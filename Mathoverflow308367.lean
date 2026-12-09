module

public import Mathoverflow308367.DihedralTowers

import Mathlib.Data.Nat.Fib.Basic

/-!
# On the set of indices of irreducible depth 3 subfactors

We study MathOverflow question 308367 (posed by Sebastien Palcoux on 15 August 2018 and edited on
20 August 2018) on the distribution and gap geometry of the set `I_n` of Jones indices of
finite-index irreducible depth-`n` type `II_1` subfactors and its minimum gap
`epsilon_n = inf { |a - b| : a, b in I_n, a != b }`, together with the higher-depth problems
formulated in Section 13 (Speculations 13.15 and 13.19 and Question 13.20) by Mainak Ghosh and
Sebastien Palcoux (2025) in the finite-index irreducible type `II_1` subfactor setting.

Working directly with concrete von Neumann algebras `VonNeumannAlgebra H` on complex Hilbert
spaces, faithful normal tracial states, standard GNS basic constructions, and iterated Jones
towers with higher relative commutant center dimensions `z_k = dim_C Z(N' cap M_{k-1})`, we prove:

1. **Local finiteness, absence of accumulation points (Question 1, affirmative for all `n >= 1`),
   closedness, and algebraic integrality**: For every `n >= 1` and every `R`, the truncated set
   `I_n cap (-infty, R]` is finite; hence `I_n` (as well as the cumulative index set `I_{<= n}`)
   has no accumulation point in the real line, is closed, and consists solely of real algebraic
   integers `>= 1`. In particular, `I_3` has no accumulation point.
2. **Multiplicative max-depth semigroup theorem**: Via spatial tensor products of finite-index
   irreducible type `II_1` subfactors and their iterated Jones towers, `I_m * I_n <= I_{max m n}`
   for all `m` and `n`.
3. **Exact low-depth spectra, higher-depth realizations, and minimal depth-3 index**: We establish
   `I_1 = {1}`, `I_2 = {d in N : d >= 2}`, `I_{<= 2} = {d in N : d >= 1}`, and `epsilon_2 = 1`
   via outer cyclic crossed products on infinite-conjugacy-class group factors; prove that
   `4 * m in I_n` for all `n >= 2` and `m >= 1` (so every `I_n` for `n >= 2` is infinite) via
   Bisch-Haagerup dihedral subfactors for outer actions of `D_n` (order `2n`); and prove that
   `(3 + sqrt 5) / 2 = 4 cos^2(pi / 5)` is the exact least element of `I_3` via the Jones `A_4`
   path-algebra subfactor, Temperley-Lieb normal-form Markov theory, and a universal harmonic
   projection-trace inequality.
4. **Vanishing minimum gap (Question 3, negative for `n = 3` and all `n >= 3`), sharp gap
   dichotomy, and uniform `O(1 / X)` decay**: Combining `I_m * I_n <= I_{max m n}` with Fibonacci
   approximations to `(3 + sqrt 5) / 2`, we prove `epsilon_3 = 0` (so `not (0 < epsilon_3)`),
   `epsilon_n = 0` and `cumulativeIndexGapInf n = 0` for all `n >= 3`, the complete dichotomy
   `0 < epsilon_n <-> n = 2` (and `0 < cumulativeIndexGapInf n <-> n = 2`) for all `n >= 2`, the
   depth-3 bound `|a - b| < 14 / X` on `I_3 cap [1, X]` for all `X >= 7`, and the depth-uniform
   bound `|a - b| < 224 / X` on `I_n cap [1, X]` for all `n >= 3` and `X >= 28`. (Question 2 on
   the unit-interval counting bound `|I_3 cap [x - 1, x]| <= x` for sufficiently large `x` remains
   open.)
-/

@[expose] public section

namespace Mathoverflow308367

set_option maxSynthPendingDepth 3

/-! ### Section 6: Jones `A_4` subfactor and least element of `I_3` -/

private theorem factor_trace_proj_normal {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {M₀ M₁ : VonNeumannAlgebra K}
    (τ₁ : NormalFaithfulTracialState M₁)
    (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] M₀.toStarSubalgebra) (hM₀₁ : M₀ ≤ M₁)
    {q : K →L[ℂ] K} (hqM : q ∈ M₁) (hqsa : IsSelfAdjoint q) (hqid : q * q = q)
    (hcm : ∀ x : M.toStarSubalgebra, (Φ x).1 * q = q * (Φ x).1)
    {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (f : ι → M.toStarSubalgebra) (x : M.toStarSubalgebra)
    (hsa : ∀ k, IsSelfAdjoint (f k).1)
    (hm : ∀ j k, j ≤ k → ((f k).1 - (f j).1).IsPositive)
    (hl : ∀ u, Filter.Tendsto (fun k => (f k).1 u) Filter.atTop (nhds (x.1 u))) :
    Filter.Tendsto (fun k => τ₁.toFun ⟨(Φ (f k)).1 * q, M₁.mul_mem (hM₀₁ (Φ (f k)).2) hqM⟩)
      Filter.atTop (nhds (τ₁.toFun ⟨(Φ x).1 * q, M₁.mul_mem (hM₀₁ (Φ x).2) hqM⟩)) := by
  let g (y : M.toStarSubalgebra) : M₁.toStarSubalgebra :=
    ⟨(Φ y).1 * q, M₁.mul_mem (hM₀₁ (Φ y).2) hqM⟩
  have hΦn := (starAlgEquivPullbackTrace Φ (restrictTrace hM₀₁ τ₁)).normal f x hsa hm hl
  have hxsa : IsSelfAdjoint x.1 := ContinuousLinearMap.ext fun u =>
    ext_inner_right ℂ fun v => by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    symm
    have h1 : Filter.Tendsto (fun k => inner ℂ ((f k).1 u) v) Filter.atTop
        (nhds (inner ℂ (x.1 u) v)) := (hl u).inner tendsto_const_nhds
    have h2 : Filter.Tendsto (fun k => inner ℂ u ((f k).1 v)) Filter.atTop
        (nhds (inner ℂ u (x.1 v))) := tendsto_const_nhds.inner (hl v)
    have heq : ∀ k, inner ℂ ((f k).1 u) v = inner ℂ u ((f k).1 v) := fun k => by
      rw [← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, (hsa k).star_eq]
    exact tendsto_nhds_unique (h1.congr heq) h2
  have hbd : ∀ k, ((Φ (x - f k)).1).IsPositive := fun k =>
    (starAlgEquiv_isPositive Φ _).mpr
      ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hxsa.sub (hsa k)), fun u =>
        ge_of_tendsto ((Complex.continuous_re.tendsto _).comp
          (((hl u).sub tendsto_const_nhds).inner tendsto_const_nhds))
          (Filter.eventually_atTop.mpr ⟨k, fun j hj =>
            (RCLike.nonneg_iff.mp ((hm k j hj).2 u)).1⟩)⟩
  have hrp : ∀ y, q * (Φ y).1 * q = (Φ y).1 * q := fun y => by
    rw [← hcm y, mul_assoc, hqid]
  have hcs : ∀ k, 0 ≤ (τ₁.toFun (g x - g (f k))).re ∧
      (τ₁.toFun (g x - g (f k))).re ≤
        (τ₁.toFun ⟨(Φ (x - f k)).1, hM₀₁ (Φ (x - f k)).2⟩).re := fun k => by
    let d := (Φ (x - f k)).1
    obtain ⟨r, hrM, hrsa, hr2⟩ := isPositive_exists_sqrt_mem M₀ (Φ (x - f k)).2 (hbd k)
    obtain ⟨z, hz⟩ := Φ.surjective ⟨r, hrM⟩
    have hcmr : r * q = q * r := by
      have := hcm z; rw [show (Φ z).1 = r from congrArg Subtype.val hz] at this; exact this
    have hgd : g x - g (f k) = ⟨q * d * q,
        M₁.mul_mem (M₁.mul_mem hqM (hM₀₁ (Φ (x - f k)).2)) hqM⟩ := Subtype.ext (by
      change (Φ x).1 * q - (Φ (f k)).1 * q = q * (Φ (x - f k)).1 * q
      rw [hrp, map_sub, AddSubgroupClass.coe_sub, sub_mul])
    have hp1 : (q * d * q).IsPositive := by
      have := isPositive_conj (hbd k) q; rwa [hqsa.star_eq] at this
    have hp2 : (d - q * d * q).IsPositive := by
      have he : d - q * d * q = star r * (1 - q) * r := by
        have hqd : q * d * q = r * q * r :=
          calc q * d * q = (q * r) * (q * r) := by
                dsimp only [d]; rw [hr2, ← mul_assoc q r r, mul_assoc (q * r) r q, hcmr]
            _ = r * ((q * q) * r) := by
                nth_rw 1 [← hcmr]; rw [mul_assoc r q (q * r), ← mul_assoc q q r]
            _ = r * q * r := by rw [hqid, ← mul_assoc]
        rw [hqd, hrsa.star_eq, mul_sub, mul_one, sub_mul]; dsimp only [d]; rw [hr2]
      rw [he]; exact isPositive_conj (isPositive_proj_compl hqsa hqid).2 r
    have h2 := (trace_isPositive_nonneg τ₁ (x := ⟨d, hM₀₁ (Φ (x - f k)).2⟩ -
      ⟨q * d * q, M₁.mul_mem (M₁.mul_mem hqM (hM₀₁ (Φ (x - f k)).2)) hqM⟩) hp2).1
    rw [map_sub, Complex.sub_re, ← hgd] at h2
    exact ⟨by rw [hgd]; exact (trace_isPositive_nonneg τ₁ hp1).1, by linarith⟩
  have hub : Filter.Tendsto (fun k =>
      (τ₁.toFun ⟨(Φ (x - f k)).1, hM₀₁ (Φ (x - f k)).2⟩).re) Filter.atTop (nhds 0) := by
    change Filter.Tendsto (fun k => τ₁.toFun ⟨(Φ (f k)).1, hM₀₁ (Φ (f k)).2⟩)
      Filter.atTop (nhds (τ₁.toFun ⟨(Φ x).1, hM₀₁ (Φ x).2⟩)) at hΦn
    have ht := (tendsto_const_nhds (x := τ₁.toFun ⟨(Φ x).1, hM₀₁ (Φ x).2⟩)).sub hΦn
    rw [sub_self] at ht
    refine ((Complex.continuous_re.tendsto 0).comp ht).congr fun k => ?_
    change (τ₁.toFun _ - τ₁.toFun _).re = (τ₁.toFun _).re
    rw [← map_sub]; congr 2; apply Subtype.ext
    change (Φ x).1 - (Φ (f k)).1 = (Φ (x - f k)).1; rw [map_sub]; rfl
  have hre0 : Filter.Tendsto (fun k => (τ₁.toFun (g x) - τ₁.toFun (g (f k))).re)
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun k => by rw [← map_sub]; exact (hcs k).1)
      (fun k => by rw [← map_sub]; exact (hcs k).2) hub
  have him0 : ∀ y : M.toStarSubalgebra, IsSelfAdjoint y.1 → (τ₁.toFun (g y)).im = 0 :=
    fun y hy => by
      have hgs : star (g y) = g y := Subtype.ext (by
        change star ((Φ y).1 * q) = (Φ y).1 * q
        have : star (Φ y).1 = (Φ y).1 := by
          change (star (Φ y)).1 = _; rw [← map_star, show star y = y from Subtype.ext hy.star_eq]
        rw [star_mul, hqsa.star_eq, this, hcm y])
      have := congrArg Complex.im (trace_map_star τ₁ (g y))
      rw [hgs, Complex.star_def, Complex.conj_im] at this; linarith
  have hre : Filter.Tendsto (fun k => (τ₁.toFun (g (f k))).re) Filter.atTop
      (nhds (τ₁.toFun (g x)).re) := by
    have := (tendsto_const_nhds (x := (τ₁.toFun (g x)).re)).sub hre0
    rw [sub_zero] at this
    exact this.congr fun k => by rw [Complex.sub_re, sub_sub_cancel]
  rw [show τ₁.toFun (g x) = (((τ₁.toFun (g x)).re : ℝ) : ℂ) from
    Complex.ext (Complex.ofReal_re _).symm ((him0 x hxsa).trans (Complex.ofReal_im _).symm)]
  exact ((Complex.continuous_ofReal.tendsto _).comp hre).congr fun k =>
    Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (him0 (f k) (hsa k)).symm)

private theorem factor_trace_mul_comm_proj {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {M₀ M₁ : VonNeumannAlgebra K}
    (hM : IsFactor M) (τ : NormalFaithfulTracialState M) (τ₁ : NormalFaithfulTracialState M₁)
    (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] M₀.toStarSubalgebra) (hM₀₁ : M₀ ≤ M₁)
    {q : K →L[ℂ] K} (hqM : q ∈ M₁) (hqsa : IsSelfAdjoint q) (hqid : q * q = q)
    (hcm : ∀ x : M.toStarSubalgebra, (Φ x).1 * q = q * (Φ x).1) (a : M.toStarSubalgebra) :
    (τ₁.toFun ⟨(Φ a).1 * q, M₁.mul_mem (hM₀₁ (Φ a).2) hqM⟩).re =
    (τ.toFun a).re * (τ₁.toFun ⟨q, hqM⟩).re := by
  let sq : ℝ := (τ₁.toFun ⟨q, hqM⟩).re
  have hsnn := trace_isPositive_nonneg τ₁ (x := ⟨q, hqM⟩) (isPositive_proj_compl hqsa hqid).1
  let c : ℝ := (1 + sq)⁻¹
  have hc : 0 < c := inv_pos.mpr (by linarith [hsnn.1])
  let g (x : M.toStarSubalgebra) : M₁.toStarSubalgebra :=
    ⟨(Φ x).1 * q, M₁.mul_mem (hM₀₁ (Φ x).2) hqM⟩
  have hmΦ : ∀ u v : M.toStarSubalgebra, (Φ (u * v)).1 = (Φ u).1 * (Φ v).1 :=
    fun u v => by rw [map_mul]; rfl
  have hgsq : ∀ x, g (star x * x) = star (g x) * g x := fun x => Subtype.ext (by
    change (Φ (star x * x)).1 * q = star ((Φ x).1 * q) * ((Φ x).1 * q)
    have h1 : (Φ (star x * x)).1 = star (Φ x).1 * (Φ x).1 := by
      rw [hmΦ, map_star]; rfl
    calc (Φ (star x * x)).1 * q = star (Φ x).1 * (((Φ x).1 * q) * q) := by
          rw [h1, mul_assoc, mul_assoc, hqid]
      _ = star ((Φ x).1 * q) * ((Φ x).1 * q) := by
          have hcs : star (Φ x).1 * q = q * star (Φ x).1 := by
            have := hcm (star x); rwa [map_star] at this
          rw [star_mul, hqsa.star_eq, ← hcs, mul_assoc (star (Φ x).1),
            ← mul_assoc q (Φ x).1, ← hcm x, mul_assoc (Φ x).1])
  let σ : NormalFaithfulTracialState M :=
    { toFun := ⟨⟨fun x => (c : ℂ) * (τ.toFun x + τ₁.toFun (g x)), fun u v => by
          have : g (u + v) = g u + g v := Subtype.ext (by
            change (Φ (u + v)).1 * q = (Φ u).1 * q + (Φ v).1 * q
            rw [map_add, AddMemClass.coe_add, add_mul])
          change (c : ℂ) * (τ.toFun (u + v) + τ₁.toFun (g (u + v))) = _
          rw [this, map_add, map_add]; ring⟩,
        fun z u => by
          have : g (z • u) = z • g u := Subtype.ext (by
            change (Φ (z • u)).1 * q = z • ((Φ u).1 * q)
            rw [map_smul, SetLike.val_smul, smul_mul_assoc])
          change (c : ℂ) * (τ.toFun (z • u) + τ₁.toFun (g (z • u))) =
            z • ((c : ℂ) * (τ.toFun u + τ₁.toFun (g u)))
          rw [this, map_smul τ.toFun, map_smul τ₁.toFun]; simp only [smul_eq_mul]; ring⟩
      map_one := by
        have h1 : g 1 = ⟨q, hqM⟩ := Subtype.ext (by
          change (Φ 1).1 * q = q; rw [map_one, OneMemClass.coe_one, one_mul])
        have hsi : τ₁.toFun ⟨q, hqM⟩ = (sq : ℂ) := Complex.ext rfl hsnn.2
        change (c : ℂ) * (τ.toFun 1 + τ₁.toFun (g 1)) = 1
        rw [τ.map_one, h1, hsi, show (1 : ℂ) + sq = ((1 + sq : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith [hsnn.1]), Complex.ofReal_one]
      map_star_mul_self_nonneg x := by
        have n1 := τ.map_star_mul_self_nonneg x
        have n2 := τ₁.map_star_mul_self_nonneg (g x)
        change 0 ≤ ((c : ℂ) * (τ.toFun (star x * x) + τ₁.toFun (g (star x * x)))).re ∧
          ((c : ℂ) * (τ.toFun (star x * x) + τ₁.toFun (g (star x * x)))).im = 0
        rw [hgsq x]; obtain ⟨r1, i1⟩ := n1; obtain ⟨r2, i2⟩ := n2
        have h12 : τ.toFun (star x * x) + τ₁.toFun (star (g x) * g x) =
            (((τ.toFun (star x * x)).re + (τ₁.toFun (star (g x) * g x)).re : ℝ) : ℂ) :=
          Complex.ext (by simp only [Complex.add_re, Complex.ofReal_re])
            (by simp only [Complex.add_im, Complex.ofReal_im, i1, i2, add_zero])
        rw [h12, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨mul_nonneg hc.le (add_nonneg r1 r2), rfl⟩
      eq_zero_of_map_star_mul_self x hx := by
        have hr := congrArg Complex.re hx
        change ((c : ℂ) * (τ.toFun (star x * x) + τ₁.toFun (g (star x * x)))).re = 0 at hr
        rw [hgsq x] at hr
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero] at hr
        have h0 : (τ.toFun (star x * x)).re = 0 := by
          have := (mul_eq_zero.mp hr).resolve_left hc.ne'
          linarith [(τ.map_star_mul_self_nonneg x).1, (τ₁.map_star_mul_self_nonneg (g x)).1]
        exact τ.eq_zero_of_map_star_mul_self x
          (Complex.ext h0 (τ.map_star_mul_self_nonneg x).2)
      map_mul_comm u v := by
        change (c : ℂ) * (τ.toFun (u * v) + τ₁.toFun (g (u * v))) =
          (c : ℂ) * (τ.toFun (v * u) + τ₁.toFun (g (v * u)))
        have e1 : g (u * v) = g u * ⟨(Φ v).1, hM₀₁ (Φ v).2⟩ := Subtype.ext (by
          change (Φ (u * v)).1 * q = (Φ u).1 * q * (Φ v).1
          rw [hmΦ, mul_assoc, hcm v, ← mul_assoc])
        have e2 : g (v * u) = ⟨(Φ v).1, hM₀₁ (Φ v).2⟩ * g u := Subtype.ext (by
          change (Φ (v * u)).1 * q = (Φ v).1 * ((Φ u).1 * q)
          rw [hmΦ, mul_assoc])
        rw [τ.map_mul_comm u v, e1, e2, τ₁.map_mul_comm]
      normal f x hsa hm hl := ((τ.normal f x hsa hm hl).add
        (factor_trace_proj_normal τ₁ Φ hM₀₁ hqM hqsa hqid hcm f x hsa hm hl)).const_mul (c : ℂ) }
  have he := congrArg (fun f => (f a).re) (unique_trace_of_isFactor hM σ τ)
  change ((c : ℂ) * (τ.toFun a + τ₁.toFun (g a))).re = (τ.toFun a).re at he
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at he
  have hpos : (1 + sq) ≠ 0 := by linarith [hsnn.1]
  have hmul := congrArg ((1 + sq) * ·) he
  dsimp only [c] at hmul; rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul] at hmul
  linarith

private theorem proj_sandwich_trace_le {K : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M₁ : VonNeumannAlgebra K} (τ₁ : NormalFaithfulTracialState M₁)
    {a e b : K →L[ℂ] K} {t lam : ℝ}
    (haM : a ∈ M₁) (heM : e ∈ M₁) (hbM : b ∈ M₁)
    (hasa : IsSelfAdjoint a) (haid : a * a = a) (hesa : IsSelfAdjoint e)
    (hbsa : IsSelfAdjoint b) (hbid : b * b = b) (hcm : a * b = b * a)
    (hbe : b * e = a * e) (heae : e * a * e = (t : ℂ) • e) (ht : 0 < t)
    (htre : τ₁.toFun ⟨a * e, M₁.mul_mem haM heM⟩ = (lam⁻¹ : ℂ) * (t : ℂ)) :
    lam⁻¹ ≤ (τ₁.toFun ⟨a * b, M₁.mul_mem haM hbM⟩).re := by
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  let ei : K →L[ℂ] K := ((t⁻¹ : ℝ) : ℂ) • (a * e * a)
  let qi : K →L[ℂ] K := a * b
  have heisa : IsSelfAdjoint ei := by
    dsimp only [ei]; rw [IsSelfAdjoint, star_smul, star_mul, star_mul, hasa.star_eq, hesa.star_eq,
      ← mul_assoc, Complex.star_def, Complex.conj_ofReal]
  have heiid : ei * ei = ei := by
    dsimp only [ei]; rw [smul_mul_smul_comm, show a * e * a * (a * e * a) = (t : ℂ) • (a * e * a) by
      calc a * e * a * (a * e * a) = a * (e * (a * a) * e) * a := by simp only [mul_assoc]
        _ = (t : ℂ) • (a * e * a) := by rw [haid, heae, mul_smul_comm, smul_mul_assoc],
      smul_smul, Complex.ofReal_inv, mul_assoc, inv_mul_cancel₀ htc, mul_one]
  have hqisa : IsSelfAdjoint qi := by
    dsimp only [qi]; rw [IsSelfAdjoint, star_mul, hbsa.star_eq, hasa.star_eq, ← hcm]
  have hqiid : qi * qi = qi := by
    dsimp only [qi]; calc a * b * (a * b) = a * ((b * a) * b) := by simp only [mul_assoc]
      _ = (a * a) * (b * b) := by rw [← hcm]; simp only [mul_assoc]
      _ = a * b := by rw [haid, hbid]
  have hqei : qi * ei = ei := by
    dsimp only [qi, ei]; rw [mul_smul_comm]; congr 1
    calc a * b * (a * e * a) = b * ((a * a) * (e * a)) := by rw [hcm]; simp only [mul_assoc]
      _ = (a * (b * e)) * a := by rw [haid, ← mul_assoc b a, ← hcm]; simp only [mul_assoc]
      _ = a * e * a := by rw [hbe, ← mul_assoc a a e, haid]
  have heqi : ei * qi = ei := by
    have := congrArg star hqei; rwa [star_mul, heisa.star_eq, hqisa.star_eq] at this
  have hpos : (qi - ei).IsPositive := (isPositive_proj_compl (hqisa.sub heisa)
    (by rw [sub_mul, mul_sub, mul_sub, hqiid, heiid, hqei, heqi]; abel)).1
  have haeM : a * e ∈ M₁ := M₁.mul_mem haM heM
  have heiM : ei ∈ M₁ := M₁.toStarSubalgebra.smul_mem (M₁.mul_mem haeM haM) _
  have hqiM : qi ∈ M₁ := M₁.mul_mem haM hbM
  have hle := (trace_isPositive_nonneg τ₁ (x := ⟨qi, hqiM⟩ - ⟨ei, heiM⟩) hpos).1
  have he1 : (⟨ei, heiM⟩ : M₁.toStarSubalgebra) = ((t⁻¹ : ℝ) : ℂ) • (⟨a * e, haeM⟩ * ⟨a, haM⟩) :=
    rfl
  have he2 : (⟨a, haM⟩ : M₁.toStarSubalgebra) * ⟨a * e, haeM⟩ = ⟨a * e, haeM⟩ :=
    Subtype.ext (by change a * (a * e) = a * e; rw [← mul_assoc, haid])
  have hti : τ₁.toFun ⟨ei, heiM⟩ = (lam⁻¹ : ℂ) := by
    rw [he1, map_smul, τ₁.map_mul_comm, he2, htre, smul_eq_mul, Complex.ofReal_inv,
      mul_left_comm ((t : ℂ)⁻¹) ((lam : ℂ)⁻¹) (t : ℂ), inv_mul_cancel₀ htc, mul_one]
  rw [map_sub, hti, ← Complex.ofReal_inv, Complex.sub_re, Complex.ofReal_re] at hle; linarith

private theorem relComm_inv_trace_sum_le {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {N M : VonNeumannAlgebra H} {M₀ M₁ : VonNeumannAlgebra K}
    {Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] M₀.toStarSubalgebra} {Ω : K} {lam : ℝ}
    (hN : IsFactor N) (hM : IsFactor M) (τ : NormalFaithfulTracialState M)
    (hbc : IsStandardBasicConstruction N M M₀ M₁ Φ Ω lam)
    {r : ℕ} (p : Fin r → H →L[ℂ] H)
    (hp : ∀ i, p i ∈ M ∧ p i ∈ N.commutant ∧ p i ≠ 0 ∧ IsSelfAdjoint (p i) ∧ p i * p i = p i)
    (horth : ∀ i j, i ≠ j → p i * p j = 0) :
    ∑ i : Fin r, ((τ.toFun ⟨p i, (hp i).1⟩).re)⁻¹ ≤ lam := by
  obtain ⟨hlam, hNM, hd, ⟨τ₀, htr₀⟩, hgen, _, ⟨τ₁, hτ₁₀, hτ₁e⟩⟩ := hbc
  have hτeq : ∀ x, τ₀.toFun x = τ.toFun x :=
    fun x => congrArg (· x) (unique_trace_of_isFactor hM τ₀ τ)
  have htr : ∀ x, inner ℂ Ω ((Φ x).1 Ω) = τ.toFun x := fun x => (htr₀ x).trans (hτeq x)
  let π : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K) := M₀.toStarSubalgebra.subtype.comp Φ.toStarAlgHom
  obtain ⟨R, hRa, _, hRs, hRc⟩ := exists_right_mul_hom τ π Ω hd htr
  have hRmul : ∀ a b, R a * R b = R (b * a) := fun a b => eq_of_eq_on_dense hd
    (by rintro _ ⟨w, rfl⟩; change R a (R b (π w Ω)) = R (b * a) (π w Ω)
        rw [hRa, hRa, hRa, mul_assoc])
  have hM₀₁ : M₀ ≤ M₁ := hgen ▸ fun x hx => subset_vonNeumannGenerate _ (Or.inl hx)
  let J := jonesSubspace N M M₀ Φ Ω
  have : CompleteSpace J := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let e : K →L[ℂ] K := jonesProjection N M M₀ Φ Ω
  have heM₁ : e ∈ M₁ := hgen ▸ subset_vonNeumannGenerate _ (Or.inr rfl)
  have hesa : IsSelfAdjoint e := isSelfAdjoint_starProjection J
  have heid : e * e = e := J.isIdempotentElem_starProjection
  let pS (i : Fin r) : M.toStarSubalgebra := ⟨p i, (hp i).1⟩
  have hpJ : ∀ i, ∀ u ∈ J, R (pS i) u = π (pS i) u := fun i u hu => sub_eq_zero.mp
    (closure_minimal ((Submodule.span_le (p := LinearMap.ker (R (pS i) - π (pS i)).toLinearMap)).mpr
      fun _ h => by
        rcases h with ⟨y, hyN, rfl⟩
        change R (pS i) (π y Ω) - π (pS i) (π y Ω) = 0; rw [sub_eq_zero]
        rw [hRa, ← clm_mul_apply, ← map_mul]; congr 2; apply Subtype.ext
        exact (VonNeumannAlgebra.mem_commutant_iff.mp (hp i).2.1) y.1 hyN)
      (isClosed_eq (R (pS i) - π (pS i)).continuous continuous_zero) hu)
  have hRM₁ : ∀ i, R (pS i) ∈ M₁ := fun i => by
    rw [← M₁.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]; intro W hW
    have hWπ : ∀ x, W * π x = π x * W := fun x =>
      ((VonNeumannAlgebra.mem_commutant_iff.mp hW) _ (hM₀₁ (Φ x).2)).symm
    have hWe : W * e = e * W := ((VonNeumannAlgebra.mem_commutant_iff.mp hW) e heM₁).symm
    have hWΩ : W Ω ∈ J := by
      have heΩ : e Ω = Ω := Submodule.starProjection_eq_self_iff.mpr
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, N.one_mem, by simp⟩))
      rw [← heΩ, show W (e Ω) = e (W Ω) from congrArg (· Ω) hWe]
      exact Submodule.starProjection_apply_mem J (W Ω)
    exact eq_of_eq_on_dense hd (by
      rintro _ ⟨x, rfl⟩
      have hRx : R (pS i) * π x = π x * R (pS i) :=
        ((VonNeumannAlgebra.mem_commutant_iff.mp (hRc (pS i))) (π x)
          (subset_vonNeumannGenerate _ ⟨x, rfl⟩)).symm
      change W (R (pS i) (π x Ω)) = R (pS i) (W (π x Ω))
      rw [show W (π x Ω) = π x (W Ω) from congrArg (· Ω) (hWπ x),
        show R (pS i) (π x (W Ω)) = π x (R (pS i) (W Ω)) from congrArg (· (W Ω)) hRx,
        hpJ i _ hWΩ]
      rw [show π (pS i) (W Ω) = W (π (pS i) Ω) from (congrArg (· Ω) (hWπ (pS i))).symm,
        show π x (W (π (pS i) Ω)) = W (π x (π (pS i) Ω)) from
          (congrArg (· (π (pS i) Ω)) (hWπ x)).symm,
        show W (π x (π (pS i) Ω)) = W (R (pS i) (π x Ω)) from congrArg W
          (by rw [← clm_mul_apply, ← map_mul, ← hRa])])
  have hRsa : ∀ i, IsSelfAdjoint (R (pS i)) := fun i => by
    rw [IsSelfAdjoint, hRs, show star (pS i) = pS i from Subtype.ext (hp i).2.2.2.1.star_eq]
  have hRid : ∀ i, R (pS i) * R (pS i) = R (pS i) := fun i => by
    rw [hRmul, show pS i * pS i = pS i from Subtype.ext (hp i).2.2.2.2]
  let t (i : Fin r) : ℝ := (τ.toFun (pS i)).re
  let s (i : Fin r) : ℝ := (τ₁.toFun ⟨R (pS i), hRM₁ i⟩).re
  have hteq : ∀ i, τ.toFun (pS i) = (t i : ℂ) ∧ 0 < t i := fun i => by
    have hsp : star (pS i) * pS i = pS i :=
      Subtype.ext (by change star (p i) * p i = p i; rw [(hp i).2.2.2.1.star_eq, (hp i).2.2.2.2])
    have hnn := τ.map_star_mul_self_nonneg (pS i); rw [hsp] at hnn
    refine ⟨Complex.ext rfl hnn.2, lt_of_le_of_ne hnn.1 fun h0 => (hp i).2.2.1
      (congrArg Subtype.val (τ.eq_zero_of_map_star_mul_self (pS i)
        (by rw [hsp]; exact Complex.ext h0.symm hnn.2)))⟩
  have hsnn : ∀ i, 0 ≤ s i := fun i =>
    (trace_isPositive_nonneg τ₁ (isPositive_proj_compl (hRsa i) (hRid i)).1).1
  have hprod : ∀ i, (τ₁.toFun ⟨π (pS i) * R (pS i), M₁.mul_mem (hM₀₁ (Φ (pS i)).2) (hRM₁ i)⟩).re =
      t i * s i := fun i => factor_trace_mul_comm_proj hM τ τ₁ Φ hM₀₁ (hRM₁ i) (hRsa i) (hRid i)
    (fun x => (VonNeumannAlgebra.mem_commutant_iff.mp (hRc (pS i))) (π x)
      (subset_vonNeumannGenerate _ ⟨x, rfl⟩)) (pS i)
  obtain ⟨E, _, hEtr, _, _, _, hEc⟩ := exists_conditional_expectation hNM τ
  have htrπ : ∀ u : M.toStarSubalgebra, inner ℂ Ω (π u Ω) = τ.toFun u := htr
  have heEx : ∀ x : M.toStarSubalgebra, e (π x Ω) = π ⟨(E x).1, hNM (E x).2⟩ Ω := fun x => by
    have hm : π ⟨(E x).1, hNM (E x).2⟩ Ω ∈ J := Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨_, (E x).2, rfl⟩)
    have hor : ∀ u ∈ J, inner ℂ u (π x Ω - π ⟨(E x).1, hNM (E x).2⟩ Ω) = 0 :=
      fun u hu => closure_minimal ((Submodule.span_le (p := ⟨⟨⟨{u | inner ℂ u _ = 0},
        by
          intro a b ha hb; rw [Set.mem_ofPred_eq] at ha hb ⊢
          rw [inner_add_left, ha, hb, add_zero]⟩,
          by change inner ℂ (0 : K) _ = 0; exact inner_zero_left _⟩,
        by intro z a ha; rw [Set.mem_ofPred_eq] at ha ⊢; rw [inner_smul_left, ha, mul_zero]⟩)).mpr
        fun _ hz => by
          rcases hz with ⟨z, hzN, rfl⟩
          change inner ℂ (π z Ω) _ = 0
          rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_right (π z),
            ← ContinuousLinearMap.adjoint_inner_right (π z),
            ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
            ← clm_mul_apply, ← clm_mul_apply, ← map_mul, ← map_mul, htrπ, htrπ]
          exact sub_eq_zero.mpr (hEtr x ⟨(star z).1, N.star_mem' hzN⟩).symm)
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hu
    have hd' : e (π x Ω) - π ⟨(E x).1, hNM (E x).2⟩ Ω ∈ J :=
      J.sub_mem (Submodule.starProjection_apply_mem J _) hm
    have hed : e (e (π x Ω) - π ⟨(E x).1, hNM (E x).2⟩ Ω) =
        e (π x Ω) - π ⟨(E x).1, hNM (E x).2⟩ Ω :=
      Submodule.starProjection_eq_self_iff.mpr hd'
    have h2 : inner ℂ (e (π x Ω) - π ⟨(E x).1, hNM (E x).2⟩ Ω) (π x Ω - e (π x Ω)) = 0 := by
      rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left e,
        ← ContinuousLinearMap.star_eq_adjoint, hesa.star_eq, hed, sub_self]
    have hd0 := congrArg₂ (· - ·) (hor _ hd') h2
    rw [← inner_sub_right, sub_sub_sub_cancel_left, sub_self] at hd0
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hd0)
  have hle_i : ∀ i, lam⁻¹ * (t i)⁻¹ ≤ s i := fun i => by
    have hEp : (E (pS i)).1 = (t i : ℂ) • 1 := by
      obtain ⟨z, hz⟩ := hN.2 (E (pS i)).1 (E (pS i)).2 (VonNeumannAlgebra.mem_commutant_iff.mpr
        fun y hy => hEc (pS i) y hy ((VonNeumannAlgebra.mem_commutant_iff.mp (hp i).2.1) y hy))
      have h1 := hEtr (pS i) ⟨1, N.one_mem⟩
      have ho : (⟨(1 : H →L[ℂ] H), hNM N.one_mem⟩ : M.toStarSubalgebra) = 1 := rfl
      rw [ho, one_mul, one_mul, show (⟨(E (pS i)).1, hNM (E (pS i)).2⟩ : M.toStarSubalgebra) =
        z • 1 from Subtype.ext hz, map_smul, τ.map_one, smul_eq_mul, mul_one, (hteq i).1] at h1
      exact hz.trans (congrArg (· • (1 : H →L[ℂ] H)) h1)
    have hepe : e * π (pS i) * e = (t i : ℂ) • e := eq_of_eq_on_dense hd (by
      rintro _ ⟨x, rfl⟩
      have heu : ∀ w ∈ J, inner ℂ w (π (pS i) (e (π x Ω)) - (t i : ℂ) • e (π x Ω)) = 0 :=
        fun w hw => closure_minimal ((Submodule.span_le (p := ⟨⟨⟨{w | inner ℂ w
          (π (pS i) (e (π x Ω)) - (t i : ℂ) • e (π x Ω)) = 0},
          by
            intro a b ha hb; rw [Set.mem_ofPred_eq] at ha hb ⊢
            rw [inner_add_left, ha, hb, add_zero]⟩,
            by change inner ℂ (0 : K) _ = 0; exact inner_zero_left _⟩,
          by
            intro z a ha; rw [Set.mem_ofPred_eq] at ha ⊢
            rw [inner_smul_left, ha, mul_zero]⟩)).mpr fun _ h => by
          rcases h with ⟨y, hyN, rfl⟩
          let ys : M.toStarSubalgebra := ⟨y.1, hNM hyN⟩
          change inner ℂ (π ys Ω) _ = 0
          rw [heEx x, inner_sub_right, inner_smul_right,
            ← ContinuousLinearMap.adjoint_inner_right (π ys),
            ← ContinuousLinearMap.adjoint_inner_right (π ys),
            ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
            ← clm_mul_apply, ← clm_mul_apply,
            ← clm_mul_apply, ← map_mul, ← map_mul, ← map_mul, htrπ, htrπ]
          let uN : N.toStarSubalgebra := ⟨((star ys) * ⟨(E x).1, hNM (E x).2⟩).1,
            N.mul_mem (N.star_mem' hyN) (E x).2⟩
          have h1 := hEtr (pS i) uN
          have h2 : (⟨uN.1, hNM uN.2⟩ : M.toStarSubalgebra) * pS i =
              star ys * pS i * ⟨(E x).1, hNM (E x).2⟩ := Subtype.ext (by
            change (star ys).1 * (E x).1 * p i = (star ys).1 * p i * (E x).1
            rw [mul_assoc, mul_assoc, (VonNeumannAlgebra.mem_commutant_iff.mp (hp i).2.1) _ (E
              x).2])
          have h3 : (⟨uN.1, hNM uN.2⟩ : M.toStarSubalgebra) *
              ⟨(E (pS i)).1, hNM (E (pS i)).2⟩ = (t i : ℂ) • (star ys * ⟨(E x).1, hNM (E x).2⟩) :=
            Subtype.ext (by change (star ys).1 * (E x).1 * (E (pS i)).1 = _
                            rw [hEp, mul_smul_comm, mul_one]; rfl)
          rw [h2, h3, map_smul, smul_eq_mul] at h1
          exact sub_eq_zero.mpr h1.symm)
          (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hw
      have hee : e (e (π x Ω)) = e (π x Ω) := congrArg (· (π x Ω)) heid
      change e (π (pS i) (e (π x Ω))) = (t i : ℂ) • e (π x Ω)
      rw [← sub_eq_zero]
      conv_lhs => arg 2; arg 2; rw [← hee]
      rw [← map_smul e, ← map_sub e]
      exact (Submodule.starProjection_apply_eq_zero_iff J).mpr
        ((Submodule.mem_orthogonal J _).mpr heu))
    have hti : 0 < t i := (hteq i).2
    have hpsa : IsSelfAdjoint (π (pS i)) := by
      rw [IsSelfAdjoint, ← map_star, show star (pS i) = pS i from
        Subtype.ext (hp i).2.2.2.1.star_eq]
    have hpid : π (pS i) * π (pS i) = π (pS i) := by
      rw [← map_mul, show pS i * pS i = pS i from Subtype.ext (hp i).2.2.2.2]
    have hle : lam⁻¹ ≤ (τ₁.toFun ⟨π (pS i) * R (pS i),
        M₁.mul_mem (hM₀₁ (Φ (pS i)).2) (hRM₁ i)⟩).re :=
      proj_sandwich_trace_le (lam := lam) τ₁ (hM₀₁ (Φ (pS i)).2) heM₁ (hRM₁ i) hpsa hpid hesa
        (hRsa i) (hRid i)
        ((VonNeumannAlgebra.mem_commutant_iff.mp (hRc (pS i))) _
          (subset_vonNeumannGenerate _ ⟨pS i, rfl⟩))
        (ContinuousLinearMap.ext fun u => hpJ i _ (Submodule.starProjection_apply_mem J u))
        hepe hti ((hτ₁e (pS i) (M₁.mul_mem (hM₀₁ (Φ (pS i)).2) heM₁)).trans
          (by rw [htr (pS i), (hteq i).1, Complex.ofReal_inv]))
    rw [hprod i] at hle
    have := (div_le_iff₀' hti).mpr hle; rwa [div_eq_mul_inv] at this
  have hsum_s : ∑ i : Fin r, s i ≤ 1 := by
    let P := ∑ i : Fin r, R (pS i)
    have hPsa : IsSelfAdjoint P := by
      rw [IsSelfAdjoint, star_sum]; exact Finset.sum_congr rfl fun i _ => (hRsa i).star_eq
    have hPid : P * P = P := by
      dsimp [P]; simp_rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]; · exact hRid i
      · intro j _ hj; rw [hRmul, show pS j * pS i = 0 from Subtype.ext (horth j i hj),
          show R 0 = 0 from eq_of_eq_on_dense hd (by
            rintro _ ⟨w, rfl⟩; change R 0 (π w Ω) = 0; rw [hRa, mul_zero, map_zero]; rfl)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hPM : P ∈ M₁ := M₁.toStarSubalgebra.sum_mem fun i _ => hRM₁ i
    have h := (trace_isPositive_nonneg τ₁ (x := ⟨1 - P, M₁.sub_mem M₁.one_mem hPM⟩)
      (isPositive_proj_compl hPsa hPid).2).1
    rw [show (⟨1 - P, M₁.sub_mem M₁.one_mem hPM⟩ : M₁.toStarSubalgebra) = 1 -
      ∑ i : Fin r, ⟨R (pS i), hRM₁ i⟩ from Subtype.ext (by
          simp [P, AddSubmonoidClass.coe_finsetSum]),
      map_sub, τ₁.map_one, map_sum, Complex.sub_re, Complex.one_re, Complex.re_sum] at h
    linarith
  have h1 := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hle_i i).trans hsum_s
  rw [← Finset.mul_sum] at h1
  have := mul_le_mul_of_nonneg_left h1 hlam.le
  rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul, mul_one] at this

private noncomputable def a4Phi : ℝ := (1 + Real.sqrt 5) / 2

private theorem a4Phi_props :
    1 < a4Phi ∧ a4Phi < 2 ∧ 0 < a4Phi ∧ a4Phi ^ 2 = a4Phi + 1 ∧
    a4Phi ^ 2 = (3 + Real.sqrt 5) / 2 ∧ ((a4Phi : ℂ)) ^ 2 = (a4Phi : ℂ) + 1 ∧
    (a4Phi : ℂ) ≠ 0 := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hl : (2 : ℝ) < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hu : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  have hsq : a4Phi ^ 2 = a4Phi + 1 := by dsimp [a4Phi]; nlinarith
  exact ⟨by dsimp [a4Phi]; linarith, by dsimp [a4Phi]; linarith, by dsimp [a4Phi]; linarith,
    hsq, by dsimp [a4Phi]; nlinarith, by exact_mod_cast hsq,
    Complex.ofReal_ne_zero.mpr (by dsimp [a4Phi]; linarith)⟩

private def a4Adj (u v : Fin 4) : Prop := (u.1 : ℤ) - v.1 = 1 ∨ (v.1 : ℤ) - u.1 = 1

private instance a4AdjDec : DecidableRel a4Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private noncomputable def a4Mu : Fin 4 → ℝ := ![1, a4Phi, a4Phi, 1]

private theorem a4Mu_props :
    (∀ u, 0 < a4Mu u) ∧
    ∀ u, ∑ v ∈ Finset.univ.filter (a4Adj u), a4Mu v = a4Phi * a4Mu u := by
  obtain ⟨_, _, hp, hsq, _, _, _⟩ := a4Phi_props
  refine ⟨fun u => by fin_cases u <;> simp [a4Mu, hp], fun u => ?_⟩
  rw [Finset.sum_filter]
  fin_cases u <;> simp [Fin.sum_univ_four, a4Adj, a4Mu] <;> linarith

private def A4Path (m : ℕ) : Type :=
  {p : Fin (m + 1) → Fin 4 // p 0 = 0 ∧ ∀ i : Fin m, a4Adj (p i.castSucc) (p i.succ)}

private instance a4PathFintype (m : ℕ) : Fintype (A4Path m) :=
  Subtype.fintype fun p : Fin (m + 1) → Fin 4 => p 0 = 0 ∧ ∀ i : Fin m,
    a4Adj (p i.castSucc) (p i.succ)

private instance a4PathDecEq (m : ℕ) : DecidableEq (A4Path m) :=
  fun _ _ => Subtype.instDecidableEq _ _

private def pInit {m : ℕ} (p : A4Path (m + 1)) : A4Path m :=
  ⟨fun i => p.1 i.castSucc, p.2.1, fun i => p.2.2 i.castSucc⟩

private def pSnoc {m : ℕ} (p : A4Path m) (v : Fin 4) (h : a4Adj (p.1 (Fin.last m)) v) :
    A4Path (m + 1) :=
  ⟨Fin.snoc p.1 v, by simp [Fin.snoc, p.2.1], fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [Fin.snoc] using h
    · rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]; exact p.2.2 j⟩

private theorem pInit_snoc {m : ℕ} (p : A4Path m) (v : Fin 4) (h : a4Adj (p.1 (Fin.last m)) v) :
    pInit (pSnoc p v h) = p := Subtype.ext (funext fun j => by simp [pInit, pSnoc])

private theorem pSnoc_last {m : ℕ} (p : A4Path m) (v : Fin 4) (h : a4Adj (p.1 (Fin.last m)) v) :
    (pSnoc p v h).1 (Fin.last (m + 1)) = v := by simp [pSnoc]

private theorem pSnoc_cast {m : ℕ} (p : A4Path m) (v : Fin 4) (h : a4Adj (p.1 (Fin.last m)) v)
    (j : Fin (m + 1)) : (pSnoc p v h).1 j.castSucc = p.1 j := by simp [pSnoc]

private def isPAlg {m : ℕ} (A : Matrix (A4Path m) (A4Path m) ℂ) : Prop :=
  ∀ p q, p.1 (Fin.last m) ≠ q.1 (Fin.last m) → A p q = 0

private noncomputable def PAlg (m : ℕ) : StarSubalgebra ℂ (Matrix (A4Path m) (A4Path m) ℂ) where
  carrier := {A | isPAlg A}
  mul_mem' {A B} hA hB p q hpq := by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun r _ => ?_
    by_cases h : p.1 (Fin.last m) = r.1 (Fin.last m)
    · rw [hB r q (h ▸ hpq), mul_zero]
    · rw [hA p r h, zero_mul]
  one_mem' p q hpq := Matrix.one_apply_ne fun e => hpq (e ▸ rfl)
  add_mem' {A B} hA hB p q hpq := by simp [hA p q hpq, hB p q hpq]
  zero_mem' _ _ _ := rfl
  algebraMap_mem' z p q hpq := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
      Matrix.one_apply_ne fun e : p = q => hpq (e ▸ rfl), smul_zero]
  star_mem' {A} hA p q hpq := by simp [Matrix.star_apply, hA q p hpq.symm]

private noncomputable def pStep (m : ℕ) : PAlg m →⋆ₐ[ℂ] PAlg (m + 1) where
  toFun A := ⟨fun p q =>
      if p.1 (Fin.last (m + 1)) = q.1 (Fin.last (m + 1)) then A.1 (pInit p) (pInit q) else 0,
    fun p q hpq => ite_eq_right hpq⟩
  map_one' := Subtype.ext (by
    ext p q; change (if _ then (1 : Matrix _ _ ℂ) _ _ else 0) = (1 : Matrix _ _ ℂ) p q
    have hiff : ∀ h : p.1 (Fin.last (m + 1)) = q.1 (Fin.last (m + 1)), pInit p = pInit q ↔ p = q :=
      fun h => ⟨fun e => Subtype.ext (funext fun i => Fin.lastCases h
        (fun j => congrArg (fun r : A4Path m => r.1 j) e) i), congrArg pInit⟩
    by_cases h : p.1 (Fin.last (m + 1)) = q.1 (Fin.last (m + 1))
    · rw [ite_eq_left h]; simp [Matrix.one_apply, hiff h]
    · rw [ite_eq_right h, Matrix.one_apply_ne fun e : p = q => h (e ▸ rfl)])
  map_zero' := Subtype.ext (by ext; change (if _ then (0 : ℂ) else 0) = 0; simp)
  map_add' A B := Subtype.ext (Matrix.ext fun p q => by
    change (if _ then A.1 _ _ + B.1 _ _ else 0) = (if _ then A.1 _ _ else 0) + (if _ then
      B.1 _ _ else 0)
    split_ifs <;> simp)
  commutes' z := Subtype.ext (by
    ext p q; simp only [Algebra.algebraMap_eq_smul_one]
    change (if _ then z * (1 : Matrix _ _ ℂ) _ _ else 0) = z * (1 : Matrix _ _ ℂ) p q
    split_ifs with h
    · have : pInit p = pInit q ↔ p = q := ⟨fun e => Subtype.ext (funext fun i => Fin.lastCases h
        (fun j => congrArg (fun r : A4Path m => r.1 j) e) i), congrArg pInit⟩
      simp [Matrix.one_apply, this]
    · rw [Matrix.one_apply_ne fun e : p = q => h (e ▸ rfl), mul_zero])
  map_mul' A B := Subtype.ext (by
    refine Matrix.ext fun p q => ?_
    change (if p.1 (Fin.last (m + 1)) = q.1 (Fin.last (m + 1)) then (A.1 *
      B.1) (pInit p) (pInit q) else 0) =
      ∑ r : A4Path (m + 1), (if p.1 (Fin.last (m + 1)) = r.1 (Fin.last (m + 1)) then
        A.1 (pInit p) (pInit r) else 0) *
        (if r.1 (Fin.last (m + 1)) = q.1 (Fin.last (m + 1)) then B.1 (pInit r) (pInit q) else 0)
    by_cases h : p.1 (Fin.last (m + 1)) = q.1 (Fin.last (m + 1))
    · rw [ite_eq_left h, Matrix.mul_apply]
      let v := p.1 (Fin.last (m + 1))
      have hpv : a4Adj ((pInit p).1 (Fin.last m)) v := p.2.2 (Fin.last m)
      symm; refine Finset.sum_bij_ne_zero (fun r _ _ => pInit r)
        (fun _ _ _ => Finset.mem_univ _)
        (fun r₁ _ h1 r₂ _ h2 he => Subtype.ext (funext fun i => Fin.lastCases (by
          have e1 : r₁.1 (Fin.last (m + 1)) = v := by
            by_contra hn; exact h1 (by rw [ite_eq_right (Ne.symm hn), zero_mul])
          have e2 : r₂.1 (Fin.last (m + 1)) = v := by
            by_contra hn; exact h2 (by rw [ite_eq_right (Ne.symm hn), zero_mul])
          exact e1.trans e2.symm) (fun j => congrArg (fun u : A4Path m => u.1 j) he) i))
        (fun s _ hs => by
          have hes : s.1 (Fin.last m) = (pInit p).1 (Fin.last m) := by
            by_contra hn; exact hs (by rw [A.2 _ _ (Ne.symm hn), zero_mul])
          refine ⟨pSnoc s v (hes.symm ▸ hpv), Finset.mem_univ _, ?_, pInit_snoc s v _⟩
          have hv' := pSnoc_last s v (hes.symm ▸ hpv)
          rwa [ite_eq_left hv'.symm, ite_eq_left (hv'.trans h), pInit_snoc])
        (fun r _ hr => by
          have hrv : r.1 (Fin.last (m + 1)) = v := by
            by_contra hn; exact hr (by rw [ite_eq_right (Ne.symm hn), zero_mul])
          rw [ite_eq_left hrv.symm, ite_eq_left (hrv.trans h)])
    · rw [ite_eq_right h]; symm; refine Finset.sum_eq_zero fun r _ => ?_
      by_cases h1 : p.1 (Fin.last (m + 1)) = r.1 (Fin.last (m + 1))
      · rw [ite_eq_right (fun h2 => h (h1.trans h2)), mul_zero]
      · rw [ite_eq_right h1, zero_mul])
  map_star' A := Subtype.ext (by
    ext p q; change (if _ then star (A.1 _ _) else 0) = star (if _ then A.1 _ _ else 0)
    by_cases h1 : p.1 (Fin.last (m + 1)) = q.1 (Fin.last (m + 1))
    · rw [ite_eq_left h1, ite_eq_left h1.symm]
    · rw [ite_eq_right h1, ite_eq_right fun e => h1 e.symm, star_zero])

private noncomputable def pTr (m : ℕ) (A : PAlg m) : ℂ :=
  ((a4Phi : ℂ)⁻¹) ^ m * ∑ p : A4Path m, (a4Mu (p.1 (Fin.last m)) : ℂ) * A.1 p p

private theorem pTr_props :
    (∀ m (A : PAlg m), pTr (m + 1) (pStep m A) = pTr m A) ∧
    (∀ m, pTr m 1 = 1) ∧
    (∀ m (A B : PAlg m), pTr m (A * B) = pTr m (B * A)) ∧
    (∀ m (A : PAlg m), 0 ≤ (pTr m (star A * A)).re ∧ (pTr m (star A * A)).im = 0) ∧
    (∀ m (A : PAlg m), pTr m (star A * A) = 0 → A = 0) ∧
    (∀ m (A B : PAlg m), (pTr m (star B * (star A * A) * B)).re ≤
      (∑ p : A4Path m, ∑ q : A4Path m, ‖A.1 p q‖ ^ 2) * (pTr m (star B * B)).re) := by
  obtain ⟨_, _, hphi, _, _, _, hphiC⟩ := a4Phi_props
  obtain ⟨hmu, hpf⟩ := a4Mu_props
  have hst : ∀ m (A : PAlg m), pTr (m + 1) (pStep m A) = pTr m A := fun m A => by
    dsimp [pTr, pStep]; simp_rw [ite_true]
    have hsum : ∑ q : A4Path (m + 1), (a4Mu (q.1 (Fin.last (m + 1))) : ℂ) *
      A.1 (pInit q) (pInit q) =
        (a4Phi : ℂ) * ∑ p : A4Path m, (a4Mu (p.1 (Fin.last m)) : ℂ) * A.1 p p := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := pInit) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hfib : ∑ q ∈ Finset.univ.filter (fun q => pInit q = p),
          (a4Mu (q.1 (Fin.last (m + 1))) : ℂ) =
          ∑ v ∈ Finset.univ.filter (a4Adj (p.1 (Fin.last m))), (a4Mu v : ℂ) :=
        Finset.sum_bij' (fun q _ => q.1 (Fin.last (m + 1)))
          (fun v hv => if h : a4Adj (p.1 (Fin.last m)) v then pSnoc p v h else
            ⟨fun _ => 0, rfl, fun _ => absurd (Finset.mem_filter.mp hv).2 h⟩)
          (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [← (Finset.mem_filter.mp hq).2]; exact q.2.2 (Fin.last m)⟩)
          (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [(Finset.mem_filter.mp hv).2, ↓reduceDIte]
            exact pInit_snoc p v _⟩)
          (fun q hq => by
            have he := (Finset.mem_filter.mp hq).2
            have ha : a4Adj (p.1 (Fin.last m)) (q.1 (Fin.last (m + 1))) := he ▸ q.2.2 (Fin.last m)
            simp only [ha, ↓reduceDIte]
            exact Subtype.ext (funext fun i => Fin.lastCases (pSnoc_last p _ ha)
              (fun j => (pSnoc_cast p _ ha j).trans (congrArg (fun r : A4Path m =>
                r.1 j) he.symm)) i))
          (fun v hv => by
              simp only [(Finset.mem_filter.mp hv).2, ↓reduceDIte, pSnoc, Fin.snoc_last])
          (fun _ _ => rfl)
      have := congrArg (fun r : ℝ => (r : ℂ)) (hpf (p.1 (Fin.last m)))
      push_cast at this
      refine (Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2]).trans ?_
      rw [← Finset.sum_mul, hfib, this, mul_assoc]
    rw [hsum, pow_succ, mul_assoc, inv_mul_cancel_left₀ hphiC]
  have hnorm : ∀ m (A : PAlg m), pTr m (star A * A) =
      (((a4Phi⁻¹ ^ m * ∑ p : A4Path m, ∑ q : A4Path m,
        a4Mu (p.1 (Fin.last m)) * ‖A.1 q p‖ ^ 2 : ℝ) : ℂ)) := fun m A => by
    dsimp [pTr]; push_cast; congr 1; refine Finset.sum_congr rfl fun p _ => ?_
    change (a4Mu _ : ℂ) * ∑ q, star (A.1 q p) * A.1 q p = _
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  refine ⟨hst, fun m => by
      induction m with
      | zero =>
        let h0 : A4Path 0 := ⟨fun _ => 0, rfl, fun i => Fin.elim0 i⟩
        have hu : ∀ p : A4Path 0, p = h0 := fun p => Subtype.ext (funext fun i =>
          by rw [Fin.eq_zero i, p.2.1])
        dsimp [pTr]; rw [Finset.sum_eq_single h0]
        · simp [h0, a4Mu]
        · intro p _ hp; exact absurd (hu p) hp
        · intro hm; exact absurd (Finset.mem_univ _) hm
      | succ m ih => rw [← map_one (pStep m), hst, ih],
    fun m A B => by
      dsimp [pTr]; congr 1
      change ∑ p, _ * ∑ q, A.1 p q * B.1 q p = ∑ q, _ * ∑ p, B.1 q p * A.1 p q
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
      by_cases h : p.1 (Fin.last m) = q.1 (Fin.last m)
      · rw [h]; ring
      · rw [A.2 p q h]; ring,
    fun m A => by
      rw [hnorm, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ =>
        Finset.sum_nonneg fun _ _ => mul_nonneg (hmu _).le (sq_nonneg _)), rfl⟩,
    fun m A h0 => Subtype.ext (Matrix.ext fun q p => by
      rw [hnorm] at h0; have hr := Complex.ofReal_eq_zero.mp h0
      have hs := (mul_eq_zero.mp hr).resolve_left (by positivity)
      have hp := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => mul_nonneg (hmu _).le (sq_nonneg _)).mp hs p (Finset.mem_univ
          p)
      have hq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        mul_nonneg (hmu _).le (sq_nonneg _)).mp hp q
        (Finset.mem_univ q)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hq).resolve_left (hmu _).ne'))),
    fun m A B => by
      have he : star B * (star A * A) * B = star (A * B) * (A * B) := by
        simp [star_mul, mul_assoc]
      rw [he, hnorm, hnorm, Complex.ofReal_re, Complex.ofReal_re, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p _ => ?_
      simp_rw [← Finset.mul_sum]; rw [mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ (hmu _).le
      refine (Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => ?_).trans_eq
        (Finset.sum_mul _ _ _).symm
      change ‖∑ r, A.1 q r * B.1 r p‖ ^ 2 ≤ (∑ r, ‖A.1 q r‖ ^ 2) * ∑ r, ‖B.1 r p‖ ^ 2
      exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
        (norm_sum_le _ _)).trans (by
          simp_rw [norm_mul]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)⟩

private noncomputable def pE (m r : ℕ) (hr : r + 2 ≤ m) : PAlg m :=
  let i0 : Fin (m + 1) := ⟨r, by omega⟩
  let i1 : Fin (m + 1) := ⟨r + 1, by omega⟩
  let i2 : Fin (m + 1) := ⟨r + 2, by omega⟩
  ⟨fun p q => if p.1 i0 = p.1 i2 ∧ ∀ t : Fin (m + 1), t ≠ i1 → p.1 t = q.1 t then
      (((Real.sqrt (a4Mu (p.1 i1) * a4Mu (q.1 i1)) / (a4Phi * a4Mu (p.1 i0)) : ℝ) : ℂ)) else 0,
   fun p q hpq => ite_eq_right fun h =>
     hpq (h.2 (Fin.last m) (Fin.ne_of_val_ne (by dsimp [i1]; omega)))⟩

private theorem pE_splice {m r : ℕ} (hr : r + 2 ≤ m) (p : A4Path m) (v : Fin 4)
    (h02 : p.1 ⟨r, by omega⟩ = p.1 ⟨r + 2, by omega⟩) (hadj : a4Adj (p.1 ⟨r, by omega⟩) v) :
    ∃ s : A4Path m, s.1 ⟨r + 1, by omega⟩ = v ∧
      ∀ t : Fin (m + 1), t ≠ ⟨r + 1, by omega⟩ → s.1 t = p.1 t := by
  let f : Fin (m + 1) → Fin 4 := fun t => if t = ⟨r + 1, by omega⟩ then v else p.1 t
  refine ⟨⟨f, show f 0 = 0 by
    dsimp only [f]; rw [ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega))]; exact p.2.1,
    fun i => show a4Adj (f i.castSucc) (f i.succ) by
      dsimp [f]; by_cases h1 : i.1 = r
      · rw [ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)),
          ite_eq_left (Fin.ext (by dsimp; omega)),
          show i.castSucc = ⟨r, by omega⟩ from Fin.ext h1]; exact hadj
      · by_cases h2 : i.1 = r + 1
        · rw [ite_eq_left (Fin.ext h2), ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)),
            show i.succ = ⟨r + 2, by omega⟩ from Fin.ext (by dsimp; omega), ← h02]; exact hadj.symm
        · rw [ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)),
            ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega))]; exact p.2.2 i⟩,
    by dsimp only [f]; exact ite_eq_left rfl, fun t ht => by dsimp only [f]; exact ite_eq_right ht⟩

private theorem pE_sq_rt (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (_ : 0 < c) :
    Real.sqrt (a * b) * Real.sqrt (b * c) = b * Real.sqrt (a * c) := by
  rw [Real.sqrt_mul ha.le, Real.sqrt_mul hb.le, Real.sqrt_mul ha.le,
    show Real.sqrt a * Real.sqrt b * (Real.sqrt b * Real.sqrt c) =
      (Real.sqrt b * Real.sqrt b) * (Real.sqrt a * Real.sqrt c) by ring,
    Real.mul_self_sqrt hb.le]

private theorem pE_braid : ∀ m r (hr : r + 3 ≤ m),
    pE m r (by omega) * pE m (r + 1) hr * pE m r (by omega) =
      (((a4Phi ^ 2)⁻¹ : ℝ) : ℂ) • pE m r (by omega) ∧
    pE m (r + 1) hr * pE m r (by omega) * pE m (r + 1) hr =
      (((a4Phi ^ 2)⁻¹ : ℝ) : ℂ) • pE m (r + 1) hr := by
  have hphi := a4Phi_props.2.2.1; have hmu := a4Mu_props.1
  exact
    fun m r hr => by
      let i0 : Fin (m + 1) := ⟨r, by omega⟩; let i1 : Fin (m + 1) := ⟨r + 1, by omega⟩
      let i2 : Fin (m + 1) := ⟨r + 2, by omega⟩; let i3 : Fin (m + 1) := ⟨r + 3, by omega⟩
      have n01 : i0 ≠ i1 := Fin.ne_of_val_ne (by dsimp [i0, i1]; omega)
      have n02 : i0 ≠ i2 := Fin.ne_of_val_ne (by dsimp [i0, i2]; omega)
      have n12 : i1 ≠ i2 := Fin.ne_of_val_ne (by dsimp [i1, i2]; omega)
      have n23 : i2 ≠ i3 := Fin.ne_of_val_ne (by dsimp [i2, i3]; omega)
      have n13 : i1 ≠ i3 := Fin.ne_of_val_ne (by dsimp [i1, i3]; omega)
      refine ⟨Subtype.ext (Matrix.ext fun p q => ?_), Subtype.ext (Matrix.ext fun p q => ?_)⟩
      · change ∑ v : A4Path m, (∑ u : A4Path m, (pE m r _).1 p u * (pE m (r + 1) hr).1 u v) *
          (pE m r _).1 v q = (((a4Phi ^ 2)⁻¹ : ℝ) : ℂ) * (pE m r _).1 p q
        dsimp [pE]
        change ∑ v : A4Path m, (∑ u : A4Path m, (if p.1 i0 = p.1 i2 ∧ ∀ t, t ≠ i1 → p.1 t =
          u.1 t then _ else 0) *
          (if u.1 i1 = u.1 i3 ∧ ∀ t, t ≠ i2 → u.1 t = v.1 t then _ else 0)) *
          (if v.1 i0 = v.1 i2 ∧ ∀ t, t ≠ i1 → v.1 t = q.1 t then _ else 0) =
          _ * if p.1 i0 = p.1 i2 ∧ ∀ t, t ≠ i1 → p.1 t = q.1 t then _ else 0
        by_cases hc : p.1 i0 = p.1 i2 ∧ ∀ t, t ≠ i1 → p.1 t = q.1 t
        · rw [ite_eq_left hc]
          have hadj : a4Adj (p.1 i0) (p.1 i3) := hc.1 ▸ p.2.2 ⟨r + 2, by omega⟩
          obtain ⟨u₀, hu₀1, hu₀t⟩ := pE_splice (by omega : r + 2 ≤ m) p (p.1 i3) hc.1 hadj
          rw [Finset.sum_eq_single u₀]
          · rw [Finset.sum_eq_single u₀]
            · have c1 : p.1 i0 = p.1 i2 ∧ ∀ t, t ≠ i1 → p.1 t = u₀.1 t :=
                ⟨hc.1, fun t ht => (hu₀t t ht).symm⟩
              have c2 : u₀.1 i1 = u₀.1 i3 ∧ ∀ t, t ≠ i2 → u₀.1 t = u₀.1 t :=
                ⟨by rw [hu₀1, hu₀t i3 n13.symm], fun _ _ => rfl⟩
              have c3 : u₀.1 i0 = u₀.1 i2 ∧ ∀ t, t ≠ i1 → u₀.1 t = q.1 t :=
                ⟨by
                    rw [hu₀t i0 n01, hu₀t i2 n12.symm, hc.1], fun t ht =>
                      (hu₀t t ht).trans (hc.2 t ht)⟩
              rw [ite_eq_left c1, ite_eq_left c2, ite_eq_left c3, hu₀1, hu₀t i0 n01,
                hu₀t i2 n12.symm, hc.1,
                ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
              have h1 : Real.sqrt (a4Mu (p.1 i3) * a4Mu (p.1 i3)) = a4Mu (p.1 i3) :=
                Real.sqrt_mul_self (hmu _).le
              have h2 : Real.sqrt (a4Mu (p.1 i2) * a4Mu (p.1 i2)) = a4Mu (p.1 i2) :=
                Real.sqrt_mul_self (hmu _).le
              have h3 := pE_sq_rt (a4Mu (p.1 i1)) (a4Mu (p.1 i3)) (a4Mu (q.1 i1))
                (hmu _) (hmu _) (hmu _)
              rw [h2, div_mul_div_comm, div_mul_div_comm,
                show Real.sqrt (a4Mu (p.1 i1) * a4Mu (p.1 i3)) * a4Mu (p.1 i2) *
                  Real.sqrt (a4Mu (p.1 i3) * a4Mu (q.1 i1)) =
                  a4Mu (p.1 i2) * (Real.sqrt (a4Mu (p.1 i1) * a4Mu (p.1 i3)) *
                    Real.sqrt (a4Mu (p.1 i3) * a4Mu (q.1 i1))) by ring, h3]
              have d1 : a4Phi ≠ 0 := hphi.ne'
              have d2 : a4Mu (p.1 i2) ≠ 0 := (hmu _).ne'
              have d3 : a4Mu (p.1 i3) ≠ 0 := (hmu _).ne'
              field_simp [d1, d2, d3]; ring
            · intro u _ hu; split_ifs with c1 c2
              · exfalso; apply hu; apply Subtype.ext; ext t
                by_cases ht : t = i1
                · subst ht; rw [hu₀1, c2.1, ← c1.2 i3 n13.symm]
                · rw [hu₀t t ht, c1.2 t ht]
              · exact mul_zero _
              · exact zero_mul _
              · exact zero_mul _
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro v _ hv; by_cases c3 : v.1 i0 = v.1 i2 ∧ ∀ t, t ≠ i1 → v.1 t = q.1 t
            · rw [Finset.sum_eq_zero fun u _ => by
                split_ifs with c1 c2
                · exfalso; apply hv; apply Subtype.ext; ext t
                  by_cases ht : t = i1
                  · subst ht; rw [hu₀1, ← c2.2 i1 n12, c2.1, ← c1.2 i3 n13.symm]
                  · rw [hu₀t t ht, c3.2 t ht, hc.2 t ht]
                · exact mul_zero _
                · exact zero_mul _
                · exact zero_mul _, zero_mul]
            · rw [ite_eq_right c3, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [ite_eq_right hc, mul_zero]; refine Finset.sum_eq_zero fun v _ => ?_
          by_cases c3 : v.1 i0 = v.1 i2 ∧ ∀ t, t ≠ i1 → v.1 t = q.1 t
          · rw [Finset.sum_eq_zero fun u _ => by
              split_ifs with c1 c2
              · exfalso; apply hc; refine ⟨c1.1, fun t ht => ?_⟩
                by_cases h2 : t = i2
                · subst h2; rw [← c1.1, c1.2 i0 n01, c2.2 i0 n02, c3.1, c3.2 i2 n12.symm]
                · rw [c1.2 t ht, c2.2 t h2, c3.2 t ht]
              · exact mul_zero _
              · exact zero_mul _
              · exact zero_mul _, zero_mul]
          · rw [ite_eq_right c3, mul_zero]
      · change ∑ v : A4Path m, (∑ u : A4Path m, (pE m (r + 1) hr).1 p u * (pE m r _).1 u v) *
          (pE m (r + 1) hr).1 v q = (((a4Phi ^ 2)⁻¹ : ℝ) : ℂ) * (pE m (r + 1) hr).1 p q
        dsimp [pE]
        change ∑ v : A4Path m, (∑ u : A4Path m, (if p.1 i1 = p.1 i3 ∧ ∀ t, t ≠ i2 → p.1 t =
          u.1 t then _ else 0) *
          (if u.1 i0 = u.1 i2 ∧ ∀ t, t ≠ i1 → u.1 t = v.1 t then _ else 0)) *
          (if v.1 i1 = v.1 i3 ∧ ∀ t, t ≠ i2 → v.1 t = q.1 t then _ else 0) =
          _ * if p.1 i1 = p.1 i3 ∧ ∀ t, t ≠ i2 → p.1 t = q.1 t then _ else 0
        by_cases hc : p.1 i1 = p.1 i3 ∧ ∀ t, t ≠ i2 → p.1 t = q.1 t
        · rw [ite_eq_left hc]
          have hadj : a4Adj (p.1 i1) (p.1 i0) := (p.2.2 ⟨r, by omega⟩).symm
          obtain ⟨u₀, hu₀2, hu₀t⟩ := pE_splice hr p (p.1 i0) hc.1 hadj
          rw [Finset.sum_eq_single u₀, Finset.sum_eq_single u₀]
          · have c1 : p.1 i1 = p.1 i3 ∧ ∀ t, t ≠ i2 → p.1 t = u₀.1 t :=
              ⟨hc.1, fun t ht => (hu₀t t ht).symm⟩
            have c2 : u₀.1 i0 = u₀.1 i2 ∧ ∀ t, t ≠ i1 → u₀.1 t = u₀.1 t :=
              ⟨by rw [hu₀2, hu₀t i0 n02], fun _ _ => rfl⟩
            have c3 : u₀.1 i1 = u₀.1 i3 ∧ ∀ t, t ≠ i2 → u₀.1 t = q.1 t :=
              ⟨by
                  rw [hu₀t i1 n12, hu₀t i3 n23.symm, hc.1], fun t ht =>
                    (hu₀t t ht).trans (hc.2 t ht)⟩
            rw [ite_eq_left c1, ite_eq_left c2, ite_eq_left c3, hu₀2, hu₀t i0 n02, hu₀t i1 n12,
              ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
            rw [Real.sqrt_mul_self (hmu _).le, div_mul_div_comm, div_mul_div_comm,
              show Real.sqrt (a4Mu (p.1 i2) * a4Mu (p.1 i0)) * a4Mu (p.1 i1) *
                Real.sqrt (a4Mu (p.1 i0) * a4Mu (q.1 i2)) =
                a4Mu (p.1 i1) * (Real.sqrt (a4Mu (p.1 i2) * a4Mu (p.1 i0)) *
                  Real.sqrt (a4Mu (p.1 i0) * a4Mu (q.1 i2))) by ring,
              pE_sq_rt _ _ _ (hmu _) (hmu _) (hmu _)]
            have d1 : a4Phi ≠ 0 := hphi.ne'
            have d2 : a4Mu (p.1 i0) ≠ 0 := (hmu _).ne'
            have d3 : a4Mu (p.1 i1) ≠ 0 := (hmu _).ne'
            field_simp [d1, d2, d3]; ring
          · intro u _ hu; split_ifs with c1 c2
            · exfalso; apply hu; apply Subtype.ext; ext t
              by_cases ht : t = i2
              · subst ht; rw [hu₀2, ← c2.1, ← c1.2 i0 n02]
              · rw [hu₀t t ht, c1.2 t ht]
            · exact mul_zero _
            · exact zero_mul _
            · exact zero_mul _
          · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro v _ hv; by_cases c3 : v.1 i1 = v.1 i3 ∧ ∀ t, t ≠ i2 → v.1 t = q.1 t
            · rw [Finset.sum_eq_zero fun u _ => by
                split_ifs with c1 c2
                · exfalso; apply hv; apply Subtype.ext; ext t
                  by_cases ht : t = i2
                  · subst ht; rw [hu₀2, ← c2.2 i2 n12.symm, ← c2.1, ← c1.2 i0 n02]
                  · rw [hu₀t t ht, c3.2 t ht, hc.2 t ht]
                · exact mul_zero _
                · exact zero_mul _
                · exact zero_mul _, zero_mul]
            · rw [ite_eq_right c3, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [ite_eq_right hc, mul_zero]; refine Finset.sum_eq_zero fun v _ => ?_
          by_cases c3 : v.1 i1 = v.1 i3 ∧ ∀ t, t ≠ i2 → v.1 t = q.1 t
          · rw [Finset.sum_eq_zero fun u _ => by
              split_ifs with c1 c2
              · exfalso; apply hc; refine ⟨c1.1, fun t ht => ?_⟩
                by_cases h1 : t = i1
                · subst h1; rw [c1.1, c1.2 i3 n23.symm, c2.2 i3 n13.symm, ← c3.1, c3.2 i1 n12]
                · rw [c1.2 t ht, c2.2 t h1, c3.2 t ht]
              · exact mul_zero _
              · exact zero_mul _
              · exact zero_mul _, zero_mul]
          · rw [ite_eq_right c3, mul_zero]

private theorem pE_adjoin : ∀ m (A : PAlg m), A ∈ StarAlgebra.adjoin ℂ
    {B : PAlg m | ∃ (r : ℕ) (hr : r + 2 ≤ m), B = pE m r hr} := by
  obtain ⟨_, _, hphi, _, _, _, _⟩ := a4Phi_props
  obtain ⟨hmu, hpf⟩ := a4Mu_props
  exact
    fun m => by
      let G (k : ℕ) := StarAlgebra.adjoin ℂ {B : PAlg k | ∃ (r : ℕ) (hr : r + 2 ≤ k), B = pE k r hr}
      let eu : ∀ {k : ℕ} (p q : A4Path k), p.1 (Fin.last k) = q.1 (Fin.last k) → PAlg k :=
        fun p q h => ⟨Matrix.single p q 1, fun a b hab => by
          simp only [Matrix.single, Matrix.of_apply]; split_ifs with hc
          · exact absurd (hc.1 ▸ hc.2 ▸ h) hab
          · rfl⟩
      have hreach : ∀ k (w : Fin 4), (∃ p : A4Path (k + 2), p.1 (Fin.last (k + 2)) = w) →
          k ≥ 1 → (k = 1 → w ≠ 3) → ∃ p₀ : A4Path k, p₀.1 (Fin.last k) = w := by
        have par : ∀ n (p : A4Path n), (p.1 (Fin.last n)).1 % 2 = n % 2 := fun n => by
          induction n with
          | zero => intro p; simp [Fin.last, p.2.1]
          | succ n ih =>
            intro p; have h1 := ih (pInit p); have h2 := p.2.2 (Fin.last n)
            have h1' : (p.1 (Fin.last n).castSucc).1 % 2 = n % 2 := h1
            have h2' : ((p.1 (Fin.last n).castSucc).1 : ℤ) - (p.1 (Fin.last (n + 1))).1 = 1 ∨
              ((p.1 (Fin.last (n + 1))).1 : ℤ) - (p.1 (Fin.last n).castSucc).1 = 1 := h2
            omega
        have mk : ∀ n, n ≥ 1 → ∀ w : Fin 4, w.1 % 2 = n % 2 → (n = 1 → w ≠ 3) →
            ∃ p : A4Path n, p.1 (Fin.last n) = w := fun n => by
          induction n with
          | zero => intro h; omega
          | succ n ih =>
            intro _ w hw hn1
            cases n with
            | zero =>
              have hw1 : w = 1 := by fin_cases w <;> simp_all
              subst hw1; exact ⟨⟨![0, 1], rfl, fun i => by fin_cases i; simp [a4Adj]⟩, rfl⟩
            | succ n' =>
              cases n' with
              | zero =>
                have hw02 : w = 0 ∨ w = 2 := by fin_cases w <;> simp_all
                rcases hw02 with rfl | rfl
                · exact ⟨⟨![0, 1, 0], rfl, fun i => by fin_cases i <;> simp [a4Adj]⟩, rfl⟩
                · exact ⟨⟨![0, 1, 2], rfl, fun i => by fin_cases i <;> simp [a4Adj]⟩, rfl⟩
              | succ n'' =>
                let u : Fin 4 := if w = 0 then 1 else if w = 1 then 0 else if w = 2 then 1 else 2
                have huw : a4Adj u w := by fin_cases w <;> simp [u, a4Adj]
                have hup : u.1 % 2 = (n'' + 2) % 2 := by fin_cases w <;> dsimp [u] at * <;> omega
                obtain ⟨p, hp⟩ := ih (by omega) u hup (by omega)
                exact ⟨pSnoc p w (hp ▸ huw), by simp [pSnoc]⟩
        intro k w ⟨p, hp⟩ hk hk1
        exact mk k hk w (by have := par (k + 2) p; rw [hp] at this; omega) hk1
      induction m with
      | zero =>
        intro A
        let h0 : A4Path 0 := ⟨fun _ => 0, rfl, fun i => Fin.elim0 i⟩
        have hu : ∀ p : A4Path 0, p = h0 := fun p => Subtype.ext (funext fun i =>
          by rw [Fin.eq_zero i, p.2.1])
        rw [show A = A.1 h0 h0 • 1 from Subtype.ext (Matrix.ext fun p q => by
          rw [hu p, hu q]; simp)]
        exact (G 0).smul_mem (G 0).one_mem _
      | succ m ih =>
        have hstepG : ∀ B : PAlg m, pStep m B ∈ G (m + 1) := fun B =>
          StarAlgebra.adjoin_induction (fun _ ⟨r, hr, he⟩ => he ▸ by
              rw [show pStep m (pE m r hr) = pE (m + 1) r (by omega) from Subtype.ext (Matrix.ext
                fun p q => by
                  change (if _ then (pE m r hr).1 _ _ else 0) = (pE (m + 1) r _).1 p q
                  dsimp [pE, pInit]
                  by_cases hl : p.1 (Fin.last (m + 1)) = q.1 (Fin.last (m + 1))
                  · rw [ite_eq_left hl]
                    have hiff : (∀ t : Fin (m + 1), t ≠ ⟨r + 1, by omega⟩ → p.1 t.castSucc =
                      q.1 t.castSucc) ↔
                        (∀ t : Fin (m + 2), t ≠ ⟨r + 1, by omega⟩ → p.1 t = q.1 t) :=
                      ⟨fun h t => Fin.lastCases (fun _ => hl) (fun j ht => h j
                        (Fin.ne_of_val_ne fun e => ht (Fin.ext e))) t,
                       fun h t ht => h t.castSucc (Fin.ne_of_val_ne fun e => ht (Fin.ext e))⟩
                    exact if_congr (and_congr Iff.rfl hiff) rfl rfl
                  · rw [ite_eq_right hl, ite_eq_right fun h => hl (h.2 (Fin.last (m + 1))
                      (Fin.ne_of_val_ne (by dsimp; omega)))])]
              exact StarAlgebra.subset_adjoin ℂ {B : PAlg (m + 1) | ∃ (r : ℕ) (hr : r + 2 ≤ m + 1),
                B = pE (m + 1) r hr} ⟨r, by omega, rfl⟩)
            (fun z => by rw [AlgHomClass.commutes]; exact (G (m + 1)).algebraMap_mem z)
            (fun _ _ _ _ ha hb => by rw [map_add]; exact (G (m + 1)).add_mem ha hb)
            (fun _ _ _ _ ha hb => by rw [map_mul]; exact (G (m + 1)).mul_mem ha hb)
            (fun _ _ ha => by rw [map_star]; exact (G (m + 1)).star_mem' ha) (ih B)
        have hcut : ∀ (hm1 : 1 ≤ m) (p q : A4Path (m + 1))
            (h : p.1 (Fin.last (m + 1)) = q.1 (Fin.last (m + 1)))
            (p₀ : A4Path (m - 1)) (hp₀ : p₀.1 (Fin.last (m - 1)) = p.1 (Fin.last (m + 1))),
            eu p q h ∈ G (m + 1) := fun hm1 p q h p₀ hp₀ => by
          obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
          dsimp at p₀ hp₀
          let w := p.1 (Fin.last (k + 2))
          have hpu : a4Adj (p₀.1 (Fin.last k)) ((pInit p).1 (Fin.last (k + 1))) :=
            hp₀ ▸ (p.2.2 (Fin.last (k + 1))).symm
          have hqv : a4Adj (p₀.1 (Fin.last k)) ((pInit q).1 (Fin.last (k + 1))) :=
            (hp₀.trans h) ▸ (q.2.2 (Fin.last (k + 1))).symm
          let a : A4Path (k + 1) := pSnoc p₀ _ hpu
          let b : A4Path (k + 1) := pSnoc p₀ _ hqv
          let c : ℝ := Real.sqrt (a4Mu (a.1 (Fin.last (k + 1))) * a4Mu (b.1 (Fin.last (k + 1)))) /
            (a4Phi * a4Mu w)
          have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
            (div_pos (Real.sqrt_pos.mpr (mul_pos (hmu _) (hmu _))) (mul_pos hphi (hmu _))).ne'
          have heq : pStep (k + 1) (eu (pInit p) a (by simp [a, pSnoc])) *
              pE (k + 2) k le_rfl *
              pStep (k + 1) (eu b (pInit q) (by simp [b, pSnoc])) = (c : ℂ) • eu p q h :=
            Subtype.ext (Matrix.ext fun x y => by
              change ∑ s, (∑ r, (pStep (k + 1) _).1 x r * (pE (k + 2) k le_rfl).1 r s) *
                (pStep (k + 1) _).1 s y = (c : ℂ) * (Matrix.single p q 1) x y
              let a' := pSnoc a w (by dsimp only [a, w]; rw [pSnoc_last, ← hp₀]; exact hpu.symm)
              let b' := pSnoc b w (by dsimp only [b, w]; rw [pSnoc_last, ← hp₀]; exact hqv.symm)
              by_cases hxy : x = p ∧ y = q
              · rcases hxy with ⟨hx, hy⟩; rw [hx, hy]
                rw [Finset.sum_eq_single b', Finset.sum_eq_single a']
                · have ha' : a'.1 (Fin.last (k + 2)) = w := by simp [a', pSnoc]
                  have hb' : b'.1 (Fin.last (k + 2)) = w := by simp [b', pSnoc]
                  have hpa : pInit a' = a := pInit_snoc a w _
                  have hpb : pInit b' = b := pInit_snoc b w _
                  have ha0 : a'.1 ⟨k, by omega⟩ = w :=
                    ((pSnoc_cast a w _ _).trans (pSnoc_cast p₀ _ hpu (Fin.last k))).trans hp₀
                  have h02 : a'.1 ⟨k, by omega⟩ = a'.1 ⟨k + 2, by omega⟩ := ha0.trans ha'.symm
                  have hab' : ∀ t : Fin (k + 3), t ≠ ⟨k + 1, by omega⟩ → a'.1 t = b'.1 t :=
                    fun t => Fin.lastCases (fun _ => ha'.trans hb'.symm) (fun j =>
                      Fin.lastCases (fun ht => False.elim (ht rfl))
                        (fun l _ => by
                          change a'.1 l.castSucc.castSucc = b'.1 l.castSucc.castSucc
                          rw [pSnoc_cast, pSnoc_cast, pSnoc_cast, pSnoc_cast]) j) t
                  have s1 : (pStep (k + 1) (eu (pInit p) a (by simp [a, pSnoc]))).1 p a' = 1 := by
                    change (if p.1 (Fin.last (k + 2)) = a'.1 (Fin.last (k + 2)) then
                      Matrix.single (pInit p) a (1 : ℂ) (pInit p) (pInit a') else 0) = 1
                    rw [ite_eq_left ha'.symm, hpa, Matrix.single_apply_same]
                  have s3 : (pStep (k + 1) (eu b (pInit q) (by simp [b, pSnoc]))).1 b' q = 1 := by
                    change (if b'.1 (Fin.last (k + 2)) = q.1 (Fin.last (k + 2)) then
                      Matrix.single b (pInit q) (1 : ℂ) (pInit b') (pInit q) else 0) = 1
                    rw [ite_eq_left (hb'.trans h), hpb, Matrix.single_apply_same]
                  rw [s1, s3, one_mul, mul_one, Matrix.single_apply_same, mul_one]
                  dsimp only [pE]; rw [ite_eq_left ⟨h02, hab'⟩]
                  have e1 : a'.1 ⟨k + 1, by omega⟩ = a.1 (Fin.last (k + 1)) :=
                    pSnoc_cast a w _ (Fin.last (k + 1))
                  have e2 : b'.1 ⟨k + 1, by omega⟩ = b.1 (Fin.last (k + 1)) :=
                    pSnoc_cast b w _ (Fin.last (k + 1))
                  rw [e1, e2, ha0]
                · intro r _ hr; dsimp [pStep, eu, Matrix.single]; split_ifs with h1 h2
                  · exact absurd (Subtype.ext (funext fun t => Fin.lastCases
                      (by rw [← h1]; simp [a', pSnoc, w])
                      (fun j => (congrArg (fun u : A4Path (k + 1) => u.1 j) h2.2.symm).trans
                        (pSnoc_cast a w _ j).symm) t)) hr
                  · simp
                  · simp
                · intro hm; exact absurd (Finset.mem_univ _) hm
                · intro s _ hs; dsimp [pStep, eu, Matrix.single]; split_ifs with h1 h2
                  · exact absurd (Subtype.ext (funext fun t => Fin.lastCases
                      (by rw [h1, ← h]; simp [b', pSnoc, w])
                      (fun j => (congrArg (fun u : A4Path (k + 1) => u.1 j) h2.1.symm).trans
                        (pSnoc_cast b w _ j).symm) t)) hs
                  · simp
                  · simp
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · rw [Matrix.single_apply,
                  ite_eq_right fun e : p = x ∧ q = y => hxy ⟨e.1.symm, e.2.symm⟩,
                  mul_zero]
                refine Finset.sum_eq_zero fun s _ => ?_
                by_cases h2 : s.1 (Fin.last (k + 2)) = y.1 (Fin.last (k + 2)) ∧
                    pInit s = b ∧ pInit y = pInit q
                · refine mul_eq_zero_of_left (Finset.sum_eq_zero fun r _ => ?_) _
                  by_cases h1 : x.1 (Fin.last (k + 2)) = r.1 (Fin.last (k + 2)) ∧
                      pInit x = pInit p ∧ pInit r = a
                  · have hne : ¬(r.1 ⟨k, by omega⟩ = r.1 ⟨k + 2, by omega⟩ ∧
                        ∀ t : Fin (k + 3), t ≠ ⟨k + 1, by omega⟩ → r.1 t = s.1 t) :=
                      fun ⟨e02, ers⟩ => hxy (by
                        have hr0 : r.1 ⟨k, by omega⟩ = w := by
                          have := congrArg (fun u : A4Path (k + 1) =>
                            u.1 (Fin.last k).castSucc) h1.2.2
                          exact this.trans ((pSnoc_cast p₀ _ hpu (Fin.last k)).trans hp₀)
                        have hx : x.1 (Fin.last (k + 2)) = w := h1.1.trans (e02.symm.trans hr0)
                        have hy : y.1 (Fin.last (k + 2)) = q.1 (Fin.last (k + 2)) :=
                          h2.1.symm.trans ((ers (Fin.last (k + 2))
                            (Fin.ne_of_val_ne (by dsimp; omega))).symm.trans
                            ((e02.symm.trans hr0).trans h))
                        exact ⟨Subtype.ext (funext fun t => Fin.lastCases hx
                            (fun j => congrArg (fun u : A4Path (k + 1) => u.1 j) h1.2.1) t),
                          Subtype.ext (funext fun t => Fin.lastCases hy
                            (fun j => congrArg (fun u : A4Path (k + 1) => u.1 j) h2.2.2) t)⟩)
                    dsimp [pE]; rw [ite_eq_right hne, mul_zero]
                  · dsimp [pStep, eu, Matrix.single]; split_ifs with c1 c2
                    · exact absurd ⟨c1, c2.1.symm, c2.2.symm⟩ h1
                    · exact zero_mul _
                    · exact zero_mul _
                · dsimp [pStep, eu, Matrix.single]; split_ifs with c1 c2
                  · exact absurd ⟨c1, c2.1.symm, c2.2.symm⟩ h2
                  · exact mul_zero _
                  · exact mul_zero _)
          have hm : (c : ℂ) • eu p q h ∈ G (k + 2) := heq ▸ (G (k + 2)).mul_mem
            ((G (k + 2)).mul_mem (hstepG _) (StarAlgebra.subset_adjoin ℂ {B : PAlg (k +
              2) | ∃ (r : ℕ) (hr : r + 2 ≤ k + 2), B = pE (k + 2) r hr} ⟨k, le_rfl, rfl⟩))
            (hstepG _)
          have hsm := Subalgebra.smul_mem (G (k + 2)).toSubalgebra hm (c : ℂ)⁻¹
          rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hsm
        have heu : ∀ (p q : A4Path (m + 1)) (h : p.1 (Fin.last (m + 1)) = q.1 (Fin.last (m + 1))),
            eu p q h ∈ G (m + 1) := fun p q h => by
          cases m with
          | zero =>
            have hp1 : ∀ x : A4Path 1, x = ⟨![0, 1], rfl, fun i => by fin_cases i; simp [a4Adj]⟩ :=
              fun x => Subtype.ext (funext fun i => by
                have h0 := x.2.1; have h1 := x.2.2 0; dsimp [a4Adj] at h1
                fin_cases i; · exact h0
                · change x.1 1 = 1; have := (x.1 1).2; rw [h0] at h1; omega)
            rw [show eu p q h = 1 from Subtype.ext (Matrix.ext fun x y => by
              have ep := hp1 p; have eq := hp1 q; subst ep; subst eq
              rw [hp1 x, hp1 y]; rfl)]
            exact (G 1).one_mem
          | succ k =>
            cases k with
            | zero =>
              have h2 : ∀ x : A4Path 2, x.1 0 = 0 ∧ x.1 1 = 1 ∧ (x.1 2 = 0 ∨ x.1 2 = 2) :=
                fun x => by
                  have h0 := x.2.1; have a0 := x.2.2 0; have a1 := x.2.2 1
                  dsimp [a4Adj] at a0 a1; have := (x.1 1).2; have := (x.1 2).2
                  have hx1 : x.1 1 = 1 := Fin.ext (by
                      have := congrArg Fin.val h0; change _ = 0 at this; omega)
                  refine ⟨h0, hx1, ?_⟩
                  have : (x.1 2).1 = 0 ∨ (x.1 2).1 = 2 := by
                    have := congrArg Fin.val hx1; change _ = 1 at this; omega
                  exact this.imp Fin.ext Fin.ext
              have hqp : q = p := Subtype.ext (funext fun i => by
                fin_cases i; · exact (h2 q).1.trans (h2 p).1.symm
                · exact (h2 q).2.1.trans (h2 p).2.1.symm
                · exact h.symm)
              cases hqp
              rcases (h2 p).2.2 with hp0 | hp2
              · exact hcut (by omega) p p rfl ⟨![0], rfl, fun i => Fin.elim0 i⟩ hp0.symm
              · let p0 : A4Path 2 := ⟨![0, 1, 0], rfl, fun i => by fin_cases i <;> simp [a4Adj]⟩
                have he0 := hcut (by omega) p0 p0 rfl ⟨![0], rfl, fun i => Fin.elim0 i⟩ rfl
                have hsum : eu p p rfl = 1 - eu p0 p0 rfl := Subtype.ext (Matrix.ext fun x y => by
                  change Matrix.single p p 1 x y = (1 : Matrix _ _ ℂ) x y - Matrix.single p0 p0 1 x
                    y
                  have hxp : x = p ∨ x = p0 := by
                    rcases (h2 x).2.2 with hx0 | hx2
                    · exact Or.inr (Subtype.ext (funext fun i => by
                        fin_cases i; exacts [(h2 x).1, (h2 x).2.1, hx0]))
                    · exact Or.inl (Subtype.ext (funext fun i => by
                        fin_cases i
                        exacts [(h2 x).1.trans (h2 p).1.symm, (h2 x).2.1.trans (h2 p).2.1.symm,
                          hx2.trans hp2.symm]))
                  have hne : p ≠ p0 := fun e => by
                    have := congrArg (fun u : A4Path 2 => u.1 2) e; rw [hp2] at this; cases this
                  have hyp : y = p ∨ y = p0 := by
                    rcases (h2 y).2.2 with hy0 | hy2
                    · exact Or.inr (Subtype.ext (funext fun i => by
                        fin_cases i; exacts [(h2 y).1, (h2 y).2.1, hy0]))
                    · exact Or.inl (Subtype.ext (funext fun i => by
                        fin_cases i
                        exacts [(h2 y).1.trans (h2 p).1.symm, (h2 y).2.1.trans (h2 p).2.1.symm,
                          hy2.trans hp2.symm]))
                  rcases hxp with hx | hx <;> rcases hyp with hy | hy <;> rw [hx, hy] <;>
                    simp [Matrix.single, hne, hne.symm])
                rw [hsum]; exact (G 2).sub_mem (G 2).one_mem he0
            | succ k' =>
              by_cases h3 : k' = 0 ∧ p.1 (Fin.last (k' + 3)) = 3
              · rcases h3 with ⟨rfl, hp3⟩
                have hp2 : (pInit p).1 (Fin.last 2) = 2 := by
                  have ha : a4Adj ((pInit p).1 (Fin.last 2)) 3 := hp3 ▸ p.2.2 (Fin.last 2)
                  generalize (pInit p).1 (Fin.last 2) = u at ha; fin_cases u <;> simp_all [a4Adj]
                have hq2 : (pInit q).1 (Fin.last 2) = 2 := by
                  have ha : a4Adj ((pInit q).1 (Fin.last 2)) 3 :=
                    (h.symm.trans hp3) ▸ q.2.2 (Fin.last 2)
                  generalize (pInit q).1 (Fin.last 2) = u at ha; fin_cases u <;> simp_all [a4Adj]
                let p1 : A4Path 3 := pSnoc (pInit p) 1 (by rw [hp2]; simp [a4Adj])
                let q1 : A4Path 3 := pSnoc (pInit q) 1 (by rw [hq2]; simp [a4Adj])
                have he1 := hcut (by omega) p1 q1 rfl
                  ⟨![0, 1], rfl, fun i => by fin_cases i; simp [a4Adj]⟩ rfl
                have hdiff : eu p q h =
                    pStep 2 (eu (pInit p) (pInit q) (hp2.trans hq2.symm)) - eu p1 q1 rfl :=
                  Subtype.ext (Matrix.ext fun x y => by
                    change Matrix.single p q (1 : ℂ) x y =
                      (if x.1 (Fin.last 3) = y.1 (Fin.last 3) then
                        Matrix.single (pInit p) (pInit q) (1 : ℂ) (pInit x) (pInit y)
                       else 0) - Matrix.single p1 q1 (1 : ℂ) x y
                    change Matrix.single p q (1 : ℂ) x y =
                      (if x.1 3 = y.1 3 then Matrix.single (pInit p) (pInit q) 1 (pInit x) (pInit y)
                       else 0) - Matrix.single p1 q1 1 x y
                    by_cases hi : pInit x = pInit p ∧ pInit y = pInit q ∧ x.1 3 = y.1 3
                    · have hx13 : x.1 3 = 1 ∨ x.1 3 = 3 := by
                        have a := x.2.2 2
                        have hx2 : x.1 2 = 2 := (congrArg (fun u : A4Path 2 =>
                          u.1 2) hi.1).trans hp2
                        change a4Adj (x.1 2) (x.1 3) at a; rw [hx2] at a; dsimp [a4Adj] at a
                        have := (x.1 3).2
                        have : (x.1 3).1 = 1 ∨ (x.1 3).1 = 3 := by omega
                        exact this.imp Fin.ext Fin.ext
                      rcases hx13 with hx1 | hx3
                      · have ex : x = p1 := Subtype.ext (funext fun i => Fin.lastCases
                          (hx1.trans (pSnoc_last (pInit p) 1 _).symm)
                          (fun j => (congrArg (fun u : A4Path 2 => u.1 j) hi.1).trans
                            (pSnoc_cast (pInit p) 1 _ j).symm) i)
                        have ey : y = q1 := Subtype.ext (funext fun i => Fin.lastCases
                          ((hi.2.2.symm.trans hx1).trans (pSnoc_last (pInit q) 1 _).symm)
                          (fun j => (congrArg (fun u : A4Path 2 => u.1 j) hi.2.1).trans
                            (pSnoc_cast (pInit q) 1 _ j).symm) i)
                        have hne : p ≠ p1 := fun e => by
                          have h1 := (hp3.symm.trans (congrArg (fun u : A4Path 3 =>
                            u.1 (Fin.last 3)) e)).trans
                            (pSnoc_last (pInit p) 1 _)
                          exact absurd (congrArg Fin.val h1) (by norm_num)
                        have h11 : p1.1 3 = q1.1 3 := (pSnoc_last (pInit p) 1 _).trans
                          (pSnoc_last (pInit q) 1 _).symm
                        rw [ex, ey, Matrix.single_apply,
                          ite_eq_right fun e : p = p1 ∧ q = q1 => hne e.1,
                          Matrix.single_apply_same, ite_eq_left h11, pInit_snoc, pInit_snoc,
                          Matrix.single_apply_same, sub_self]
                      · have ex : x = p := Subtype.ext (funext fun i => Fin.lastCases
                          (hx3.trans hp3.symm)
                          (fun j => congrArg (fun u : A4Path 2 => u.1 j) hi.1) i)
                        have ey : y = q := Subtype.ext (funext fun i => Fin.lastCases
                          (hi.2.2.symm.trans (hx3.trans (hp3.symm.trans h)))
                          (fun j => congrArg (fun u : A4Path 2 => u.1 j) hi.2.1) i)
                        have hne : p1 ≠ p := fun e => by
                          have h1 := ((pSnoc_last (pInit p) 1 _).symm.trans
                            (congrArg (fun u : A4Path 3 => u.1 (Fin.last 3)) e)).trans hp3
                          exact absurd (congrArg Fin.val h1) (by norm_num)
                        have hpq3 : p.1 3 = q.1 3 := h
                        rw [ex, ey, Matrix.single_apply_same, ite_eq_left hpq3,
                          Matrix.single_apply_same, Matrix.single_apply,
                          ite_eq_right fun e : p1 = p ∧ q1 = q => hne e.1, sub_zero]
                    · have hne1 : ¬(p = x ∧ q = y) := fun ⟨e1, e2⟩ => hi ⟨e1 ▸ rfl, e2 ▸ rfl,
                        e1 ▸ e2 ▸ h⟩
                      have h11 : p1.1 3 = q1.1 3 := (pSnoc_last (pInit p) 1 _).trans
                        (pSnoc_last (pInit q) 1 _).symm
                      have hne2 : ¬(p1 = x ∧ q1 = y) := fun ⟨e1, e2⟩ => hi
                        ⟨e1 ▸ pInit_snoc _ _ _, e2 ▸ pInit_snoc _ _ _,
                         by rw [← e1, ← e2]; exact h11⟩
                      rw [Matrix.single_apply p q, ite_eq_right hne1, Matrix.single_apply p1 q1,
                        ite_eq_right hne2, sub_zero]
                      split_ifs with hl
                      · rw [Matrix.single_apply,
                          ite_eq_right fun ⟨e1, e2⟩ => hi ⟨e1.symm, e2.symm, hl⟩]
                      · rfl)
                rw [hdiff]; exact (G 3).sub_mem (hstepG _) he1
              · obtain ⟨p₀, hp₀⟩ := hreach (k' + 1) (p.1 (Fin.last (k' + 3))) ⟨p, rfl⟩ (by omega)
                  (fun hk1 hw3 => h3 ⟨by omega, hw3⟩)
                exact hcut (by omega) p q h p₀ hp₀
        intro A
        have hexp : A = ∑ p : A4Path (m + 1), ∑ q : A4Path (m + 1),
            if h : p.1 (Fin.last (m + 1)) = q.1 (Fin.last (m + 1)) then A.1 p q • eu p q h else 0 :=
          Subtype.ext (Matrix.ext fun x y => by
            simp only [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
            rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
            · by_cases h : x.1 (Fin.last (m + 1)) = y.1 (Fin.last (m + 1))
              · simp [dite_eq_left h, eu]
              · simp [dite_eq_right h, A.2 x y h]
            · intro q _ hq; split_ifs <;> simp [eu, hq]
            · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro p _ hp; exact Finset.sum_eq_zero fun q _ => by
                split_ifs <;> simp [eu, hp]
            · intro hm; exact absurd (Finset.mem_univ _) hm)
        rw [hexp]; exact (G (m + 1)).sum_mem fun p _ => (G (m + 1)).sum_mem fun q _ => by
          split_ifs with h; exacts [(G (m + 1)).smul_mem (heu p q h) _, (G (m + 1)).zero_mem]

private theorem pE_props :
    (∀ m r (hr : r + 2 ≤ m), star (pE m r hr) = pE m r hr ∧ pE m r hr * pE m r hr = pE m r hr) ∧
    (∀ m r (hr : r + 2 ≤ m), pStep m (pE m r hr) = pE (m + 1) r (by omega)) ∧
    (∀ m r s (hr : r + 2 ≤ m) (hs : s + 2 ≤ m), r + 2 ≤ s →
      pE m r hr * pE m s hs = pE m s hs * pE m r hr) ∧
    (∀ m r (hr : r + 3 ≤ m),
      pE m r (by omega) * pE m (r + 1) hr * pE m r (by omega) =
        (((a4Phi ^ 2)⁻¹ : ℝ) : ℂ) • pE m r (by omega) ∧
      pE m (r + 1) hr * pE m r (by omega) * pE m (r + 1) hr =
        (((a4Phi ^ 2)⁻¹ : ℝ) : ℂ) • pE m (r + 1) hr) ∧
    (∀ r (A : PAlg (r + 1)), pTr (r + 2) (pStep (r + 1) A * pE (r + 2) r le_rfl) =
      (((a4Phi ^ 2)⁻¹ : ℝ) : ℂ) * pTr (r + 1) A) ∧
    (∀ m (A : PAlg m), A ∈ StarAlgebra.adjoin ℂ
      {B : PAlg m | ∃ (r : ℕ) (hr : r + 2 ≤ m), B = pE m r hr}) := by
  obtain ⟨_, _, hphi, _, _, _, _⟩ := a4Phi_props
  obtain ⟨hmu, hpf⟩ := a4Mu_props
  refine ⟨fun m r hr => ⟨Subtype.ext (Matrix.ext fun p q => by
      change star ((pE m r hr).1 q p) = (pE m r hr).1 p q; dsimp [pE]
      have hiff : (q.1 ⟨r, by omega⟩ = q.1 ⟨r + 2, by omega⟩ ∧
            ∀ t : Fin (m + 1), t ≠ ⟨r + 1, by omega⟩ → q.1 t = p.1 t) ↔
          (p.1 ⟨r, by omega⟩ = p.1 ⟨r + 2, by omega⟩ ∧
            ∀ t : Fin (m + 1), t ≠ ⟨r + 1, by omega⟩ → p.1 t = q.1 t) :=
        ⟨fun ⟨e, h⟩ => ⟨by rw [← h _ (Fin.ne_of_val_ne (by dsimp; omega)),
          ← h _ (Fin.ne_of_val_ne (by dsimp; omega)), e], fun t ht => (h t ht).symm⟩,
         fun ⟨e, h⟩ => ⟨by rw [← h _ (Fin.ne_of_val_ne (by dsimp; omega)),
          ← h _ (Fin.ne_of_val_ne (by dsimp; omega)), e], fun t ht => (h t ht).symm⟩⟩
      by_cases hc : p.1 ⟨r, by omega⟩ = p.1 ⟨r + 2, by omega⟩ ∧
          ∀ t : Fin (m + 1), t ≠ ⟨r + 1, by omega⟩ → p.1 t = q.1 t
      · rw [ite_eq_left hc, ite_eq_left (hiff.mpr hc), Complex.conj_ofReal,
          mul_comm (a4Mu (q.1 _)), hc.2 ⟨r, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))]
      · rw [ite_eq_right hc, ite_eq_right (mt hiff.mp hc), map_zero]),
    Subtype.ext (Matrix.ext fun p q => by
      change ∑ s : A4Path m, (pE m r hr).1 p s * (pE m r hr).1 s q = (pE m r hr).1 p q
      dsimp [pE]
      let i0 : Fin (m + 1) := ⟨r, by omega⟩
      let i1 : Fin (m + 1) := ⟨r + 1, by omega⟩
      let i2 : Fin (m + 1) := ⟨r + 2, by omega⟩
      by_cases hc : p.1 i0 = p.1 i2 ∧ ∀ t, t ≠ i1 → p.1 t = q.1 t
      · rw [ite_eq_left hc]
        have hbij : ∑ s : A4Path m,
            (if p.1 i0 = p.1 i2 ∧ ∀ t, t ≠ i1 → p.1 t = s.1 t then
              ((Real.sqrt (a4Mu (p.1 i1) * a4Mu (s.1 i1)) / (a4Phi * a4Mu (p.1 i0)) : ℝ) : ℂ) else
                0) *
            (if s.1 i0 = s.1 i2 ∧ ∀ t, t ≠ i1 → s.1 t = q.1 t then
              ((Real.sqrt (a4Mu (s.1 i1) * a4Mu (q.1 i1)) / (a4Phi * a4Mu (s.1 i0)) : ℝ) : ℂ) else
                0) =
            ∑ v ∈ Finset.univ.filter (a4Adj (p.1 i0)),
              ((a4Mu v * Real.sqrt (a4Mu (p.1 i1) * a4Mu (q.1 i1)) /
                (a4Phi * a4Mu (p.1 i0)) ^ 2 : ℝ) : ℂ) :=
          (Finset.sum_filter_of_ne (p := fun s : A4Path m => ∀ t, t ≠ i1 → p.1 t = s.1 t)
            fun s _ h0 => by
              by_contra hn
              exact h0 (by rw [ite_eq_right (fun h => hn h.2), zero_mul])).symm.trans <|
          Finset.sum_bij (fun (s : A4Path m) _ => s.1 i1)
            (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [(Finset.mem_filter.mp hs).2 i0 (Fin.ne_of_val_ne (by dsimp [i0, i1]; omega))]
              exact s.2.2 ⟨r, by omega⟩⟩)
            (fun s₁ hs₁ s₂ hs₂ he => Subtype.ext (funext fun t => by
              by_cases h : t = i1
              · subst h; exact he
              · exact ((Finset.mem_filter.mp hs₁).2 t h).symm.trans
                  ((Finset.mem_filter.mp hs₂).2 t h)))
            (fun v hv => by
              obtain ⟨s, hv', ht⟩ := pE_splice hr p v hc.1 (Finset.mem_filter.mp hv).2
              exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t h => (ht t h).symm⟩, hv'⟩)
            (fun s hs => by
              have h1 := (Finset.mem_filter.mp hs).2
              have hs0 : s.1 i0 = p.1 i0 :=
                (h1 i0 (Fin.ne_of_val_ne (by dsimp [i0, i1]; omega))).symm
              have hs2 : s.1 i2 = p.1 i2 :=
                (h1 i2 (Fin.ne_of_val_ne (by dsimp [i2, i1]; omega))).symm
              rw [ite_eq_left ⟨hc.1, h1⟩, ite_eq_left ⟨by rw [hs0, hs2, hc.1],
                fun t ht => (h1 t ht).symm.trans (hc.2 t ht)⟩, hs0, ← Complex.ofReal_mul]
              congr 1; rw [div_mul_div_comm, ← sq, pE_sq_rt _ _ _ (hmu _) (hmu _) (hmu _)])
        have hsplit : ∑ s : A4Path m,
            (if p.1 i0 = p.1 i2 ∧ ∀ t, t ≠ i1 → p.1 t = s.1 t then
              ((Real.sqrt (a4Mu (p.1 i1) * a4Mu (s.1 i1)) / (a4Phi * a4Mu (p.1 i0)) : ℝ) : ℂ) else
                0) *
            (if s.1 i0 = s.1 i2 ∧ ∀ t, t ≠ i1 → s.1 t = q.1 t then
              ((Real.sqrt (a4Mu (s.1 i1) * a4Mu (q.1 i1)) / (a4Phi * a4Mu (s.1 i0)) : ℝ) : ℂ) else
                0) =
            ((∑ v ∈ Finset.univ.filter (a4Adj (p.1 i0)), a4Mu v : ℝ) : ℂ) *
              ((Real.sqrt (a4Mu (p.1 i1) * a4Mu (q.1 i1)) / (a4Phi * a4Mu (p.1 i0)) ^ 2 : ℝ) : ℂ) :=
                by
          rw [hbij]; push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hsplit, hpf (p.1 i0), ← Complex.ofReal_mul]; congr 1
        have hd : a4Phi * a4Mu (p.1 i0) ≠ 0 := (mul_pos hphi (hmu _)).ne'
        field_simp [hd]; ring
      · rw [ite_eq_right hc]; refine Finset.sum_eq_zero fun s _ => ?_
        split_ifs with h1 h2
        · exact absurd ⟨h1.1, fun t ht => (h1.2 t ht).trans (h2.2 t ht)⟩ hc
        · exact mul_zero _
        · exact zero_mul _
        · exact zero_mul _)⟩,
    fun m r hr => Subtype.ext (Matrix.ext fun p q => by
      change (if p.1 (Fin.last (m + 1)) = q.1 (Fin.last (m + 1)) then
        (pE m r hr).1 (pInit p) (pInit q) else 0) = (pE (m + 1) r _).1 p q
      dsimp [pE, pInit]
      by_cases hl : p.1 (Fin.last (m + 1)) = q.1 (Fin.last (m + 1))
      · rw [ite_eq_left hl]
        have hiff : (∀ t : Fin (m + 1), t ≠ ⟨r + 1, by omega⟩ → p.1 t.castSucc = q.1 t.castSucc) ↔
            (∀ t : Fin (m + 2), t ≠ ⟨r + 1, by omega⟩ → p.1 t = q.1 t) :=
          ⟨fun h t => Fin.lastCases (fun _ => hl) (fun j ht => h j (Fin.ne_of_val_ne
            fun e => ht (Fin.ext e))) t,
           fun h t ht => h t.castSucc (Fin.ne_of_val_ne fun e => ht (Fin.ext e))⟩
        exact if_congr (and_congr Iff.rfl hiff) rfl rfl
      · rw [ite_eq_right hl, ite_eq_right fun h => hl (h.2 (Fin.last (m + 1))
          (Fin.ne_of_val_ne (by dsimp; omega)))]),
    fun m r s hr hs hrs => Subtype.ext (Matrix.ext fun p q => by
      change ∑ u : A4Path m, (pE m r hr).1 p u * (pE m s hs).1 u q =
        ∑ u : A4Path m, (pE m s hs).1 p u * (pE m r hr).1 u q
      dsimp [pE]
      let r1 : Fin (m + 1) := ⟨r + 1, by omega⟩; let s1 : Fin (m + 1) := ⟨s + 1, by omega⟩
      have hcond : (p.1 ⟨r, by omega⟩ = p.1 ⟨r + 2, by omega⟩ ∧
          q.1 ⟨s, by omega⟩ = q.1 ⟨s + 2, by omega⟩ ∧
          ∀ t : Fin (m + 1), t ≠ r1 → t ≠ s1 → p.1 t = q.1 t) →
          ∃ u₁ u₂ : A4Path m,
            (∀ u, ((p.1 ⟨r, by omega⟩ = p.1 ⟨r + 2, by omega⟩ ∧ ∀ t, t ≠ r1 → p.1 t = u.1 t) ∧
              (u.1 ⟨s, by omega⟩ = u.1 ⟨s + 2, by omega⟩ ∧ ∀ t, t ≠ s1 → u.1 t = q.1 t)) ↔ u = u₁) ∧
            (∀ u, ((p.1 ⟨s, by omega⟩ = p.1 ⟨s + 2, by omega⟩ ∧ ∀ t, t ≠ s1 → p.1 t = u.1 t) ∧
              (u.1 ⟨r, by omega⟩ = u.1 ⟨r + 2, by omega⟩ ∧ ∀ t, t ≠ r1 → u.1 t = q.1 t)) ↔ u = u₂) ∧
            u₁.1 r1 = q.1 r1 ∧ u₁.1 s1 = p.1 s1 ∧ u₁.1 ⟨s, by omega⟩ = p.1 ⟨s, by omega⟩ ∧
            u₂.1 s1 = q.1 s1 ∧ u₂.1 r1 = p.1 r1 ∧ u₂.1 ⟨r, by omega⟩ = p.1 ⟨r, by omega⟩ := by
        rintro ⟨hr02, hs02, ht⟩
        have hqr : a4Adj (p.1 ⟨r, by omega⟩) (q.1 r1) := by
          rw [ht ⟨r, by omega⟩ (Fin.ne_of_val_ne (by dsimp [r1]; omega))
            (Fin.ne_of_val_ne (by dsimp [s1]; omega))]; exact q.2.2 ⟨r, by omega⟩
        have hps02 : p.1 ⟨s, by omega⟩ = p.1 ⟨s + 2, by omega⟩ := by
          rw [ht ⟨s, by omega⟩ (Fin.ne_of_val_ne (by dsimp [r1]; omega))
              (Fin.ne_of_val_ne (by dsimp [s1]; omega)),
            ht ⟨s + 2, by omega⟩ (Fin.ne_of_val_ne (by dsimp [r1]; omega))
              (Fin.ne_of_val_ne (by dsimp [s1]; omega)), hs02]
        have hqs : a4Adj (p.1 ⟨s, by omega⟩) (q.1 s1) := by
          rw [ht ⟨s, by omega⟩ (Fin.ne_of_val_ne (by dsimp [r1]; omega))
            (Fin.ne_of_val_ne (by dsimp [s1]; omega))]; exact q.2.2 ⟨s, by omega⟩
        obtain ⟨u₁, hu₁r, hu₁t⟩ := pE_splice hr p (q.1 r1) hr02 hqr
        obtain ⟨u₂, hu₂s, hu₂t⟩ := pE_splice hs p (q.1 s1) hps02 hqs
        have hrs_ne : r1 ≠ s1 := Fin.ne_of_val_ne (by dsimp [r1, s1]; omega)
        refine ⟨u₁, u₂, fun u => ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => Subtype.ext (funext fun t => by
            by_cases e : t = r1
            · subst e; rw [hu₁r, h2 r1 hrs_ne]
            · rw [hu₁t t e, h1 t e]),
          fun e => by
            subst e; refine ⟨⟨hr02, fun t e => (hu₁t t e).symm⟩, ?_, fun t e => ?_⟩
            · rw [hu₁t ⟨s, by omega⟩ (Fin.ne_of_val_ne (by dsimp [r1]; omega)),
                hu₁t ⟨s + 2, by omega⟩ (Fin.ne_of_val_ne (by dsimp [r1]; omega)), hps02]
            · by_cases er : t = r1
              · subst er; exact hu₁r
              · rw [hu₁t t er, ht t er e]⟩,
          fun u => ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => Subtype.ext (funext fun t => by
            by_cases e : t = s1
            · subst e; rw [hu₂s, h2 s1 hrs_ne.symm]
            · rw [hu₂t t e, h1 t e]),
          fun e => by
            subst e; refine ⟨⟨hps02, fun t e => (hu₂t t e).symm⟩, ?_, fun t e => ?_⟩
            · rw [hu₂t ⟨r, by omega⟩ (Fin.ne_of_val_ne (by dsimp [s1]; omega)),
                hu₂t ⟨r + 2, by omega⟩ (Fin.ne_of_val_ne (by dsimp [s1]; omega)), hr02]
            · by_cases es : t = s1
              · subst es; exact hu₂s
              · rw [hu₂t t es, ht t e es]⟩,
          hu₁r, hu₁t s1 hrs_ne.symm, hu₁t ⟨s, by omega⟩ (Fin.ne_of_val_ne (by dsimp [r1]; omega)),
          hu₂s, hu₂t r1 hrs_ne, hu₂t ⟨r, by omega⟩ (Fin.ne_of_val_ne (by dsimp [s1]; omega))⟩
      by_cases hc : p.1 ⟨r, by omega⟩ = p.1 ⟨r + 2, by omega⟩ ∧
          q.1 ⟨s, by omega⟩ = q.1 ⟨s + 2, by omega⟩ ∧ ∀ t, t ≠ r1 → t ≠ s1 → p.1 t = q.1 t
      · obtain ⟨u₁, u₂, h1, h2, a1, a2, a3, b1, b2, b3⟩ := hcond hc
        rw [Finset.sum_eq_single u₁, Finset.sum_eq_single u₂]
        · obtain ⟨c1, c2⟩ := (h1 u₁).mpr rfl; obtain ⟨d1, d2⟩ := (h2 u₂).mpr rfl
          rw [ite_eq_left c1, ite_eq_left c2, ite_eq_left d1, ite_eq_left d2, a1, a2, a3, b1, b2,
            b3, mul_comm]
        · intro u _ hu
          by_cases d : p.1 ⟨s, by omega⟩ = p.1 ⟨s + 2, by omega⟩ ∧ ∀ t, t ≠ s1 → p.1 t = u.1 t
          · rw [ite_eq_right fun d' => hu ((h2 u).mp ⟨d, d'⟩), mul_zero]
          · rw [ite_eq_right d, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro u _ hu
          by_cases c : p.1 ⟨r, by omega⟩ = p.1 ⟨r + 2, by omega⟩ ∧ ∀ t, t ≠ r1 → p.1 t = u.1 t
          · rw [ite_eq_right fun c' => hu ((h1 u).mp ⟨c, c'⟩), mul_zero]
          · rw [ite_eq_right c, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · exact (Finset.sum_eq_zero fun u _ => by
          split_ifs with c1 c2
          · exfalso; apply hc; refine ⟨c1.1, ?_, fun t e1 e2 => (c1.2 t e1).trans (c2.2 t e2)⟩
            rw [← c2.2 ⟨s, by omega⟩ (Fin.ne_of_val_ne (by dsimp [s1]; omega)),
              ← c2.2 ⟨s + 2, by omega⟩ (Fin.ne_of_val_ne (by dsimp [s1]; omega)), c2.1]
          · exact mul_zero _
          · exact zero_mul _
          · exact zero_mul _).trans (Finset.sum_eq_zero fun u _ => by
          split_ifs with d1 d2
          · exfalso; apply hc; refine ⟨?_, ?_, fun t e1 e2 => (d1.2 t e2).trans (d2.2 t e1)⟩
            · rw [d1.2 ⟨r, by omega⟩ (Fin.ne_of_val_ne (by dsimp [s1]; omega)),
                d1.2 ⟨r + 2, by omega⟩ (Fin.ne_of_val_ne (by dsimp [s1]; omega)), d2.1]
            · rw [← d2.2 ⟨s, by omega⟩ (Fin.ne_of_val_ne (by dsimp [r1]; omega)),
                ← d2.2 ⟨s + 2, by omega⟩ (Fin.ne_of_val_ne (by dsimp [r1]; omega)),
                ← d1.2 ⟨s, by omega⟩ (Fin.ne_of_val_ne (by dsimp [s1]; omega)),
                ← d1.2 ⟨s + 2, by omega⟩ (Fin.ne_of_val_ne (by dsimp [s1]; omega)), d1.1]
          · exact mul_zero _
          · exact zero_mul _
          · exact zero_mul _).symm),
    pE_braid,
    fun r A => by
      dsimp [pTr, pStep, pE]
      have hterm : ∀ p : A4Path (r + 2),
          (a4Mu (p.1 (Fin.last (r + 2))) : ℂ) *
            ∑ s : A4Path (r + 2),
              (if p.1 (Fin.last (r + 2)) = s.1 (Fin.last (r + 2)) then
                A.1 (pInit p) (pInit s) else 0) *
              (if s.1 ⟨r, by omega⟩ = s.1 ⟨r + 2, by omega⟩ ∧
                ∀ t : Fin (r + 3), t ≠ ⟨r + 1, by omega⟩ → s.1 t = p.1 t then
                ((Real.sqrt (a4Mu (s.1 ⟨r + 1, by omega⟩) * a4Mu (p.1 ⟨r + 1, by omega⟩)) /
                  (a4Phi * a4Mu (s.1 ⟨r, by omega⟩)) : ℝ) : ℂ) else 0) =
          if p.1 (Fin.last (r + 2)) = (pInit p).1 ⟨r, by omega⟩ then
            (a4Phi : ℂ)⁻¹ * ((a4Mu ((pInit p).1 (Fin.last (r + 1))) : ℂ) * A.1 (pInit p) (pInit p))
          else 0 := fun p => by
        by_cases hp : p.1 (Fin.last (r + 2)) = (pInit p).1 ⟨r, by omega⟩
        · rw [ite_eq_left hp, Finset.sum_eq_single p]
          · have h02 : p.1 ⟨r, by omega⟩ = p.1 ⟨r + 2, by omega⟩ := hp.symm
            rw [ite_eq_left rfl, ite_eq_left ⟨h02, fun _ _ => rfl⟩, Real.sqrt_mul_self (hmu _).le]
            have he1 : p.1 ⟨r + 1, by omega⟩ = (pInit p).1 (Fin.last (r + 1)) := rfl
            have he2 : p.1 (Fin.last (r + 2)) = p.1 ⟨r, by omega⟩ := hp
            rw [he1, he2]; push_cast
            have d1 : (a4Phi : ℂ) ≠ 0 := a4Phi_props.2.2.2.2.2.2
            have d2 : (a4Mu (p.1 ⟨r, by omega⟩) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hmu _).ne'
            field_simp [d1, d2]
          · intro s _ hs; split_ifs with c1 c2
            · by_cases hl : (pInit p).1 (Fin.last (r + 1)) = (pInit s).1 (Fin.last (r + 1))
              · exact absurd (Subtype.ext (funext fun t => by
                  by_cases ht : t = ⟨r + 1, by omega⟩
                  · subst ht; exact hl.symm
                  · exact c2.2 t ht)) hs
              · rw [A.2 _ _ hl, zero_mul]
            · exact mul_zero _
            · exact zero_mul _
            · exact zero_mul _
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [ite_eq_right hp, mul_eq_zero]; refine Or.inr (Finset.sum_eq_zero fun s _ => ?_)
          split_ifs with c1 c2
          · exfalso; apply hp
            have h1 := c2.2 ⟨r, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))
            have h2 := c2.2 (Fin.last (r + 2)) (Fin.ne_of_val_ne (by dsimp; omega))
            exact h2.symm.trans (c2.1.symm.trans h1)
          · exact mul_zero _
          · exact zero_mul _
          · exact zero_mul _
      refine (congrArg _ (Finset.sum_congr rfl fun p _ => hterm p)).trans ?_
      have hsum : ∑ p : A4Path (r + 2),
          (if p.1 (Fin.last (r + 2)) = (pInit p).1 ⟨r, by omega⟩ then
            (a4Phi : ℂ)⁻¹ * ((a4Mu ((pInit p).1 (Fin.last (r + 1))) : ℂ) * A.1 (pInit p) (pInit p))
          else 0) =
          (a4Phi : ℂ)⁻¹ * ∑ q : A4Path (r + 1),
            (a4Mu (q.1 (Fin.last (r + 1))) : ℂ) * A.1 q q := by
        rw [Finset.mul_sum]
        refine (Finset.sum_filter_of_ne
          (p := fun p : A4Path (r + 2) => p.1 (Fin.last (r + 2)) = (pInit p).1 ⟨r, by omega⟩)
          fun p _ h0 => by by_contra hn; exact h0 (ite_eq_right hn)).symm.trans ?_
        exact Finset.sum_bij (fun (p : A4Path (r + 2)) _ => pInit p)
          (fun _ _ => Finset.mem_univ _)
          (fun p₁ h₁ p₂ h₂ he => Subtype.ext (funext fun i => Fin.lastCases
            ((Finset.mem_filter.mp h₁).2.trans
              ((congrArg (fun u : A4Path (r + 1) => u.1 ⟨r, by omega⟩) he).trans
                (Finset.mem_filter.mp h₂).2.symm))
            (fun j => congrArg (fun u : A4Path (r + 1) => u.1 j) he) i))
          (fun q _ => by
            have ha : a4Adj (q.1 (Fin.last (r + 1))) (q.1 ⟨r, by omega⟩) :=
              (q.2.2 (Fin.last r)).symm
            refine ⟨pSnoc q (q.1 ⟨r, by omega⟩) ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              pInit_snoc q _ ha⟩
            rw [pSnoc_last, pInit_snoc])
          (fun p hp => ite_eq_left (Finset.mem_filter.mp hp).2)
      rw [hsum, ← mul_assoc, pow_succ, show ((a4Phi : ℂ)⁻¹) ^ (r + 1) * (a4Phi : ℂ)⁻¹ *
        (a4Phi : ℂ)⁻¹ = (((a4Phi ^ 2)⁻¹ : ℝ) : ℂ) * ((a4Phi : ℂ)⁻¹) ^ (r + 1) by
          push_cast; ring, mul_assoc],
    pE_adjoin⟩

private noncomputable def pStepTo : ∀ {m n : ℕ}, m ≤ n → (PAlg m →⋆ₐ[ℂ] PAlg n)
  | m, 0, h => by cases Nat.eq_zero_of_le_zero h; exact StarAlgHom.id ℂ _
  | m, n + 1, h => if h' : m ≤ n then (pStep n).comp (pStepTo h')
    else by cases (show m = n + 1 by omega); exact StarAlgHom.id ℂ _

private theorem pStepTo_props :
    (∀ m (h : m ≤ m), pStepTo h = StarAlgHom.id ℂ _) ∧
    (∀ {m n} (h : m ≤ n), pStepTo (Nat.le_succ_of_le h) = (pStep n).comp (pStepTo h)) ∧
    (∀ {a b c} (h1 : a ≤ b) (h2 : b ≤ c) x, pStepTo h2 (pStepTo h1 x) = pStepTo (h1.trans h2) x) ∧
    (∀ {m n} (h : m ≤ n) x, pTr n (pStepTo h x) = pTr m x) ∧
    (∀ {m n} (h : m ≤ n) r (hr : r + 2 ≤ m), pStepTo h (pE m r hr) = pE n r (hr.trans h)) := by
  have h1 : ∀ m (h : m ≤ m), pStepTo h = StarAlgHom.id ℂ _ := fun m h => by
    cases m with | zero => rfl | succ m => simp [pStepTo]
  have h2 : ∀ {m n} (h : m ≤ n), pStepTo (Nat.le_succ_of_le h) = (pStep n).comp (pStepTo h) :=
    fun h => by simp [pStepTo, h]
  have h3 : ∀ {a b c} (ha : a ≤ b) (hb : b ≤ c) x,
      pStepTo hb (pStepTo ha x) = pStepTo (ha.trans hb) x := fun {a b c} ha hb x => by
    induction c with
    | zero => cases Nat.eq_zero_of_le_zero hb; cases Nat.eq_zero_of_le_zero ha; rfl
    | succ c ih =>
      by_cases hbc : b ≤ c
      · rw [h2 hbc, h2 (ha.trans hbc), StarAlgHom.comp_apply, StarAlgHom.comp_apply, ih hbc]
      · obtain rfl : b = c + 1 := by omega
        rw [h1]; rfl
  refine ⟨h1, h2, h3, fun {m n} h x => ?_, fun {m n} h r hr => ?_⟩
  · induction n with
    | zero => cases Nat.eq_zero_of_le_zero h; rfl
    | succ n ih =>
      by_cases hmn : m ≤ n
      · rw [h2 hmn, StarAlgHom.comp_apply, pTr_props.1, ih hmn]
      · have : m = n + 1 := by omega
        subst this; rw [h1]; rfl
  · induction n with
    | zero => omega
    | succ n ih =>
      by_cases hmn : m ≤ n
      · rw [h2 hmn, StarAlgHom.comp_apply, ih hmn, pE_props.2.1]
      · have : m = n + 1 := by omega
        subst this; rw [h1]; rfl

private noncomputable def pEu {m : ℕ} (p q : A4Path m) (h : p.1 (Fin.last m) =
    q.1 (Fin.last m)) : PAlg m :=
  ⟨Matrix.single p q 1, fun a b hab => by
    simp only [Matrix.single, Matrix.of_apply]; split_ifs with hc
    · exact absurd (hc.1 ▸ hc.2 ▸ h) hab
    · rfl⟩

private theorem pEu_props {m : ℕ} :
    (∀ (p q : A4Path m) (h : p.1 (Fin.last m) = q.1 (Fin.last m)),
      star (pEu p q h) = pEu q p h.symm) ∧
    (∀ (p q r s : A4Path m) (h1 : p.1 (Fin.last m) = q.1 (Fin.last m))
      (h2 : r.1 (Fin.last m) = s.1 (Fin.last m)),
      pEu p q h1 * pEu r s h2 = if h : q = r then pEu p s (h1.trans (h ▸ h2)) else 0) ∧
    (∀ A : PAlg m, A = ∑ p : A4Path m, ∑ q : A4Path m,
      if h : p.1 (Fin.last m) = q.1 (Fin.last m) then A.1 p q • pEu p q h else 0) :=
  ⟨fun p q _ => Subtype.ext (Matrix.ext fun a b => by
      change star (Matrix.single p q (1 : ℂ) b a) = Matrix.single q p 1 a b
      by_cases h : a = q ∧ b = p
      · rcases h with ⟨rfl, rfl⟩; simp
      · rw [Matrix.single_apply, ite_eq_right fun e : p = b ∧ q = a => h ⟨e.2.symm, e.1.symm⟩,
          Matrix.single_apply, ite_eq_right fun e : q = a ∧ p = b => h ⟨e.1.symm, e.2.symm⟩,
          star_zero]),
   fun p q r s h1 h2 => Subtype.ext (Matrix.ext fun a b => by
      change (Matrix.single p q (1 : ℂ) * Matrix.single r s (1 : ℂ)) a b =
        (if h : q = r then pEu p s (h1.trans (h ▸ h2)) else 0).1 a b
      by_cases h : q = r
      · cases h; rw [dite_eq_left rfl, Matrix.single_mul_single_same, one_mul]; rfl
      · rw [dite_eq_right h]
        change ∑ c, Matrix.single p q (1 : ℂ) a c * Matrix.single r s (1 : ℂ) c b = 0
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hqc : q = c
        · rw [Matrix.single_apply r s, ite_eq_right fun e => h (hqc.trans e.1.symm), mul_zero]
        · rw [Matrix.single_apply p q, ite_eq_right fun e => hqc e.2, zero_mul]),
   fun A => Subtype.ext (Matrix.ext fun a b => by
      simp only [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
      rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
      · by_cases h : a.1 (Fin.last m) = b.1 (Fin.last m)
        · simp [dite_eq_left h, pEu]
        · simp [dite_eq_right h, A.2 a b h]
      · intro q _ hq; split_ifs with h
        · change (A.1 a q • Matrix.single a q (1 : ℂ)) a b = 0
          rw [Matrix.smul_apply, Matrix.single_apply, ite_eq_right fun e => hq e.2, smul_zero]
        · rfl
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro p _ hp; refine Finset.sum_eq_zero fun q _ => ?_
        split_ifs with h
        · change (A.1 p q • Matrix.single p q (1 : ℂ)) a b = 0
          rw [Matrix.smul_apply, Matrix.single_apply, ite_eq_right fun e => hp e.1, smul_zero]
        · rfl
      · intro hm; exact absurd (Finset.mem_univ _) hm)⟩

private theorem pTr_lin {m : ℕ} :
    (∀ A B : PAlg m, pTr m (A + B) = pTr m A + pTr m B) ∧
    (∀ (z : ℂ) (A : PAlg m), pTr m (z • A) = z * pTr m A) ∧
    (pTr m 0 = 0) ∧
    (∀ A : PAlg m, pTr m (star A) = star (pTr m A)) :=
  ⟨fun A B => by
      dsimp only [pTr]; rw [← mul_add, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => mul_add _ _ _),
   fun z A => by
      dsimp only [pTr]; rw [mul_left_comm]
      refine congrArg ((a4Phi : ℂ)⁻¹ ^ m * ·) ((Finset.mul_sum _ _ z).symm ▸
        Finset.sum_congr rfl fun p _ => ?_)
      change (a4Mu (p.1 (Fin.last m)) : ℂ) * (z * A.1 p p) =
        z * ((a4Mu (p.1 (Fin.last m)) : ℂ) * A.1 p p)
      ring,
   by simp [pTr],
   fun A => by
      dsimp only [pTr]; symm
      rw [star_mul, star_sum, star_pow, star_inv₀, Complex.star_def, Complex.conj_ofReal, mul_comm]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => by
        rw [← Complex.star_def, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]; rfl)⟩

private theorem pAlg_l2_bound {m n : ℕ} (h : m ≤ n) (A : PAlg m) (B : PAlg n) :
    let K : ℝ := ∑ p : A4Path m, ∑ q : A4Path m, ‖A.1 p q‖
    let A' := pStepTo h A
    (pTr n (star (A' * B) * (A' * B))).re ≤ K ^ 2 * (pTr n (star B * B)).re ∧
    (pTr n (star (B * A') * (B * A'))).re ≤ K ^ 2 * (pTr n (star B * B)).re := by
  have hzz : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hproj : ∀ P : PAlg m, star P = P → P * P = P → ∀ C : PAlg n,
      (pTr n (star C * pStepTo h P * C)).re ≤ (pTr n (star C * C)).re := fun P hs hi C => by
    let W : PAlg n := pStepTo h (1 - P) * C
    have he : star C * C = star C * pStepTo h P * C + star W * W := by
      have h1 : (1 - P) * (1 - P) = 1 - P := by
        rw [sub_mul, one_mul, mul_sub, mul_one, hi]; abel
      have h2 : star (1 - P) = 1 - P := by rw [star_sub, star_one, hs]
      have hsw : star W * W = star C * (1 - pStepTo h P) * C := by
        calc star W * W = star C * ((star (pStepTo h (1 - P)) * pStepTo h (1 - P)) * C) := by
              dsimp only [W]; rw [star_mul]; simp only [mul_assoc]
          _ = star C * (1 - pStepTo h P) * C := by
              rw [← map_star, h2, ← map_mul, h1, map_sub, map_one, mul_assoc]
      rw [hsw]; simp only [sub_mul, mul_sub, mul_one, mul_assoc]; abel
    have hr := congrArg (fun X => (pTr n X).re) he
    rw [pTr_lin.1, Complex.add_re] at hr; linarith [(pTr_props.2.2.2.1 n W).1]
  have heu : ∀ (p q : A4Path m) (hpq : p.1 (Fin.last m) = q.1 (Fin.last m)),
      (pTr n (star (pStepTo h (pEu p q hpq) * B) * (pStepTo h (pEu p q hpq) * B))).re ≤
        (pTr n (star B * B)).re ∧
      (pTr n (star (B * pStepTo h (pEu p q hpq)) * (B * pStepTo h (pEu p q hpq)))).re ≤
        (pTr n (star B * B)).re := fun p q hpq => by
    have hP : ∀ u : A4Path m, star (pEu u u rfl) = pEu u u rfl ∧
        pEu u u rfl * pEu u u rfl = pEu u u rfl :=
      fun u => ⟨pEu_props.1 u u rfl, by rw [pEu_props.2.1, dite_eq_left rfl]⟩
    refine ⟨?_, ?_⟩
    · have : star (pStepTo h (pEu p q hpq) * B) * (pStepTo h (pEu p q hpq) * B) =
          star B * pStepTo h (pEu q q rfl) * B := by
        calc star (pStepTo h (pEu p q hpq) * B) * (pStepTo h (pEu p q hpq) * B)
            = star B * ((star (pStepTo h (pEu p q hpq)) * pStepTo h (pEu p q hpq)) * B) := by
              rw [star_mul]; simp only [mul_assoc]
          _ = star B * pStepTo h (pEu q q rfl) * B := by
              rw [← map_star, ← map_mul, pEu_props.1, pEu_props.2.1, dite_eq_left rfl, mul_assoc]
      rw [this]; exact hproj _ (hP q).1 (hP q).2 B
    · have h1 : pTr n (star (B * pStepTo h (pEu p q hpq)) * (B * pStepTo h (pEu p q hpq))) =
          pTr n (star (star B) * pStepTo h (pEu p p rfl) * star B) := by
        rw [star_mul, pTr_props.2.2.1, star_star]
        refine congrArg (pTr n) ?_
        calc B * pStepTo h (pEu p q hpq) * (star (pStepTo h (pEu p q hpq)) * star B)
            = B * ((pStepTo h (pEu p q hpq) * star (pStepTo h (pEu p q hpq))) * star B) := by
              simp only [mul_assoc]
          _ = B * pStepTo h (pEu p p rfl) * star B := by
              rw [← map_star, ← map_mul, pEu_props.1, pEu_props.2.1, dite_eq_left rfl, mul_assoc]
      rw [h1, show (pTr n (star B * B)).re = (pTr n (star (star B) * star B)).re by
        rw [star_star, pTr_props.2.2.1]]
      exact hproj _ (hP p).1 (hP p).2 (star B)
  have hcs : ∀ {ι : Type} (s : Finset ι) (f : ι → PAlg n) (b : ι → ℝ),
      (∀ i ∈ s, 0 ≤ b i ∧ (pTr n (star (f i) * f i)).re ≤ b i ^ 2) →
      (pTr n (star (∑ i ∈ s, f i) * ∑ i ∈ s, f i)).re ≤ (∑ i ∈ s, b i) ^ 2 :=
    fun s f b hb => by
      have hre : ∀ X Y : PAlg n, (pTr n (star X * Y)).re ≤
          Real.sqrt (pTr n (star X * X)).re * Real.sqrt (pTr n (star Y * Y)).re := fun X Y => by
        by_cases hY : (pTr n (star Y * Y)).re = 0
        · have hY0 : Y = 0 := pTr_props.2.2.2.2.1 n Y
            (Complex.ext hY (pTr_props.2.2.2.1 n Y).2)
          simp [hY0, pTr_lin.2.2.1]
        · have hYp : 0 < (pTr n (star Y * Y)).re :=
            lt_of_le_of_ne (pTr_props.2.2.2.1 n Y).1 (Ne.symm hY)
          let t : ℂ := -(pTr n (star Y * X)) / ((pTr n (star Y * Y)).re : ℂ)
          have hnn := (pTr_props.2.2.2.1 n (X + t • Y)).1
          have hexp : pTr n (star (X + t • Y) * (X + t • Y)) = pTr n (star X * X) +
              t * pTr n (star X * Y) + star t * pTr n (star Y * X) +
              (star t * t) * pTr n (star Y * Y) := by
            simp only [star_add, star_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
              pTr_lin.1, pTr_lin.2.1]; ring
          have hxy : pTr n (star Y * X) = star (pTr n (star X * Y)) := by
            rw [← pTr_lin.2.2.2, star_mul, star_star]
          have hyy : pTr n (star Y * Y) = ((pTr n (star Y * Y)).re : ℂ) :=
            Complex.ext rfl (pTr_props.2.2.2.1 n Y).2
          let u := pTr n (star X * Y)
          have hq : (pTr n (star (X + t • Y) * (X + t • Y))).re =
              (pTr n (star X * X)).re - ‖u‖ ^ 2 / (pTr n (star Y * Y)).re := by
            have h1 : pTr n (star (X + t • Y) * (X + t • Y)) =
                pTr n (star X * X) - ((‖u‖ ^ 2 : ℝ) : ℂ) / ((pTr n (star Y * Y)).re : ℂ) := by
              rw [hexp, hxy, hyy]; dsimp only [t, u]; rw [hxy]
              have hne : ((pTr n (star Y * Y)).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hYp.ne'
              have hcj : star u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := hzz u
              simp only [map_div₀, map_neg, Complex.star_def, Complex.conj_ofReal,
                RingHomCompTriple.comp_apply, RingHom.id_apply]
              rw [Complex.star_def] at hcj; field_simp [hne]
              linear_combination -((pTr n (star Y * Y)).re : ℂ) * hcj
            rw [h1, Complex.sub_re, ← Complex.ofReal_div, Complex.ofReal_re]
          rw [hq] at hnn
          have hru : u.re ^ 2 ≤ ‖u‖ ^ 2 := by
            rw [← sq_abs u.re]
            exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_re_le_norm u)
          have hsq : u.re ^ 2 ≤ (pTr n (star X * X)).re * (pTr n (star Y * Y)).re :=
            hru.trans ((div_le_iff₀ hYp).mp (sub_nonneg.mp hnn))
          by_cases hpos : 0 ≤ u.re
          · rw [← Real.sqrt_mul (pTr_props.2.2.2.1 n X).1]
            exact Real.le_sqrt_of_sq_le hsq
          · exact le_trans (le_of_not_ge hpos)
              (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hsp : (pTr n (star (∑ i ∈ s, f i) * ∑ i ∈ s, f i)).re =
          ∑ i ∈ s, ∑ j ∈ s, (pTr n (star (f i) * f j)).re := by
        have h1 : ∀ {α : Type} (t : Finset α) (g : α → PAlg n),
            (pTr n (∑ a ∈ t, g a)).re = ∑ a ∈ t, (pTr n (g a)).re := fun t g => by
          classical
          induction t using Finset.induction_on with
          | empty => simp [pTr_lin.2.2.1]
          | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pTr_lin.1,
              Complex.add_re, ih]
        simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum, h1]
      rw [hsp, sq, Finset.sum_mul]; refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj => ?_
      exact (hre (f i) (f j)).trans (mul_le_mul
        (Real.sqrt_le_iff.mpr ⟨(hb i hi).1, (hb i hi).2⟩)
        (Real.sqrt_le_iff.mpr ⟨(hb j hj).1, (hb j hj).2⟩)
        (Real.sqrt_nonneg _) (hb i hi).1)
  let rB : ℝ := Real.sqrt (pTr n (star B * B)).re
  have hrB2 : rB ^ 2 = (pTr n (star B * B)).re := Real.sq_sqrt (pTr_props.2.2.2.1 n B).1
  have hrB : 0 ≤ rB := Real.sqrt_nonneg _
  let t (pq : A4Path m × A4Path m) : PAlg m :=
    if hpq : pq.1.1 (Fin.last m) = pq.2.1 (Fin.last m) then A.1 pq.1 pq.2 • pEu pq.1 pq.2 hpq
    else 0
  have hAeq : pStepTo h A = ∑ pq : A4Path m × A4Path m, pStepTo h (t pq) := by
    conv_lhs => rw [pEu_props.2.2 A]
    simp_rw [map_sum]; exact (Fintype.sum_prod_type fun pq => pStepTo h (t pq)).symm
  have hbsum : (∑ pq : A4Path m × A4Path m, ‖A.1 pq.1 pq.2‖ * rB) ^ 2 =
      (∑ p, ∑ q, ‖A.1 p q‖) ^ 2 * (pTr n (star B * B)).re := by
    rw [← Finset.sum_mul, mul_pow, hrB2, Fintype.sum_prod_type]
  have hsm_re : ∀ (z : ℂ) (X : PAlg n),
      (pTr n (star (z • X) * (z • X))).re = ‖z‖ ^ 2 * (pTr n (star X * X)).re := fun z X => by
    rw [star_smul, smul_mul_assoc, mul_smul_comm, pTr_lin.2.1, pTr_lin.2.1, ← mul_assoc,
      hzz z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine ⟨?_, ?_⟩
  · rw [hAeq, Finset.sum_mul, ← hbsum]
    refine hcs Finset.univ _ _ fun pq _ => ⟨by positivity, ?_⟩
    dsimp only [t]; split_ifs with hpq
    · rw [map_smul, smul_mul_assoc, hsm_re, mul_pow, hrB2]
      exact mul_le_mul_of_nonneg_left (heu pq.1 pq.2 hpq).1 (sq_nonneg _)
    · rw [map_zero, zero_mul, star_zero, zero_mul, pTr_lin.2.2.1, Complex.zero_re]; positivity
  · rw [hAeq, Finset.mul_sum, ← hbsum]
    refine hcs Finset.univ _ _ fun pq _ => ⟨by positivity, ?_⟩
    dsimp only [t]; split_ifs with hpq
    · rw [map_smul, mul_smul_comm, hsm_re, mul_pow, hrB2]
      exact mul_le_mul_of_nonneg_left (heu pq.1 pq.2 hpq).2 (sq_nonneg _)
    · rw [map_zero, mul_zero, star_zero, zero_mul, pTr_lin.2.2.1, Complex.zero_re]; positivity

private theorem a4_central_contract :
    let Sv (m : ℕ) (v : Fin 4) : Finset (A4Path m) := Finset.univ.filter (·.1 (Fin.last m) = v)
    let cv (m : ℕ) (B : PAlg m) (v : Fin 4) : ℂ :=
      ((Sv m v).card : ℂ)⁻¹ * ∑ p ∈ Sv m v, B.1 p p
    let Pv (m : ℕ) (v : Fin 4) : PAlg m :=
      ⟨Matrix.diagonal fun p => if p.1 (Fin.last m) = v then 1 else 0,
       fun _ _ hpq => Matrix.diagonal_apply_ne _ fun e => hpq (e ▸ rfl)⟩
    ∀ (m₀ : ℕ) (A₁ : PAlg m₀), pTr m₀ A₁ = 0 → ∀ δ : ℝ, 0 < δ →
      ∃ (m : ℕ) (hm : m₀ ≤ m),
        let Z := ∑ v : Fin 4, cv m (pStepTo hm A₁) v • Pv m v
        (pTr m (star Z * Z)).re ≤ δ ^ 2 := by
  intro Sv cv Pv m₀ A₁ hA₁ δ hδ
  let sN (m : ℕ) (v : Fin 4) : ℕ := (Sv m v).card
  have hadj_of : ∀ {m : ℕ} {w : Fin 4} {p : A4Path (m + 1)},
      p.1 (Fin.last (m + 1)) = w → a4Adj ((pInit p).1 (Fin.last m)) w := fun {m w p} hw => by
    have h := p.2.2 (Fin.last m); rwa [Fin.succ_last, hw] at h
  have hs_rec : ∀ m w, sN (m + 1) w = ∑ v ∈ Finset.univ.filter (a4Adj · w), sN m v := fun m w => by
    dsimp only [sN, Sv]
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (t := Finset.univ.filter (a4Adj · w)) (g := fun p => (pInit p).1 (Fin.last m))
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_of (Finset.mem_filter.mp hp).2⟩)]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← Finset.card_eq_sum_ones]
    exact Finset.card_bij (fun p _ => pInit p)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun p₁ hp₁ p₂ hp₂ he => Subtype.ext (funext fun i => Fin.lastCases
        ((Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.trans
         (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.symm)
        (fun j => congrArg (fun r : A4Path m => r.1 j) he) i))
      (fun q hq =>
        let hqw : a4Adj (q.1 (Fin.last m)) w :=
          (Finset.mem_filter.mp hq).2.symm ▸ (Finset.mem_filter.mp hv).2
        ⟨pSnoc q w hqw,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, pSnoc_last q w hqw⟩,
            by rw [pInit_snoc]; exact (Finset.mem_filter.mp hq).2⟩, pInit_snoc q w hqw⟩)
  have hne02 : (0 : Fin 4) ≠ 2 := fun h => by cases h
  have hne13 : (1 : Fin 4) ≠ 3 := fun h => by cases h
  have hf0 : Finset.univ.filter (a4Adj · 0) = {1} := by
    ext v; fin_cases v <;> simp [a4Adj]
  have hf1 : Finset.univ.filter (a4Adj · 1) = {0, 2} := by
    ext v; fin_cases v <;> simp [a4Adj]
  have hf2 : Finset.univ.filter (a4Adj · 2) = {1, 3} := by
    ext v; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, h⟩ => ?_, fun h => ⟨Finset.mem_univ _, ?_⟩⟩
    · fin_cases v
      · rcases h with h | h <;> cases h
      · exact Or.inl rfl
      · rcases h with h | h <;> cases h
      · exact Or.inr rfl
    · rcases h with rfl | rfl; exacts [Or.inr rfl, Or.inl rfl]
  have hf3 : Finset.univ.filter (a4Adj · 3) = {2} := by
    ext v; fin_cases v <;> simp [a4Adj]
  have hs_rec02 : ∀ m, sN (m + 1) 0 = sN m 1 ∧ sN (m + 1) 1 = sN m 0 + sN m 2 ∧
      sN (m + 1) 2 = sN m 1 + sN m 3 ∧ sN (m + 1) 3 = sN m 2 := fun m =>
    ⟨by rw [hs_rec, hf0, Finset.sum_singleton],
     by rw [hs_rec, hf1, Finset.sum_pair hne02],
     by rw [hs_rec, hf2, Finset.sum_pair hne13],
     by rw [hs_rec, hf3, Finset.sum_singleton]⟩
  have hs_ineq : ∀ m, 2 ≤ m →
      (Even m → 1 ≤ sN m 0 ∧ sN m 0 ≤ sN m 2 ∧ sN m 1 = 0 ∧ sN m 3 = 0) ∧
      (¬Even m → 1 ≤ sN m 3 ∧ sN m 3 ≤ sN m 1 ∧ sN m 0 = 0 ∧ sN m 2 = 0) := by
    have h0 : sN 0 0 = 1 ∧ sN 0 1 = 0 ∧ sN 0 2 = 0 ∧ sN 0 3 = 0 := by
      let p0 : A4Path 0 := ⟨fun _ => 0, rfl, fun i => Fin.elim0 i⟩
      have hu : (Finset.univ : Finset (A4Path 0)) = {p0} := by
        ext p; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subtype.ext (funext fun i => by rw [Fin.eq_zero i, p.2.1])
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [sN, Sv] <;> rw [hu]
      · rw [Finset.filter_singleton, ite_eq_left rfl, Finset.card_singleton]
      · rw [Finset.filter_singleton, ite_eq_right (fun h : (0 : Fin 4) = 1 => by cases h),
          Finset.card_empty]
      · rw [Finset.filter_singleton, ite_eq_right hne02, Finset.card_empty]
      · rw [Finset.filter_singleton, ite_eq_right (fun h : (0 : Fin 4) = 3 => by cases h),
          Finset.card_empty]
    rcases h0 with ⟨h00, h01, h02, h03⟩
    rcases hs_rec02 0 with ⟨h10, h11, h12, h13⟩
    rcases hs_rec02 1 with ⟨h20, h21, h22, h23⟩
    intro m hm; obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
    induction d with
    | zero =>
      refine ⟨fun _ => ?_, fun h => False.elim (h ⟨1, rfl⟩)⟩
      change 1 ≤ sN (1 + 1) 0 ∧ sN (1 + 1) 0 ≤ sN (1 + 1) 2 ∧
        sN (1 + 1) 1 = 0 ∧ sN (1 + 1) 3 = 0
      rw [h20, h21, h22, h23]
      change 1 ≤ sN (0 + 1) 1 ∧ sN (0 + 1) 1 ≤ sN (0 + 1) 1 + sN (0 + 1) 3 ∧
        sN (0 + 1) 0 + sN (0 + 1) 2 = 0 ∧ sN (0 + 1) 2 = 0
      rw [h10, h11, h12, h13, h00, h01, h02, h03]; omega
    | succ d ih =>
      rcases hs_rec02 (d + 2) with ⟨r0, r1, r2, r3⟩
      by_cases hd : Even (d + 2)
      · have ho : ¬Even (d + 3) := by simpa [Nat.even_add_one] using hd
        rcases (ih (by omega)).1 hd with ⟨i1, i2, i3, i4⟩
        exact ⟨fun h => False.elim (ho h), fun _ => by
          change 1 ≤ sN ((d + 2) + 1) 3 ∧ sN ((d + 2) + 1) 3 ≤ sN ((d + 2) + 1) 1 ∧
            sN ((d + 2) + 1) 0 = 0 ∧ sN ((d + 2) + 1) 2 = 0
          rw [r0, r1, r2, r3]; omega⟩
      · have he : Even (d + 3) := by simpa [Nat.even_add_one] using hd
        rcases (ih (by omega)).2 hd with ⟨i1, i2, i3, i4⟩
        exact ⟨fun _ => by
          change 1 ≤ sN ((d + 2) + 1) 0 ∧ sN ((d + 2) + 1) 0 ≤ sN ((d + 2) + 1) 2 ∧
            sN ((d + 2) + 1) 1 = 0 ∧ sN ((d + 2) + 1) 3 = 0
          rw [r0, r1, r2, r3]; omega, fun h => False.elim (h he)⟩
  have hmul : ∀ k (C : PAlg k) u, (sN k u : ℂ) * cv k C u = ∑ p ∈ Sv k u, C.1 p p := fun k C u => by
    by_cases h0 : (Sv k u).card = 0
    · rw [Finset.card_eq_zero.mp h0]; simp [sN, cv, h0]
    · dsimp only [sN, cv]; rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr h0)]
  have hcv_rec : ∀ m (B : PAlg m) w, ((sN (m + 1) w : ℂ)) * cv (m + 1) (pStep m B) w =
      ∑ v ∈ Finset.univ.filter (a4Adj · w), (sN m v : ℂ) * cv m B v := fun m B w => by
    simp_rw [hmul]
    have hdiag : ∀ p : A4Path (m + 1), (pStep m B).1 p p = B.1 (pInit p) (pInit p) :=
      fun p => ite_eq_left rfl
    simp_rw [hdiag]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.filter (a4Adj · w))
      (g := fun p => (pInit p).1 (Fin.last m))
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_of (Finset.mem_filter.mp hp).2⟩)]
    exact Finset.sum_congr rfl fun v hv => Finset.sum_bij (fun p _ => pInit p)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun p₁ hp₁ p₂ hp₂ he => Subtype.ext (funext fun i => Fin.lastCases
        ((Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.trans
         (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.symm)
        (fun j => congrArg (fun r : A4Path m => r.1 j) he) i))
      (fun q hq =>
        let hqw : a4Adj (q.1 (Fin.last m)) w :=
          (Finset.mem_filter.mp hq).2.symm ▸ (Finset.mem_filter.mp hv).2
        ⟨pSnoc q w hqw,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, pSnoc_last q w hqw⟩,
            by rw [pInit_snoc]; exact (Finset.mem_filter.mp hq).2⟩,
          pInit_snoc q w hqw⟩) (fun _ _ => rfl)
  let gap (m : ℕ) (B : PAlg m) : ℝ :=
    if Even m then ‖cv m B 0 - cv m B 2‖ else ‖cv m B 1 - cv m B 3‖
  have hgap_nn : ∀ m B, 0 ≤ gap m B := fun m B => by
    dsimp only [gap]; split_ifs <;> exact norm_nonneg _
  have hgap_step : ∀ m, 2 ≤ m → ∀ B : PAlg m,
      gap (m + 1) (pStep m B) ≤ (1 / 2 : ℝ) * gap m B := fun m hm B => by
    have hr := hs_rec02 m
    by_cases he : Even m
    · obtain ⟨a1, a2, _, _⟩ := (hs_ineq m hm).1 he
      have ho : ¬Even (m + 1) := by simpa [Nat.even_add_one] using he
      dsimp only [gap]; rw [ite_eq_left he, ite_eq_right ho]
      have r1 := hcv_rec m B 1; have r3 := hcv_rec m B 3
      rw [hf1, Finset.sum_pair hne02] at r1; rw [hf3, Finset.sum_singleton] at r3
      have hc3 : cv (m + 1) (pStep m B) 3 = cv m B 2 :=
        mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (sN m 2 : ℂ) ≠ 0)
          (by rwa [hr.2.2.2] at r3)
      rw [hc3]
      have hn := congrArg norm (show ((sN m 0 + sN m 2 : ℕ) : ℂ) *
          (cv (m + 1) (pStep m B) 1 - cv m B 2) = (sN m 0 : ℂ) * (cv m B 0 - cv m B 2) by
        rw [hr.2.1] at r1; rw [mul_sub, r1]; push_cast; ring)
      simp only [norm_mul, Complex.norm_natCast] at hn
      have hle : (sN m 0 : ℝ) ≤ (1 / 2 : ℝ) * ((sN m 0 + sN m 2 : ℕ) : ℝ) := by
        push_cast; linarith [show (sN m 0 : ℝ) ≤ sN m 2 by exact_mod_cast a2]
      nlinarith [norm_nonneg (cv m B 0 - cv m B 2),
        show (0 : ℝ) < ((sN m 0 + sN m 2 : ℕ) : ℝ) from Nat.cast_pos.mpr (by omega)]
    · obtain ⟨a1, a2, _, _⟩ := (hs_ineq m hm).2 he
      have he' : Even (m + 1) := by simpa [Nat.even_add_one] using he
      dsimp only [gap]; rw [ite_eq_right he, ite_eq_left he']
      have r0 := hcv_rec m B 0; have r2 := hcv_rec m B 2
      rw [hf0, Finset.sum_singleton] at r0; rw [hf2, Finset.sum_pair hne13] at r2
      have hc0 : cv (m + 1) (pStep m B) 0 = cv m B 1 :=
        mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (sN m 1 : ℂ) ≠ 0)
          (by rwa [hr.1] at r0)
      rw [hc0]
      have hn := congrArg norm (show ((sN m 1 + sN m 3 : ℕ) : ℂ) *
          (cv m B 1 - cv (m + 1) (pStep m B) 2) = (sN m 3 : ℂ) * (cv m B 1 - cv m B 3) by
        rw [hr.2.2.1] at r2; rw [mul_sub, r2]; push_cast; ring)
      simp only [norm_mul, Complex.norm_natCast] at hn
      have hle : (sN m 3 : ℝ) ≤ (1 / 2 : ℝ) * ((sN m 1 + sN m 3 : ℕ) : ℝ) := by
        push_cast; linarith [show (sN m 3 : ℝ) ≤ sN m 1 by exact_mod_cast a2]
      nlinarith [norm_nonneg (cv m B 1 - cv m B 3),
        show (0 : ℝ) < ((sN m 1 + sN m 3 : ℕ) : ℝ) from Nat.cast_pos.mpr (by omega)]
  have hnorm_gap : ∀ m, 2 ≤ m → ∀ B : PAlg m, pTr m B = 0 →
      (pTr m (star (∑ v : Fin 4, cv m B v • Pv m v) *
        ∑ v : Fin 4, cv m B v • Pv m v)).re ≤ gap m B ^ 2 := fun m hm B hB0 => by
    let Z := ∑ v : Fin 4, cv m B v • Pv m v
    let w (v : Fin 4) : ℝ := a4Phi⁻¹ ^ m * a4Mu v * sN m v
    have hwnn : ∀ v, 0 ≤ w v := fun v => by
      have := a4Phi_props.2.2.1; have := a4Mu_props.1 v; dsimp only [w]; positivity
    have hfib : ∀ (f : Fin 4 → ℂ) (D : PAlg m), (∀ p, D.1 p p = f (p.1 (Fin.last m))) →
        pTr m D = ∑ v : Fin 4, (w v : ℂ) * f v := fun f D hD => by
      dsimp only [pTr, w]; rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
        (g := fun p : A4Path m => p.1 (Fin.last m)) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hs : ∑ p ∈ Finset.univ.filter (fun p : A4Path m => p.1 (Fin.last m) = v),
          (a4Mu (p.1 (Fin.last m)) : ℂ) * D.1 p p = (sN m v : ℂ) * ((a4Mu v : ℂ) * f v) := by
        trans ∑ _p ∈ Sv m v, (a4Mu v : ℂ) * f v
        · exact Finset.sum_congr rfl fun p hp => by rw [hD p, (Finset.mem_filter.mp hp).2]
        · simp [sN]
      rw [hs]; push_cast; ring
    have hw1 : ∑ v : Fin 4, w v = 1 := by
      have := congrArg Complex.re ((pTr_props.2.1 m).symm.trans
        (hfib (fun _ => 1) 1 fun p => Matrix.one_apply_eq p))
      simpa using this.symm
    have hw0 : ∑ v : Fin 4, (w v : ℂ) * cv m B v = 0 := by
      rw [← hB0]; dsimp only [pTr, w]
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
        (g := fun p : A4Path m => p.1 (Fin.last m)) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hs : ∑ p ∈ Finset.univ.filter (fun p : A4Path m => p.1 (Fin.last m) = v),
          (a4Mu (p.1 (Fin.last m)) : ℂ) * B.1 p p =
          (a4Mu v : ℂ) * ((sN m v : ℂ) * cv m B v) := by
        rw [hmul, Finset.mul_sum]; exact Finset.sum_congr rfl fun p hp => by
          rw [(Finset.mem_filter.mp hp).2]
      rw [hs]; push_cast; ring
    have hbd2 : ∀ (a b : Fin 4), a ≠ b → (∀ u, u ≠ a → u ≠ b → sN m u = 0) →
        ∀ v, sN m v ≠ 0 → ‖cv m B v‖ ≤ ‖cv m B a - cv m B b‖ := fun a b hab h0 v hv => by
      have h4 : ∀ f : Fin 4 → ℂ, (∀ u, u ≠ a → u ≠ b → f u = 0) → ∑ u, f u = f a + f b :=
        fun f hf => by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Finset.sum_eq_single b]
          · intro u hu hub; exact hf u (Finset.ne_of_mem_erase hu) hub
          · intro hb; exact absurd (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩) hb
      have s1 : (w a : ℂ) + w b = 1 := by
        rw [← h4 (fun u => (w u : ℂ)) fun u x y => by simp [w, h0 u x y]]
        exact_mod_cast hw1
      have s1r : w a + w b = 1 := by exact_mod_cast s1
      have s0 : (w a : ℂ) * cv m B a + (w b : ℂ) * cv m B b = 0 := by
        rw [← h4 (fun u => (w u : ℂ) * cv m B u) fun u x y => by simp [w, h0 u x y]]; exact hw0
      have hwa : 0 ≤ w a := hwnn a
      have hwb : 0 ≤ w b := hwnn b
      have hwa1 : w a ≤ 1 := by linarith
      have hwb1 : w b ≤ 1 := by linarith
      by_cases hva : v = a
      · have he : cv m B a = (w b : ℂ) * (cv m B a - cv m B b) := by
          linear_combination s0 - cv m B a * s1
        rw [hva]; conv_lhs => rw [he]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwb]
        exact mul_le_of_le_one_left (norm_nonneg _) hwb1
      · have hvb : v = b := by by_contra hvb; exact hv (h0 v hva hvb)
        have he : cv m B b = -(w a : ℂ) * (cv m B a - cv m B b) := by
          linear_combination s0 - cv m B b * s1
        rw [hvb]; conv_lhs => rw [he]
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hwa]
        exact mul_le_of_le_one_left (norm_nonneg _) hwa1
    have hZ2 := congrArg Complex.re (hfib (fun v => ((‖cv m B v‖ ^ 2 : ℝ) : ℂ)) (star Z * Z)
      fun p => by
        change ∑ q, star (Z.1 q p) * Z.1 q p = _; rw [Finset.sum_eq_single p]
        · have hZp : Z.1 p p = cv m B (p.1 (Fin.last m)) := by
            simp only [Z, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
              Matrix.smul_apply, Pv, Matrix.diagonal_apply_eq, smul_eq_mul]
            rw [Finset.sum_eq_single (p.1 (Fin.last m))]; · simp
            · intro u _ hu; simp [hu.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hZp, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro q _ hq
          have hZq : Z.1 q p = 0 := by
            simp only [Z, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
              Matrix.smul_apply, Pv, Matrix.diagonal_apply_ne _ hq, smul_zero,
              Finset.sum_const_zero]
          rw [hZq, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h)
    simp only [Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re] at hZ2
    rw [hZ2]; refine (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => ?_).trans_eq
      (by rw [← Finset.sum_mul, hw1, one_mul])
    by_cases hv : sN m v = 0
    · simp [w, hv]
    · refine mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (hgap_nn m B)).mpr ?_) (hwnn v)
      by_cases he : Even m
      · obtain ⟨_, _, h1, h3⟩ := (hs_ineq m hm).1 he; dsimp only [gap]; rw [ite_eq_left he]
        exact hbd2 0 2 hne02 (fun u a b => by
          fin_cases u; exacts [absurd rfl a, h1, absurd rfl b, h3]) v hv
      · obtain ⟨_, _, h0, h2⟩ := (hs_ineq m hm).2 he; dsimp only [gap]; rw [ite_eq_right he]
        exact hbd2 1 3 hne13 (fun u a b => by
          fin_cases u; exacts [h0, absurd rfl a, h2, absurd rfl b]) v hv
  let m₁ := max m₀ 2
  have hpow : ∀ k, gap (m₁ + k) (pStepTo (show m₀ ≤ m₁ + k by omega) A₁) ≤
      (1 / 2 : ℝ) ^ k * gap m₁ (pStepTo (Nat.le_max_left m₀ 2) A₁) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pStepTo_props.2.1 (show m₀ ≤ m₁ + k by omega), StarAlgHom.comp_apply]
      exact (hgap_step (m₁ + k) (by dsimp only [m₁]; omega) _).trans
        (by rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left ih (by norm_num))
  have ht0 : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k *
      gap m₁ (pStepTo (Nat.le_max_left m₀ 2) A₁)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const _
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp ht0 δ hδ
  have hgk : gap (m₁ + k) (pStepTo (show m₀ ≤ m₁ + k by omega) A₁) ≤ δ := (hpow k).trans (by
    have := hk k le_rfl
    rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (by positivity) (hgap_nn _ _))] at this
    exact this.le)
  exact ⟨m₁ + k, by omega, (hnorm_gap (m₁ + k) (by omega) _
    (by rw [pStepTo_props.2.2.2.1, hA₁])).trans ((sq_le_sq₀ (hgap_nn _ _) hδ.le).mpr hgk)⟩

private theorem pStepTo_inj {m n : ℕ} (h : m ≤ n) : Function.Injective (pStepTo h) := fun a b he =>
  sub_eq_zero.mp (pTr_props.2.2.2.2.1 _ _ (by
    rw [← pStepTo_props.2.2.2.1 h, map_mul, map_star, map_sub, he, sub_self, mul_zero,
      pTr_lin.2.2.1]))

private def a4Setoid : Setoid (Σ m : ℕ, PAlg m) where
  r x y := pStepTo (Nat.le_max_left x.1 y.1) x.2 = pStepTo (Nat.le_max_right x.1 y.1) y.2
  iseqv := ⟨fun _ => rfl,
    fun {x y} h => pStepTo_inj (le_of_eq (Nat.max_comm y.1 x.1))
      (by simp only [pStepTo_props.2.2.1]; exact h.symm),
    fun {x y z} h1 h2 => by
      let M := max (max x.1 y.1) z.1
      apply pStepTo_inj (show max x.1 z.1 ≤ M by omega)
      have e1 := congrArg (pStepTo (show max x.1 y.1 ≤ M by omega)) h1
      have e2 := congrArg (pStepTo (show max y.1 z.1 ≤ M by omega)) h2
      simp only [pStepTo_props.2.2.1] at e1 e2 ⊢; exact e1.trans e2⟩

private theorem a4Rel {x y : Σ m : ℕ, PAlg m} (M : ℕ) (hx : x.1 ≤ M) (hy : y.1 ≤ M)
    (he : pStepTo hx x.2 = pStepTo hy y.2) :
    Quotient.mk a4Setoid x = Quotient.mk a4Setoid y :=
  Quotient.sound (pStepTo_inj (max_le hx hy) (by
    change pStepTo _ (pStepTo _ x.2) = pStepTo _ (pStepTo _ y.2)
    rw [pStepTo_props.2.2.1, pStepTo_props.2.2.1]; exact he))

private theorem pStepTo_self {m : ℕ} (h : m ≤ m) (X : PAlg m) : pStepTo h X = X :=
  congrArg (fun f : PAlg m →⋆ₐ[ℂ] PAlg m => f X) (pStepTo_props.1 m h)

private theorem a4Rel' {m n : ℕ} {A : PAlg m} {B : PAlg n} (M : ℕ) (hx : m ≤ M) (hy : n ≤ M)
    (he : pStepTo hx A = pStepTo hy B) :
    Quotient.mk a4Setoid ⟨m, A⟩ = Quotient.mk a4Setoid ⟨n, B⟩ := a4Rel M hx hy he

private noncomputable def a4AddR (x y : Σ m : ℕ, PAlg m) : Σ m : ℕ, PAlg m :=
  ⟨max x.1 y.1, pStepTo (Nat.le_max_left _ _) x.2 + pStepTo (Nat.le_max_right _ _) y.2⟩

private noncomputable def a4AddL : Quotient a4Setoid → Quotient a4Setoid → Quotient a4Setoid :=
  Quotient.lift₂ (fun x y => Quotient.mk a4Setoid (a4AddR x y)) fun a₁ a₂ b₁ b₂ h1 h2 => by
    let M := max (max a₁.1 b₁.1) (max a₂.1 b₂.1)
    have e1 : pStepTo (show a₁.1 ≤ M by omega) a₁.2 = pStepTo (show b₁.1 ≤ M by omega) b₁.2 := by
      have := congrArg (pStepTo (show max a₁.1 b₁.1 ≤ M by omega)) h1
      simpa only [pStepTo_props.2.2.1] using this
    have e2 : pStepTo (show a₂.1 ≤ M by omega) a₂.2 = pStepTo (show b₂.1 ≤ M by omega) b₂.2 := by
      have := congrArg (pStepTo (show max a₂.1 b₂.1 ≤ M by omega)) h2
      simpa only [pStepTo_props.2.2.1] using this
    exact a4Rel' M (by omega) (by omega) (by simp only [map_add, pStepTo_props.2.2.1, e1, e2])

private noncomputable def a4NegL : Quotient a4Setoid → Quotient a4Setoid :=
  Quotient.lift (fun x => Quotient.mk a4Setoid ⟨x.1, -x.2⟩) fun a b h => Quotient.sound (by
    have h' : pStepTo (Nat.le_max_left a.1 b.1) a.2 = pStepTo (Nat.le_max_right a.1 b.1) b.2 := h
    change pStepTo (Nat.le_max_left a.1 b.1) (-a.2) = pStepTo (Nat.le_max_right a.1 b.1) (-b.2)
    rw [map_neg, map_neg, h'])

private noncomputable def a4SmulL (z : ℂ) : Quotient a4Setoid → Quotient a4Setoid :=
  Quotient.lift (fun x => Quotient.mk a4Setoid ⟨x.1, z • x.2⟩) fun a b h => Quotient.sound (by
    have h' : pStepTo (Nat.le_max_left a.1 b.1) a.2 = pStepTo (Nat.le_max_right a.1 b.1) b.2 := h
    change pStepTo (Nat.le_max_left a.1 b.1) (z • a.2) =
      pStepTo (Nat.le_max_right a.1 b.1) (z • b.2)
    rw [map_smul, map_smul, h'])

private theorem a4Smul_add (z w : ℂ) {m : ℕ} (X : PAlg m) :
    Quotient.mk a4Setoid ⟨m, (z + w) • X⟩ =
      a4AddL (Quotient.mk a4Setoid ⟨m, z • X⟩) (Quotient.mk a4Setoid ⟨m, w • X⟩) :=
  a4Rel' m le_rfl (max_le le_rfl le_rfl)
    (by simp only [map_add, pStepTo_props.2.2.1, pStepTo_props.1, add_smul])

private theorem a4Smul_zero {m : ℕ} (X : PAlg m) :
    Quotient.mk a4Setoid ⟨m, (0 : ℂ) • X⟩ = Quotient.mk a4Setoid ⟨0, 0⟩ :=
  a4Rel' m le_rfl (Nat.zero_le m) (by rw [zero_smul, map_zero, map_zero])

private theorem a4Smul_one {m : ℕ} (X : PAlg m) :
    Quotient.mk a4Setoid ⟨m, (1 : ℂ) • X⟩ = Quotient.mk a4Setoid ⟨m, X⟩ :=
  congrArg (fun Y => Quotient.mk a4Setoid ⟨m, Y⟩) (one_smul ℂ X)

private theorem pStepTo_addR (x y : Σ m : ℕ, PAlg m) {M : ℕ} (h : (a4AddR x y).1 ≤ M) :
    pStepTo h (a4AddR x y).2 =
      pStepTo (le_trans (Nat.le_max_left x.1 y.1) h) x.2 +
      pStepTo (le_trans (Nat.le_max_right x.1 y.1) h) y.2 := by
  rcases x with ⟨mx, X⟩; rcases y with ⟨my, Y⟩
  exact ((pStepTo h).map_add _ _).trans
    (congrArg₂ (· + ·) (pStepTo_props.2.2.1 _ _ _) (pStepTo_props.2.2.1 _ _ _))

private theorem a4Add_assoc (x y z : Σ m : ℕ, PAlg m) :
    a4AddL (a4AddL (Quotient.mk a4Setoid x) (Quotient.mk a4Setoid y)) (Quotient.mk a4Setoid z) =
      a4AddL (Quotient.mk a4Setoid x) (a4AddL (Quotient.mk a4Setoid y) (Quotient.mk a4Setoid z)) :=
        by
  let M := max (max x.1 y.1) z.1
  refine a4Rel M (show (a4AddR (a4AddR x y) z).1 ≤ M by dsimp only [a4AddR]; omega)
    (show (a4AddR x (a4AddR y z)).1 ≤ M by dsimp only [a4AddR]; omega) ?_
  rw [pStepTo_addR, pStepTo_addR, pStepTo_addR, pStepTo_addR, add_assoc]

private theorem a4Add_comm (x y : Σ m : ℕ, PAlg m) :
    a4AddL (Quotient.mk a4Setoid x) (Quotient.mk a4Setoid y) =
      a4AddL (Quotient.mk a4Setoid y) (Quotient.mk a4Setoid x) :=
  a4Rel' (m := max x.1 y.1) (n := max y.1 x.1) (max x.1 y.1) (by omega) (by omega)
    (by simp only [map_add, pStepTo_props.2.2.1]; exact add_comm _ _)

private noncomputable instance a4AddCommGroup : AddCommGroup (Quotient a4Setoid) where
  add := a4AddL
  zero := Quotient.mk a4Setoid ⟨0, 0⟩
  neg := a4NegL
  nsmul n := a4SmulL (n : ℂ)
  nsmul_zero a := Quotient.inductionOn a fun x =>
    (congrArg (fun z => a4SmulL z (Quotient.mk a4Setoid x)) Nat.cast_zero).trans (a4Smul_zero x.2)
  nsmul_succ n a := Quotient.inductionOn a fun x =>
    (congrArg (fun z => a4SmulL z (Quotient.mk a4Setoid x)) (Nat.cast_succ n)).trans
      ((a4Smul_add (n : ℂ) 1 x.2).trans (congrArg (a4AddL _) (a4Smul_one x.2)))
  zsmul n := a4SmulL (n : ℂ)
  zsmul_zero' a := Quotient.inductionOn a fun x =>
    (congrArg (fun z => a4SmulL z (Quotient.mk a4Setoid x)) Int.cast_zero).trans (a4Smul_zero x.2)
  zsmul_succ' n a := Quotient.inductionOn a fun x =>
    (congrArg (fun z => a4SmulL z (Quotient.mk a4Setoid x))
      (by simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, Int.cast_add,
            Int.cast_one])).trans
      ((a4Smul_add ((n : ℤ) : ℂ) 1 x.2).trans (congrArg (a4AddL _) (a4Smul_one x.2)))
  zsmul_neg' n a := Quotient.inductionOn a fun x =>
    congrArg (fun Y => Quotient.mk a4Setoid ⟨x.1, Y⟩)
      (by rw [Int.cast_negSucc, neg_smul, Int.cast_natCast])
  add_assoc a b c := Quotient.inductionOn₃ a b c a4Add_assoc
  zero_add a := Quotient.inductionOn a fun x =>
    a4Rel' x.1 (Nat.max_le.mpr ⟨Nat.zero_le _, le_rfl⟩) le_rfl
      (by rw [map_add, pStepTo_props.2.2.1, pStepTo_props.2.2.1, map_zero, zero_add])
  add_zero a := Quotient.inductionOn a fun x =>
    a4Rel' x.1 (Nat.max_le.mpr ⟨le_rfl, Nat.zero_le _⟩) le_rfl
      (by rw [map_add, pStepTo_props.2.2.1, pStepTo_props.2.2.1, map_zero, add_zero])
  add_comm a b := Quotient.inductionOn₂ a b a4Add_comm
  neg_add_cancel a := Quotient.inductionOn a fun x =>
    a4Rel' x.1 (Nat.max_le.mpr ⟨Nat.le_refl _, Nat.le_refl _⟩) (Nat.zero_le _)
      (by rw [map_add, pStepTo_props.2.2.1, pStepTo_props.2.2.1, pStepTo_self, pStepTo_self,
        neg_add_cancel, map_zero])

private noncomputable instance a4Module : Module ℂ (Quotient a4Setoid) where
  smul := a4SmulL
  one_smul a := Quotient.inductionOn a fun x => a4Smul_one x.2
  mul_smul z w a := Quotient.inductionOn a fun x =>
    congrArg (fun Y => Quotient.mk a4Setoid ⟨x.1, Y⟩) (mul_smul z w x.2)
  smul_zero _ := congrArg (fun Y => Quotient.mk a4Setoid ⟨0, Y⟩) (smul_zero _)
  smul_add z a b := Quotient.inductionOn₂ a b fun x y =>
    a4Rel' (m := max x.1 y.1) (n := max x.1 y.1) (max x.1 y.1) (by omega) (by omega) (by
      change pStepTo _ (z • (_ + _)) = pStepTo _ (_ + _)
      simp only [smul_add, map_add, map_smul, pStepTo_props.2.2.1])
  add_smul z w a := Quotient.inductionOn a fun x => a4Smul_add z w x.2
  zero_smul a := Quotient.inductionOn a fun x => a4Smul_zero x.2

private noncomputable def a4InnR (x y : Σ m : ℕ, PAlg m) : ℂ :=
  pTr (max x.1 y.1) (star (pStepTo (Nat.le_max_left _ _) x.2) * pStepTo (Nat.le_max_right _ _) y.2)

private theorem a4InnR_eq (x y : Σ m : ℕ, PAlg m) (M : ℕ) (hx : x.1 ≤ M) (hy : y.1 ≤ M) :
    a4InnR x y = pTr M (star (pStepTo hx x.2) * pStepTo hy y.2) := by
  dsimp only [a4InnR]; rw [← pStepTo_props.2.2.2.1 (max_le hx hy), map_mul, map_star,
    pStepTo_props.2.2.1, pStepTo_props.2.2.1]

private theorem a4InnR_smul (z : ℂ) (x y : Σ m : ℕ, PAlg m) :
    a4InnR ⟨x.1, z • x.2⟩ y = starRingEnd ℂ z * a4InnR x y := by
  have h1 : ∀ {n} (A B : PAlg n), pTr n (star (z • A) * B) = starRingEnd ℂ z * pTr n (star A * B) :=
    fun A B => by rw [star_smul, smul_mul_assoc, pTr_lin.2.1, Complex.star_def]
  exact (congrArg (fun U => pTr _ (star U * pStepTo (Nat.le_max_right x.1 y.1) y.2))
    (map_smul (pStepTo (Nat.le_max_left x.1 y.1)) z x.2)).trans (h1 _ _)

private noncomputable abbrev a4Core : InnerProductSpace.Core ℂ (Quotient a4Setoid) where
  inner := Quotient.lift₂ a4InnR fun a₁ a₂ b₁ b₂ h1 h2 => by
    let M := max (max a₁.1 b₁.1) (max a₂.1 b₂.1)
    have e1 := congrArg (pStepTo (show max a₁.1 b₁.1 ≤ M by omega)) h1
    have e2 := congrArg (pStepTo (show max a₂.1 b₂.1 ≤ M by omega)) h2
    simp only [pStepTo_props.2.2.1] at e1 e2
    rw [a4InnR_eq a₁ a₂ M (by omega) (by omega), a4InnR_eq b₁ b₂ M (by omega) (by omega), e1, e2]
  conj_inner_symm a b := Quotient.inductionOn₂ a b fun x y => by
    change star (a4InnR y x) = a4InnR x y
    rw [a4InnR_eq y x (max x.1 y.1) (Nat.le_max_right _ _) (Nat.le_max_left _ _),
      a4InnR_eq x y (max x.1 y.1) (Nat.le_max_left _ _) (Nat.le_max_right _ _),
      ← pTr_lin.2.2.2, star_mul, star_star]
  re_inner_nonneg a := Quotient.inductionOn a fun x => by
    change 0 ≤ (a4InnR x x).re; rw [a4InnR_eq x x x.1 le_rfl le_rfl]
    exact (pTr_props.2.2.2.1 _ _).1
  definite a := Quotient.inductionOn a fun x h0 => by
    change a4InnR x x = 0 at h0; rw [a4InnR_eq x x x.1 le_rfl le_rfl, pStepTo_self] at h0
    exact a4Rel x.1 le_rfl (Nat.zero_le _)
      (by rw [pTr_props.2.2.2.2.1 x.1 x.2 h0, map_zero, map_zero])
  add_left a b c := Quotient.inductionOn₃ a b c fun x y z => by
    let M := max (max x.1 y.1) z.1
    change a4InnR (a4AddR x y) z = a4InnR x z + a4InnR y z
    rw [a4InnR_eq (a4AddR x y) z M (show (a4AddR x y).1 ≤ M by dsimp only [a4AddR]; omega)
        (by omega), pStepTo_addR,
      a4InnR_eq x z M (by omega) (by omega), a4InnR_eq y z M (by omega) (by omega),
      star_add, add_mul, pTr_lin.1]
  smul_left a b z := Quotient.inductionOn₂ a b fun x y => a4InnR_smul z x y

private theorem exists_a4_pre :
    ∃ (L : Type) (iN : NormedAddCommGroup L) (iI : letI := iN; InnerProductSpace ℂ L),
      letI := iN; letI := iI
      ∃ (qL : ∀ m, PAlg m → L),
        (∀ {m n} (h : m ≤ n) A, qL n (pStepTo h A) = qL m A) ∧
        (∀ a : L, ∃ m A, a = qL m A) ∧
        (∀ m (z : ℂ) A, z • qL m A = qL m (z • A)) ∧
        (∀ m A n B, qL m A + qL n B = qL (max m n)
          (pStepTo (Nat.le_max_left m n) A + pStepTo (Nat.le_max_right m n) B)) ∧
        (∀ m A n B, inner ℂ (qL m A) (qL n B) =
          pTr (max m n) (star (pStepTo (Nat.le_max_left m n) A) *
            pStepTo (Nat.le_max_right m n) B)) ∧
        (∀ m (A : PAlg m) (rt : Bool), ∃ g : L →L[ℂ] L, ∀ n (B : PAlg n),
          g (qL n B) = qL (max m n)
            (if rt then pStepTo (Nat.le_max_right m n) B * pStepTo (Nat.le_max_left m n) A
             else pStepTo (Nat.le_max_left m n) A * pStepTo (Nat.le_max_right m n) B)) ∧
        (∃ jL : L → L, Isometry jL ∧ ∀ m A, jL (qL m A) = qL m (star A)) := by
  let Raw := Σ m : ℕ, PAlg m
  let iNL : NormedAddCommGroup (Quotient a4Setoid) := a4Core.toNormedAddCommGroup
  let iIL : InnerProductSpace ℂ (Quotient a4Setoid) := InnerProductSpace.ofCore a4Core.toCore
  have hnsq : ∀ y : Raw, @Norm.norm (Quotient a4Setoid) iNL.toNorm (Quotient.mk a4Setoid y) ^ 2 =
      (pTr y.1 (star y.2 * y.2)).re := fun y => by
    change Real.sqrt (a4InnR y y).re ^ 2 = _
    have h1 : a4InnR y y = pTr y.1 (star y.2 * y.2) := by
      rw [a4InnR_eq y y y.1 le_rfl le_rfl, pStepTo_self]
    rw [h1, Real.sq_sqrt (pTr_props.2.2.2.1 y.1 y.2).1]
  exact ⟨Quotient a4Setoid, iNL, iIL,
    fun m A => Quotient.mk a4Setoid ⟨m, A⟩,
    fun h A => a4Rel' _ le_rfl h (pStepTo_self le_rfl _),
    fun a => Quotient.inductionOn a fun x => ⟨x.1, x.2, rfl⟩,
    fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun m A rt => by
      let fR (x : Raw) : Raw := ⟨max m x.1,
        if rt then pStepTo (Nat.le_max_right m x.1) x.2 * pStepTo (Nat.le_max_left m x.1) A
        else pStepTo (Nat.le_max_left m x.1) A * pStepTo (Nat.le_max_right m x.1) x.2⟩
      let f : Quotient a4Setoid →ₗ[ℂ] Quotient a4Setoid :=
        { toFun := Quotient.lift (fun x => Quotient.mk a4Setoid (fR x)) fun x y h => by
            let M := max m (max x.1 y.1)
            have e := congrArg (pStepTo (show max x.1 y.1 ≤ M by omega)) h
            refine a4Rel M (by dsimp only [fR]; omega) (by dsimp only [fR]; omega) ?_
            dsimp only [fR]; split_ifs <;>
              (simp only [pStepTo_props.2.2.1] at e; simp only [map_mul, pStepTo_props.2.2.1, e])
          map_add' := fun a b => Quotient.inductionOn₂ a b fun x y => by
            let M := max m (max x.1 y.1)
            refine a4Rel M (show (fR (a4AddR x y)).1 ≤ M by dsimp only [fR, a4AddR]; omega)
              (show (a4AddR (fR x) (fR y)).1 ≤ M by dsimp only [fR, a4AddR]; omega) ?_
            rw [pStepTo_addR]; dsimp only [fR]
            cases rt <;> simp only [Bool.false_eq_true, ite_false, ite_true, map_mul, pStepTo_addR,
              pStepTo_props.2.2.1, map_add, mul_add, add_mul]
          map_smul' := fun z a => Quotient.inductionOn a fun x =>
            congrArg (fun Y => Quotient.mk a4Setoid ⟨max m x.1, Y⟩) (by
              change (fR ⟨x.1, z • x.2⟩).2 = z • (fR x).2; dsimp only [fR]
              cases rt <;> simp only [Bool.false_eq_true, ite_false, ite_true, map_smul,
                smul_mul_assoc, mul_smul_comm]) }
      let K : ℝ := ∑ p : A4Path m, ∑ q : A4Path m, ‖A.1 p q‖
      have hbd : ∀ u, ‖f u‖ ≤ K * ‖u‖ := fun u => Quotient.inductionOn u fun x =>
        le_of_sq_le_sq (by
          change @Norm.norm _ iNL.toNorm (Quotient.mk a4Setoid (fR x)) ^ 2 ≤ _
          rw [mul_pow, hnsq (fR x), hnsq x,
            ← pStepTo_props.2.2.2.1 (Nat.le_max_right m x.1) (star x.2 * x.2), map_mul, map_star]
          have hb := pAlg_l2_bound (Nat.le_max_left m x.1) A (pStepTo (Nat.le_max_right m x.1) x.2)
          cases rt; exacts [hb.1, hb.2]) (by dsimp only [K]; positivity)
      exact ⟨LinearMap.mkContinuous f K hbd, fun _ _ => rfl⟩,
    by
      let jL : Quotient a4Setoid → Quotient a4Setoid :=
        Quotient.lift (fun x => Quotient.mk a4Setoid ⟨x.1, star x.2⟩) fun a b h =>
          Quotient.sound (by
            have h' : pStepTo (Nat.le_max_left a.1 b.1) a.2 =
              pStepTo (Nat.le_max_right a.1 b.1) b.2 := h
            change pStepTo (Nat.le_max_left a.1 b.1) (star a.2) =
              pStepTo (Nat.le_max_right a.1 b.1) (star b.2)
            rw [map_star, map_star, h'])
      have hjL_add : ∀ a b, jL (a + b) = jL a + jL b := fun a b => Quotient.inductionOn₂ a b
        fun x y => a4Rel' (m := max x.1 y.1) (n := max x.1 y.1) (max x.1 y.1) (by omega)
          (by omega) (by
            change pStepTo _ (star (_ + _)) = pStepTo _ (_ + _)
            simp only [star_add, map_add, map_star, pStepTo_props.2.2.1])
      exact ⟨jL, AddMonoidHomClass.isometry_of_norm (AddMonoidHom.mk' jL hjL_add) fun a =>
        Quotient.inductionOn a fun x => by
          have he : @Norm.norm _ iNL.toNorm (Quotient.mk a4Setoid ⟨x.1, star x.2⟩) ^ 2 =
              @Norm.norm _ iNL.toNorm (Quotient.mk a4Setoid x) ^ 2 := by
            rw [hnsq ⟨x.1, star x.2⟩, hnsq x, star_star, pTr_props.2.2.1]
          exact le_antisymm (le_of_sq_le_sq he.le (norm_nonneg _))
            (le_of_sq_le_sq he.ge (norm_nonneg _)),
        fun _ _ => rfl⟩⟩

private theorem exists_a4_gns :
    ∃ (H : Type) (iN : NormedAddCommGroup H) (iI : letI := iN; InnerProductSpace ℂ H)
      (iC : letI := iN; CompleteSpace H),
      letI := iN; letI := iI; letI := iC
      ∃ (act : ∀ m, PAlg m →⋆ₐ[ℂ] (H →L[ℂ] H)) (rop : ∀ m, PAlg m → (H →L[ℂ] H)) (Ω : H),
        (∀ {m n} (h : m ≤ n) A, act n (pStepTo h A) = act m A) ∧
        (∀ m A, inner ℂ Ω (act m A Ω) = pTr m A) ∧
        Dense {u : H | ∃ m A, u = act m A Ω} ∧
        (∀ m A, rop m A Ω = act m A Ω) ∧
        (∀ m A, star (rop m A) = rop m (star A)) ∧
        (∀ m A n B, rop m A * act n B = act n B * rop m A) ∧
        (∃ J : H → H, (∀ u v, inner ℂ (J u) (J v) = inner ℂ v u) ∧ (∀ u, J (J u) = u) ∧
          (∀ m A, J (act m A Ω) = act m (star A) Ω)) := by
  obtain ⟨L, iNL, iIL, qL, hq_eq, hq_surj, hq_smul, hq_add, hq_inn, mkOpL,
    jL, hjL_iso, hjL_mk⟩ := exists_a4_pre
  have hq0 : ∀ m, qL m 0 = 0 := fun m => by
    have h := hq_eq (Nat.zero_le m) 0; rw [map_zero] at h
    have h0 : (0 : L) = qL 0 0 := by
      have := hq_smul 0 (0 : ℂ) 0; rwa [zero_smul, zero_smul] at this
    exact h.trans h0.symm
  let H := UniformSpace.Completion L
  let coeL : L → H := UniformSpace.Completion.coe'
  let mkH (m : ℕ) (A : PAlg m) : H := coeL (qL m A)
  have hmk_eq : ∀ {m n} (h : m ≤ n) (A : PAlg m), mkH n (pStepTo h A) = mkH m A :=
    fun h A => congrArg coeL (hq_eq h A)
  have mkOp : ∀ (m : ℕ) (A : PAlg m) (rt : Bool), ∃ T : H →L[ℂ] H,
      ∀ n (B : PAlg n), T (mkH n B) = mkH (max m n)
        (if rt then pStepTo (Nat.le_max_right m n) B * pStepTo (Nat.le_max_left m n) A
         else pStepTo (Nat.le_max_left m n) A * pStepTo (Nat.le_max_right m n) B) :=
    fun m A rt => by
      obtain ⟨g, hg⟩ := mkOpL m A rt
      let fC : L →L[ℂ] H := UniformSpace.Completion.toComplL.comp g
      have hu : UniformContinuous fC := fC.uniformContinuous
      exact ⟨{ toFun := UniformSpace.Completion.extension fC
               map_add' := fun u v => UniformSpace.Completion.induction_on₂ u v
                 (isClosed_eq (UniformSpace.Completion.continuous_extension.comp continuous_add)
                   ((UniformSpace.Completion.continuous_extension.comp continuous_fst).add
                    (UniformSpace.Completion.continuous_extension.comp continuous_snd)))
                 fun a b => by
                   rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.extension_coe hu,
                     UniformSpace.Completion.extension_coe hu,
                     UniformSpace.Completion.extension_coe hu, map_add]
               map_smul' := fun z u => UniformSpace.Completion.induction_on u
                 (isClosed_eq (UniformSpace.Completion.continuous_extension.comp
                     (continuous_const_smul z))
                   ((continuous_const_smul z).comp UniformSpace.Completion.continuous_extension))
                 fun a => by
                   have hcs : z • (UniformSpace.Completion.coe' a : H) =
                       UniformSpace.Completion.coe' (z • a) :=
                     (UniformSpace.Completion.toComplL (S := ℂ) (α := L)).map_smul z a |>.symm
                   change UniformSpace.Completion.extension fC (z • _) = z • _
                   rw [hcs, UniformSpace.Completion.extension_coe hu,
                     UniformSpace.Completion.extension_coe hu, map_smul]
               cont := UniformSpace.Completion.continuous_extension },
             fun n B => (UniformSpace.Completion.extension_coe hu (qL n B)).trans
               (congrArg coeL (hg n B))⟩
  choose op hop using mkOp
  have hd : Dense {u : H | ∃ m A, u = mkH m A} :=
    UniformSpace.Completion.denseRange_coe.mono fun _ h => by
      rcases h with ⟨a, rfl⟩; obtain ⟨m, A, rfl⟩ := hq_surj a; exact ⟨m, A, rfl⟩
  let Ω : H := mkH 0 1
  have hmk_inn : ∀ m A n B, inner ℂ (mkH m A) (mkH n B) =
      pTr (max m n) (star (pStepTo (Nat.le_max_left m n) A) * pStepTo (Nat.le_max_right m n) B) :=
    fun m A n B => (UniformSpace.Completion.inner_coe _ _).trans (hq_inn m A n B)
  have hop_st : ∀ m A rt, star (op m A rt) = op m (star A) rt := fun m A rt =>
    ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u =>
      closure_minimal (by
        rintro _ ⟨n₁, B₁, rfl⟩
        exact closure_minimal (by
          rintro _ ⟨n₂, B₂, rfl⟩
          change inner ℂ (mkH n₁ B₁) ((star (op m A rt)) (mkH n₂ B₂)) =
            inner ℂ (mkH n₁ B₁) (op m (star A) rt (mkH n₂ B₂))
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
            hop, hop, hmk_inn, hmk_inn]
          let M := max m (max n₁ n₂)
          rw [← pStepTo_props.2.2.2.1 (show max n₁ (max m n₂) ≤ M by omega),
            ← pStepTo_props.2.2.2.1 (show max (max m n₁) n₂ ≤ M by omega)]
          cases rt
          · simp only [Bool.false_eq_true, ite_false, map_mul, map_star, star_mul,
              pStepTo_props.2.2.1, mul_assoc]
          · simp only [ite_true, map_mul, map_star, star_mul, pStepTo_props.2.2.1]
            rw [← mul_assoc, pTr_props.2.2.1 M _ (star (pStepTo (show m ≤ M by omega) A)),
              mul_assoc])
          (isClosed_eq (continuous_const.inner (star (op m A rt)).continuous)
            (continuous_const.inner (op m (star A) rt).continuous)) (hd v))
        (isClosed_eq (continuous_id.inner continuous_const)
          (continuous_id.inner continuous_const)) (hd u)
  have hmk_eq2 : ∀ {m₁ m₂} (M : ℕ) (h1 : m₁ ≤ M) (h2 : m₂ ≤ M) (A₁ : PAlg m₁) (A₂ : PAlg m₂),
      pStepTo h1 A₁ = pStepTo h2 A₂ → mkH m₁ A₁ = mkH m₂ A₂ := fun _ h1 h2 A₁ A₂ he =>
    (hmk_eq h1 A₁).symm.trans ((congrArg (mkH _) he).trans (hmk_eq h2 A₂))
  have hopF : ∀ m A n B, op m A false (mkH n B) =
      mkH (max m n) (pStepTo (Nat.le_max_left m n) A * pStepTo (Nat.le_max_right m n) B) :=
    fun m A n B => (hop m A false n B).trans (by simp)
  have hopT : ∀ m A n B, op m A true (mkH n B) =
      mkH (max m n) (pStepTo (Nat.le_max_right m n) B * pStepTo (Nat.le_max_left m n) A) :=
    fun m A n B => (hop m A true n B).trans (by simp)
  let act (m : ℕ) : PAlg m →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun A => op m A false
      map_one' := eq_of_eq_on_dense hd (by
        rintro _ ⟨n, B, rfl⟩; rw [hopF, map_one, one_mul, one_apply_eq_self]; exact hmk_eq _ B)
      map_zero' := eq_of_eq_on_dense hd (by
        rintro _ ⟨n, B, rfl⟩; rw [hopF, map_zero, zero_mul, zero_apply]
        exact (congrArg coeL (hq0 _)).trans (UniformSpace.Completion.coe_zero (α := L)))
      map_add' := fun A₁ A₂ => eq_of_eq_on_dense hd (by
        rintro _ ⟨n, B, rfl⟩; simp only [add_apply, hopF, map_add, add_mul]
        dsimp only [mkH, coeL]; rw [← UniformSpace.Completion.coe_add, hq_add]
        exact hmk_eq2 (max m n) le_rfl (by omega) _ _
          (by simp only [map_add, pStepTo_props.2.2.1]))
      map_mul' := fun A₁ A₂ => eq_of_eq_on_dense hd (by
        rintro _ ⟨n, B, rfl⟩; simp only [clm_mul_apply, hopF]
        exact hmk_eq2 (max m n) le_rfl (by omega) _ _
          (by simp only [map_mul, pStepTo_props.2.2.1, mul_assoc]))
      commutes' := fun z => eq_of_eq_on_dense hd (by
        rintro _ ⟨n, B, rfl⟩; simp only [Algebra.algebraMap_eq_smul_one, smul_apply,
          one_apply_eq_self, hopF, map_smul, map_one, smul_mul_assoc, one_mul]
        have hcs : z • mkH (max m n) (pStepTo (Nat.le_max_right m n) B) =
            mkH (max m n) (z • pStepTo (Nat.le_max_right m n) B) :=
          ((UniformSpace.Completion.toComplL (S := ℂ) (α := L)).map_smul z _).symm.trans
            (congrArg coeL (hq_smul _ z _))
        rw [← hmk_eq (Nat.le_max_right m n) B, hcs])
      map_star' := fun A => (hop_st m A false).symm }
  have hact_comp : ∀ {m n} (h : m ≤ n) A, act n (pStepTo h A) = act m A := fun {m n} h A =>
    eq_of_eq_on_dense hd (by
      rintro _ ⟨k, B, rfl⟩; change op _ _ false _ = op _ _ false _; rw [hopF, hopF]
      exact hmk_eq2 (max n k) le_rfl (by omega) _ _
        (by simp only [map_mul, pStepTo_props.2.2.1]))
  have hact_Ω : ∀ m A, act m A Ω = mkH m A := fun m A => by
    change op m A false (mkH 0 1) = mkH m A; rw [hopF, map_one, mul_one]; exact hmk_eq _ A
  have hrΩ : ∀ m A, op m A true Ω = mkH m A := fun m A => by
    rw [hopT, map_one, one_mul]; exact hmk_eq _ A
  have hact_tr : ∀ m A, inner ℂ Ω (act m A Ω) = pTr m A := fun m A => by
    rw [hact_Ω, hmk_inn, map_one, star_one, one_mul, pStepTo_props.2.2.2.1]
  have hdΩ : Dense {u : H | ∃ m A, u = act m A Ω} := by
    convert hd using 1; ext u; simp_rw [hact_Ω]
  have hrc : ∀ m A n B, op m A true * act n B = act n B * op m A true := fun m A n B =>
    eq_of_eq_on_dense hd (by
      rintro _ ⟨k, C, rfl⟩; change op m A true (op n B false _) = op n B false (op m A true _)
      rw [hopF, hopT, hopT, hopF]
      exact hmk_eq2 (max m (max n k)) (by omega) (by omega) _ _
        (by simp only [map_mul, pStepTo_props.2.2.1, mul_assoc]))
  let jC : L → H := coeL ∘ jL
  have hjCu : UniformContinuous jC :=
    (UniformSpace.Completion.uniformContinuous_coe L).comp hjL_iso.uniformContinuous
  let J : H → H := UniformSpace.Completion.extension jC
  have hJc : Continuous J := UniformSpace.Completion.continuous_extension
  have hJ_mk : ∀ m A, J (mkH m A) = mkH m (star A) := fun m A =>
    (UniformSpace.Completion.extension_coe hjCu (qL m A)).trans (congrArg coeL (hjL_mk m A))
  have hJ_inn : ∀ u v, inner ℂ (J u) (J v) = inner ℂ v u := fun u v =>
    closure_minimal (by
      rintro _ ⟨m, A, rfl⟩
      exact closure_minimal (by
        rintro _ ⟨n, B, rfl⟩
        change inner ℂ (J (mkH m A)) (J (mkH n B)) = inner ℂ (mkH n B) (mkH m A)
        rw [hJ_mk, hJ_mk, hmk_inn, hmk_inn,
          ← pStepTo_props.2.2.2.1 (le_of_eq (Nat.max_comm n m))]
        simp only [map_mul, map_star, star_star, pStepTo_props.2.2.1]
        exact pTr_props.2.2.1 _ _ _)
        (isClosed_eq (continuous_const.inner hJc) (continuous_id.inner continuous_const)) (hd v))
      (isClosed_eq (hJc.inner continuous_const) (continuous_const.inner continuous_id)) (hd u)
  have hJ_inv : ∀ u, J (J u) = u := fun u =>
    closure_minimal (by rintro _ ⟨m, A, rfl⟩; change J (J (mkH m A)) = mkH m A
                        rw [hJ_mk, hJ_mk, star_star])
      (isClosed_eq (hJc.comp hJc) continuous_id) (hd u)
  exact ⟨H, inferInstance, inferInstance, inferInstance, act, fun m A => op m A true, Ω,
    hact_comp, hact_tr, hdΩ, fun m A => (hrΩ m A).trans (hact_Ω m A).symm,
    fun m A => hop_st m A true, hrc, J, hJ_inn, hJ_inv,
    fun m A => by rw [hact_Ω, hact_Ω, hJ_mk]⟩

private theorem exists_a4_system :
    ∃ (H : Type) (iN : NormedAddCommGroup H) (iI : letI := iN; InnerProductSpace ℂ H)
      (iC : letI := iN; CompleteSpace H),
      letI := iN; letI := iI; letI := iC
      ∃ (act : ∀ m, PAlg m →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H),
        (∀ {m n} (h : m ≤ n) A, act n (pStepTo h A) = act m A) ∧
        (∀ m A, inner ℂ Ω (act m A Ω) = pTr m A) ∧
        Dense {u : H | ∃ m A, u = act m A Ω} ∧
        let jE : ℕ → H →L[ℂ] H := fun r => act (r + 2) (pE (r + 2) r le_rfl)
        let Q : ℕ → VonNeumannAlgebra H := fun s => vonNeumannGenerate {T | ∃ r ≥ s, T = jE r}
        (∀ m A, act m A ∈ Q 0) ∧
        (∃ τ : NormalFaithfulTracialState (Q 0),
          (∀ x : (Q 0).toStarSubalgebra, τ.toFun x = inner ℂ Ω (x.1 Ω)) ∧
          IsII1Factor (Q 0)) := by
  obtain ⟨H, iN, iI, iC, act, rop, Ω, hact_comp, hact_tr, hdΩ, hrΩ, hop_st, hrc,
    J, hJ_inn, hJ_inv, hJ_mk⟩ := exists_a4_gns
  let jE (r : ℕ) : H →L[ℂ] H := act (r + 2) (pE (r + 2) r le_rfl)
  let Q (s : ℕ) : VonNeumannAlgebra H := vonNeumannGenerate {T | ∃ r ≥ s, T = jE r}
  have hact_Q0 : ∀ m A, act m A ∈ Q 0 := fun m A =>
    StarAlgebra.adjoin_induction (fun _ ⟨r, hr, he⟩ => by
        subst he; rw [← pStepTo_props.2.2.2.2 hr r le_rfl, hact_comp]
        exact subset_vonNeumannGenerate _ ⟨r, Nat.zero_le r, rfl⟩)
      (fun z => by rw [AlgHomClass.commutes]; exact (Q 0).toStarSubalgebra.algebraMap_mem z)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact (Q 0).add_mem ha hb)
      (fun _ _ _ _ ha hb => by rw [map_mul]; exact (Q 0).mul_mem ha hb)
      (fun _ _ ha => by rw [map_star]; exact (Q 0).star_mem' ha) (pE_props.2.2.2.2.2 m A)
  have hrcomm : ∀ m A, ∀ x ∈ Q 0, x * rop m A = rop m A * x := fun m A x hx =>
    (VonNeumannAlgebra.mem_commutant_iff.mp (mem_comm_of_gen rfl (rop m A) (by
      rintro _ ⟨r, _, rfl⟩
      have hc : rop m A * jE r = jE r * rop m A := hrc m A _ _
      have hs : star (jE r) = jE r := by dsimp only [jE]; rw [← map_star, (pE_props.1 _ _ _).1]
      exact ⟨hc, by rwa [hs]⟩))) x hx
  have hJ_adj : ∀ x ∈ Q 0, (star x) Ω = J (x Ω) := fun x hx => ext_inner_left ℂ fun u =>
    closure_minimal (by
      rintro _ ⟨m, A, rfl⟩
      change inner ℂ (act m A Ω) ((star x) Ω) = inner ℂ (act m A Ω) (J (x Ω))
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        ← hrΩ m A, show x (rop m A Ω) = rop m A (x Ω) from congrArg (· Ω) (hrcomm m A x hx),
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        hop_st, hrΩ, ← hJ_mk, ← hJ_inn (J (act m A Ω)) (x Ω), hJ_inv, hrΩ])
      (isClosed_eq (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)) (hdΩ u)
  let τ : NormalFaithfulTracialState (Q 0) :=
    { toFun := ⟨⟨fun x => inner ℂ Ω (x.1 Ω), fun _ _ => by simp [inner_add_right]⟩,
        fun _ _ => by simp [inner_smul_right]⟩
      map_one := by simpa [map_one, pTr_props.2.1] using hact_tr 0 1
      map_star_mul_self_nonneg := fun x => by
        change 0 ≤ (inner ℂ Ω ((star x.1) (x.1 Ω))).re ∧ (inner ℂ Ω ((star x.1) (x.1 Ω))).im = 0
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        exact ⟨by rw [inner_self_re_eq_norm_sq]; exact sq_nonneg _, inner_self_im (𝕜 := ℂ) (x.1 Ω)⟩
      eq_zero_of_map_star_mul_self := fun x h0 => Subtype.ext (eq_of_eq_on_dense hdΩ (by
        have hx0 : x.1 Ω = 0 := inner_self_eq_zero.mp (by
          rwa [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint])
        rintro _ ⟨m, A, rfl⟩
        rw [← hrΩ, show x.1 (rop m A Ω) = rop m A (x.1 Ω) from
          congrArg (· Ω) (hrcomm m A x.1 x.2), hx0, map_zero]; rfl))
      map_mul_comm := fun x y => by
        change inner ℂ Ω (x.1 (y.1 Ω)) = inner ℂ Ω (y.1 (x.1 Ω))
        rw [← ContinuousLinearMap.adjoint_inner_left x.1, ← ContinuousLinearMap.star_eq_adjoint,
          hJ_adj x.1 x.2, ← hJ_inv (y.1 Ω), hJ_inn, ← hJ_adj y.1 y.2,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      normal := fun _ _ _ _ hl => ((continuous_const.inner continuous_id).tendsto _).comp (hl Ω) }
  have hΩ1 : ‖Ω‖ = 1 := by
    have := congrArg Complex.re τ.map_one; change (inner ℂ Ω ((1 : H →L[ℂ] H) Ω)).re = 1 at this
    rw [one_apply_eq_self, inner_self_re_eq_norm_sq] at this; nlinarith [norm_nonneg Ω]
  have hfac : IsFactor (Q 0) := by
    refine ⟨⟨⟨Ω, 0, fun h => by rw [h, norm_zero] at hΩ1; norm_num at hΩ1⟩⟩, fun X hX hXc => ?_⟩
    let z : ℂ := τ.toFun ⟨X, hX⟩
    let Y : (Q 0).toStarSubalgebra := ⟨X - z • 1,
      (Q 0).sub_mem hX ((Q 0).toStarSubalgebra.smul_mem (Q 0).one_mem z)⟩
    have hYc : ∀ m A, act m A * Y.1 = Y.1 * act m A := fun m A => by
      have := (VonNeumannAlgebra.mem_commutant_iff.mp hXc) (act m A) (hact_Q0 m A)
      simp [Y, mul_sub, sub_mul, this]
    have hYtr : inner ℂ Ω (Y.1 Ω) = 0 := by
      change τ.toFun (⟨X, hX⟩ - z • 1) = 0; simp [z, τ.map_one]
    refine ⟨z, sub_eq_zero.mp (congrArg Subtype.val (τ.eq_zero_of_map_star_mul_self Y
      (Complex.ext (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
        (τ.map_star_mul_self_nonneg Y).1) (τ.map_star_mul_self_nonneg Y).2)))⟩
    rw [Complex.zero_re, zero_add, show (τ.toFun (star Y * Y)).re = ‖Y.1 Ω‖ ^ 2 by
      change (inner ℂ Ω ((star Y.1) (Y.1 Ω))).re = _
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_self_re_eq_norm_sq]]
    let δ : ℝ := Real.sqrt ε / 3
    have hδ : 0 < δ := by positivity
    obtain ⟨_, ⟨m₀, A₀, rfl⟩, hA₀⟩ := Metric.mem_closure_iff.mp (hdΩ (Y.1 Ω)) δ hδ
    rw [dist_eq_norm] at hA₀
    let A₁ : PAlg m₀ := A₀ - pTr m₀ A₀ • 1
    have hA₁tr : pTr m₀ A₁ = 0 := by
      rw [show A₁ = A₀ + (-pTr m₀ A₀) • 1 by dsimp only [A₁]; rw [sub_eq_add_neg, neg_smul],
        pTr_lin.1, pTr_lin.2.1, pTr_props.2.1, mul_one, add_neg_cancel]
    have hYA₁ : ‖Y.1 Ω - act m₀ A₁ Ω‖ ≤ 2 * δ := by
      have hpt : ‖pTr m₀ A₀‖ ≤ δ := by
        rw [← hact_tr, show inner ℂ Ω (act m₀ A₀ Ω) = inner ℂ Ω (act m₀ A₀ Ω - Y.1 Ω) by
          rw [inner_sub_right, hYtr, sub_zero]]
        exact (norm_inner_le_norm _ _).trans (by rw [hΩ1, one_mul, norm_sub_rev]; exact hA₀.le)
      rw [show Y.1 Ω - act m₀ A₁ Ω = (Y.1 Ω - act m₀ A₀ Ω) + pTr m₀ A₀ • Ω by
        have : act m₀ A₁ Ω = act m₀ A₀ Ω - pTr m₀ A₀ • Ω := by
          dsimp only [A₁]; rw [map_sub, map_smul, map_one, sub_apply, smul_apply, one_apply_eq_self]
        rw [this]; abel]
      linarith [norm_add_le (Y.1 Ω - act m₀ A₀ Ω) (pTr m₀ A₀ • Ω),
        show ‖pTr m₀ A₀ • Ω‖ = ‖pTr m₀ A₀‖ by rw [norm_smul, hΩ1, mul_one]]
    let Sv (m : ℕ) (v : Fin 4) : Finset (A4Path m) := Finset.univ.filter (·.1 (Fin.last m) = v)
    let cv (m : ℕ) (B : PAlg m) (v : Fin 4) : ℂ :=
      ((Sv m v).card : ℂ)⁻¹ * ∑ p ∈ Sv m v, B.1 p p
    let Pv (m : ℕ) (v : Fin 4) : PAlg m :=
      ⟨Matrix.diagonal fun p => if p.1 (Fin.last m) = v then 1 else 0,
       fun _ _ hpq => Matrix.diagonal_apply_ne _ fun e => hpq (e ▸ rfl)⟩
    obtain ⟨m, hm, hZbd⟩ := a4_central_contract m₀ A₁ hA₁tr δ hδ
    let B := pStepTo hm A₁
    let Z : PAlg m := ∑ v : Fin 4, cv m B v • Pv m v
    let D : PAlg m := B - Z
    have hDsum : ∀ v : Fin 4, ∑ p ∈ Sv m v, D.1 p p = 0 := fun v => by
      have hZp : ∀ p ∈ Sv m v, Z.1 p p = cv m B v := fun p hp => by
        simp only [Z, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
          Matrix.smul_apply, Pv, Matrix.diagonal_apply_eq, smul_eq_mul]
        rw [Finset.sum_eq_single v]; · simp [(Finset.mem_filter.mp hp).2]
        · intro u _ hu; simp [(Finset.mem_filter.mp hp).2, hu.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      change ∑ p ∈ Sv m v, (B.1 p p - Z.1 p p) = 0
      rw [Finset.sum_sub_distrib, Finset.sum_congr rfl hZp, Finset.sum_const, nsmul_eq_mul]
      by_cases h0 : (Sv m v).card = 0
      · rw [Finset.card_eq_zero.mp h0]; simp
      · dsimp [cv]; rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr h0), sub_self]
    have htrC : ∀ u : H, (∀ p q (hpq : p.1 (Fin.last m) = q.1 (Fin.last m)),
        inner ℂ (act m (pEu p q hpq) Ω) u = if p = q then inner ℂ (act m (pEu p p rfl) Ω) u
          else 0) →
        (∀ p q (hpq : p.1 (Fin.last m) = q.1 (Fin.last m)),
          inner ℂ (act m (pEu p p rfl) Ω) u = inner ℂ (act m (pEu q q rfl) Ω) u) →
        inner ℂ (act m D Ω) u = 0 := fun u hoff hdiag => by
      conv_lhs => rw [pEu_props.2.2 D]
      simp only [map_sum, sum_apply, sum_inner]
      have h1 : ∀ p : A4Path m, ∑ q : A4Path m, inner ℂ ((act m
          (if h : p.1 (Fin.last m) = q.1 (Fin.last m) then D.1 p q • pEu p q h else 0)) Ω) u =
          star (D.1 p p) * inner ℂ (act m (pEu p p rfl) Ω) u := fun p => by
        rw [Finset.sum_eq_single p]
        · simp [map_smul, inner_smul_left]
        · intro q _ hq; by_cases h : p.1 (Fin.last m) = q.1 (Fin.last m)
          · rw [dite_eq_left h, map_smul, smul_apply, inner_smul_left, hoff p q h,
              ite_eq_right hq.symm,
              mul_zero]
          · rw [dite_eq_right h, map_zero, zero_apply, inner_zero_left]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
        (g := fun p : A4Path m => p.1 (Fin.last m)) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hne : (Sv m v).Nonempty
      · obtain ⟨p₀, hp₀⟩ := hne
        have : ∀ p ∈ Sv m v, inner ℂ (act m (pEu p p rfl) Ω) u =
            inner ℂ (act m (pEu p₀ p₀ rfl) Ω) u := fun p hp =>
          hdiag p p₀ ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp₀).2.symm)
        calc ∑ p ∈ Sv m v, star (D.1 p p) * inner ℂ (act m (pEu p p rfl) Ω) u
            = (∑ p ∈ Sv m v, star (D.1 p p)) * inner ℂ (act m (pEu p₀ p₀ rfl) Ω) u := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p hp => by rw [this p hp]
          _ = 0 := by rw [← star_sum, hDsum v, star_zero, zero_mul]
      · change ∑ p ∈ Sv m v, _ = 0
        rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have htr_comm : ∀ W : (Q 0).toStarSubalgebra, (∀ A, act m A * W.1 = W.1 * act m A) →
        inner ℂ (act m D Ω) (W.1 Ω) = 0 := fun W hWc => by
      have hev : ∀ C : PAlg m, inner ℂ (act m C Ω) (W.1 Ω) =
          τ.toFun (⟨act m (star C), hact_Q0 m _⟩ * W) := fun C => by
        change inner ℂ _ _ = inner ℂ Ω (act m (star C) (W.1 Ω))
        rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      have hcyc : ∀ A C : PAlg m,
          τ.toFun (⟨act m (A * C), hact_Q0 m _⟩ * W) =
          τ.toFun (⟨act m (C * A), hact_Q0 m _⟩ * W) := fun A C => by
        have e1 : (⟨act m (A * C), hact_Q0 m _⟩ : (Q 0).toStarSubalgebra) * W =
            ⟨act m A, hact_Q0 m A⟩ * (⟨act m C, hact_Q0 m C⟩ * W) :=
          Subtype.ext (by change act m (A * C) * W.1 = act m A * (act m C * W.1)
                          rw [map_mul, mul_assoc])
        have e2 : (⟨act m C, hact_Q0 m C⟩ * W) * ⟨act m A, hact_Q0 m A⟩ =
            ⟨act m (C * A), hact_Q0 m _⟩ * W :=
          Subtype.ext (by change act m C * W.1 * act m A = act m (C * A) * W.1
                          rw [mul_assoc, ← hWc A, ← mul_assoc, ← map_mul])
        rw [e1, τ.map_mul_comm, e2]
      refine htrC (W.1 Ω) (fun p q hpq => ?_) (fun p q hpq => ?_)
      · by_cases h : p = q
        · subst h; rw [ite_eq_left rfl]
        · rw [ite_eq_right h, hev, pEu_props.1]
          have e1 : pEu q q rfl * pEu q p hpq.symm = pEu q p hpq.symm := by
            rw [pEu_props.2.1, dite_eq_left rfl]
          have e2 : pEu q p hpq.symm * pEu q q rfl = 0 := by
            rw [pEu_props.2.1, dite_eq_right h]
          rw [← e1, hcyc, e2, show (⟨act m 0, hact_Q0 m 0⟩ : (Q 0).toStarSubalgebra) = 0 from
            Subtype.ext (map_zero _), zero_mul]; exact trace_map_zero τ
      · rw [hev, hev, pEu_props.1, pEu_props.1]
        have e1 : pEu p q hpq * pEu q p hpq.symm = pEu p p rfl := by
          rw [pEu_props.2.1, dite_eq_left rfl]
        have e2 : pEu q p hpq.symm * pEu p q hpq = pEu q q rfl := by
          rw [pEu_props.2.1, dite_eq_left rfl]
        rw [← e1, hcyc, e2]
    have hZc : ∀ A, act m A * act m Z = act m Z * act m A := fun A => by
      rw [← map_mul, ← map_mul]; congr 1; refine Subtype.ext (Matrix.ext fun p q => ?_)
      have hZd : ∀ r, Z.1 r r = cv m B (r.1 (Fin.last m)) := fun r => by
        simp only [Z, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
          Matrix.smul_apply, Pv, Matrix.diagonal_apply_eq, smul_eq_mul]
        rw [Finset.sum_eq_single (r.1 (Fin.last m))]; · simp
        · intro u _ hu; simp [hu.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hZo : ∀ r t, r ≠ t → Z.1 r t = 0 := fun r t h => by
        simp only [Z, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
          Matrix.smul_apply, Pv, Matrix.diagonal_apply_ne _ h, smul_zero, Finset.sum_const_zero]
      change ∑ r, A.1 p r * Z.1 r q = ∑ r, Z.1 p r * A.1 r q
      rw [Finset.sum_eq_single q, Finset.sum_eq_single p]
      · rw [hZd, hZd]; by_cases h : p.1 (Fin.last m) = q.1 (Fin.last m)
        · rw [h, mul_comm]
        · rw [A.2 p q h, mul_zero, zero_mul]
      · intro r _ hr; rw [hZo p r hr.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro r _ hr; rw [hZo r q hr, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have horth : inner ℂ (act m D Ω) (Y.1 Ω - act m Z Ω) = 0 := by
      rw [inner_sub_right, htr_comm Y (hYc m), htr_comm ⟨act m Z, hact_Q0 m Z⟩ hZc, sub_self]
    have hYZ : ‖Y.1 Ω - act m Z Ω‖ ≤ 2 * δ := le_of_sq_le_sq (by
      have hpy : ‖Y.1 Ω - act m B Ω‖ ^ 2 = ‖Y.1 Ω - act m Z Ω‖ ^ 2 + ‖act m D Ω‖ ^ 2 := by
        let u := Y.1 Ω - act m Z Ω; let v := act m D Ω
        have huv : inner ℂ u v = 0 := by rw [← inner_conj_symm, horth, map_zero]
        have heq : Y.1 Ω - act m B Ω = u - v := by
          have : act m D Ω = act m B Ω - act m Z Ω := by dsimp only [D]; rw [map_sub, sub_apply]
          dsimp only [u, v]; rw [this]; abel
        rw [heq, ← inner_self_re_eq_norm_sq, inner_sub_left, inner_sub_right u u v,
          inner_sub_right v u v, horth, huv, sub_zero, zero_sub, sub_neg_eq_add, Complex.add_re,
          inner_self_re_eq_norm_sq, inner_self_re_eq_norm_sq]
      rw [hact_comp hm A₁] at hpy
      have hb : ‖Y.1 Ω - act m₀ A₁ Ω‖ ^ 2 ≤ (2 * δ) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hYA₁
      nlinarith [sq_nonneg ‖act m D Ω‖]) (by positivity)
    have hZn : ‖act m Z Ω‖ ≤ δ := le_of_sq_le_sq (by
      rwa [← inner_self_re_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← clm_mul_apply, ← map_mul,
        hact_tr]) hδ.le
    have hY3 : ‖Y.1 Ω‖ ≤ Real.sqrt ε := by
      have h1 := norm_add_le (Y.1 Ω - act m Z Ω) (act m Z Ω)
      rw [sub_add_cancel] at h1; dsimp [δ] at hYZ hZn; linarith
    exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg ε)).mpr hY3).trans_eq (Real.sq_sqrt hε.le)
  have hinf : ¬ FiniteDimensional ℂ (Q 0).toStarSubalgebra := by
    let c : ℝ := (a4Phi ^ 2)⁻¹
    have hc : 0 < c ∧ c < 1 := ⟨by have := a4Phi_props.2.2.1; positivity,
      inv_lt_one_of_one_lt₀ (by nlinarith [a4Phi_props.1])⟩
    let f (k : ℕ) : (Q 0).toStarSubalgebra :=
      ⟨jE (2 * k) - (c : ℂ) • 1, (Q 0).sub_mem
        (subset_vonNeumannGenerate _ ⟨2 * k, Nat.zero_le _, rfl⟩)
        ((Q 0).toStarSubalgebra.smul_mem (Q 0).one_mem _)⟩
    have htrE : ∀ r, inner ℂ Ω (jE r Ω) = (c : ℂ) := fun r => by
      dsimp only [jE, c]; rw [hact_tr, ← one_mul (pE _ _ _), ← map_one (pStep (r + 1)),
        pE_props.2.2.2.2.1, pTr_props.2.1, mul_one, sq]
    have htr2 : ∀ j k, j < k → inner ℂ Ω ((jE (2 * j) * jE (2 * k)) Ω) = (c : ℂ) ^ 2 :=
      fun j k hjk => by
        let A : PAlg (2 * k + 1) := pE (2 * k + 1) (2 * j) (by omega)
        have h1 : jE (2 * j) = act (2 * k + 2) (pStep (2 * k + 1) A) := by
          rw [pE_props.2.1, ← pStepTo_props.2.2.2.2 (show 2 * j + 2 ≤ 2 * k + 2 by omega),
            hact_comp]
        rw [h1]; dsimp only [jE]; rw [← map_mul, hact_tr, pE_props.2.2.2.2.1,
          ← hact_tr, show act (2 * k + 1) A = jE (2 * j) by
            dsimp only [A, jE]; rw [← pStepTo_props.2.2.2.2 (show 2 * j + 2 ≤ 2 * k + 1 by omega),
              hact_comp], htrE]; dsimp only [c]; push_cast; ring
    have hfj : ∀ j, star (f j) = f j := fun j => Subtype.ext (by
      change star (jE (2 * j) - (c : ℂ) • 1) = jE (2 * j) - (c : ℂ) • 1
      have hs : star (jE (2 * j)) = jE (2 * j) := by
        dsimp only [jE]; rw [← map_star, (pE_props.1 _ _ _).1]
      rw [star_sub, star_smul, star_one, hs, Complex.star_def, Complex.conj_ofReal])
    have hinn : ∀ j k, inner ℂ ((f j).1 Ω) ((f k).1 Ω) =
        if j = k then ((c * (1 - c) : ℝ) : ℂ) else 0 := fun j k => by
      have he : inner ℂ ((f j).1 Ω) ((f k).1 Ω) =
          inner ℂ Ω ((jE (2 * j) * jE (2 * k)) Ω) - (c : ℂ) ^ 2 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          show star (f j).1 = (f j).1 from congrArg Subtype.val (hfj j)]
        simp only [f, sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul,
          inner_sub_right, inner_smul_right, htrE, show inner ℂ Ω Ω = 1 from τ.map_one,
          ← clm_mul_apply]
        ring
      rw [he]; by_cases h : j = k
      · subst h; rw [ite_eq_left rfl, show jE (2 * j) * jE (2 * j) = jE (2 * j) by
          dsimp only [jE]; rw [← map_mul, (pE_props.1 _ _ _).2], htrE]; push_cast; ring
      · rw [ite_eq_right h]; rcases lt_or_gt_of_ne h with hlt | hgt
        · rw [htr2 j k hlt, sub_self]
        · rw [show jE (2 * j) * jE (2 * k) = jE (2 * k) * jE (2 * j) by
              let M := 2 * j + 2
              have e1 : jE (2 * k) = act M (pE M (2 * k) (by omega)) := by
                dsimp only [jE]; rw [← pStepTo_props.2.2.2.2 (show 2 * k + 2 ≤ M by omega),
                  hact_comp]
              rw [e1]; change act M _ * act M _ = act M _ * act M _
              rw [← map_mul, ← map_mul, (pE_props.2.2.1 M (2 * k) (2 * j) _ _ (by omega)).symm],
            htr2 k j hgt, sub_self]
    have hli : LinearIndependent ℂ f := linearIndependent_iff'.mpr fun t a hta m hm => by
      have h0 : ∑ k ∈ t, a k * inner ℂ ((f m).1 Ω) ((f k).1 Ω) = 0 := by
        have hv : ∑ k ∈ t, a k • (f k).1 Ω = 0 := by
          simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero,
            sum_apply, smul_apply, zero_apply] using congrArg (fun x : (Q 0).toStarSubalgebra =>
              x.1 Ω) hta
        simpa only [inner_sum, inner_smul_right, inner_zero_right] using
          congrArg (inner ℂ ((f m).1 Ω)) hv
      simp_rw [hinn, mul_ite, mul_zero, Finset.sum_ite_eq t m, ite_eq_left hm] at h0
      exact (mul_eq_zero.mp h0).resolve_right (Complex.ofReal_ne_zero.mpr (by nlinarith))
    exact fun _ =>
      let n := Module.finrank ℂ (Q 0).toStarSubalgebra + 1
      have hle := (hli.comp (fun j : Fin n => j.1) Fin.val_injective).fintype_card_le_finrank
      by rw [Fintype.card_fin] at hle; omega
  exact ⟨H, inferInstance, inferInstance, inferInstance, act, Ω, hact_comp, hact_tr, hdΩ,
    hact_Q0, τ, fun _ => rfl, hfac, hinf, ⟨τ⟩⟩

private abbrev TLTerm := List ℕ ⊕ (List ℕ × List ℕ)

private def tlRed (ci : ℂ) : ℕ → List ℕ → List (ℂ × TLTerm)
  | 0, [] => [(1, Sum.inl [])]
  | 0, _ :: rs =>
      (tlRed ci 0 rs).map fun t => (t.1, Sum.inr ([], []))
  | _ + 1, [] => [(1, Sum.inl [])]
  | K + 1, r :: rs =>
      (tlRed ci (K + 1) rs).flatMap fun (c, x) =>
        match x with
        | Sum.inl u =>
            if r < K + 1 then [(c, Sum.inl (r :: u))] else [(c, Sum.inr ([], u))]
        | Sum.inr (u, v) =>
            if r < K + 1 then [(c, Sum.inr (r :: u, v))]
            else (tlRed ci K u).map fun (d, y) =>
              match y with
              | Sum.inl w => (c * d, Sum.inr ([], w ++ v))
              | Sum.inr (w₁, w₂) => (c * d * ci, Sum.inr (w₁, w₂ ++ v))

private def tlEv {A : Type} [Ring A] (E : ℕ → A) (l : List ℕ) : A := (l.map E).prod

private def tlTermEv {A : Type} [Ring A] (E : ℕ → A) (K : ℕ) : TLTerm → A
  | Sum.inl u => tlEv E u
  | Sum.inr (u, v) => tlEv E u * E K * tlEv E v

private def tlTermLt (K : ℕ) : TLTerm → Prop
  | Sum.inl u => ∀ s ∈ u, s < K
  | Sum.inr (u, v) => (∀ s ∈ u, s < K) ∧ (∀ s ∈ v, s < K)

private theorem tlRed_spec {A : Type} [Ring A] [Algebra ℂ A] (ci : ℂ) (E : ℕ → A)
    (hid : ∀ r, E r * E r = E r) :
    ∀ K, (∀ m s, m ≤ K → s + 2 ≤ m → E m * E s = E s * E m) →
      (∀ m, m + 1 ≤ K → E (m + 1) * E m * E (m + 1) = ci • E (m + 1)) →
      ∀ (l : List ℕ), (∀ r ∈ l, r ≤ K) →
        (∀ t ∈ tlRed ci K l, tlTermLt K t.2) ∧
        tlEv E l = ((tlRed ci K l).map fun t => t.1 • tlTermEv E K t.2).sum := by
  have hev_app : ∀ u v, tlEv E (u ++ v) = tlEv E u * tlEv E v := fun u v => by
    simp [tlEv, List.map_append, List.prod_append]
  have hev_cm : ∀ K (hcm : ∀ s, s + 2 ≤ K + 1 → E (K + 1) * E s = E s * E (K + 1)) u,
      (∀ s ∈ u, s < K) → E (K + 1) * tlEv E u = tlEv E u * E (K + 1) :=
    fun K hcm u hu => by
      induction u with
      | nil => simp [tlEv]
      | cons s u ih =>
        have hs := hu s List.mem_cons_self
        have hc := hcm s (by omega)
        simp only [tlEv, List.map_cons, List.prod_cons] at ih ⊢
        rw [← mul_assoc, hc, mul_assoc, ih fun t ht => hu t (List.mem_cons_of_mem _ ht), mul_assoc]
  have hlsum : ∀ {α : Type} (a : A) (L : List α) (f : α → A),
      a * (L.map f).sum = (L.map fun x => a * f x).sum := fun a L f => by
    induction L with
    | nil => simp
    | cons x L ih => simp [mul_add, ih]
  have hflat : ∀ {α β : Type} (L : List α) (g : α → List β) (f : β → A),
      ((L.flatMap g).map f).sum = (L.map fun x => ((g x).map f).sum).sum := fun L g f => by
    induction L with
    | nil => simp
    | cons x L ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  intro K; induction K with
  | zero =>
    intro _ _ l hl; induction l with
    | nil => simp [tlRed, tlTermLt, tlEv, tlTermEv]
    | cons r rs ihr =>
      have hr0 : r = 0 := Nat.eq_zero_of_le_zero (hl r List.mem_cons_self)
      obtain ⟨hlt, heq⟩ := ihr fun s hs => hl s (List.mem_cons_of_mem _ hs)
      refine ⟨by intro t ht; simp only [tlRed, List.mem_map] at ht
                 rcases ht with ⟨_, _, rfl⟩; exact ⟨by simp, by simp⟩, ?_⟩
      subst hr0; change E 0 * tlEv E rs = _
      rw [heq, hlsum, tlRed, List.map_map]; congr 1
      refine List.map_congr_left fun ⟨c, x⟩ hx => ?_
      have htx := hlt (c, x) hx
      cases x with
      | inl u =>
        have : u = [] := List.eq_nil_iff_forall_not_mem.mpr fun s hs => by have := htx s hs; omega
        subst this; change E 0 * (c • 1) = c • (1 * E 0 * 1)
        rw [one_mul, mul_one, mul_smul_comm, mul_one]
      | inr uv =>
        have hu : uv.1 = [] := List.eq_nil_iff_forall_not_mem.mpr fun s hs => by
          have := htx.1 s hs; omega
        have hv : uv.2 = [] := List.eq_nil_iff_forall_not_mem.mpr fun s hs => by
          have := htx.2 s hs; omega
        rcases uv with ⟨u, v⟩; subst hu hv
        change E 0 * (c • (1 * E 0 * 1)) = c • (1 * E 0 * 1)
        rw [one_mul, mul_one, mul_smul_comm, hid 0]
  | succ K ihK =>
    intro hcm hbr l hl
    have ihK' := ihK (fun m s hm => hcm m s (Nat.le_succ_of_le hm))
      (fun m hm => hbr m (Nat.le_succ_of_le hm))
    have hcm1 : ∀ s, s + 2 ≤ K + 1 → E (K + 1) * E s = E s * E (K + 1) :=
      fun s => hcm (K + 1) s le_rfl
    induction l with
    | nil => simp [tlRed, tlTermLt, tlEv, tlTermEv]
    | cons r rs ihr =>
      have hrle : r ≤ K + 1 := hl r List.mem_cons_self
      obtain ⟨hlt, heq⟩ := ihr fun s hs => hl s (List.mem_cons_of_mem _ hs)
      refine ⟨fun t ht => ?_, ?_⟩
      · simp only [tlRed, List.mem_flatMap] at ht
        rcases ht with ⟨⟨c, x⟩, hx, ht⟩
        have htx := hlt (c, x) hx
        cases x with
        | inl u =>
          split_ifs at ht with hr <;> simp only [List.mem_singleton] at ht <;> subst ht
          · intro s hs; rcases List.mem_cons.mp hs with rfl | hs; exacts [hr, htx s hs]
          · exact ⟨by simp, htx⟩
        | inr uv =>
          split_ifs at ht with hr
          · simp only [List.mem_singleton] at ht; subst ht
            exact ⟨fun s hs => (List.mem_cons.mp hs).elim (fun e => e ▸ hr) (htx.1 s), htx.2⟩
          · simp only [List.mem_map] at ht; rcases ht with ⟨⟨d, y⟩, hy, rfl⟩
            have hty := (ihK' uv.1 fun s hs => Nat.le_of_lt_succ (htx.1 s hs)).1 (d, y) hy
            cases y with
            | inl w =>
              exact ⟨by simp, fun s hs => (List.mem_append.mp hs).elim
                (fun h => Nat.lt_succ_of_lt (hty s h)) (htx.2 s)⟩
            | inr ww =>
              exact ⟨fun s hs => Nat.lt_succ_of_lt (hty.1 s hs), fun s hs =>
                (List.mem_append.mp hs).elim (fun h => Nat.lt_succ_of_lt (hty.2 s h)) (htx.2 s)⟩
      · change E r * tlEv E rs = _
        rw [heq, hlsum, tlRed, hflat]; congr 1
        refine List.map_congr_left fun ⟨c, x⟩ hx => ?_
        have htx := hlt (c, x) hx
        cases x with
        | inl u =>
          by_cases hr : r < K + 1
          · change E r * (c • tlEv E u) = (List.map _ (if r < K + 1 then _ else _)).sum
            rw [ite_eq_left hr]; simp [tlTermEv, tlEv]
          · have hre : r = K + 1 := by omega
            subst hre
            change E (K + 1) * (c • tlEv E u) = (List.map _ (if K + 1 < K + 1 then _ else _)).sum
            rw [ite_eq_right hr]; simp [tlTermEv, tlEv]
        | inr uv =>
          rcases uv with ⟨u, v⟩
          by_cases hr : r < K + 1
          · change E r * (c • (tlEv E u * E (K + 1) * tlEv E v)) =
              (List.map _ (if r < K + 1 then _ else _)).sum
            rw [ite_eq_left hr]; simp [tlTermEv, tlEv, mul_assoc]
          · have hre : r = K + 1 := by omega
            subst hre
            change E (K + 1) * (c • (tlEv E u * E (K + 1) * tlEv E v)) =
              (List.map _ (if K + 1 < K + 1 then _ else _)).sum
            rw [ite_eq_right hr, List.map_map]
            obtain ⟨hu_lt, hu_eq⟩ := ihK' u fun s hs => Nat.le_of_lt_succ (htx.1 s hs)
            have hrm : ∀ {α : Type} (L : List α) (f : α → A) (b : A),
                (L.map f).sum * b = (L.map fun z => f z * b).sum := fun L f b => by
              induction L with
              | nil => simp
              | cons z L ih => simp [add_mul, ih]
            have hcs : ∀ L : List A, c • L.sum = (L.map (c • ·)).sum := fun L => by
              induction L with
              | nil => simp
              | cons z L ih => simp [smul_add, ih]
            rw [mul_smul_comm, hu_eq, hrm, hrm, hlsum, hcs, List.map_map]; congr 1
            refine List.map_congr_left fun ⟨d, y⟩ hy => ?_
            have hty := hu_lt (d, y) hy
            cases y with
            | inl w =>
              have henil : tlEv E [] = 1 := rfl
              dsimp [Function.comp, tlTermEv]
              simp only [smul_mul_assoc, mul_smul_comm, smul_smul, henil, one_mul, hev_app]
              refine congrArg ((c * d) • ·) ?_
              calc E (K + 1) * (tlEv E w * E (K + 1) * tlEv E v)
                  = (E (K + 1) * tlEv E w) * E (K + 1) * tlEv E v := by simp only [mul_assoc]
                _ = tlEv E w * (E (K + 1) * E (K + 1)) * tlEv E v := by
                    rw [hev_cm K hcm1 w hty, mul_assoc (tlEv E w)]
                _ = E (K + 1) * (tlEv E w * tlEv E v) := by
                    rw [hid, ← hev_cm K hcm1 w hty, mul_assoc]
            | inr ww =>
              rcases ww with ⟨w₁, w₂⟩; dsimp [Function.comp, tlTermEv]
              simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hev_app]
              have hmid : E (K + 1) * (tlEv E w₁ * E K * tlEv E w₂ * E (K + 1) * tlEv E v) =
                  ci • (tlEv E w₁ * E (K + 1) * (tlEv E w₂ * tlEv E v)) :=
                calc E (K + 1) * (tlEv E w₁ * E K * tlEv E w₂ * E (K + 1) * tlEv E v)
                    = (E (K + 1) * tlEv E w₁) * E K * (tlEv E w₂ * E (K + 1)) * tlEv E v := by
                        simp only [mul_assoc]
                  _ = tlEv E w₁ * (E (K + 1) * E K * E (K + 1)) * (tlEv E w₂ * tlEv E v) := by
                        rw [hev_cm K hcm1 w₁ hty.1, ← hev_cm K hcm1 w₂ hty.2]
                        simp only [mul_assoc]
                  _ = ci • (tlEv E w₁ * E (K + 1) * (tlEv E w₂ * tlEv E v)) := by
                        rw [hbr K le_rfl, mul_smul_comm, smul_mul_assoc]
              rw [hmid, smul_smul, mul_assoc]

private theorem tl_trace_unique {A₁ A₂ : Type} [Ring A₁] [Algebra ℂ A₁] [Ring A₂] [Algebra ℂ A₂]
    (ci : ℂ) (E₁ : ℕ → A₁) (E₂ : ℕ → A₂) (τ₁ : A₁ →ₗ[ℂ] ℂ) (τ₂ : A₂ →ₗ[ℂ] ℂ)
    (hid₁ : ∀ r, E₁ r * E₁ r = E₁ r)
    (hcm₁ : ∀ r s, r + 2 ≤ s ∨ s + 2 ≤ r → E₁ r * E₁ s = E₁ s * E₁ r)
    (hbr₁ : ∀ r s, r + 1 = s ∨ s + 1 = r → E₁ r * E₁ s * E₁ r = ci • E₁ r)
    (h1₁ : τ₁ 1 = 1) (hcy₁ : ∀ a b, τ₁ (a * b) = τ₁ (b * a))
    (hmk₁ : ∀ m u, (∀ r ∈ u, r < m) → τ₁ (tlEv E₁ u * E₁ m) = ci * τ₁ (tlEv E₁ u))
    (hid₂ : ∀ r, E₂ r * E₂ r = E₂ r)
    (hcm₂ : ∀ r s, r + 2 ≤ s ∨ s + 2 ≤ r → E₂ r * E₂ s = E₂ s * E₂ r)
    (hbr₂ : ∀ r s, r + 1 = s ∨ s + 1 = r → E₂ r * E₂ s * E₂ r = ci • E₂ r)
    (h1₂ : τ₂ 1 = 1) (hcy₂ : ∀ a b, τ₂ (a * b) = τ₂ (b * a))
    (hmk₂ : ∀ m u, (∀ r ∈ u, r < m) → τ₂ (tlEv E₂ u * E₂ m) = ci * τ₂ (tlEv E₂ u)) :
    ∀ K l, (∀ r ∈ l, r ≤ K) → τ₁ (tlEv E₁ l) = τ₂ (tlEv E₂ l) := by
  have hlt_eq : ∀ K, (∀ m < K, ∀ l, (∀ r ∈ l, r ≤ m) → τ₁ (tlEv E₁ l) = τ₂ (tlEv E₂ l)) →
      ∀ u, (∀ r ∈ u, r < K) → τ₁ (tlEv E₁ u) = τ₂ (tlEv E₂ u) := fun K ih u hu => by
    cases K with
    | zero =>
      have : u = [] := List.eq_nil_iff_forall_not_mem.mpr fun r hr => by have := hu r hr; omega
      subst this; simp [tlEv, h1₁, h1₂]
    | succ m => exact ih m (Nat.lt_succ_self m) u fun r hr => Nat.le_of_lt_succ (hu r hr)
  intro K; induction K using Nat.strong_induction_on with
  | h K ih =>
    intro l hl
    obtain ⟨hlt, e1⟩ := tlRed_spec ci E₁ hid₁ K (fun m s _ h => hcm₁ m s (Or.inr h))
      (fun m _ => hbr₁ (m + 1) m (Or.inr rfl)) l hl
    obtain ⟨_, e2⟩ := tlRed_spec ci E₂ hid₂ K (fun m s _ h => hcm₂ m s (Or.inr h))
      (fun m _ => hbr₂ (m + 1) m (Or.inr rfl)) l hl
    rw [e1, e2, map_list_sum, map_list_sum, List.map_map, List.map_map]; congr 1
    refine List.map_congr_left fun ⟨c, x⟩ hx => ?_
    have htx := hlt (c, x) hx
    dsimp [Function.comp]; rw [map_smul, map_smul]; congr 1
    cases x with
    | inl u => exact hlt_eq K ih u htx
    | inr uv =>
      rcases uv with ⟨u, v⟩; dsimp [tlTermEv]
      have hvu : ∀ r ∈ v ++ u, r < K := fun r hr => (List.mem_append.mp hr).elim (htx.2 r) (htx.1 r)
      have ha1 : tlEv E₁ v * tlEv E₁ u = tlEv E₁ (v ++ u) := by
        simp [tlEv, List.map_append, List.prod_append]
      have ha2 : tlEv E₂ v * tlEv E₂ u = tlEv E₂ (v ++ u) := by
        simp [tlEv, List.map_append, List.prod_append]
      rw [hcy₁, ← mul_assoc, ha1, hmk₁ K _ hvu, hcy₂, ← mul_assoc, ha2, hmk₂ K _ hvu,
        hlt_eq K ih _ hvu]

private structure WordM where
  toList : List ℕ

private instance wordMMul : Mul WordM := ⟨fun a b => ⟨a.1 ++ b.1⟩⟩

private instance wordMOne : One WordM := ⟨⟨[]⟩⟩

private theorem tl_starSubalg {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (jE : ℕ → H →L[ℂ] H) (hsa : ∀ r, IsSelfAdjoint (jE r)) (s : ℕ) :
    let Q := vonNeumannGenerate {T | ∃ r ≥ s, T = jE r}
    let v : WordM → H →L[ℂ] H := fun w => tlEv (fun r => jE (r + s)) w.1
    ∃ A : StarSubalgebra ℂ (H →L[ℂ] H),
      ((∀ a ∈ A, a ∈ Q) ∧ Q ≤ vonNeumannGenerate (A : Set (H →L[ℂ] H))) ∧
      (∀ w, v w ∈ A) ∧ A.toSubmodule = Submodule.span ℂ (Set.range v) ∧
      v 1 = 1 ∧ (∀ a b, v a * v b = v (a * b)) ∧
      (∀ w, star (v w) = v ⟨w.1.reverse⟩) := by
  intro Q v
  have hv1 : v 1 = 1 := rfl
  have hvm : ∀ a b, v a * v b = v (a * b) := fun a b => by
    simp [v, tlEv, HMul.hMul, Mul.mul, List.map_append, List.prod_append]
  have hvs : ∀ w, star (v w) = v ⟨w.1.reverse⟩ := fun ⟨l⟩ => by
    induction l with
    | nil => simp [v, tlEv]
    | cons r l ih =>
      have hcr : v ⟨r :: l⟩ = jE (r + s) * v ⟨l⟩ := by simp [v, tlEv]
      have hrv : v ⟨(r :: l).reverse⟩ = v (⟨l.reverse⟩ * ⟨[r]⟩) := by
        simp [v, tlEv, HMul.hMul, Mul.mul]
      rw [hcr, hrv, star_mul, ih, (hsa _).star_eq, ← hvm]; simp [v, tlEv]
  let S : Submodule ℂ (H →L[ℂ] H) := Submodule.span ℂ (Set.range v)
  let A : StarSubalgebra ℂ (H →L[ℂ] H) :=
    { carrier := S
      mul_mem' := fun {x y} hx hy => Submodule.span_induction
        (fun _ ⟨a, ha⟩ => ha ▸ Submodule.span_induction
          (fun _ ⟨b, hb⟩ => hb ▸ (hvm a b).symm ▸ Submodule.subset_span ⟨a * b, rfl⟩)
          (by rw [mul_zero]; exact S.zero_mem)
          (fun _ _ _ _ h1 h2 => by rw [mul_add]; exact S.add_mem h1 h2)
          (fun z _ _ h1 => by rw [mul_smul_comm]; exact S.smul_mem z h1) hy)
        (by rw [zero_mul]; exact S.zero_mem)
        (fun _ _ _ _ h1 h2 => by rw [add_mul]; exact S.add_mem h1 h2)
        (fun z _ _ h1 => by rw [smul_mul_assoc]; exact S.smul_mem z h1) hx
      one_mem' := hv1 ▸ Submodule.subset_span ⟨1, rfl⟩
      add_mem' := S.add_mem
      zero_mem' := S.zero_mem
      algebraMap_mem' := fun z => by
        rw [Algebra.algebraMap_eq_smul_one, ← hv1]
        exact S.smul_mem z (Submodule.subset_span ⟨1, rfl⟩)
      star_mem' := fun {x} hx => Submodule.span_induction
        (fun _ ⟨w, hw⟩ => hw ▸ (hvs w).symm ▸ Submodule.subset_span ⟨⟨w.1.reverse⟩, rfl⟩)
        (by rw [star_zero]; exact S.zero_mem)
        (fun _ _ _ _ h1 h2 => by rw [star_add]; exact S.add_mem h1 h2)
        (fun z _ _ h1 => by rw [star_smul]; exact S.smul_mem _ h1) hx }
  have hvQ : ∀ w, v w ∈ Q := fun ⟨l⟩ => by
    induction l with
    | nil => exact Q.one_mem
    | cons r l ih =>
      exact Q.mul_mem (subset_vonNeumannGenerate _ ⟨r + s, by omega, rfl⟩) ih
  exact ⟨A, ⟨fun a ha => Submodule.span_induction (fun _ ⟨w, hw⟩ => hw ▸ hvQ w) Q.zero_mem
      (fun _ _ _ _ => Q.add_mem) (fun z _ _ h => Q.toStarSubalgebra.smul_mem h z) ha,
    vonNeumannGenerate_mono fun _ ⟨r, hr, hT⟩ => hT ▸
      show jE r ∈ S by
        have : v ⟨[r - s]⟩ = jE r := by simp [v, tlEv, Nat.sub_add_cancel hr]
        exact this ▸ Submodule.subset_span ⟨⟨[r - s]⟩, rfl⟩⟩,
    fun w => Submodule.subset_span ⟨w, rfl⟩, rfl, hv1, hvm, hvs⟩

private theorem a4_index_lt_four_irr {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {N M : VonNeumannAlgebra H} {M₀ M₁ : VonNeumannAlgebra K}
    {Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] M₀.toStarSubalgebra} {Ω : K} {lam : ℝ}
    (hN : IsII1Factor N) (hM : IsII1Factor M) (τ : NormalFaithfulTracialState M)
    (hbc : IsStandardBasicConstruction N M M₀ M₁ Φ Ω lam) (hlt4 : lam < 4) :
    IsIrreducibleSubfactor N M := by
  refine ⟨hN, hM, hbc.2.1, fun x hxM hxN => ?_⟩
  have hno2 : ∀ p : Fin 2 → H →L[ℂ] H,
      (∀ i, p i ∈ M ∧ p i ∈ N.commutant ∧ p i ≠ 0 ∧ IsSelfAdjoint (p i) ∧ p i * p i = p i) →
      (∀ i j, i ≠ j → p i * p j = 0) → False := fun p hp ho => by
    have hinv := relComm_inv_trace_sum_le hN.1 hM.1 τ hbc p hp ho
    rw [Fin.sum_univ_two] at hinv
    let t (i : Fin 2) : ℝ := (τ.toFun ⟨p i, (hp i).1⟩).re
    have ht : ∀ i, 0 < t i := fun i => by
      let qi : M.toStarSubalgebra := ⟨p i, (hp i).1⟩
      have hsq : star qi * qi = qi := Subtype.ext (by
        change star (p i) * p i = p i; rw [(hp i).2.2.2.1.star_eq, (hp i).2.2.2.2])
      have hnn := τ.map_star_mul_self_nonneg qi; rw [hsq] at hnn
      exact lt_of_le_of_ne hnn.1 fun he => (hp i).2.2.1
        (congrArg Subtype.val (τ.eq_zero_of_map_star_mul_self qi
          (by rw [hsq]; exact Complex.ext he.symm hnn.2)))
    have hsum : t 0 + t 1 ≤ 1 := by
      have hSid : (p 0 + p 1) * (p 0 + p 1) = p 0 + p 1 := by
        rw [add_mul, mul_add, mul_add, (hp 0).2.2.2.2, (hp 1).2.2.2.2,
          ho 0 1 (by omega), ho 1 0 (by omega), add_zero, zero_add]
      have hnn := (trace_isPositive_nonneg τ
        (x := ⟨1 - (p 0 + p 1), M.sub_mem M.one_mem (M.add_mem (hp 0).1 (hp 1).1)⟩)
        (isPositive_proj_compl ((hp 0).2.2.2.1.add (hp 1).2.2.2.1) hSid).2).1
      rw [show (⟨1 - (p 0 + p 1), M.sub_mem M.one_mem (M.add_mem (hp 0).1 (hp 1).1)⟩ :
          M.toStarSubalgebra) = 1 - ⟨p 0, (hp 0).1⟩ - ⟨p 1, (hp 1).1⟩ from
          Subtype.ext (by change (1 : H →L[ℂ] H) - (p 0 + p 1) = 1 - p 0 - p 1; abel),
        map_sub, map_sub, τ.map_one, Complex.sub_re, Complex.sub_re, Complex.one_re] at hnn
      linarith
    have ht0 := ht 0; have ht1 := ht 1
    change (t 0)⁻¹ + (t 1)⁻¹ ≤ lam at hinv
    have h4 : 4 * (t 0 * t 1) ≤ ((t 0)⁻¹ + (t 1)⁻¹) * (t 0 + t 1) * (t 0 * t 1) := by
      have e : ((t 0)⁻¹ + (t 1)⁻¹) * (t 0 + t 1) * (t 0 * t 1) = (t 0 + t 1) ^ 2 := by
        field_simp [ht0.ne', ht1.ne']; ring
      rw [e]; nlinarith [sq_nonneg (t 0 - t 1)]
    have h4' : 4 ≤ ((t 0)⁻¹ + (t 1)⁻¹) * (t 0 + t 1) :=
      le_of_mul_le_mul_right h4 (mul_pos ht0 ht1)
    nlinarith [inv_pos.mpr ht0, inv_pos.mpr ht1]
  let A := vnaInter M N.commutant
  have h1ne : (1 : H →L[ℂ] H) ≠ 0 := fun h0 => zero_ne_one
    ((show (1 : M.toStarSubalgebra) = 0 from Subtype.ext h0) ▸ τ.map_one |>
      (trace_map_zero τ).symm.trans)
  exact minimal_proj_corner_eq_scalar A A.one_mem h1ne (IsSelfAdjoint.one (H →L[ℂ] H)) (mul_one 1)
    (fun f hf hfsa hfid _ _ => by
      by_contra h; push Not at h
      refine hno2 ![f, 1 - f] (fun i => by
        fin_cases i
        · exact ⟨hf.1, hf.2, h.1, hfsa, hfid⟩
        · exact ⟨M.sub_mem M.one_mem hf.1, N.commutant.sub_mem N.commutant.one_mem hf.2,
            sub_ne_zero.mpr (Ne.symm h.2), (IsSelfAdjoint.one (H →L[ℂ] H)).sub hfsa,
            by dsimp; rw [sub_mul, one_mul, mul_sub, mul_one, hfid, sub_self, sub_zero]⟩)
        fun i j hij => by
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · dsimp; rw [mul_sub, mul_one, hfid, sub_self]
          · dsimp; rw [sub_mul, one_mul, hfid, sub_self]
          · exact absurd rfl hij) ⟨hxM, hxN⟩ (one_mul x) (mul_one x)

private theorem jonesTower_irr_level0 {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N M : VonNeumannAlgebra H} {idx : ℝ} (hirr : IsIrreducibleSubfactor N M)
    (T0 : JonesTower N M idx) (h1 : 1 ≤ T0.centerDim 1) :
    (letI := T0.instNormed 0; letI := T0.instInner 0; letI := T0.instComplete 0
      ∀ y ∈ T0.higherRelativeCommutant 0, ∃ c : ℂ, y = c • (1 : T0.space 0 →L[ℂ] _)) ∧
    T0.centerDim 1 = 1 := by
  let _ := T0.instNormed 0; let _ := T0.instInner 0; let _ := T0.instComplete 0
  have hirrT0 : ∀ y ∈ T0.higherRelativeCommutant 0, ∃ c : ℂ, y = c • (1 : T0.space 0 →L[ℂ] _) :=
    fun y hy => by
      let x := T0.baseIso.symm ⟨y, hy.1⟩
      have hx : (T0.baseIso x).1 = y :=
        congrArg Subtype.val (T0.baseIso.apply_symm_apply ⟨y, hy.1⟩)
      have hxc : x.1 ∈ N.commutant := VonNeumannAlgebra.mem_commutant_iff.mpr fun u hu => by
        have hc := (VonNeumannAlgebra.mem_commutant_iff.mp hy.2) _
          ((T0.baseIso_mem_iff ⟨u, hirr.2.2.1 hu⟩).mp hu)
        have hm1 : (T0.baseIso (⟨u, hirr.2.2.1 hu⟩ * x)).1 = (T0.baseIso ⟨u, hirr.2.2.1 hu⟩).1 *
          y := by
          rw [map_mul]; change _ * (T0.baseIso x).1 = _; rw [hx]
        have hm2 : (T0.baseIso (x * ⟨u, hirr.2.2.1 hu⟩)).1 = y * (T0.baseIso ⟨u,
          hirr.2.2.1 hu⟩).1 := by
          rw [map_mul]; change (T0.baseIso x).1 * _ = _; rw [hx]
        exact congrArg Subtype.val (T0.baseIso.injective (Subtype.ext (hm1.trans (hc.trans
          hm2.symm))))
      obtain ⟨c, hc⟩ := hirr.2.2.2 x.1 x.2 hxc
      exact ⟨c, by rw [← hx, show x = c • 1 from Subtype.ext hc, map_smul, map_one]; rfl⟩
  refine ⟨hirrT0, ?_⟩
  let C := Subalgebra.center ℂ (T0.higherRelativeCommutant 0).toSubalgebra
  have : Nontrivial (T0.space 0) := by
    obtain ⟨u, v, huv⟩ := hirr.2.1.1.1
    by_contra hnt; rw [not_nontrivial_iff_subsingleton] at hnt
    have h10 : (1 : (T0.alg 0).toStarSubalgebra) = 0 :=
      Subtype.ext (ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _)
    have hm := congrArg (fun a : M.toStarSubalgebra => a.1 u - a.1 v)
      (T0.baseIso.injective ((map_one T0.baseIso).trans (h10.trans (map_zero T0.baseIso).symm)))
    exact huv (sub_eq_zero.mp (by simpa using hm))
  let fC : ℂ →ₗ[ℂ] C :=
    { toFun := fun z => z • 1
      map_add' := fun a b => add_smul a b 1
      map_smul' := fun a b => smul_assoc a b 1 }
  have hsurj : Function.Surjective fC := fun w => by
    obtain ⟨c, hc⟩ := hirrT0 w.1.1 w.1.2; exact ⟨c, Subtype.ext (Subtype.ext hc.symm)⟩
  have : FiniteDimensional ℂ C := Module.Finite.of_surjective fC hsurj
  exact le_antisymm ((LinearMap.finrank_le_finrank_of_surjective hsurj).trans_eq
    (Module.finrank_self ℂ)) h1

private theorem a4_bratteli_depth_three {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N M : VonNeumannAlgebra H} (hirr : IsIrreducibleSubfactor N M)
    (T0 : JonesTower N M (a4Phi ^ 2)) :
    (3 + Real.sqrt 5) / 2 ∈ IrreducibleDepthIndexSet 3 := by
  obtain ⟨hphi1, _, hphi, hphi_sq, hphi_val, _, _⟩ := a4Phi_props
  have hphi2_pos : 0 < a4Phi ^ 2 := sq_pos_of_pos hphi
  have hphi_ne : a4Phi ≠ 0 := hphi.ne'
  obtain ⟨_, hz0, hzbd, _, t, Λ, ht0, hΛ0irr, htpos, htΛ, hcol, hrefl⟩ :=
    tower_bratteli_package hirr.1.1 hirr.2.1.1 hirr.2.2.1 T0
  obtain ⟨hirrT0, hTz1⟩ := jonesTower_irr_level0 hirr T0 (hzbd 1).1
  let z0 : Fin (T0.centerDim 0) := ⟨0, by omega⟩
  let z1 : Fin (T0.centerDim 1) := ⟨0, by omega⟩
  have hsub1 : Subsingleton (Fin (T0.centerDim 1)) := Fin.subsingleton_iff_le_one.mpr (by omega)
  have ht1 : t 1 z1 = 1 := by
    have h := htΛ 0 z0
    rw [ht0 z0, Fintype.sum_subsingleton _ z1, hΛ0irr hirrT0 z0 z1, Nat.cast_one, one_mul] at h
    exact h.symm
  let lam := a4Phi ^ 2
  have hlam : 1 < lam ∧ lam < 3 := by
    dsimp [lam]; rw [hphi_val]
    have : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    exact ⟨by nlinarith [Real.sqrt_nonneg 5], by nlinarith [Real.sqrt_nonneg 5]⟩
  obtain ⟨ν0, _, hν0t, hν0Λ⟩ := hrefl 0
  obtain ⟨ν1, _, hν1t, hν1Λ⟩ := hrefl 1
  obtain ⟨ν2, hν2inj, hν2t, hν2Λ⟩ := hrefl 2
  let u0 : Fin (T0.centerDim 2) := ν0 z0
  have hu0t : t 2 u0 = lam⁻¹ := by rw [hν0t z0, ht0 z0, mul_one]
  have hu0_1 : ∀ u, 1 ≤ Λ 1 z1 u := fun u => by
    obtain ⟨s, hs⟩ := hcol 1 u; rwa [Subsingleton.elim s z1] at hs
  let w0 : Fin (T0.centerDim 3) := ν1 z1
  have hw0t : t 3 w0 = lam⁻¹ := by rw [hν1t z1, ht1, mul_one]
  have ht2_lb : ∀ u, (Λ 1 z1 u : ℝ) * lam⁻¹ ≤ t 2 u := fun u => by
    rw [htΛ 2 u, ← hw0t, ← hν1Λ z1 u]
    exact Finset.single_le_sum (f := fun w => (Λ 2 u w : ℝ) * t 3 w)
      (fun w _ => mul_nonneg (Nat.cast_nonneg _) (htpos 3 w).le) (Finset.mem_univ w0)
  have hsum2 : (∑ u : Fin (T0.centerDim 2), Λ 1 z1 u * Λ 1 z1 u : ℕ) ≤ 2 := by
    have h1 : (∑ u, (Λ 1 z1 u : ℝ) * (Λ 1 z1 u : ℝ)) * lam⁻¹ ≤ 1 := by
      rw [Finset.sum_mul, ← ht1, htΛ 1 z1]
      exact Finset.sum_le_sum fun u _ => by
        linarith [mul_le_mul_of_nonneg_left (ht2_lb u) (Nat.cast_nonneg (Λ 1 z1 u))]
    have hm := mul_le_mul_of_nonneg_right h1 hphi2_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hphi2_pos.ne', mul_one, one_mul] at hm
    have h4 : (∑ u : Fin (T0.centerDim 2), Λ 1 z1 u * Λ 1 z1 u : ℕ) < 3 :=
      (Nat.cast_lt (α := ℝ)).mp (by push_cast; exact lt_of_le_of_lt hm hlam.2)
    omega
  have hTz2 : T0.centerDim 2 = 2 := by
    have hle : T0.centerDim 2 ≤ 2 := by
      have hc : ∑ _u : Fin (T0.centerDim 2), 1 ≤ ∑ u, Λ 1 z1 u * Λ 1 z1 u :=
        Finset.sum_le_sum fun u _ => Nat.mul_le_mul (hu0_1 u) (hu0_1 u)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hc
      exact hc.trans hsum2
    have := (hzbd 2).1; by_contra hne
    have : Subsingleton (Fin (T0.centerDim 2)) := Fin.subsingleton_iff_le_one.mpr (by omega)
    have he := htΛ 1 z1
    rw [ht1, Fintype.sum_subsingleton _ u0, hν0Λ z0 z1, hΛ0irr hirrT0 z0 z1, Nat.cast_one,
      one_mul, hu0t] at he
    have hm : 1 * lam = lam⁻¹ * lam := congrArg (· * lam) he
    rw [one_mul, inv_mul_cancel₀ hphi2_pos.ne'] at hm; linarith [hlam.1]
  have hΛ1_eq : ∀ u, Λ 1 z1 u = 1 := fun u => by
    by_contra hne; have h2 : 2 ≤ Λ 1 z1 u := by have := hu0_1 u; omega
    have h4 : 4 ≤ ∑ u', Λ 1 z1 u' * Λ 1 z1 u' := le_trans (Nat.mul_le_mul h2 h2)
      (Finset.single_le_sum (f := fun u' => Λ 1 z1 u' * Λ 1 z1 u')
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ u))
    exact absurd (h4.trans hsum2) (by decide)
  obtain ⟨u1, hu10⟩ : ∃ u1 : Fin (T0.centerDim 2), u1 ≠ u0 :=
    ⟨if u0.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
      split_ifs <;> intro he <;> have := congrArg Fin.val he <;> dsimp at this <;> omega⟩
  have huniv2 : (Finset.univ : Finset (Fin (T0.centerDim 2))) = {u0, u1} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_pair hu10.symm, Finset.card_univ, Fintype.card_fin, hTz2])).symm
  have hu1t : t 2 u1 = a4Phi⁻¹ := by
    have he := htΛ 1 z1
    rw [ht1, huniv2, Finset.sum_pair hu10.symm, hΛ1_eq, hΛ1_eq, Nat.cast_one, one_mul,
      one_mul, hu0t] at he
    linarith [show 1 - lam⁻¹ = a4Phi⁻¹ by dsimp [lam]; field_simp [hphi_ne]; linarith [hphi_sq]]
  have hzero_of_sum : ∀ {n : ℕ} (s : Finset (Fin (T0.centerDim n))) (f : Fin (T0.centerDim n) → ℕ),
      ∑ x ∈ s, (f x : ℝ) * t n x = 0 → ∀ x ∈ s, f x = 0 := fun {n} s f h0 x hx => by
    have hle := (Finset.single_le_sum (f := fun y => (f y : ℝ) * t n y)
      (fun y _ => mul_nonneg (Nat.cast_nonneg _) (htpos n y).le) hx).trans_eq h0
    have : f x ≤ 0 := by exact_mod_cast nonpos_of_mul_nonpos_left hle (htpos n x)
    omega
  have hΛ2_u0 : ∀ w, w ≠ w0 → Λ 2 u0 w = 0 := fun w hw =>
    hzero_of_sum (Finset.univ.erase w0) (Λ 2 u0) (by
      have he := htΛ 2 u0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w0), hν1Λ z1 u0, hΛ1_eq, Nat.cast_one,
        one_mul, hw0t, hu0t] at he; linarith) w (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)
  have hp3_id : a4Phi⁻¹ - lam⁻¹ = (a4Phi ^ 3)⁻¹ := by
    dsimp [lam]; field_simp [hphi_ne]; nlinarith [hphi_sq]
  have hp3_mul : lam⁻¹ * a4Phi⁻¹ = (a4Phi ^ 3)⁻¹ := by dsimp [lam]; field_simp [hphi_ne]
  have hp3_pos : 0 < (a4Phi ^ 3)⁻¹ := by positivity
  have hrem3 : ∑ w ∈ Finset.univ.erase w0, (Λ 2 u1 w : ℝ) * t 3 w = (a4Phi ^ 3)⁻¹ := by
    have he := htΛ 2 u1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w0), hν1Λ z1 u1, hΛ1_eq, Nat.cast_one,
      one_mul, hw0t, hu1t] at he; linarith
  have hΛ2_u1_pos : ∀ w, w ≠ w0 → 1 ≤ Λ 2 u1 w := fun w hw => by
    obtain ⟨u, hu⟩ := hcol 2 w
    rcases Finset.mem_insert.mp (huniv2 ▸ Finset.mem_univ u) with rfl | h1
    · rw [hΛ2_u0 w hw] at hu; omega
    · rwa [Finset.mem_singleton.mp h1] at hu
  have hsum3 : ∑ w ∈ Finset.univ.erase w0, Λ 2 u1 w * Λ 2 u1 w ≤ 1 := by
    have h1 : (∑ w ∈ Finset.univ.erase w0, (Λ 2 u1 w : ℝ) * (Λ 2 u1 w : ℝ)) *
        (a4Phi ^ 3)⁻¹ ≤ (a4Phi ^ 3)⁻¹ := by
      rw [Finset.sum_mul]; conv_rhs => rw [← hrem3]
      refine Finset.sum_le_sum fun w _ => ?_
      have hlb : (Λ 2 u1 w : ℝ) * (a4Phi ^ 3)⁻¹ ≤ t 3 w := by
        rw [htΛ 3 w, ← hp3_mul, ← hu1t, ← hν2t u1, ← hν2Λ u1 w]
        exact Finset.single_le_sum (f := fun x => (Λ 3 w x : ℝ) * t 4 x)
          (fun x _ => mul_nonneg (Nat.cast_nonneg _) (htpos 4 x).le) (Finset.mem_univ (ν2 u1))
      exact (mul_assoc (Λ 2 u1 w : ℝ) (Λ 2 u1 w : ℝ) (a4Phi ^ 3)⁻¹).trans_le
        (mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg _))
    have h1' : (∑ w ∈ Finset.univ.erase w0, (Λ 2 u1 w : ℝ) * (Λ 2 u1 w : ℝ)) ≤ 1 :=
      le_of_mul_le_mul_right (by simpa only [one_mul] using h1) hp3_pos
    exact (Nat.cast_le (α := ℝ)).mp (by push_cast; exact h1')
  have her3_card : (Finset.univ.erase w0).card = 1 := by
    have hc : ∑ _w ∈ Finset.univ.erase w0, 1 ≤
        ∑ w ∈ Finset.univ.erase w0, Λ 2 u1 w * Λ 2 u1 w := Finset.sum_le_sum fun w hw =>
      Nat.mul_le_mul (hΛ2_u1_pos w (Finset.ne_of_mem_erase hw))
        (hΛ2_u1_pos w (Finset.ne_of_mem_erase hw))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hc
    have hne : (Finset.univ.erase w0).Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.sum_empty] at hrem3
      linarith
    have := hne.card_pos; omega
  have hTz3 : T0.centerDim 3 = 2 := by
    have := Finset.card_erase_of_mem (Finset.mem_univ w0)
    rw [Finset.card_univ, Fintype.card_fin, her3_card] at this; have := (hzbd 3).1; omega
  obtain ⟨w1, hw1eq⟩ := Finset.card_eq_one.mp her3_card
  have hw10 : w1 ≠ w0 := Finset.ne_of_mem_erase (hw1eq ▸ Finset.mem_singleton_self w1)
  have hΛ2_11 : Λ 2 u1 w1 = 1 := by
    rw [hw1eq, Finset.sum_singleton] at hsum3
    have h1 := hΛ2_u1_pos w1 hw10
    have h2 : Λ 2 u1 w1 ≤ Λ 2 u1 w1 * Λ 2 u1 w1 := Nat.le_mul_self _
    omega
  have hw1t : t 3 w1 = (a4Phi ^ 3)⁻¹ := by
    rw [hw1eq, Finset.sum_singleton, hΛ2_11, Nat.cast_one, one_mul] at hrem3; exact hrem3
  let x0 : Fin (T0.centerDim 4) := ν2 u0; let x1 : Fin (T0.centerDim 4) := ν2 u1
  have hx01 : x0 ≠ x1 := fun h => hu10 (hν2inj h.symm)
  let R : Finset (Fin (T0.centerDim 4)) := (Finset.univ.erase x0).erase x1
  have hsplit4 : ∀ f : Fin (T0.centerDim 4) → ℝ, ∑ x, f x = f x0 + f x1 + ∑ x ∈ R, f x := fun f =>
    by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ x0),
      ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hx01.symm, Finset.mem_univ x1⟩), add_assoc]
  have hR_w0 : ∀ x ∈ R, Λ 3 w0 x = 0 := hzero_of_sum R (Λ 3 w0) (by
    have he := htΛ 3 w0
    rw [hsplit4, hν2Λ, hν2Λ, hν1Λ, hν1Λ, hΛ1_eq, hΛ1_eq, hν2t, hν2t, hu0t, hu1t, hw0t] at he
    simp only [Nat.cast_one] at he
    linarith [show (1 : ℝ) * (lam⁻¹ * lam⁻¹) + 1 * (lam⁻¹ * a4Phi⁻¹) = lam⁻¹ by
      dsimp [lam]; field_simp [hphi_ne]; nlinarith [hphi_sq]])
  have hR_w1 : ∀ x ∈ R, Λ 3 w1 x = 0 := hzero_of_sum R (Λ 3 w1) (by
    have he := htΛ 3 w1
    rw [hsplit4, hν2Λ, hν2Λ, hΛ2_u0 w1 hw10, hΛ2_11, hν2t u1, hu1t, hp3_mul, hw1t] at he
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul] at he; linarith)
  have hRemp : R = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
    obtain ⟨w, hw⟩ := hcol 3 x
    by_cases h0 : w = w0
    · rw [h0, hR_w0 x hx] at hw; omega
    · have : w ∈ ({w1} : Finset _) := hw1eq ▸ Finset.mem_erase.mpr ⟨h0, Finset.mem_univ w⟩
      rw [Finset.mem_singleton.mp this, hR_w1 x hx] at hw; omega
  have hTz4 : T0.centerDim 4 = 2 := by
    have h1 : R.card = 0 := by rw [hRemp]; rfl
    have h2 := Finset.card_erase_of_mem (s := Finset.univ.erase x0)
      (Finset.mem_erase.mpr ⟨hx01.symm, Finset.mem_univ x1⟩)
    have h3 := Finset.card_erase_of_mem (Finset.mem_univ x0)
    rw [Finset.card_univ, Fintype.card_fin] at h3; change R.card = _ at h2
    have hge : 2 ≤ T0.centerDim 4 := by
      have := Fintype.card_le_of_injective ν2 hν2inj; simpa [hTz2] using this
    omega
  refine ⟨H, _, _, _, N, M, hirr,
    hphi_val ▸ hasJonesIndex_of_jonesTower hirr.1 hirr.2.1 hirr.2.2.1 T0,
    by omega, hirr.1, hirr.2.1, hirr.2.2.1, a4Phi ^ 2, T0,
    by change T0.centerDim 2 = T0.centerDim 4; rw [hTz2, hTz4], fun k hk1 hkl => ?_⟩
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · change T0.centerDim 0 ≠ T0.centerDim 2; omega
  · change T0.centerDim 1 ≠ T0.centerDim 3; omega

private theorem ce_l2_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N M : VonNeumannAlgebra H} (hNM : N ≤ M) (τ : NormalFaithfulTracialState M) {Ω : H}
    (hτ : ∀ u : M.toStarSubalgebra, τ.toFun u = inner ℂ Ω (u.1 Ω))
    (CE : M.toStarSubalgebra →ₗ[ℂ] N.toStarSubalgebra)
    (hCEtr : ∀ (x : M.toStarSubalgebra) (y : N.toStarSubalgebra),
      τ.toFun (⟨y.1, hNM y.2⟩ * ⟨(CE x).1, hNM (CE x).2⟩) = τ.toFun (⟨y.1, hNM y.2⟩ * x))
    (w : M.toStarSubalgebra) : ‖(CE w).1 Ω‖ ^ 2 ≤ ‖w.1 Ω‖ ^ 2 := by
  let c : M.toStarSubalgebra := ⟨(CE w).1, hNM (CE w).2⟩
  let r : M.toStarSubalgebra := w - c
  have hor : τ.toFun (star c * r) = 0 := by
    change τ.toFun (⟨(star (CE w)).1, hNM (star (CE w)).2⟩ * (w - c)) = 0
    rw [mul_sub, map_sub, hCEtr w (star (CE w)), sub_self]
  have hor' : τ.toFun (star r * c) = 0 := by
    have h := trace_map_star τ (star c * r)
    rwa [star_mul, star_star, hor, star_zero] at h
  have hexp : τ.toFun (star w * w) = τ.toFun (star r * r) + τ.toFun (star c * c) := by
    have hw : w = r + c := by dsimp only [r]; abel
    conv_lhs => rw [hw]
    rw [star_add, add_mul, mul_add, mul_add, map_add, map_add, map_add, hor, hor',
      add_zero, zero_add]
  have hsq : ∀ u : M.toStarSubalgebra, (τ.toFun (star u * u)).re = ‖u.1 Ω‖ ^ 2 := fun u => by
    rw [hτ]; change (inner ℂ Ω ((star u.1) (u.1 Ω))).re = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_re_eq_norm_sq]
  have hr := congrArg Complex.re hexp
  rw [Complex.add_re, hsq, hsq, hsq] at hr; linarith [sq_nonneg ‖r.1 Ω‖]

private theorem proj_sandwich_l2_le {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} (τ : NormalFaithfulTracialState M) {Ω : H}
    (hτ : ∀ u : M.toStarSubalgebra, τ.toFun u = inner ℂ Ω (u.1 Ω))
    {e : H →L[ℂ] H} (heM : e ∈ M) (hesa : IsSelfAdjoint e) (heid : e * e = e)
    (w : M.toStarSubalgebra) : ‖(e * w.1 * e) Ω‖ ≤ ‖w.1 Ω‖ := by
  have hsq : ∀ u : M.toStarSubalgebra, (τ.toFun (star u * u)).re = ‖u.1 Ω‖ ^ 2 := fun u => by
    rw [hτ]; change (inner ℂ Ω ((star u.1) (u.1 Ω))).re = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_re_eq_norm_sq]
  have hp : ∀ u : H, ‖e u‖ ≤ ‖u‖ := fun u => le_of_sq_le_sq (by
    have ho : inner ℂ (e u) (u - e u) = 0 := by
      rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, hesa.star_eq, ← clm_mul_apply, heid, sub_self]
    let u1 := e u; let u2 := u - u1
    have ho' : inner ℂ u2 u1 = 0 := by rw [← inner_conj_symm, ho, map_zero]
    have h : ‖u‖ ^ 2 = ‖u1‖ ^ 2 + ‖u2‖ ^ 2 := by
      conv_lhs => rw [show u = u1 + u2 by dsimp only [u2]; abel]
      rw [← inner_self_re_eq_norm_sq, inner_add_left, inner_add_right u1 u1 u2,
        inner_add_right u2 u1 u2, ho, ho', add_zero, zero_add, Complex.add_re,
        inner_self_re_eq_norm_sq, inner_self_re_eq_norm_sq]
    nlinarith [sq_nonneg ‖u2‖]) (norm_nonneg _)
  let eS : M.toStarSubalgebra := ⟨e, heM⟩
  have heS : star eS = eS := Subtype.ext hesa.star_eq
  have hst_eq : ∀ u : M.toStarSubalgebra, ‖(star u).1 Ω‖ ^ 2 = ‖u.1 Ω‖ ^ 2 := fun u => by
    have h := congrArg Complex.re (τ.map_mul_comm (star u) u)
    have h2 := hsq (star u); rw [star_star] at h2
    exact h2.symm.trans (h.symm.trans (hsq u))
  refine (hp _).trans (le_of_sq_le_sq ?_ (norm_nonneg _))
  have e1 : ‖(w * eS).1 Ω‖ ^ 2 = ‖(eS * star w).1 Ω‖ ^ 2 := by
    rw [← hst_eq (w * eS), star_mul, heS]
  exact e1.trans_le (((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (hp ((star w).1 Ω))).trans_eq (hst_eq w))

private theorem ce_proj_l2_le {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q2 Q1 Q0 : VonNeumannAlgebra H} (h21 : Q2 ≤ Q1) (h10 : Q1 ≤ Q0)
    (τ : NormalFaithfulTracialState Q0) {Ω : H}
    (hτ : ∀ u : Q0.toStarSubalgebra, τ.toFun u = inner ℂ Ω (u.1 Ω))
    {e : H →L[ℂ] H} (he0 : e ∈ Q0) (hesa : IsSelfAdjoint e) (heid : e * e = e)
    (hcm : ∀ y ∈ Q2, e * y = y * e) {r : ℝ} (hr1 : r ≤ 1)
    (hmk : ∀ (x : H →L[ℂ] H) (hx : x ∈ Q1),
      τ.toFun ⟨x * e, Q0.mul_mem (h10 hx) he0⟩ = (r : ℂ) * τ.toFun ⟨x, h10 hx⟩)
    (CE : Q1.toStarSubalgebra →ₗ[ℂ] Q2.toStarSubalgebra)
    (hCEtr : ∀ (x : Q1.toStarSubalgebra) (y : Q2.toStarSubalgebra),
      (restrictTrace h10 τ).toFun (⟨y.1, h21 y.2⟩ * ⟨(CE x).1, h21 (CE x).2⟩) =
        (restrictTrace h10 τ).toFun (⟨y.1, h21 y.2⟩ * x))
    (w : Q1.toStarSubalgebra) : ‖((CE w).1 * e) Ω‖ ≤ ‖w.1 Ω‖ := by
  have h20 : Q2 ≤ Q0 := h21.trans h10
  have hsq : ∀ u : Q0.toStarSubalgebra, (τ.toFun (star u * u)).re = ‖u.1 Ω‖ ^ 2 := fun u => by
    rw [hτ]; change (inner ℂ Ω ((star u.1) (u.1 Ω))).re = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_re_eq_norm_sq]
  refine le_of_sq_le_sq (le_trans ?_
    (ce_l2_le h21 (restrictTrace h10 τ) (fun u => hτ ⟨u.1, h10 u.2⟩) CE hCEtr w)) (norm_nonneg _)
  let c := CE w
  let ceS : Q0.toStarSubalgebra := ⟨c.1 * e, Q0.mul_mem (h20 c.2) he0⟩
  let ccS : Q0.toStarSubalgebra := ⟨star c.1 * c.1, h20 (Q2.mul_mem (Q2.star_mem' c.2) c.2)⟩
  have h1 : star ceS * ceS = ccS * ⟨e, he0⟩ := Subtype.ext (by
    change star (c.1 * e) * (c.1 * e) = star c.1 * c.1 * e
    rw [star_mul, hesa.star_eq, mul_assoc e (star c.1) (c.1 * e), ← mul_assoc (star c.1) c.1 e,
      ← mul_assoc e (star c.1 * c.1) e, hcm _ (Q2.mul_mem (Q2.star_mem' c.2) c.2),
      mul_assoc, heid])
  have h2 := congrArg Complex.re (hmk (star c.1 * c.1) (h21 (Q2.mul_mem (Q2.star_mem' c.2) c.2)))
  have h3 : (τ.toFun ccS).re = ‖c.1 Ω‖ ^ 2 := hsq ⟨c.1, h20 c.2⟩
  have h4 : ‖ceS.1 Ω‖ ^ 2 = r * ‖c.1 Ω‖ ^ 2 := by
    rw [← hsq ceS, h1]; change (τ.toFun ⟨star c.1 * c.1 * e, _⟩).re = _
    rw [h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact congrArg (r * ·) h3
  exact h4.trans_le (mul_le_of_le_one_left (sq_nonneg _) hr1)

private theorem ce_eq_of_proj_sandwich {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q2 Q1 Q0 : VonNeumannAlgebra H} (h21 : Q2 ≤ Q1) (h10 : Q1 ≤ Q0)
    (τ : NormalFaithfulTracialState Q0)
    {e : H →L[ℂ] H} (he0 : e ∈ Q0) (heid : e * e = e) (hcm : ∀ z ∈ Q2, e * z = z * e)
    {ci : ℂ} (hci0 : ci ≠ 0)
    (hmk : ∀ (x : H →L[ℂ] H) (hx : x ∈ Q1),
      τ.toFun ⟨x * e, Q0.mul_mem (h10 hx) he0⟩ = ci * τ.toFun ⟨x, h10 hx⟩)
    (CE : Q1.toStarSubalgebra →ₗ[ℂ] Q2.toStarSubalgebra)
    (hCEtr : ∀ (x : Q1.toStarSubalgebra) (z : Q2.toStarSubalgebra),
      (restrictTrace h10 τ).toFun (⟨z.1, h21 z.2⟩ * ⟨(CE x).1, h21 (CE x).2⟩) =
        (restrictTrace h10 τ).toFun (⟨z.1, h21 z.2⟩ * x))
    {a y : H →L[ℂ] H} (ha : a ∈ Q1) (hy : y ∈ Q2) (hye : e * a * e = y * e) :
    e * a * e = (CE ⟨a, ha⟩).1 * e := by
  have h20 : Q2 ≤ Q0 := h21.trans h10
  let τ1 := restrictTrace h10 τ
  let ca := CE ⟨a, ha⟩
  let d : Q2.toStarSubalgebra := ⟨y, hy⟩ - ca
  suffices d = 0 by
    have : y = ca.1 := sub_eq_zero.mp (congrArg Subtype.val this)
    rw [hye, this]
  refine (restrictTrace h21 τ1).eq_zero_of_map_star_mul_self d ?_
  have htr_z : ∀ z : Q2.toStarSubalgebra,
      τ1.toFun (⟨z.1, h21 z.2⟩ * ⟨y, h21 hy⟩) =
      τ1.toFun (⟨z.1, h21 z.2⟩ * ⟨ca.1, h21 ca.2⟩) := fun z => by
    rw [hCEtr]; refine mul_left_cancel₀ hci0 ?_
    change ci * τ.toFun ⟨z.1 * y, Q0.mul_mem (h20 z.2) (h20 hy)⟩ =
      ci * τ.toFun ⟨z.1 * a, Q0.mul_mem (h20 z.2) (h10 ha)⟩
    rw [← hmk (z.1 * y) (Q1.mul_mem (h21 z.2) (h21 hy)),
      ← hmk (z.1 * a) (Q1.mul_mem (h21 z.2) ha)]
    have e1 : z.1 * y * e = e * (z.1 * a * e) :=
      calc z.1 * y * e = z.1 * (e * a * e) := by rw [mul_assoc, hye]
        _ = (z.1 * e) * (a * e) := by simp only [mul_assoc]
        _ = e * (z.1 * a * e) := by rw [← hcm z.1 z.2]; simp only [mul_assoc]
    have e2 : z.1 * a * e * e = z.1 * a * e := by rw [mul_assoc, heid]
    have hzae : z.1 * a * e ∈ Q0 := Q0.mul_mem (Q0.mul_mem (h20 z.2) (h10 ha)) he0
    exact (congrArg τ.toFun (Subtype.ext e1)).trans
      ((τ.map_mul_comm ⟨e, he0⟩ ⟨z.1 * a * e, hzae⟩).trans
        (congrArg τ.toFun (Subtype.ext e2)))
  change τ1.toFun (⟨(star d).1, h21 (star d).2⟩ * (⟨y, h21 hy⟩ - ⟨ca.1, h21 ca.2⟩)) = 0
  rw [mul_sub, map_sub, htr_z (star d), sub_self]

private theorem ce_l2_extend {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q2 Q1 Q0 : VonNeumannAlgebra H} (h21 : Q2 ≤ Q1) (h10 : Q1 ≤ Q0)
    (τ : NormalFaithfulTracialState Q0) {Ω : H}
    (hτ : ∀ u : Q0.toStarSubalgebra, τ.toFun u = inner ℂ Ω (u.1 Ω))
    {e : H →L[ℂ] H} (he0 : e ∈ Q0) (hesa : IsSelfAdjoint e) (heid : e * e = e)
    (hcm : ∀ z ∈ Q2, e * z = z * e) {r : ℝ} (hr1 : r ≤ 1)
    (hmk : ∀ (x : H →L[ℂ] H) (hx : x ∈ Q1),
      τ.toFun ⟨x * e, Q0.mul_mem (h10 hx) he0⟩ = (r : ℂ) * τ.toFun ⟨x, h10 hx⟩)
    (CE : Q1.toStarSubalgebra →ₗ[ℂ] Q2.toStarSubalgebra)
    (hCEtr : ∀ (x : Q1.toStarSubalgebra) (z : Q2.toStarSubalgebra),
      (restrictTrace h10 τ).toFun (⟨z.1, h21 z.2⟩ * ⟨(CE x).1, h21 (CE x).2⟩) =
        (restrictTrace h10 τ).toFun (⟨z.1, h21 z.2⟩ * x))
    (A1 : StarSubalgebra ℂ (H →L[ℂ] H))
    (hA1 : (∀ a ∈ A1, a ∈ Q1) ∧ Q1 ≤ vonNeumannGenerate (A1 : Set (H →L[ℂ] H)))
    (hA_eq : ∀ (a : H →L[ℂ] H) (ha : a ∈ A1), e * a * e = (CE ⟨a, hA1.1 a ha⟩).1 * e)
    {x : H →L[ℂ] H} (hx : x ∈ Q1) : e * x * e = (CE ⟨x, hx⟩).1 * e := by
  have h20 : Q2 ≤ Q0 := h21.trans h10
  have hsq : ∀ u : Q0.toStarSubalgebra, (τ.toFun (star u * u)).re = ‖u.1 Ω‖ ^ 2 := fun u => by
    rw [hτ]; change (inner ℂ Ω ((star u.1) (u.1 Ω))).re = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_re_eq_norm_sq]
  let τ1 := restrictTrace h10 τ
  let D : Q0.toStarSubalgebra :=
    ⟨e * x * e - (CE ⟨x, hx⟩).1 * e, Q0.sub_mem
      (Q0.mul_mem (Q0.mul_mem he0 (h10 hx)) he0) (Q0.mul_mem (h20 (CE ⟨x, hx⟩).2) he0)⟩
  suffices D = 0 from sub_eq_zero.mp (congrArg Subtype.val this)
  refine τ.eq_zero_of_map_star_mul_self D (Complex.ext (le_antisymm
    (le_of_forall_pos_le_add fun ε hε => ?_) (τ.map_star_mul_self_nonneg D).1)
    (τ.map_star_mul_self_nonneg D).2)
  rw [Complex.zero_re, zero_add, hsq D]
  obtain ⟨a, ha, hlt⟩ := trace_starSubalgebra_L2_approx Q1 τ1 A1 hA1.1 hA1.2 ⟨x, hx⟩
    (show 0 < (Real.sqrt ε / 2) ^ 2 by positivity)
  let w : Q1.toStarSubalgebra := ⟨x, hx⟩ - ⟨a, hA1.1 a ha⟩
  have hw : ‖w.1 Ω‖ ≤ Real.sqrt ε / 2 := le_of_sq_le_sq
    ((hsq ⟨w.1, h10 w.2⟩).symm.trans_le hlt.le) (by positivity)
  have hDe : D.1 = e * w.1 * e - (CE w).1 * e := by
    have hce : (CE w).1 = (CE ⟨x, hx⟩).1 - (CE ⟨a, hA1.1 a ha⟩).1 :=
      congrArg Subtype.val (map_sub CE ⟨x, hx⟩ ⟨a, hA1.1 a ha⟩)
    change e * x * e - (CE ⟨x, hx⟩).1 * e = e * (x - a) * e - (CE w).1 * e
    rw [hce, mul_sub, sub_mul, sub_mul, hA_eq a ha]; abel
  have hDn : ‖D.1 Ω‖ ≤ Real.sqrt ε := by
    rw [hDe, sub_apply]
    linarith [norm_sub_le ((e * w.1 * e) Ω) (((CE w).1 * e) Ω),
      proj_sandwich_l2_le τ hτ he0 hesa heid ⟨w.1, h10 w.2⟩,
      ce_proj_l2_le h21 h10 τ hτ he0 hesa heid hcm hr1 hmk CE hCEtr w]
  exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg ε)).mpr hDn).trans_eq (Real.sq_sqrt hε.le)

private theorem a4_jw_cover {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q1 Q0 : VonNeumannAlgebra H} (h10 : Q1 ≤ Q0) (τ : NormalFaithfulTracialState Q0)
    (jE : ℕ → H →L[ℂ] H) (hsa : ∀ r, IsSelfAdjoint (jE r)) (hid : ∀ r, jE r * jE r = jE r)
    (hcm13 : jE 1 * jE 3 = jE 3 * jE 1)
    (hbr : ∀ r, jE (r + 1) * jE r * jE (r + 1) = ((a4Phi : ℂ) ^ 2)⁻¹ • jE (r + 1))
    (hE1 : ∀ r, 1 ≤ r → jE r ∈ Q1)
    (hrmk : ∀ k u, (∀ r ∈ u, r < k) →
      let g : ℕ → Q0.toStarSubalgebra := fun r => ⟨jE (r + 1), h10 (hE1 (r + 1) (by omega))⟩
      τ.toFun (tlEv g u * g k) = ((a4Phi : ℂ) ^ 2)⁻¹ * τ.toFun (tlEv g u)) :
    ∃ (m : ℕ) (w : Fin m → H →L[ℂ] H),
      (∀ c, w c ∈ Q1) ∧ ∑ c, w c * jE 0 * star (w c) = 1 := by
  obtain ⟨_, _, hphi, _, _, hphiC_sq, hphiC0⟩ := a4Phi_props
  let ci : ℂ := ((a4Phi : ℂ) ^ 2)⁻¹
  let g : ℕ → Q0.toStarSubalgebra := fun r => ⟨jE (r + 1), h10 (hE1 (r + 1) (by omega))⟩
  have hmk1 : ∀ k (x : Q0.toStarSubalgebra),
      x ∈ Submodule.span ℂ {y | ∃ u, (∀ r ∈ u, r < k) ∧ y = tlEv g u} →
      τ.toFun (x * g k) = ci * τ.toFun x := fun k x hx =>
    Submodule.span_induction (p := fun x _ => τ.toFun (x * g k) = ci * τ.toFun x)
      (by rintro _ ⟨u, hu, rfl⟩; exact hrmk k u hu)
      (by rw [zero_mul, trace_map_zero, mul_zero])
      (fun a b _ _ ha hb => by rw [add_mul, map_add, map_add, ha, hb, mul_add])
      (fun z a _ ha => by
        rw [smul_mul_assoc, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ha, mul_left_comm]) hx
  have hsp_1 : ∀ k, (1 : Q0.toStarSubalgebra) ∈
      Submodule.span ℂ {y | ∃ u, (∀ r ∈ u, r < k) ∧ y = tlEv g u} := fun _ =>
    Submodule.subset_span ⟨[], by simp, rfl⟩
  have hsp_g : ∀ k r, r < k → g r ∈
      Submodule.span ℂ {y | ∃ u, (∀ r ∈ u, r < k) ∧ y = tlEv g u} := fun _ r hr =>
    Submodule.subset_span ⟨[r], by simpa using hr, (mul_one (g r)).symm⟩
  have hsp_mul : ∀ k {a b},
      a ∈ Submodule.span ℂ {y | ∃ u, (∀ r ∈ u, r < k) ∧ y = tlEv g u} →
      b ∈ Submodule.span ℂ {y | ∃ u, (∀ r ∈ u, r < k) ∧ y = tlEv g u} →
      a * b ∈ Submodule.span ℂ {y | ∃ u, (∀ r ∈ u, r < k) ∧ y = tlEv g u} := fun k {a b} ha hb =>
    Submodule.span_induction
      (p := fun a _ => a * b ∈ Submodule.span ℂ {y | ∃ u, (∀ r ∈ u, r < k) ∧ y = tlEv g u})
      (by rintro _ ⟨u, hu, rfl⟩
          exact Submodule.span_induction
            (p := fun b _ => tlEv g u * b ∈
              Submodule.span ℂ {y | ∃ u, (∀ r ∈ u, r < k) ∧ y = tlEv g u})
            (by rintro _ ⟨v, hv, rfl⟩; exact Submodule.subset_span ⟨u ++ v,
                fun r hr => (List.mem_append.mp hr).elim (hu r) (hv r),
                by simp [tlEv, List.map_append, List.prod_append]⟩)
            (by rw [mul_zero]; exact Submodule.zero_mem _)
            (fun x y _ _ hx hy => by rw [mul_add]; exact Submodule.add_mem _ hx hy)
            (fun z x _ hx => by rw [mul_smul_comm]; exact Submodule.smul_mem _ z hx) hb)
      (by rw [zero_mul]; exact Submodule.zero_mem _)
      (fun x y _ _ hx hy => by rw [add_mul]; exact Submodule.add_mem _ hx hy)
      (fun z x _ hx => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ z hx) ha
  let e1 := jE 1; let e2 := jE 2; let e3 := jE 3
  let m1 : H →L[ℂ] H := 1 - e1; let q1 := (a4Phi : ℂ) • (m1 * e2 * m1)
  let p3 := m1 - q1; let q2 := ((a4Phi : ℂ) ^ 2) • (p3 * e3 * p3)
  have hp2 : (a4Phi : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hphiC0
  have alg1 : 1 - ci = (a4Phi : ℂ)⁻¹ := by
    dsimp [ci]; field_simp [hphiC0]; linear_combination hphiC_sq
  have alg2 : 1 - (a4Phi : ℂ) * ci = ci := by
    dsimp [ci]; field_simp [hphiC0]; linear_combination hphiC_sq
  have hm1_sa : IsSelfAdjoint m1 := (IsSelfAdjoint.one (H →L[ℂ] H)).sub (hsa 1)
  have hm1_id : m1 * m1 = m1 := by
    dsimp only [m1]; rw [sub_mul, one_mul, mul_sub, mul_one, hid]; abel
  have hq1_sa : IsSelfAdjoint q1 := by
    dsimp only [q1]; rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal,
      star_mul, star_mul, hm1_sa.star_eq, (hsa 2).star_eq, mul_assoc]
  have hq1_id : q1 * q1 = q1 := by
    have h : e2 * m1 * e2 = (a4Phi : ℂ)⁻¹ • e2 := by
      dsimp only [m1]; rw [mul_sub, mul_one, sub_mul, hid, hbr 1, ← alg1, sub_smul, one_smul]
    have hm : m1 * e2 * m1 * (m1 * e2 * m1) = (a4Phi : ℂ)⁻¹ • (m1 * e2 * m1) :=
      calc m1 * e2 * m1 * (m1 * e2 * m1)
          = m1 * e2 * (m1 * m1) * e2 * m1 := by simp only [mul_assoc]
        _ = m1 * (e2 * m1 * e2) * m1 := by rw [hm1_id]; simp only [mul_assoc]
        _ = (a4Phi : ℂ)⁻¹ • (m1 * e2 * m1) := by rw [h, mul_smul_comm, smul_mul_assoc]
    dsimp only [q1]; rw [smul_mul_smul_comm, hm, smul_smul, mul_assoc,
      mul_inv_cancel₀ hphiC0, mul_one]
  have hm1q1 : m1 * q1 = q1 ∧ q1 * m1 = q1 :=
    ⟨by dsimp only [q1]; rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, hm1_id],
     by dsimp only [q1]; rw [smul_mul_assoc, mul_assoc, hm1_id]⟩
  have hp3_sa : IsSelfAdjoint p3 := hm1_sa.sub hq1_sa
  have hp3_id : p3 * p3 = p3 := by
    rw [show p3 * p3 = m1 * m1 - m1 * q1 - q1 * m1 + q1 * q1 by
      dsimp only [p3]; rw [sub_mul m1 q1, mul_sub m1 m1 q1, mul_sub q1 m1 q1]; abel,
      hm1_id, hq1_id, hm1q1.1, hm1q1.2]; dsimp only [p3]; abel
  have hm1e3 : m1 * e3 = e3 * m1 := by
    dsimp only [m1]; rw [sub_mul, one_mul, mul_sub, mul_one, hcm13]
  have hq2_sa : IsSelfAdjoint q2 := by
    dsimp only [q2]; rw [IsSelfAdjoint, star_smul, star_pow, Complex.star_def, Complex.conj_ofReal,
      star_mul, star_mul, hp3_sa.star_eq, (hsa 3).star_eq, mul_assoc]
  have hq2_id : q2 * q2 = q2 := by
    have he3 : e3 * p3 * e3 = ci • (m1 * e3) := by
      have h : e3 * (m1 * e2 * m1) * e3 = ci • (m1 * e3) :=
        calc e3 * (m1 * e2 * m1) * e3
            = (e3 * m1) * e2 * (m1 * e3) := by simp only [mul_assoc]
          _ = (m1 * e3) * e2 * (e3 * m1) := by rw [← hm1e3, hm1e3]
          _ = m1 * (e3 * e2 * e3) * m1 := by simp only [mul_assoc]
          _ = ci • (m1 * e3) := by
              rw [hbr 2, mul_smul_comm, smul_mul_assoc, mul_assoc, ← hm1e3,
                ← mul_assoc, hm1_id]
      have h0 : e3 * m1 * e3 = m1 * e3 := by rw [← hm1e3, mul_assoc, hid]
      dsimp only [p3, q1]
      rw [mul_sub, sub_mul, h0, mul_smul_comm, smul_mul_assoc, h, smul_smul]
      conv_rhs => rw [← alg2]
      rw [sub_smul, one_smul]
    have hp3m1 : p3 * m1 = p3 := by dsimp only [p3]; rw [sub_mul m1 q1 m1, hm1_id, hm1q1.2]
    have hm : p3 * e3 * p3 * (p3 * e3 * p3) = ci • (p3 * e3 * p3) :=
      calc p3 * e3 * p3 * (p3 * e3 * p3)
          = p3 * e3 * (p3 * p3) * e3 * p3 := by simp only [mul_assoc]
        _ = p3 * (e3 * p3 * e3) * p3 := by rw [hp3_id]; simp only [mul_assoc]
        _ = ci • (p3 * e3 * p3) := by
            rw [he3, mul_smul_comm, smul_mul_assoc, ← mul_assoc p3 m1, hp3m1]
    dsimp only [q2]; rw [smul_mul_smul_comm, hm, smul_smul]
    dsimp only [ci]; rw [mul_assoc, mul_inv_cancel₀ hp2, mul_one]
  have he1Q : e1 ∈ Q1 := hE1 1 le_rfl
  have he2Q : e2 ∈ Q1 := hE1 2 (by omega)
  have he3Q : e3 ∈ Q1 := hE1 3 (by omega)
  have hm1Q : m1 ∈ Q1 := Q1.sub_mem Q1.one_mem he1Q
  have hq1Q : q1 ∈ Q1 := Q1.toStarSubalgebra.smul_mem (Q1.mul_mem (Q1.mul_mem hm1Q he2Q) hm1Q) _
  have hp3Q : p3 ∈ Q1 := Q1.sub_mem hm1Q hq1Q
  have hq2Q : q2 ∈ Q1 := Q1.toStarSubalgebra.smul_mem (Q1.mul_mem (Q1.mul_mem hp3Q he3Q) hp3Q) _
  let m1S : Q0.toStarSubalgebra := 1 - g 0
  let p3S : Q0.toStarSubalgebra := m1S - (a4Phi : ℂ) • (m1S * g 1 * m1S)
  have htr_m1 : τ.toFun m1S = (a4Phi : ℂ)⁻¹ := by
    have h0 := hmk1 0 1 (hsp_1 0); rw [one_mul, τ.map_one, mul_one] at h0
    rw [map_sub, τ.map_one, h0, alg1]
  have htr_q1 : τ.toFun ⟨q1, h10 hq1Q⟩ = ci := by
    have h : (⟨q1, h10 hq1Q⟩ : Q0.toStarSubalgebra) = (a4Phi : ℂ) • (m1S * g 1 * m1S) := rfl
    have hidS : m1S * m1S = m1S := Subtype.ext hm1_id
    rw [h, map_smul, smul_eq_mul, τ.map_mul_comm, ← mul_assoc, hidS,
      hmk1 1 m1S (Submodule.sub_mem _ (hsp_1 1) (hsp_g 1 0 (by omega))), htr_m1]
    dsimp [ci]; field_simp [hphiC0]
  have htr_p3 : τ.toFun p3S = ((a4Phi : ℂ) ^ 3)⁻¹ := by
    change τ.toFun (m1S - ⟨q1, h10 hq1Q⟩) = _
    rw [map_sub, htr_m1, htr_q1]; dsimp [ci]; field_simp [hphiC0]; linear_combination hphiC_sq
  have hq2_eq : q2 = p3 := by
    have htr_q2 : τ.toFun ⟨q2, h10 hq2Q⟩ = ((a4Phi : ℂ) ^ 3)⁻¹ := by
      have h : (⟨q2, h10 hq2Q⟩ : Q0.toStarSubalgebra) =
          ((a4Phi : ℂ) ^ 2) • (p3S * g 2 * p3S) := rfl
      have hidS : p3S * p3S = p3S := Subtype.ext hp3_id
      have hm2 := Submodule.sub_mem _ (hsp_1 2) (hsp_g 2 0 (by omega))
      have hp2s : p3S ∈ Submodule.span ℂ {y | ∃ u, (∀ r ∈ u, r < 2) ∧ y = tlEv g u} :=
        Submodule.sub_mem _ hm2 (Submodule.smul_mem _ _
          (hsp_mul 2 (hsp_mul 2 hm2 (hsp_g 2 1 (by omega))) hm2))
      rw [h, map_smul, smul_eq_mul, τ.map_mul_comm, ← mul_assoc, hidS, hmk1 2 p3S hp2s, htr_p3]
      dsimp [ci]; field_simp [hphiC0]
    let d : Q0.toStarSubalgebra := p3S - ⟨q2, h10 hq2Q⟩
    have hd2 : star d * d = d := Subtype.ext (by
      have h1 : p3 * q2 = q2 := by
        dsimp only [q2]; rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, hp3_id]
      have h2 : q2 * p3 = q2 := by dsimp only [q2]; rw [smul_mul_assoc, mul_assoc, hp3_id]
      have hst : (star d).1 = p3 - q2 := (hp3_sa.sub hq2_sa).star_eq
      change (star d).1 * (p3 - q2) = p3 - q2
      rw [hst, sub_mul p3 q2, mul_sub p3 p3 q2, mul_sub q2 p3 q2, hp3_id, hq2_id, h1, h2]; abel)
    exact (sub_eq_zero.mp (congrArg Subtype.val (τ.eq_zero_of_map_star_mul_self d
      (by rw [hd2, map_sub, htr_p3, htr_q2, sub_self])))).symm
  let w : Fin 3 → H →L[ℂ] H := ![(a4Phi : ℂ) • e1,
    ((a4Phi ^ 2 * Real.sqrt a4Phi : ℝ) : ℂ) • (m1 * e2 * e1),
    ((a4Phi : ℂ) ^ 4) • (p3 * e3 * e2 * e1)]
  refine ⟨3, w, fun c => by
    fin_cases c
    · exact Q1.toStarSubalgebra.smul_mem he1Q _
    · exact Q1.toStarSubalgebra.smul_mem (Q1.mul_mem (Q1.mul_mem hm1Q he2Q) he1Q) _
    · exact Q1.toStarSubalgebra.smul_mem
        (Q1.mul_mem (Q1.mul_mem (Q1.mul_mem hp3Q he3Q) he2Q) he1Q) _, ?_⟩
  rw [Fin.sum_univ_three]; dsimp only [w, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have t0 : (a4Phi : ℂ) • e1 * jE 0 * star ((a4Phi : ℂ) • e1) = e1 := by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, (hsa 1).star_eq,
      smul_mul_assoc, smul_mul_smul_comm]
    change ((a4Phi : ℂ) * (a4Phi : ℂ)) • (jE 1 * jE 0 * jE 1) = jE 1
    rw [hbr 0, smul_smul]; field_simp [hphiC0]; exact one_smul ℂ e1
  have t1 : ((a4Phi ^ 2 * Real.sqrt a4Phi : ℝ) : ℂ) • (m1 * e2 * e1) * jE 0 *
      star (((a4Phi ^ 2 * Real.sqrt a4Phi : ℝ) : ℂ) • (m1 * e2 * e1)) = q1 := by
    have hst : star (m1 * e2 * e1) = e1 * (e2 * m1) := by
      rw [star_mul, star_mul, (hsa 1).star_eq, (hsa 2).star_eq, hm1_sa.star_eq]
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, hst, smul_mul_assoc, smul_mul_smul_comm]
    have hm : m1 * e2 * e1 * jE 0 * (e1 * (e2 * m1)) = (ci * ci) • (m1 * e2 * m1) := by
      have b0 : e1 * jE 0 * e1 = ci • e1 := hbr 0
      have b1 : e2 * e1 * e2 = ci • e2 := hbr 1
      calc m1 * e2 * e1 * jE 0 * (e1 * (e2 * m1))
          = m1 * e2 * (e1 * jE 0 * e1) * e2 * m1 := by simp only [mul_assoc]
        _ = ci • (m1 * (e2 * e1 * e2) * m1) := by
            rw [b0]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = (ci * ci) • (m1 * e2 * m1) := by
            rw [b1, mul_smul_comm, smul_mul_assoc, smul_smul]
    rw [hm, smul_smul]; refine congrArg (· • (m1 * e2 * m1)) ?_
    dsimp only [ci]
    rw [← Complex.ofReal_mul, show a4Phi ^ 2 * Real.sqrt a4Phi * (a4Phi ^ 2 * Real.sqrt a4Phi) =
      a4Phi ^ 5 by nlinarith [Real.mul_self_sqrt hphi.le, sq_nonneg a4Phi]]
    push_cast; field_simp [hphiC0]
  have t2 : ((a4Phi : ℂ) ^ 4) • (p3 * e3 * e2 * e1) * jE 0 *
      star (((a4Phi : ℂ) ^ 4) • (p3 * e3 * e2 * e1)) = q2 := by
    have hst : star (p3 * e3 * e2 * e1) = e1 * (e2 * (e3 * p3)) := by
      rw [star_mul, star_mul, star_mul, (hsa 1).star_eq, (hsa 2).star_eq, (hsa 3).star_eq,
        hp3_sa.star_eq]
    rw [star_smul, star_pow, Complex.star_def, Complex.conj_ofReal, hst,
      smul_mul_assoc, smul_mul_smul_comm]
    have hm : p3 * e3 * e2 * e1 * jE 0 * (e1 * (e2 * (e3 * p3))) =
        (ci * ci * ci) • (p3 * e3 * p3) := by
      have b0 : e1 * jE 0 * e1 = ci • e1 := hbr 0
      have b1 : e2 * e1 * e2 = ci • e2 := hbr 1
      have b2 : e3 * e2 * e3 = ci • e3 := hbr 2
      calc p3 * e3 * e2 * e1 * jE 0 * (e1 * (e2 * (e3 * p3)))
          = p3 * e3 * e2 * (e1 * jE 0 * e1) * e2 * e3 * p3 := by simp only [mul_assoc]
        _ = ci • (p3 * e3 * (e2 * e1 * e2) * e3 * p3) := by
            rw [b0]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = (ci * ci) • (p3 * (e3 * e2 * e3) * p3) := by
            rw [b1]; simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
        _ = (ci * ci * ci) • (p3 * e3 * p3) := by
            rw [b2, mul_smul_comm, smul_mul_assoc, smul_smul]
    rw [hm, smul_smul]; refine congrArg (· • (p3 * e3 * p3)) ?_
    dsimp only [ci]; field_simp [hphiC0]
  rw [t0, t1, t2, hq2_eq]; dsimp only [p3, m1]; abel

private theorem a4_tower_finish {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q2 Q1 Q0 : VonNeumannAlgebra H} (h21 : Q2 ≤ Q1) (h10 : Q1 ≤ Q0)
    (hQ0 : IsII1Factor Q0) (τ : NormalFaithfulTracialState Q0)
    (Sh : Q0.toStarSubalgebra ≃⋆ₐ[ℂ] Q1.toStarSubalgebra)
    (hShs1 : ∀ x : Q0.toStarSubalgebra, x.1 ∈ Q1 ↔ (Sh x).1 ∈ Q2)
    {e : H →L[ℂ] H} (he0 : e ∈ Q0) (hesa : IsSelfAdjoint e) (heid : e * e = e)
    (hgen : Q0 = vonNeumannGenerate ((Q1 : Set (H →L[ℂ] H)) ∪ {e}))
    (hmk0 : ∀ (x : H →L[ℂ] H) (hx : x ∈ Q1),
      τ.toFun ⟨x * e, Q0.mul_mem (h10 hx) he0⟩ =
        (((a4Phi ^ 2)⁻¹ : ℝ) : ℂ) * τ.toFun ⟨x, h10 hx⟩)
    (hcm02 : ∀ y ∈ Q2, e * y = y * e)
    (hcomp0 : ∀ x ∈ Q1, ∃ y ∈ Q2, e * x * e = y * e)
    (hcov0 : ∃ (m : ℕ) (w : Fin m → H →L[ℂ] H),
      (∀ c, w c ∈ Q1) ∧ ∑ c, w c * e * star (w c) = 1) :
    (3 + Real.sqrt 5) / 2 ∈ IrreducibleDepthIndexSet 3 := by
  obtain ⟨_, hphi2, hphi, _, _, _, _⟩ := a4Phi_props
  obtain ⟨K, kN, kI, kC, M₀, M₁, Φ, Ψ, Ωk, hM₀₁, hbc1, hcompΦ, _⟩ :=
    markov_extension_basic_construction Q2 Q1 Q0 h21 h10 hQ0 τ (sq_pos_of_pos hphi)
      e he0 hesa heid hgen hmk0 hcm02 hcomp0 hcov0
  let _ := kN; let _ := kI; let _ := kC
  have hQ1 : IsII1Factor Q1 := isII1Factor_of_starAlgEquiv hQ0.1.1 Sh hQ0
  have hQ2 : IsII1Factor Q2 := isII1Factor_of_starAlgEquiv hQ0.1.1
    (Sh.trans (restrictStarAlgEquiv h10 h21 Sh hShs1)) hQ0
  have hirr12 : IsIrreducibleSubfactor Q2 Q1 :=
    a4_index_lt_four_irr hQ2 hQ1 (restrictTrace h10 τ) hbc1 (by nlinarith)
  have hirr01 : IsIrreducibleSubfactor Q1 Q0 :=
    ⟨hQ1, hQ0, h10, fun x hx0 hx1 => by
      obtain ⟨c, hc⟩ := hirr12.2.2.2 (Sh ⟨x, hx0⟩).1 (Sh ⟨x, hx0⟩).2
        (VonNeumannAlgebra.mem_commutant_iff.mpr fun y hy2 => by
          let u := Sh.symm ⟨y, h21 hy2⟩
          have hu1 : u.1 ∈ Q1 := (hShs1 u).mpr (by rw [Sh.apply_symm_apply]; exact hy2)
          have he : u * ⟨x, hx0⟩ = ⟨x, hx0⟩ * u :=
            Subtype.ext (VonNeumannAlgebra.mem_commutant_iff.mp hx1 u.1 hu1)
          have hm := congrArg Sh he
          rw [map_mul, map_mul, Sh.apply_symm_apply] at hm; exact congrArg Subtype.val hm)
      have h1 : (Sh (c • 1)).1 = c • 1 := by rw [map_smul, map_one]; rfl
      exact ⟨c, congrArg Subtype.val (Sh.injective (Subtype.ext (hc.trans h1.symm)))⟩⟩
  have hiff_M : ∀ w : M₁.toStarSubalgebra, w.1 ∈ M₀ ↔ (Sh (Ψ.symm w)).1 ∈ Q2 := fun w => by
    rw [← hShs1 (Ψ.symm w)]; refine ⟨fun hw => ?_, fun h1 => ?_⟩
    · obtain ⟨x, hx⟩ := Φ.surjective ⟨w.1, hw⟩
      have he : w = Ψ ⟨x.1, h10 x.2⟩ :=
        Subtype.ext ((congrArg Subtype.val hx).symm.trans (hcompΦ x).symm)
      rw [he, StarAlgEquiv.symm_apply_apply]; exact x.2
    · have hw1 : w.1 = (Φ ⟨(Ψ.symm w).1, h1⟩).1 :=
        (congrArg Subtype.val (Ψ.apply_symm_apply w).symm).trans (hcompΦ ⟨(Ψ.symm w).1, h1⟩)
      rw [hw1]; exact (Φ _).2
  exact a4_bratteli_depth_three hirr01
    { space := fun _ => K, instNormed := fun _ => kN, instInner := fun _ => kI,
      instComplete := fun _ => kC, alg := fun _ => M₁, subAlg := fun _ => M₀,
      baseIso := Ψ,
      baseIso_mem_iff := fun x => ⟨fun hx1 => by rw [hcompΦ ⟨x.1, hx1⟩]; exact (Φ _).2,
        fun hM => by
          obtain ⟨y, hy⟩ := Φ.surjective ⟨(Ψ x).1, hM⟩
          have he : x = ⟨y.1, h10 y.2⟩ := Ψ.injective (Subtype.ext
            ((congrArg Subtype.val hy).symm.trans (hcompΦ y).symm))
          rw [he]; exact y.2⟩,
      stepIso := fun _ => (Ψ.symm.trans Sh).trans Φ,
      cyclicVec := fun _ => Ωk,
      step_basic := fun _ =>
        isStandardBasicConstruction_pullback hM₀₁ (Ψ.symm.trans Sh) hiff_M hbc1 }

private theorem a4_comp_word {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q2 : VonNeumannAlgebra H) (jE : ℕ → H →L[ℂ] H) (ci : ℂ)
    (hid : ∀ r, jE r * jE r = jE r)
    (hcm : ∀ r s, r + 2 ≤ s ∨ s + 2 ≤ r → jE r * jE s = jE s * jE r)
    (hbr : ∀ r s, r + 1 = s ∨ s + 1 = r → jE r * jE s * jE r = ci • jE r)
    (hE2 : ∀ r, 2 ≤ r → jE r ∈ Q2) (hcm02 : ∀ y ∈ Q2, jE 0 * y = y * jE 0) (l : List ℕ) :
    ∃ y ∈ Q2, jE 0 * tlEv (fun r => jE (r + 1)) l * jE 0 = y * jE 0 := by
  let K := l.foldr max 0
  have hlK : ∀ r ∈ l, r ≤ K := by
    dsimp only [K]; clear K; induction l with
    | nil => intro _ h; cases h
    | cons b bs ih =>
      intro r hr; rcases List.mem_cons.mp hr with h | hr
      · rw [h]; exact Nat.le_max_left b _
      · exact (ih r hr).trans (Nat.le_max_right b _)
  have hl' : ∀ r ∈ l.map (K - ·), r ≤ K := by
    intro r hr; rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; omega
  let Eg (r : ℕ) : H →L[ℂ] H := jE (K + 1 - r)
  obtain ⟨hlt, heq⟩ := tlRed_spec ci Eg (fun _ => hid _) K
    (fun _ _ hm h => hcm _ _ (Or.inl (by omega)))
    (fun _ hm => hbr _ _ (Or.inl (by omega))) (l.map (K - ·)) hl'
  have hEq : tlEv Eg (l.map (K - ·)) = tlEv (fun r => jE (r + 1)) l := by
    simp only [tlEv, List.map_map]; congr 1
    refine List.map_congr_left fun r hr => ?_
    have := hlK r hr; exact congrArg jE (by dsimp [Function.comp]; omega)
  have huQ2 : ∀ u, (∀ r ∈ u, r < K) → tlEv Eg u ∈ Q2 := fun u hu => by
    induction u with
    | nil => exact Q2.one_mem
    | cons r u ih =>
      have := hu r List.mem_cons_self
      exact Q2.mul_mem (hE2 _ (by omega)) (ih fun s hs => hu s (List.mem_cons_of_mem _ hs))
  have hterm : ∀ t ∈ tlRed ci K (l.map (K - ·)),
      ∃ y ∈ Q2, jE 0 * (t.1 • tlTermEv Eg K t.2) * jE 0 = y * jE 0 := by
    rintro ⟨c, x⟩ hx; have htx := hlt (c, x) hx
    cases x with
    | inl u =>
      have hu := huQ2 u htx
      exact ⟨c • tlEv Eg u, Q2.toStarSubalgebra.smul_mem hu c, by
        simp only [tlTermEv, mul_smul_comm, smul_mul_assoc, hcm02 _ hu, mul_assoc, hid]⟩
    | inr uv =>
      rcases uv with ⟨u, v⟩
      have hu := huQ2 u htx.1; have hv := huQ2 v htx.2
      have hEK : Eg K = jE 1 := congrArg jE (by omega)
      refine ⟨(c * ci) • (tlEv Eg u * tlEv Eg v),
        Q2.toStarSubalgebra.smul_mem (Q2.mul_mem hu hv) _, ?_⟩
      simp only [tlTermEv, hEK, mul_smul_comm, smul_mul_assoc]
      rw [mul_smul]; refine congrArg (c • ·) ?_
      calc jE 0 * (tlEv Eg u * jE 1 * tlEv Eg v) * jE 0
          = tlEv Eg u * (jE 0 * jE 1 * jE 0) * tlEv Eg v := by
            simp only [mul_assoc]; rw [← mul_assoc (jE 0) (tlEv Eg u), hcm02 _ hu]
            simp only [mul_assoc]; rw [← hcm02 _ hv]
        _ = ci • (tlEv Eg u * tlEv Eg v * jE 0) := by
            rw [hbr 0 1 (Or.inl rfl), mul_smul_comm, smul_mul_assoc, mul_assoc,
              hcm02 _ hv, ← mul_assoc]
  rw [← hEq, heq]
  suffices ∀ L : List (ℂ × TLTerm),
      (∀ t ∈ L, ∃ y ∈ Q2, jE 0 * (t.1 • tlTermEv Eg K t.2) * jE 0 = y * jE 0) →
      ∃ y ∈ Q2, jE 0 * (L.map fun t => t.1 • tlTermEv Eg K t.2).sum * jE 0 = y * jE 0 from
    this _ hterm
  intro L hL; induction L with
  | nil => exact ⟨0, Q2.zero_mem, by simp⟩
  | cons t L ih =>
    obtain ⟨y1, hy1, e1⟩ := hL t List.mem_cons_self
    obtain ⟨y2, hy2, e2⟩ := ih fun s hs => hL s (List.mem_cons_of_mem _ hs)
    exact ⟨y1 + y2, Q2.add_mem hy1 hy2, by
      simp only [List.map_cons, List.sum_cons, mul_add, add_mul, e1, e2]⟩

private theorem three_add_sqrt_five_div_two_mem_depth_three :
    (3 + Real.sqrt 5) / 2 ∈ IrreducibleDepthIndexSet 3 := by
  obtain ⟨hphi1, hphi2, hphi, hphi_sq, hphi_val, hphiC_sq, hphiC0⟩ := a4Phi_props
  obtain ⟨H, iN, iI, iC, act, Ω, hcomp, hact_tr, _, hact_Q0, τ, hτ, hQ0⟩ := exists_a4_system
  let _ := iN; let _ := iI; let _ := iC
  let jE (r : ℕ) : H →L[ℂ] H := act (r + 2) (pE (r + 2) r le_rfl)
  let Q (s : ℕ) : VonNeumannAlgebra H := vonNeumannGenerate {T | ∃ r ≥ s, T = jE r}
  have hjEQ : ∀ s r, s ≤ r → jE r ∈ Q s := fun s r hr => subset_vonNeumannGenerate _ ⟨r, hr, rfl⟩
  have hQmono : ∀ {a b}, a ≤ b → Q b ≤ Q a := fun h =>
    vonNeumannGenerate_mono fun _ ⟨r, hr, hT⟩ => ⟨r, h.trans hr, hT⟩
  have hjE_act : ∀ m r (hr : r + 2 ≤ m), act m (pE m r hr) = jE r := fun m r hr => by
    dsimp [jE]; rw [← pStepTo_props.2.2.2.2 hr r le_rfl, hcomp]
  have hjE_sa : ∀ r, IsSelfAdjoint (jE r) := fun r => by
    dsimp [jE]; rw [IsSelfAdjoint, ← map_star, (pE_props.1 _ _ _).1]
  have hjE_id : ∀ r, jE r * jE r = jE r := fun r => by
    dsimp [jE]; rw [← map_mul, (pE_props.1 _ _ _).2]
  have hjE_cm : ∀ r s, r + 2 ≤ s ∨ s + 2 ≤ r → jE r * jE s = jE s * jE r := fun r s h => by
    let M := max r s + 2
    rw [← hjE_act M r (by omega), ← hjE_act M s (by omega), ← map_mul, ← map_mul]
    rcases h with h | h
    · rw [pE_props.2.2.1 M r s _ _ h]
    · rw [pE_props.2.2.1 M s r _ _ h]
  let ci : ℂ := (((a4Phi ^ 2)⁻¹ : ℝ) : ℂ)
  have hci : ci = ((a4Phi : ℂ) ^ 2)⁻¹ := by dsimp [ci]; push_cast; rfl
  have hjE_br : ∀ r s, r + 1 = s ∨ s + 1 = r → jE r * jE s * jE r = ci • jE r := fun r s h => by
    rcases h with rfl | rfl
    · rw [← hjE_act (r + 3) r (by omega), ← hjE_act (r + 3) (r + 1) le_rfl, ← map_mul, ← map_mul,
        (pE_props.2.2.2.1 (r + 3) r le_rfl).1, map_smul]
    · rw [← hjE_act (s + 3) s (by omega), ← hjE_act (s + 3) (s + 1) le_rfl, ← map_mul, ← map_mul,
        (pE_props.2.2.2.1 (s + 3) s le_rfl).2, map_smul]
  have hlist_max : ∀ (L : List ℕ) r, r ∈ L → r ≤ L.foldr max 0 := fun L => by
    induction L with
    | nil => intro _ h; cases h
    | cons b bs ih =>
      intro r hr; rcases List.mem_cons.mp hr with h | hr
      · rw [h]; exact Nat.le_max_left b _
      · exact (ih r hr).trans (Nat.le_max_right b _)
  have hrmk_act : ∀ k (A : PAlg (k + 1)),
      τ.toFun ⟨act (k + 1) A * jE k, (Q 0).mul_mem (hact_Q0 _ _) (hjEQ 0 k (Nat.zero_le _))⟩ =
      ci * τ.toFun ⟨act (k + 1) A, hact_Q0 _ _⟩ := fun k A => by
    rw [hτ, hτ]; dsimp only [jE]
    have he1 := (hcomp (Nat.le_succ (k + 1)) A).symm
    rw [pStepTo_props.2.1 le_rfl, StarAlgHom.comp_apply, pStepTo_self] at he1
    have he2 : act (k + 1) A * act (k + 2) (pE (k + 2) k le_rfl) =
        act (k + 2) (pStep (k + 1) A * pE (k + 2) k le_rfl) := by rw [map_mul, ← he1]
    rw [he2, hact_tr, pE_props.2.2.2.2.1, ← hact_tr]
  have hev_act : ∀ k (f : ℕ → ℕ) u, (∀ r ∈ u, f r < k) →
      ∃ A : PAlg (k + 1), tlEv (fun r => jE (f r)) u = act (k + 1) A := fun k f u hu => by
    induction u with
    | nil => exact ⟨1, (map_one _).symm⟩
    | cons r u ih =>
      obtain ⟨A, hA⟩ := ih fun s hs => hu s (List.mem_cons_of_mem _ hs)
      have hr : f r + 2 ≤ k + 1 := by have := hu r List.mem_cons_self; omega
      exact ⟨pE (k + 1) (f r) hr * A, by
        change jE (f r) * tlEv _ u = _; rw [map_mul, hjE_act, hA]⟩
  let τL : (Q 0).toStarSubalgebra →ₗ[ℂ] ℂ := τ.toFun
  let jES (r : ℕ) : (Q 0).toStarSubalgebra := ⟨jE r, hjEQ 0 r (Nat.zero_le _)⟩
  have hevS : ∀ (f : ℕ → ℕ) u, (tlEv (fun r => jES (f r)) u).1 = tlEv (fun r => jE (f r)) u :=
    fun f u => by
      induction u with
      | nil => rfl
      | cons r u ih =>
        change jE (f r) * (tlEv (fun s => jES (f s)) u).1 = jE (f r) * tlEv (fun s => jE (f s)) u
        rw [ih]
  have hrmkS : ∀ sh m u, (∀ r ∈ u, r < m) →
      τL (tlEv (fun r => jES (r + sh)) u * jES (m + sh)) =
      ci * τL (tlEv (fun r => jES (r + sh)) u) := fun sh m u hu => by
    obtain ⟨A, hA⟩ := hev_act (m + sh) (· + sh) u fun r hr => by have := hu r hr; omega
    have e1 : tlEv (fun r => jES (r + sh)) u = ⟨act (m + sh + 1) A, hact_Q0 _ _⟩ :=
      Subtype.ext ((hevS _ u).trans hA)
    rw [e1]; exact hrmk_act (m + sh) A
  have htr_sh1 : ∀ l, τL (tlEv jES l) = τL (tlEv (fun r => jES (r + 1)) l) := fun l =>
    tl_trace_unique ci jES (fun r => jES (r + 1)) τL τL
      (fun r => Subtype.ext (hjE_id r)) (fun r s h => Subtype.ext (hjE_cm r s h))
      (fun r s h => Subtype.ext (hjE_br r s h)) τ.map_one τ.map_mul_comm
      (by simpa using hrmkS 0)
      (fun r => Subtype.ext (hjE_id _))
      (fun r s h => Subtype.ext (hjE_cm _ _ (h.imp (by omega) (by omega))))
      (fun r s h => Subtype.ext (hjE_br _ _ (h.imp (by omega) (by omega))))
      τ.map_one τ.map_mul_comm (hrmkS 1)
      (l.foldr max 0) l (hlist_max l)
  obtain ⟨A0, hA0, hv0, hsp0, h10, hm0, hs0⟩ := tl_starSubalg jE hjE_sa 0
  obtain ⟨A1, hA1, hv1, hsp1, h11, hm1, hs1⟩ := tl_starSubalg jE hjE_sa 1
  let τ1 := restrictTrace (hQmono (Nat.zero_le 1)) τ
  obtain ⟨Sh, hShv, hShtr⟩ := exists_gns_iso τ τ1 A0 hA0 A1 hA1
    (fun w : WordM => tlEv (fun r => jE (r + 0)) w.1)
    (fun w : WordM => tlEv (fun r => jE (r + 1)) w.1)
    hv0 hv1 hsp0 hsp1 h10 h11 hm0 hm1 fun q p => by
      have e0 : star (tlEv (fun r => jE (r + 0)) q.1) * tlEv (fun r => jE (r + 0)) p.1 =
          (tlEv jES (q.1.reverse ++ p.1)).1 := by
        rw [hs0, hm0, hevS]; rfl
      have e1 : star (tlEv (fun r => jE (r + 1)) q.1) * tlEv (fun r => jE (r + 1)) p.1 =
          (tlEv (fun r => jES (r + 1)) (q.1.reverse ++ p.1)).1 := by
        rw [hs1, hm1, hevS]; rfl
      exact (congrArg τ.toFun (Subtype.ext e0)).trans
        ((htr_sh1 _).trans (congrArg τ.toFun (Subtype.ext e1.symm)))
  have hShE : ∀ r, (Sh ⟨jE r, hjEQ 0 r (Nat.zero_le _)⟩).1 = jE (r + 1) := fun r => by
    simpa [tlEv] using hShv ⟨[r]⟩
  have htl_map : ∀ sh k (l : List ℕ),
      tlEv (fun r => jE (r + sh)) (l.map (· + k)) = tlEv (fun r => jE (r + (k + sh))) l :=
    fun sh k l => by
      simp only [tlEv, List.map_map]
      exact congrArg List.prod (congrArg (fun f => List.map f l)
        (funext fun r => congrArg jE (by dsimp [Function.comp]; omega)))
  have hShs1 : ∀ x : (Q 0).toStarSubalgebra, x.1 ∈ Q 1 ↔ (Sh x).1 ∈ Q 2 := fun x => by
    obtain ⟨A2, hA2, hv2, hsp2, _, _, _⟩ := tl_starSubalg jE hjE_sa 2
    refine ⟨vna_mem_sub_of_trace_iso (hQmono (Nat.zero_le 1)) (hQmono (by omega : 1 ≤ 2))
        τ τ1 Sh hShtr A1 hA1 _ hsp1 (by
          rintro _ ⟨w, rfl⟩ hg
          have he : tlEv (fun r => jE (r + 1)) w.1 =
              tlEv (fun r => jE (r + 0)) (w.1.map (· + 1)) := (htl_map 0 1 w.1).symm
          have hs : (Sh ⟨tlEv (fun r => jE (r + 1)) w.1, hg⟩).1 =
              tlEv (fun r => jE (r + 2)) w.1 :=
            (congrArg (fun y => (Sh y).1) (Subtype.ext he)).trans
              ((hShv ⟨w.1.map (· + 1)⟩).trans (htl_map 1 1 w.1))
          rw [hs]; exact hA2.1 _ (hv2 w)) x,
      fun h2 => by
        have hb := vna_mem_sub_of_trace_iso (hQmono (by omega : 1 ≤ 2)) (hQmono (Nat.zero_le 1))
          τ1 τ Sh.symm (fun y => by simpa using (hShtr (Sh.symm y)).symm) A2 hA2 _ hsp2
          (by rintro _ ⟨w, rfl⟩ hg
              have hs : (Sh ⟨tlEv (fun r => jE (r + 0)) (w.1.map (· + 1)),
                  hA0.1 _ (hv0 ⟨w.1.map (· + 1)⟩)⟩).1 = tlEv (fun r => jE (r + 2)) w.1 :=
                (hShv ⟨w.1.map (· + 1)⟩).trans (htl_map 1 1 w.1)
              have hsy : (Sh.symm ⟨tlEv (fun r => jE (r + 2)) w.1, hg⟩).1 =
                  tlEv (fun r => jE (r + 0)) (w.1.map (· + 1)) :=
                congrArg Subtype.val (Sh.injective
                  ((Sh.apply_symm_apply ⟨tlEv (fun r => jE (r + 2)) w.1, hg⟩).trans
                    (Subtype.ext hs.symm)))
              rw [hsy, htl_map 0 1 w.1]; exact hA1.1 _ (hv1 w)) (Sh x) h2
        rwa [Sh.symm_apply_apply] at hb⟩
  have htr_E : ∀ r, τL (jES r) = ci := fun r => by
    have h := hrmkS 0 r [] (by simp)
    change τL (1 * jES (r + 0)) = ci * τL 1 at h
    rw [one_mul, Nat.add_zero, show τL 1 = 1 from τ.map_one, mul_one] at h; exact h
  have hlmk_w : ∀ K l, (∀ r ∈ l, r ≤ K) →
      τL (tlEv (fun r => jES (r + 1)) l * jES 0) = ci * τL (tlEv (fun r => jES (r + 1)) l) := by
    have hlt_m : ∀ K, (∀ m < K, ∀ l, (∀ r ∈ l, r ≤ m) →
        τL (tlEv (fun r => jES (r + 1)) l * jES 0) = ci * τL (tlEv (fun r => jES (r + 1)) l)) →
        ∀ u, (∀ r ∈ u, r < K) →
        τL (tlEv (fun r => jES (r + 1)) u * jES 0) = ci * τL (tlEv (fun r => jES (r + 1)) u) :=
      fun K ih u hu => by
        cases K with
        | zero =>
          have : u = [] := List.eq_nil_iff_forall_not_mem.mpr fun r hr => by have := hu r hr; omega
          subst this; change τL (1 * jES 0) = ci * τL 1
          rw [one_mul, htr_E 0, show τL 1 = 1 from τ.map_one, mul_one]
        | succ m => exact ih m (Nat.lt_succ_self m) u fun r hr => Nat.le_of_lt_succ (hu r hr)
    intro K; induction K using Nat.strong_induction_on with
    | h K ih =>
      intro l hl
      obtain ⟨hlt, heq⟩ := tlRed_spec ci (fun r => jES (r + 1))
        (fun _ => Subtype.ext (hjE_id _)) K
        (fun m s _ h => Subtype.ext (hjE_cm _ _ (Or.inr (by omega))))
        (fun m _ => Subtype.ext (hjE_br _ _ (Or.inr rfl))) l hl
      have hrm : ∀ {α : Type} (L : List α) (f : α → (Q 0).toStarSubalgebra),
          (L.map f).sum * jES 0 = (L.map fun z => f z * jES 0).sum := fun L f => by
        induction L with | nil => simp | cons z L i => simp [add_mul, i]
      have hcs : ∀ L : List ℂ, ci * L.sum = (L.map (ci * ·)).sum := fun L => by
        induction L with | nil => simp | cons z L i => simp [mul_add, i]
      rw [heq, hrm, map_list_sum, map_list_sum, hcs, List.map_map, List.map_map,
        List.map_map]; congr 1
      refine List.map_congr_left fun ⟨c, x⟩ hx => ?_
      have htx := hlt (c, x) hx
      dsimp only [Function.comp]; rw [smul_mul_assoc, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul, mul_left_comm]; congr 1
      cases x with
      | inl u => exact hlt_m K ih u htx
      | inr uv =>
        rcases uv with ⟨u, v⟩; dsimp [tlTermEv]
        have ha : ∀ a b, tlEv (fun r => jES (r + 1)) a * tlEv (fun r => jES (r + 1)) b =
            tlEv (fun r => jES (r + 1)) (a ++ b) := fun a b => by
          simp [tlEv, List.map_append, List.prod_append]
        have h1 : τL (tlEv (fun r => jES (r + 1)) u * jES (K + 1) *
            tlEv (fun r => jES (r + 1)) v * jES 0) =
            τL (tlEv (fun r => jES (r + 1)) v * jES 0 *
              tlEv (fun r => jES (r + 1)) u * jES (K + 1)) := by
          rw [mul_assoc (tlEv (fun r => jES (r + 1)) u * jES (K + 1)),
            τ.map_mul_comm (tlEv (fun r => jES (r + 1)) u * jES (K + 1))]
          exact congrArg τL (by simp only [mul_assoc])
        obtain ⟨Au, hAu⟩ := hev_act (K + 1) (· + 1) u fun r hr => by have := htx.1 r hr; omega
        obtain ⟨Av, hAv⟩ := hev_act (K + 1) (· + 1) v fun r hr => by have := htx.2 r hr; omega
        have he0 : jE 0 = act (K + 2) (pE (K + 2) 0 (by omega)) := (hjE_act _ 0 _).symm
        have hmk_lhs : τL (tlEv (fun r => jES (r + 1)) v * jES 0 *
            tlEv (fun r => jES (r + 1)) u * jES (K + 1)) =
            ci * τL (tlEv (fun r => jES (r + 1)) v * jES 0 *
              tlEv (fun r => jES (r + 1)) u) := by
          have he : tlEv (fun r => jES (r + 1)) v * jES 0 * tlEv (fun r => jES (r + 1)) u =
              ⟨act (K + 2) (Av * pE (K + 2) 0 (by omega) * Au), hact_Q0 _ _⟩ :=
            Subtype.ext (by
              change (tlEv (fun r => jES (r + 1)) v).1 * jE 0 *
                (tlEv (fun r => jES (r + 1)) u).1 =
                act (K + 2) (Av * pE (K + 2) 0 (by omega) * Au)
              rw [hevS, hevS, hAv, hAu, he0, map_mul, map_mul])
          rw [he]; exact hrmk_act (K + 1) _
        have huv : ∀ r ∈ u ++ v, r < K := fun r hr =>
          (List.mem_append.mp hr).elim (htx.1 r) (htx.2 r)
        have hvu : ∀ r ∈ v ++ u, r < K := fun r hr =>
          (List.mem_append.mp hr).elim (htx.2 r) (htx.1 r)
        rw [h1, hmk_lhs, τ.map_mul_comm (_ * jES 0), ← mul_assoc, ha, hlt_m K ih _ huv,
          ← ha, τ.map_mul_comm (tlEv _ u), ha, ← hrmkS 1 K (v ++ u) hvu, ← ha, mul_assoc,
          τ.map_mul_comm (tlEv _ v)]
  have hA1m : ∀ {z},
      z ∈ Submodule.span ℂ (Set.range fun w : WordM => tlEv (fun r => jE (r + 1)) w.1) →
      z ∈ A1 := fun {z} hz => show z ∈ A1.toSubalgebra.toSubmodule by rwa [hsp1]
  have hA1s : ∀ {z}, z ∈ A1 →
      z ∈ Submodule.span ℂ (Set.range fun w : WordM => tlEv (fun r => jE (r + 1)) w.1) :=
    fun {z} hz => by rw [← hsp1]; exact hz
  have hmk0 : ∀ (x : H →L[ℂ] H) (hx : x ∈ Q 1),
      τ.toFun ⟨x * jE 0, (Q 0).mul_mem (hQmono (Nat.zero_le 1) hx) (hjEQ 0 0 le_rfl)⟩ =
      ci * τ.toFun ⟨x, hQmono (Nat.zero_le 1) hx⟩ := fun x hx => by
    have hA : ∀ (a : H →L[ℂ] H) (ha : a ∈ A1),
        τL (⟨a, hQmono (Nat.zero_le 1) (hA1.1 a ha)⟩ * jES 0) =
        ci * τL ⟨a, hQmono (Nat.zero_le 1) (hA1.1 a ha)⟩ := fun a ha =>
      Submodule.span_induction
        (p := fun a ha' =>
          τL (⟨a, hQmono (Nat.zero_le 1) (hA1.1 a (hA1m ha'))⟩ * jES 0) =
            ci * τL ⟨a, hQmono (Nat.zero_le 1) (hA1.1 a (hA1m ha'))⟩)
        (by rintro _ ⟨⟨l⟩, rfl⟩
            exact (congrArg (fun y => τL (y * jES 0)) (Subtype.ext (hevS _ l).symm)).trans
              ((hlmk_w _ l (hlist_max l)).trans (congrArg (ci * τL ·) (Subtype.ext (hevS _ l)))))
        (by simp [show (⟨0, (Q 0).zero_mem⟩ : (Q 0).toStarSubalgebra) = 0 from rfl])
        (fun u v hu hv i1 i2 => by
          have eu : (⟨u + v, hQmono (Nat.zero_le 1) (hA1.1 _ (hA1m (Submodule.add_mem _ hu hv)))⟩ :
              (Q 0).toStarSubalgebra) = ⟨u, hQmono (Nat.zero_le 1) (hA1.1 u (hA1m hu))⟩ +
              ⟨v, hQmono (Nat.zero_le 1) (hA1.1 v (hA1m hv))⟩ := rfl
          rw [eu, add_mul, map_add, map_add, i1, i2, mul_add])
        (fun z u hu i1 => by
          have eu : (⟨z • u, hQmono (Nat.zero_le 1) (hA1.1 _ (hA1m (Submodule.smul_mem _ z hu)))⟩ :
              (Q 0).toStarSubalgebra) = z • ⟨u, hQmono (Nat.zero_le 1) (hA1.1 u (hA1m hu))⟩ := rfl
          rw [eu, smul_mul_assoc, map_smul, map_smul, smul_eq_mul, smul_eq_mul, i1, mul_left_comm])
        (hA1s ha)
    refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)))
    rw [zero_add]
    let M : ℝ := 1 + ‖ci‖
    obtain ⟨a, ha, hlt⟩ := trace_starSubalgebra_L2_approx (Q 1) τ1 A1 hA1.1 hA1.2 ⟨x, hx⟩
      (show 0 < (ε / M) ^ 2 by positivity)
    let d : (Q 0).toStarSubalgebra :=
      ⟨x, hQmono (Nat.zero_le 1) hx⟩ - ⟨a, hQmono (Nat.zero_le 1) (hA1.1 a ha)⟩
    have hd : ‖d.1 Ω‖ ≤ ε / M := le_of_sq_le_sq (by
      have : (τ.toFun (star d * d)).re = ‖d.1 Ω‖ ^ 2 := by
        rw [hτ]; change (inner ℂ Ω ((star d.1) (d.1 Ω))).re = _
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          inner_self_re_eq_norm_sq]
      rw [← this]; exact hlt.le) (by positivity)
    have hΩ1 : ‖Ω‖ ≤ 1 := le_of_sq_le_sq (by
      have := congrArg Complex.re τ.map_one; rw [hτ] at this
      change (inner ℂ Ω ((1 : H →L[ℂ] H) Ω)).re = (1 : ℂ).re at this
      rw [Complex.one_re, one_apply_eq_self, inner_self_re_eq_norm_sq] at this
      exact this.le.trans (by norm_num)) zero_le_one
    have he0 : ‖jE 0 Ω‖ ≤ 1 := le_of_sq_le_sq (by
      rw [← inner_self_re_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, (hjE_sa 0).star_eq, ← clm_mul_apply, hjE_id]
      have := congrArg Complex.re (htr_E 0); rw [hτ] at this
      change (inner ℂ Ω (jE 0 Ω)).re = ci.re at this; rw [this]
      change (a4Phi ^ 2)⁻¹ ≤ 1 ^ 2; rw [one_pow]
      exact inv_le_one_of_one_le₀ (by nlinarith)) zero_le_one
    have hsp : τL (⟨x, hQmono (Nat.zero_le 1) hx⟩ * jES 0) -
        ci * τL ⟨x, hQmono (Nat.zero_le 1) hx⟩ = τL (d * jES 0) - ci * τL d := by
      simp only [d, sub_mul, map_sub, mul_sub, hA a ha]; ring
    have hb1 : ‖τL (d * jES 0)‖ ≤ ‖d.1 Ω‖ := by
      change ‖τ.toFun (d * jES 0)‖ ≤ _; rw [τ.map_mul_comm, hτ]
      change ‖inner ℂ Ω (jE 0 (d.1 Ω))‖ ≤ _
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        (hjE_sa 0).star_eq]
      exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) he0)
    have hb2 : ‖τL d‖ ≤ ‖d.1 Ω‖ := by
      change ‖τ.toFun d‖ ≤ _; rw [hτ]
      exact (norm_inner_le_norm Ω (d.1 Ω)).trans (mul_le_of_le_one_left (norm_nonneg _) hΩ1)
    change ‖τL (⟨x, hQmono (Nat.zero_le 1) hx⟩ * jES 0) -
      ci * τL ⟨x, hQmono (Nat.zero_le 1) hx⟩‖ ≤ ε
    rw [hsp]; refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have : (1 + ‖ci‖) * (ε / M) = ε := mul_div_cancel₀ ε (by dsimp [M]; positivity)
    nlinarith [norm_nonneg ci]
  have hcm02 : ∀ y ∈ Q 2, jE 0 * y = y * jE 0 := fun y hy =>
    (VonNeumannAlgebra.mem_commutant_iff.mp (mem_comm_of_gen rfl (jE 0) (by
      rintro _ ⟨r, hr, rfl⟩
      have hc := hjE_cm 0 r (Or.inl (by omega))
      exact ⟨hc, by rwa [(hjE_sa r).star_eq]⟩))) y hy |>.symm
  have hcomp0 : ∀ x ∈ Q 1, ∃ y ∈ Q 2, jE 0 * x * jE 0 = y * jE 0 := by
    obtain ⟨CE, _, hCEtr, _, _, _, _⟩ :=
      exists_conditional_expectation (hQmono (by omega : 1 ≤ 2)) τ1
    intro x hx; refine ⟨(CE ⟨x, hx⟩).1, (CE ⟨x, hx⟩).2, ?_⟩
    have hci0 : ci ≠ 0 := by rw [hci]; positivity
    have hA_eq : ∀ (a : H →L[ℂ] H) (ha : a ∈ A1),
        jE 0 * a * jE 0 = (CE ⟨a, hA1.1 a ha⟩).1 * jE 0 := fun a ha => by
      obtain ⟨y, hy, hye⟩ : ∃ y ∈ Q 2, jE 0 * a * jE 0 = y * jE 0 :=
        Submodule.span_induction (p := fun a _ => ∃ y ∈ Q 2, jE 0 * a * jE 0 = y * jE 0)
          (by rintro _ ⟨⟨l⟩, rfl⟩
              exact a4_comp_word (Q 2) jE ci hjE_id hjE_cm hjE_br (hjEQ 2) hcm02 l)
          ⟨0, (Q 2).zero_mem, by simp⟩
          (fun _ _ _ _ ⟨y1, h1, e1⟩ ⟨y2, h2, e2⟩ =>
            ⟨y1 + y2, (Q 2).add_mem h1 h2, by rw [mul_add, add_mul, e1, e2, add_mul]⟩)
          (fun z _ _ ⟨y1, h1, e1⟩ => ⟨z • y1, (Q 2).toStarSubalgebra.smul_mem h1 z, by
            rw [mul_smul_comm, smul_mul_assoc, e1, smul_mul_assoc]⟩) (hA1s ha)
      exact ce_eq_of_proj_sandwich (hQmono (by omega : 1 ≤ 2)) (hQmono (Nat.zero_le 1)) τ
        (hjEQ 0 0 le_rfl) (hjE_id 0) hcm02 hci0 hmk0 CE hCEtr (hA1.1 a ha) hy hye
    exact ce_l2_extend (hQmono (by omega : 1 ≤ 2)) (hQmono (Nat.zero_le 1)) τ hτ
      (hjEQ 0 0 le_rfl) (hjE_sa 0) (hjE_id 0) hcm02
      (inv_le_one_of_one_le₀ (by nlinarith)) hmk0 CE hCEtr A1 hA1 hA_eq hx
  have hcov0 : ∃ (m : ℕ) (w : Fin m → H →L[ℂ] H),
      (∀ c, w c ∈ Q 1) ∧ ∑ c, w c * jE 0 * star (w c) = 1 :=
    a4_jw_cover (hQmono (Nat.zero_le 1)) τ jE hjE_sa hjE_id
      (hjE_cm 1 3 (Or.inl (by omega))) (fun r => hci ▸ hjE_br (r + 1) r (Or.inr rfl))
      (hjEQ 1) (fun k u hu => hci ▸ hrmkS 1 k u hu)
  have hQ0_gen : Q 0 = vonNeumannGenerate ((Q 1 : Set _) ∪ {jE 0}) :=
    le_antisymm (vonNeumannGenerate_le_iff.mpr fun _ ⟨r, _, hT⟩ => hT ▸
      if hr : r = 0 then hr ▸ subset_vonNeumannGenerate _ (Or.inr rfl)
      else subset_vonNeumannGenerate _ (Or.inl (hjEQ 1 r (by omega))))
      (vonNeumannGenerate_le_iff.mpr fun _ h => h.elim (fun h1 => hQmono (Nat.zero_le 1) h1)
        fun he => he.symm ▸ hjEQ 0 0 le_rfl)
  exact a4_tower_finish (hQmono (by omega : 1 ≤ 2)) (hQmono (Nat.zero_le 1)) hQ0 τ Sh hShs1
    (hjEQ 0 0 le_rfl) (hjE_sa 0) (hjE_id 0) hQ0_gen hmk0 hcm02 hcomp0 hcov0

/-- The least element of `I_3` is the Jones `A_4` subfactor index
`(3 + sqrt 5) / 2 = 4 cos^2(pi / 5)`. -/
theorem isLeast_irreducibleDepthIndexSet_three :
    IsLeast (IrreducibleDepthIndexSet 3) ((3 + Real.sqrt 5) / 2) :=
  ⟨three_add_sqrt_five_div_two_mem_depth_three,
   fun _ hx => three_add_sqrt_five_div_two_le_of_depth_three hx⟩

/-! ### Section 7: Vanishing minimum gap (Question 3), dichotomy, and `O(1 / X)` decay -/

private theorem fib_depth_three_pair (r : ℕ) (hr : 1 ≤ r) :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    let a : ℝ := (Nat.fib (r + 2) : ℝ) * φ ^ 2
    let b : ℝ := (Nat.fib r : ℝ) * φ ^ 4
    a ∈ IrreducibleDepthIndexSet 3 ∧ b ∈ IrreducibleDepthIndexSet 3 ∧
      a ≠ b ∧ |a - b| = φ ^ (2 - (r : ℤ)) ∧
      (r = 1 → max a b = φ ^ 4) ∧ (r = 2 → max a b = 3 * φ ^ 2) ∧
      (r = 3 → max a b = 2 * φ ^ 4) ∧
      (4 ≤ r → max a b ≤ (φ ^ (r + 4) + 1) / Real.sqrt 5) := by
  intro φ a b
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5p : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hφp : 0 < φ := by dsimp only [φ]; positivity
  have hφ2 : φ ^ 2 = φ + 1 := by dsimp only [φ]; nlinarith
  have hφ2e : φ ^ 2 = (3 + Real.sqrt 5) / 2 := by dsimp only [φ]; nlinarith
  have hφ2I : φ ^ 2 ∈ IrreducibleDepthIndexSet 3 :=
    hφ2e.symm ▸ isLeast_irreducibleDepthIndexSet_three.1
  have hφ4I : φ ^ 4 ∈ IrreducibleDepthIndexSet 3 := by
    have : φ ^ 4 = φ ^ 2 * φ ^ 2 := by ring
    rw [this]
    exact irreducibleDepthIndexSet_mul_subset_max 3 3 hφ2I hφ2I
  have hnat_mul : ∀ {k : ℕ}, 1 ≤ k → ∀ {y : ℝ}, y ∈ IrreducibleDepthIndexSet 3 →
      (k : ℝ) * y ∈ IrreducibleDepthIndexSet 3 := fun {k} hk {y} hy => by
    rcases eq_or_lt_of_le hk with rfl | hgt
    · simpa using hy
    · have hkI : (k : ℝ) ∈ IrreducibleDepthIndexSet 2 := by
        rw [irreducibleDepthIndexSet_two]; exact ⟨k, hgt, rfl⟩
      simpa using irreducibleDepthIndexSet_mul_subset_max 2 3 hkI hy
  have haI : a ∈ IrreducibleDepthIndexSet 3 :=
    hnat_mul (le_trans (by
        norm_num [Nat.fib_add_two] : 1 ≤ Nat.fib 3) (Nat.fib_mono (by omega))) hφ2I
  have hbI : b ∈ IrreducibleDepthIndexSet 3 :=
    hnat_mul (Nat.fib_pos.mpr (by omega)) hφ4I
  have hid : ∀ k : ℕ, (Nat.fib (k + 2) : ℝ) * φ ^ 2 - (Nat.fib k : ℝ) * φ ^ 4 =
      (-1 : ℝ) ^ k * φ ^ (2 - (k : ℤ)) := fun k => by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      match k with
      | 0 => simp
      | 1 =>
        simp only [show Nat.fib 3 = 2 by
          norm_num [Nat.fib_add_two], Nat.fib_one, Nat.cast_ofNat, Nat.cast_one,
          one_mul, pow_one, show (2 - (1 : ℤ)) = 1 by omega, zpow_one]
        nlinarith [hφ2]
      | m + 2 =>
        have h0 := ih m (by omega)
        have h1 := ih (m + 1) (by omega)
        have hf1 : (Nat.fib (m + 4) : ℝ) = Nat.fib (m + 2) + Nat.fib (m + 3) := by
          exact_mod_cast Nat.fib_add_two (n := m + 2)
        have hf2 : (Nat.fib (m + 2) : ℝ) = Nat.fib m + Nat.fib (m + 1) := by
          exact_mod_cast Nat.fib_add_two (n := m)
        have hzp1 : φ ^ (2 - ((m + 1 : ℕ) : ℤ)) = φ * φ ^ (2 - ((m + 2 : ℕ) : ℤ)) := by
          rw [← zpow_one_add₀ (ne_of_gt hφp)]; congr 1; omega
        have hzp0 : φ ^ (2 - (m : ℤ)) = φ ^ 2 * φ ^ (2 - ((m + 2 : ℕ) : ℤ)) := by
          rw [← zpow_natCast φ 2, ← zpow_add₀ (ne_of_gt hφp)]; congr 1; omega
        have hpw : (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m := by rw [pow_add]; ring
        have hpw1 : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by rw [pow_succ]; ring
        calc (Nat.fib (m + 4) : ℝ) * φ ^ 2 - (Nat.fib (m + 2) : ℝ) * φ ^ 4
            = ((Nat.fib (m + 2) : ℝ) * φ ^ 2 - (Nat.fib m : ℝ) * φ ^ 4) +
              ((Nat.fib (m + 3) : ℝ) * φ ^ 2 - (Nat.fib (m + 1) : ℝ) * φ ^ 4) := by
                rw [hf1, hf2]; ring
          _ = (-1 : ℝ) ^ (m + 2) * φ ^ (2 - ((m + 2 : ℕ) : ℤ)) := by
                rw [h0, h1, hzp0, hzp1, hpw, hpw1, hφ2]; ring
  have habs : |a - b| = φ ^ (2 - (r : ℤ)) := by
    dsimp only [a, b]; rw [hid r, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (zpow_pos hφp _)]
  have hne : a ≠ b := fun h => ne_of_gt (zpow_pos hφp (2 - (r : ℤ))) (by
      rw [← habs, h, sub_self, abs_zero])
  let ψ : ℝ := (1 - Real.sqrt 5) / 2
  have hψ2 : ψ ^ 2 = ψ + 1 := by dsimp only [ψ]; nlinarith
  have hbinet : ∀ k : ℕ, (Nat.fib k : ℝ) * Real.sqrt 5 = φ ^ k - ψ ^ k := fun k => by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      match k with
      | 0 => simp
      | 1 => dsimp only [φ, ψ]; simp; ring
      | m + 2 =>
        have hf : (Nat.fib (m + 2) : ℝ) = Nat.fib m + Nat.fib (m + 1) := by
          exact_mod_cast Nat.fib_add_two (n := m)
        rw [hf, add_mul, ih m (by omega), ih (m + 1) (by omega)]
        have e1 : φ ^ (m + 2) = φ ^ m * φ ^ 2 := by ring
        have e2 : ψ ^ (m + 2) = ψ ^ m * ψ ^ 2 := by ring
        have e3 : φ ^ (m + 1) = φ ^ m * φ := by ring
        have e4 : ψ ^ (m + 1) = ψ ^ m * ψ := by ring
        rw [e1, e2, e3, e4, hφ2, hψ2]; ring
  have hψabs : |ψ| < 1 := by
    dsimp only [ψ]; rw [abs_lt]; constructor <;> nlinarith [hs5, hs5p]
  have hψφ : ψ * φ = -1 := by dsimp only [φ, ψ]; nlinarith
  refine ⟨haI, hbI, hne, habs, ?_, ?_, ?_, ?_⟩
  · rintro rfl; dsimp only [a, b]
    simp only [show Nat.fib 3 = 2 by
        norm_num [Nat.fib_add_two], Nat.fib_one, Nat.cast_ofNat, Nat.cast_one, one_mul]
    exact max_eq_right (by nlinarith [hφ2, hφp])
  · rintro rfl; dsimp only [a, b]
    simp only [show Nat.fib 4 = 3 by
      norm_num [Nat.fib_add_two], show Nat.fib 2 = 1 by norm_num [Nat.fib_add_two],
      Nat.cast_ofNat, Nat.cast_one, one_mul]
    exact max_eq_left (by nlinarith [hφ2, hφp])
  · rintro rfl; dsimp only [a, b]
    simp only [show Nat.fib 5 = 5 by
        norm_num [Nat.fib_add_two], show Nat.fib 3 = 2 by
            norm_num [Nat.fib_add_two], Nat.cast_ofNat]
    exact max_eq_right (by nlinarith [hφ2, hφp])
  · intro hr4; refine max_le ?_ ?_
    · rw [le_div_iff₀ hs5p]; dsimp only [a]
      have hb1 := hbinet (r + 2)
      have hmul : (Nat.fib (r + 2) : ℝ) * φ ^ 2 * Real.sqrt 5 =
          φ ^ (r + 4) - ψ ^ (r + 2) * φ ^ 2 := by
        calc (Nat.fib (r + 2) : ℝ) * φ ^ 2 * Real.sqrt 5
            = ((Nat.fib (r + 2) : ℝ) * Real.sqrt 5) * φ ^ 2 := by ring
          _ = φ ^ (r + 4) - ψ ^ (r + 2) * φ ^ 2 := by rw [hb1]; ring
      have hbd : |ψ ^ (r + 2) * φ ^ 2| ≤ 1 := by
        have hsp : ψ ^ (r + 2) * φ ^ 2 = ψ ^ r * (ψ * φ) ^ 2 := by ring
        rw [hsp, hψφ, neg_one_sq, mul_one, abs_pow]
        exact pow_le_one₀ (abs_nonneg ψ) (le_of_lt hψabs)
      linarith [(abs_le.mp hbd).1]
    · rw [le_div_iff₀ hs5p]; dsimp only [b]
      have hb1 := hbinet r
      have hmul : (Nat.fib r : ℝ) * φ ^ 4 * Real.sqrt 5 = φ ^ (r + 4) - ψ ^ r * φ ^ 4 := by
        calc (Nat.fib r : ℝ) * φ ^ 4 * Real.sqrt 5
            = ((Nat.fib r : ℝ) * Real.sqrt 5) * φ ^ 4 := by ring
          _ = φ ^ (r + 4) - ψ ^ r * φ ^ 4 := by rw [hb1]; ring
      have hbd : |ψ ^ r * φ ^ 4| ≤ 1 := by
        obtain ⟨m, rfl⟩ : ∃ m, r = m + 4 := ⟨r - 4, by omega⟩
        have hsp : ψ ^ (m + 4) * φ ^ 4 = ψ ^ m * (ψ * φ) ^ 4 := by ring
        rw [hsp, hψφ, show (-1 : ℝ) ^ 4 = 1 by norm_num, mul_one, abs_pow]
        exact pow_le_one₀ (abs_nonneg ψ) (le_of_lt hψabs)
      linarith [(abs_le.mp hbd).1]

/-- **Depth-3 uniform gap decay**: for every `X >= 7`, `I_3 cap [1, X]` contains two distinct
indices `a != b` with `|a - b| < 14 / X`. -/
theorem irreducibleDepthIndexSet_three_gap_decay (X : ℝ) (hX : 7 ≤ X) :
    ∃ a ∈ IrreducibleDepthIndexSet 3, ∃ b ∈ IrreducibleDepthIndexSet 3,
      a ≤ X ∧ b ≤ X ∧ a ≠ b ∧ |a - b| < 14 / X := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5p : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hφ1 : 1 < φ := by dsimp only [φ]; nlinarith
  have hφp : 0 < φ := by linarith
  have hφ2 : φ ^ 2 = φ + 1 := by dsimp only [φ]; nlinarith
  let a : ℕ → ℝ := fun r => (Nat.fib (r + 2) : ℝ) * φ ^ 2
  let b : ℕ → ℝ := fun r => (Nat.fib r : ℝ) * φ ^ 4
  let M : ℕ → ℝ := fun r => max (a r) (b r)
  have hM1 : M 1 ≤ X := by
    have h1 := (fib_depth_three_pair 1 le_rfl).2.2.2.2.1 rfl
    change M 1 = φ ^ 4 at h1
    have hφ4 : φ ^ 4 = (7 + 3 * Real.sqrt 5) / 2 := by dsimp only [φ]; nlinarith
    have : 3 * Real.sqrt 5 < 7 := by nlinarith
    linarith
  have hex_gt : ∃ k : ℕ, 1 ≤ k ∧ X < M k := by
    obtain ⟨k, hk⟩ := exists_nat_gt X
    refine ⟨k + 3, by omega, lt_of_lt_of_le hk ?_⟩
    refine le_trans ?_ (le_max_left (a (k + 3)) (b (k + 3)))
    dsimp only [a]
    have hfk : ∀ n : ℕ, n ≤ Nat.fib (n + 5) := fun n => by
      induction n with
      | zero => norm_num [Nat.fib_add_two]
      | succ m ih =>
        have h1 : Nat.fib (m + 6) = Nat.fib (m + 4) + Nat.fib (m + 5) := Nat.fib_add_two
        have h2 : 1 ≤ Nat.fib (m + 4) := Nat.fib_pos.mpr (by omega)
        change m + 1 ≤ Nat.fib (m + 6); omega
    have hfk' : (k : ℝ) ≤ Nat.fib (k + 5) := by exact_mod_cast hfk k
    have : 1 ≤ φ ^ 2 := by nlinarith
    nlinarith
  classical
  let k₀ : ℕ := Nat.find hex_gt
  have hk₀ : 1 ≤ k₀ ∧ X < M k₀ := Nat.find_spec hex_gt
  have hk₀2 : 2 ≤ k₀ := by
    by_contra hlt; have he : k₀ = 1 := by omega
    rw [he] at hk₀; linarith
  let r : ℕ := k₀ - 1
  have hr1 : 1 ≤ r := by omega
  have hrk : r + 1 = k₀ := by omega
  have hMr : M r ≤ X := by
    by_contra hgt; push Not at hgt
    exact Nat.find_min hex_gt (by omega : r < k₀) ⟨hr1, hgt⟩
  have hXlt : X < M (r + 1) := hrk.symm ▸ hk₀.2
  obtain ⟨haI, hbI, hne, habs, _, _, _, _⟩ := fib_depth_three_pair r hr1
  have hprod : |a r - b r| * X < 14 := by
    have hXpos : 0 < X := by linarith
    have hmul : |a r - b r| * X < φ ^ (2 - (r : ℤ)) * M (r + 1) := by
      rw [habs]; exact mul_lt_mul_of_pos_left hXlt (zpow_pos hφp _)
    refine lt_of_lt_of_le hmul (le_of_lt ?_)
    obtain ⟨_, _, _, _, _, h2, h3, h4⟩ := fib_depth_three_pair (r + 1) (by omega)
    rcases (show r = 1 ∨ r = 2 ∨ 3 ≤ r by omega) with hr | hr | hr3
    · have hm2 : M (r + 1) = 3 * φ ^ 2 := h2 (by omega)
      rw [hm2, hr, show (2 - ((1 : ℕ) : ℤ)) = 1 by omega, zpow_one]
      have : φ * (3 * φ ^ 2) = 6 + 3 * Real.sqrt 5 := by dsimp only [φ]; nlinarith
      rw [this]; nlinarith
    · have hm3 : M (r + 1) = 2 * φ ^ 4 := h3 (by omega)
      rw [hm3, hr, show (2 - ((2 : ℕ) : ℤ)) = 0 by omega, zpow_zero, one_mul]
      have : 2 * φ ^ 4 = 7 + 3 * Real.sqrt 5 := by dsimp only [φ]; nlinarith
      rw [this]; nlinarith
    · have hle := mul_le_mul_of_nonneg_left (h4 (by omega)) (le_of_lt (zpow_pos hφp (2 - (r : ℤ))))
      have hle' : φ ^ (2 - (r : ℤ)) * M (r + 1) ≤
          φ ^ (2 - (r : ℤ)) * ((φ ^ (r + 1 + 4) + 1) / Real.sqrt 5) := hle
      refine lt_of_le_of_lt hle' ?_
      rw [← mul_div_assoc, div_lt_iff₀ hs5p]
      have h1 : φ ^ (2 - (r : ℤ)) * (φ ^ (r + 1 + 4) + 1) = φ ^ 7 + φ ^ (2 - (r : ℤ)) := by
        have h7 : φ ^ (2 - (r : ℤ)) * φ ^ ((r + 1 + 4 : ℕ) : ℤ) = φ ^ (7 : ℤ) := by
          rw [← zpow_add₀ (ne_of_gt hφp)]; congr 1; omega
        rw [mul_add, mul_one, ← zpow_natCast φ (r + 1 + 4), h7]; norm_cast
      have h2' : φ ^ (2 - (r : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (le_of_lt hφ1) (by omega)
      have hφ7 : φ ^ 7 = (29 + 13 * Real.sqrt 5) / 2 := by
        have : φ ^ 7 = 13 * φ + 8 := by
          linear_combination (φ ^ 5 + φ ^ 4 + 2 * φ ^ 3 + 3 * φ ^ 2 + 5 * φ + 8) * hφ2
        rw [this]; dsimp only [φ]; ring
      rw [h1, hφ7]; nlinarith
  refine ⟨a r, haI, b r, hbI, le_trans (le_max_left _ _) hMr, le_trans (le_max_right _ _) hMr,
    hne, (lt_div_iff₀ (by linarith)).mpr hprod⟩

/-- **Uniform higher-depth gap decay**: for every depth `n >= 3` and every `X >= 28`,
`I_n cap [1, X]` contains two distinct indices `a != b` with `|a - b| < 224 / X`. -/
theorem irreducibleDepthIndexSet_uniform_gap_decay {n : ℕ} (hn : 3 ≤ n) (X : ℝ) (hX : 28 ≤ X) :
    ∃ a ∈ IrreducibleDepthIndexSet n, ∃ b ∈ IrreducibleDepthIndexSet n,
      a ≤ X ∧ b ≤ X ∧ a ≠ b ∧ |a - b| < 224 / X := by
  obtain ⟨a, ha, b, hb, haX, hbX, hab, hgap⟩ :=
    irreducibleDepthIndexSet_three_gap_decay (X / 4) (by linarith)
  have h4 : (4 : ℝ) ∈ IrreducibleDepthIndexSet n := by
    simpa using four_mul_mem_irreducibleDepthIndexSet (n := n) (m := 1) (by omega) le_rfl
  have hmax : max n 3 = n := Nat.max_eq_left hn
  have h4a : 4 * a ∈ IrreducibleDepthIndexSet n :=
    hmax ▸ irreducibleDepthIndexSet_mul_subset_max n 3 h4 ha
  have h4b : 4 * b ∈ IrreducibleDepthIndexSet n :=
    hmax ▸ irreducibleDepthIndexSet_mul_subset_max n 3 h4 hb
  refine ⟨4 * a, h4a, 4 * b, h4b, by linarith, by linarith, fun h => hab (by linarith), ?_⟩
  have hsub : |4 * a - 4 * b| = 4 * |a - b| := by
    rw [show 4 * a - 4 * b = (4 : ℝ) * (a - b) by ring, abs_mul, abs_of_pos (by norm_num)]
  have hdiv : 4 * (14 / (X / 4)) = 224 / X := by field_simp; norm_num
  linarith

/-- For every depth `n >= 3`, the minimum index gap `epsilon_n = indexGapInf n` is `0`. -/
theorem indexGapInf_eq_zero_of_three_le {n : ℕ} (hn : 3 ≤ n) : indexGapInf n = 0 := by
  let S : Set ℝ := {d : ℝ | ∃ a ∈ IrreducibleDepthIndexSet n,
    ∃ b ∈ IrreducibleDepthIndexSet n, a ≠ b ∧ d = |a - b|}
  have h0lb : ∀ d ∈ S, 0 ≤ d := by rintro _ ⟨_, _, _, _, _, rfl⟩; exact abs_nonneg _
  have hbdd : BddBelow S := ⟨0, h0lb⟩
  have hne : S.Nonempty := by
    obtain ⟨a, ha, b, hb, _, _, hab, _⟩ :=
      irreducibleDepthIndexSet_uniform_gap_decay hn 28 le_rfl
    exact ⟨|a - b|, a, ha, b, hb, hab, rfl⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_csInf hne h0lb)
  rw [zero_add]
  let X : ℝ := max 28 (224 / ε)
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨a, ha, b, hb, _, _, hab, hgap⟩ :=
    irreducibleDepthIndexSet_uniform_gap_decay hn X (le_max_left _ _)
  have hle : 224 / X ≤ ε := by
    rw [div_le_iff₀ hXpos]
    have : 224 / ε ≤ X := le_max_right _ _
    have := mul_le_mul_of_nonneg_left this (le_of_lt hε)
    rwa [mul_div_cancel₀ _ (ne_of_gt hε)] at this
  exact le_trans (csInf_le hbdd ⟨a, ha, b, hb, hab, rfl⟩) (le_of_lt (lt_of_lt_of_le hgap hle))

/-- The minimum gap `epsilon_3` of the irreducible depth-3 subfactor index set `I_3` is `0`. -/
theorem indexGapInf_three : indexGapInf 3 = 0 :=
  indexGapInf_eq_zero_of_three_le le_rfl

/-- **MathOverflow 308367, Question 3 (negative)**: the minimum gap `epsilon_3` of the set `I_3`
of Jones indices of finite-index irreducible depth-3 type `II_1` subfactors is not strictly
positive. -/
theorem mathoverflow_308367_question3 : ¬ (0 < indexGapInf 3) := by
  rw [indexGapInf_three]; exact lt_irrefl 0

/-- For every `n >= 3`, the cumulative minimum index gap `cumulativeIndexGapInf n` is `0`. -/
theorem cumulativeIndexGapInf_eq_zero_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    cumulativeIndexGapInf n = 0 := by
  let S : Set ℝ := {d : ℝ | ∃ a ∈ IrreducibleAtMostDepthIndexSet n,
    ∃ b ∈ IrreducibleAtMostDepthIndexSet n, a ≠ b ∧ d = |a - b|}
  have h0lb : ∀ d ∈ S, 0 ≤ d := by rintro _ ⟨_, _, _, _, _, rfl⟩; exact abs_nonneg _
  have hbdd : BddBelow S := ⟨0, h0lb⟩
  have hsub : IrreducibleDepthIndexSet 3 ⊆ IrreducibleAtMostDepthIndexSet n :=
    fun x hx => ⟨3, by omega, hn, hx⟩
  obtain ⟨a₀, ha₀, b₀, hb₀, _, _, hab₀, _⟩ :=
    irreducibleDepthIndexSet_three_gap_decay 7 le_rfl
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (le_csInf ⟨|a₀ - b₀|, a₀, hsub ha₀, b₀, hsub hb₀, hab₀, rfl⟩ h0lb)
  rw [zero_add]
  let X : ℝ := max 7 (14 / ε)
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨a, ha, b, hb, _, _, hab, hgap⟩ :=
    irreducibleDepthIndexSet_three_gap_decay X (le_max_left _ _)
  have hle : 14 / X ≤ ε := by
    rw [div_le_iff₀ hXpos]
    have := mul_le_mul_of_nonneg_left (le_max_right 7 (14 / ε)) (le_of_lt hε)
    rwa [mul_div_cancel₀ _ (ne_of_gt hε)] at this
  exact le_trans (csInf_le hbdd ⟨a, hsub ha, b, hsub hb, hab, rfl⟩)
    (le_of_lt (lt_of_lt_of_le hgap hle))

/-- **Sharp minimum-gap dichotomy**: for every depth `n >= 2`, `0 < epsilon_n` if and only if
`n = 2`. -/
theorem indexGapInf_pos_iff {n : ℕ} (hn : 2 ≤ n) : 0 < indexGapInf n ↔ n = 2 := by
  constructor
  · intro hpos; by_contra hne
    rw [indexGapInf_eq_zero_of_three_le (by omega)] at hpos; exact lt_irrefl 0 hpos
  · rintro rfl; rw [indexGapInf_two]; exact zero_lt_one

/-- **Sharp cumulative minimum-gap dichotomy**: for every depth `n >= 2`,
`0 < cumulativeIndexGapInf n` if and only if `n = 2`. -/
theorem cumulativeIndexGapInf_pos_iff {n : ℕ} (hn : 2 ≤ n) :
    0 < cumulativeIndexGapInf n ↔ n = 2 := by
  constructor
  · intro hpos; by_contra hne
    rw [cumulativeIndexGapInf_eq_zero_of_three_le (by omega)] at hpos; exact lt_irrefl 0 hpos
  · rintro rfl; rw [cumulativeIndexGapInf_two]; exact zero_lt_one

end Mathoverflow308367

end
