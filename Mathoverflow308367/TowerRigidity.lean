module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathoverflow308367.Foundations

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Bratteli-Perron-Frobenius tower rigidity and the max-depth semigroup theorem

Supporting module for `Mathoverflow308367` (MathOverflow question 308367, posed by Sebastien
Palcoux on 15 August 2018 and edited on 20 August 2018, and Section 13 of Mainak Ghosh and
Sebastien Palcoux, 2025). Establishes finite-dimensionality and reflected
Bratteli-Perron-Frobenius rigidity of iterated Jones towers, local finiteness of
`I_n cap (-infty, R]` and absence of accumulation points in `I_n` and `I_{<= n}` (resolving
Question 1 affirmatively for all depths), closedness and algebraic integrality of `I_n`, and the
spatial tensor-product max-depth semigroup inclusion `I_m * I_n <= I_{max m n}`.
-/

@[expose] public section

namespace Mathoverflow308367

set_option maxSynthPendingDepth 3

/-! ### Section 3: Bratteli-Perron-Frobenius tower rigidity and Question 1 -/

/-- Intersection of two von Neumann algebras on a complex Hilbert space. -/
noncomputable def vnaInter {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P Q : VonNeumannAlgebra H) : VonNeumannAlgebra H where
  toStarSubalgebra := P.toStarSubalgebra ⊓ Q.toStarSubalgebra
  centralizer_centralizer' := Set.Subset.antisymm
    (fun _ hx => ⟨P.centralizer_centralizer.subset fun y hy => hx y fun z hz => hy z hz.1,
      Q.centralizer_centralizer.subset fun y hy => hx y fun z hz => hy z hz.2⟩)
    Set.subset_centralizer_centralizer

theorem starAlgEquiv_map_subVNA {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {P₀ P : VonNeumannAlgebra H} {Q : VonNeumannAlgebra K} (hP₀P : P₀ ≤ P)
    (Φ : P.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra)
    (τQ : NormalFaithfulTracialState Q) :
    let S : Set (K →L[ℂ] K) :=
      {y | ∃ x : P.toStarSubalgebra, (x : H →L[ℂ] H) ∈ P₀ ∧ y = (Φ x : K →L[ℂ] K)}
    vonNeumannGenerate S ≤ Q ∧ (vonNeumannGenerate S : Set (K →L[ℂ] K)) = S := by
  intro S
  have hSQ : vonNeumannGenerate S ≤ Q := vonNeumannGenerate_le_iff.mpr
    fun _ ⟨x, _, hy⟩ => hy ▸ (Φ x).2
  refine ⟨hSQ, Set.Subset.antisymm ?_ (subset_vonNeumannGenerate S)⟩
  intro z hz
  let τP : NormalFaithfulTracialState P := starAlgEquivPullbackTrace Φ τQ
  obtain ⟨E, _, hEtr, _, _, _, _⟩ := exists_conditional_expectation hP₀P τP
  let x : P.toStarSubalgebra := Φ.symm ⟨z, hSQ hz⟩
  let ex : P.toStarSubalgebra := ⟨(E x : H →L[ℂ] H), hP₀P (E x).2⟩
  let A : StarSubalgebra ℂ (K →L[ℂ] K) :=
    { carrier := S
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, P₀.mul_mem ha hb, congrArg Subtype.val (map_mul Φ a b).symm⟩
      one_mem' := ⟨1, P₀.one_mem, congrArg Subtype.val (map_one Φ).symm⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, P₀.add_mem ha hb, congrArg Subtype.val (map_add Φ a b).symm⟩
      zero_mem' := ⟨0, P₀.zero_mem, congrArg Subtype.val (map_zero Φ).symm⟩
      algebraMap_mem' := fun c => ⟨algebraMap ℂ _ c, P₀.toStarSubalgebra.algebraMap_mem c,
        congrArg Subtype.val (AlgHomClass.commutes Φ c).symm⟩
      star_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨star a, P₀.star_mem' ha, congrArg Subtype.val (map_star Φ a).symm⟩ }
  let Q₀ : VonNeumannAlgebra K := vonNeumannGenerate S
  let τ₀ : NormalFaithfulTracialState Q₀ :=
    { toFun :=
        { toFun := fun w => τQ.toFun ⟨w.1, hSQ w.2⟩
          map_add' := fun a b => τQ.toFun.map_add ⟨a.1, hSQ a.2⟩ ⟨b.1, hSQ b.2⟩
          map_smul' := fun c a => τQ.toFun.map_smul c ⟨a.1, hSQ a.2⟩ }
      map_one := τQ.map_one
      map_star_mul_self_nonneg := fun w => τQ.map_star_mul_self_nonneg ⟨w.1, hSQ w.2⟩
      eq_zero_of_map_star_mul_self := fun w hw => Subtype.ext
        (congrArg (fun t : Q.toStarSubalgebra => t.1)
          (τQ.eq_zero_of_map_star_mul_self ⟨w.1, hSQ w.2⟩ hw))
      map_mul_comm := fun a b => τQ.map_mul_comm ⟨a.1, hSQ a.2⟩ ⟨b.1, hSQ b.2⟩
      normal := fun f w hsa hm hl =>
        τQ.normal (fun i => ⟨(f i).1, hSQ (f i).2⟩) ⟨w.1, hSQ w.2⟩ hsa hm hl }
  have hex₀ : (Φ ex : K →L[ℂ] K) ∈ Q₀ := subset_vonNeumannGenerate S ⟨ex, (E x).2, rfl⟩
  let r : Q₀.toStarSubalgebra := ⟨z, hz⟩ - ⟨(Φ ex : K →L[ℂ] K), hex₀⟩
  have horth : ∀ a ∈ A, ∀ (ha : a ∈ Q₀), τ₀.toFun (star ⟨a, ha⟩ * r) = 0 := by
    rintro _ ⟨u, hu, rfl⟩ ha
    have h1 : τ₀.toFun (star ⟨(Φ u).1, ha⟩ * r) = τP.toFun (star u * (x - ex)) := by
      change τQ.toFun (star (Φ u) * (⟨z, hSQ hz⟩ - Φ ex)) =
        τQ.toFun (Φ (star u * (x - ex)))
      rw [map_mul Φ, map_star Φ, map_sub Φ, show Φ x = ⟨z, hSQ hz⟩ from Φ.apply_symm_apply _]
    rw [h1, mul_sub, map_sub, sub_eq_zero]
    exact (hEtr x ⟨star u.1, P₀.star_mem' hu⟩).symm
  have hr0 : r = 0 := by
    by_contra hne
    have hpos : 0 < (τ₀.toFun (star r * r)).re :=
      lt_of_le_of_ne (τ₀.map_star_mul_self_nonneg r).1 fun heq => hne
        (τ₀.eq_zero_of_map_star_mul_self r
          (Complex.ext heq.symm (τ₀.map_star_mul_self_nonneg r).2))
    have hnr : 0 < Real.sqrt (τ₀.toFun (star r * r)).re := Real.sqrt_pos.mpr hpos
    have hAQ₀ : ∀ w ∈ A, w ∈ Q₀ := fun w hw => subset_vonNeumannGenerate S hw
    obtain ⟨a, haA, hdist⟩ := trace_starSubalgebra_L2_approx Q₀ τ₀ A hAQ₀ le_rfl r
      (ε := (τ₀.toFun (star r * r)).re / 4) (by positivity)
    let d : Q₀.toStarSubalgebra := r - ⟨a, hAQ₀ a haA⟩
    have hexp : star r * r = star ⟨a, hAQ₀ a haA⟩ * r + star d * r := by
      have hr : r = ⟨a, hAQ₀ a haA⟩ + d := (add_sub_cancel _ _).symm
      calc star r * r = (star ⟨a, hAQ₀ a haA⟩ + star d) * r := by
            conv_lhs => arg 1; rw [hr]
            rw [star_add]
        _ = star ⟨a, hAQ₀ a haA⟩ * r + star d * r := add_mul _ _ _
    have hcs := trace_cauchy_schwarz τ₀ d r
    have hre : (τ₀.toFun (star r * r)).re ≤ ‖τ₀.toFun (star d * r)‖ := by
      rw [hexp, map_add, horth a haA (hAQ₀ a haA), zero_add]; exact Complex.re_le_norm _
    have hsq : (τ₀.toFun (star r * r)).re ^ 2 ≤ ‖τ₀.toFun (star d * r)‖ ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hpos) hre 2
    nlinarith
  have hzeq : z = (Φ ex : K →L[ℂ] K) := sub_eq_zero.mp (congrArg Subtype.val hr0)
  exact ⟨ex, (E x).2, hzeq⟩

/-- Restriction of a star-algebra equivalence to compatible von Neumann subalgebras. -/
noncomputable def restrictStarAlgEquiv {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {P₀ P : VonNeumannAlgebra H} {Q₀ Q : VonNeumannAlgebra K}
    (hP : P₀ ≤ P) (hQ : Q₀ ≤ Q) (Φ : P.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra)
    (hiff : ∀ x : P.toStarSubalgebra, x.1 ∈ P₀ ↔ (Φ x).1 ∈ Q₀) :
    P₀.toStarSubalgebra ≃⋆ₐ[ℂ] Q₀.toStarSubalgebra where
  toFun := fun y => ⟨(Φ ⟨y.1, hP y.2⟩).1, (hiff ⟨y.1, hP y.2⟩).mp y.2⟩
  invFun := fun z =>
    ⟨(Φ.symm ⟨z.1, hQ z.2⟩).1, (hiff _).mpr ((Φ.apply_symm_apply ⟨z.1, hQ z.2⟩).symm ▸ z.2)⟩
  left_inv := fun y =>
    Subtype.ext (congrArg (fun t : P.toStarSubalgebra => t.1) (Φ.symm_apply_apply ⟨y.1, hP y.2⟩))
  right_inv := fun z =>
    Subtype.ext (congrArg (fun t : Q.toStarSubalgebra => t.1) (Φ.apply_symm_apply ⟨z.1, hQ z.2⟩))
  map_mul' := fun a b => Subtype.ext (congrArg (fun t : Q.toStarSubalgebra => t.1)
    (map_mul Φ ⟨a.1, hP a.2⟩ ⟨b.1, hP b.2⟩))
  map_add' := fun a b => Subtype.ext (congrArg (fun t : Q.toStarSubalgebra => t.1)
    (map_add Φ ⟨a.1, hP a.2⟩ ⟨b.1, hP b.2⟩))
  map_smul' := fun c a =>
    Subtype.ext (congrArg (fun t : Q.toStarSubalgebra => t.1) (map_smul Φ c ⟨a.1, hP a.2⟩))
  map_star' := fun a =>
    Subtype.ext (congrArg (fun t : Q.toStarSubalgebra => t.1) (map_star Φ ⟨a.1, hP a.2⟩))

private theorem pimsner_popa_pos_step {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} (hNM : N ≤ M)
    (E : M.toStarSubalgebra →ₗ[ℂ] N.toStarSubalgebra)
    (hEbim : ∀ (y₁ y₂ : N.toStarSubalgebra) (x : M.toStarSubalgebra),
      E (⟨y₁.1, hNM y₁.2⟩ * x * ⟨y₂.1, hNM y₂.2⟩) = y₁ * E x * y₂)
    (hEpos : ∀ x : M.toStarSubalgebra, x.1.IsPositive → (E x).1.IsPositive)
    {c : ℝ} (hunit : ∀ x' : M.toStarSubalgebra, x'.1.IsPositive → (1 - (E x').1).IsPositive →
      (1 - c • x'.1).IsPositive)
    (x : M.toStarSubalgebra) (hx : x.1.IsPositive) :
    ((E x).1 - c • x.1).IsPositive := by
  let a : H →L[ℂ] H := (E x).1
  have hapos : a.IsPositive := hEpos x hx
  have hasa : IsSelfAdjoint a := hapos.isSelfAdjoint
  have heps : ∀ ε : ℝ, 0 < ε → (a + ε • (1 : H →L[ℂ] H) - c • x.1).IsPositive := fun ε hε => by
    let f : ℝ → ℝ := fun r => Real.sqrt (max 0 r + ε)⁻¹
    let g : ℝ → ℝ := fun r => Real.sqrt (max 0 r + ε)
    let h : ℝ → ℝ := fun r => Real.sqrt (ε * (max 0 r + ε)⁻¹)
    have hpos_d : ∀ r : ℝ, 0 < max 0 r + ε := fun r => by positivity
    have hfC : Continuous f := Real.continuous_sqrt.comp
      (((continuous_const.max continuous_id).add continuous_const).inv₀
        fun r => ne_of_gt (hpos_d r))
    have hgC : Continuous g :=
      Real.continuous_sqrt.comp ((continuous_const.max continuous_id).add continuous_const)
    have hhC : Continuous h := Real.continuous_sqrt.comp (continuous_const.mul
      (((continuous_const.max continuous_id).add continuous_const).inv₀
        fun r => ne_of_gt (hpos_d r)))
    let u : H →L[ℂ] H := cfc f a
    let d : H →L[ℂ] H := cfc g a
    have huN : u ∈ N := cfc_real_mem_vonNeumannAlgebra N (E x).2 f
    have husa : IsSelfAdjoint u := cfc_predicate f a
    have hdsa : IsSelfAdjoint d := cfc_predicate g a
    have hud : u * d = 1 := by
      rw [← cfc_mul_eq a hasa hfC hgC, show cfc (fun r => f r * g r) a = cfc (fun _ => (1 : ℝ)) a
        from cfc_congr fun r _ => by
          dsimp only [f, g]; rw [← Real.sqrt_mul (by positivity),
            inv_mul_cancel₀ (ne_of_gt (hpos_d r)), Real.sqrt_one], cfc_one_eq a hasa]
    have hdu : d * u = 1 := by
      simpa only [star_mul, husa.star_eq, hdsa.star_eq, star_one] using congrArg star hud
    have hdd : d * d = a + ε • 1 := by
      rw [← cfc_mul_eq a hasa hgC hgC, show cfc (fun r => g r * g r) a =
        cfc (fun r => id r + (fun _ => ε) r) a from cfc_congr fun r hr => by
          dsimp only [g, id]; rw [← sq, Real.sq_sqrt (le_of_lt (hpos_d r)),
            max_eq_right (spectrum_real_nonneg_of_isPositive hapos r hr)],
        cfc_add_eq a hasa continuous_id continuous_const, cfc_id ℝ a,
        cfc_const ε a, Algebra.algebraMap_eq_smul_one]
    have h1uau : (1 - u * a * u).IsPositive := by
      let v : H →L[ℂ] H := cfc h a
      have hvsa : IsSelfAdjoint v := cfc_predicate h a
      have heq : 1 - u * a * u = star v * v := by
        rw [hvsa.star_eq, ← cfc_mul_eq a hasa hhC hhC]
        have huau : u * a * u = cfc (fun r => (f r * id r) * f r) a := by
          have ha_id : a = cfc (id : ℝ → ℝ) a := (cfc_id ℝ a).symm
          calc u * a * u = (cfc f a * cfc (id : ℝ → ℝ) a) * cfc f a := by
                conv_lhs => arg 1; arg 2; rw [ha_id]
            _ = cfc (fun r => f r * id r) a * cfc f a := by rw [cfc_mul_eq a hasa hfC continuous_id]
            _ = _ := (cfc_mul_eq a hasa (hfC.mul continuous_id) hfC).symm
        rw [huau, ← cfc_one_eq a hasa,
          show cfc (fun _ : ℝ => (1 : ℝ)) a - cfc (fun r => (f r * id r) * f r) a =
            cfc (fun r => 1 - (f r * id r) * f r) a from
            (cfc_sub_eq a hasa continuous_const ((hfC.mul continuous_id).mul hfC)).symm]
        refine cfc_congr fun r hr => ?_
        have hr0 := spectrum_real_nonneg_of_isPositive hapos r hr
        dsimp only [f, h, id]
        have h1 : Real.sqrt (max 0 r + ε)⁻¹ * r * Real.sqrt (max 0 r + ε)⁻¹ = r * (r + ε)⁻¹ := by
          rw [mul_right_comm, ← sq, Real.sq_sqrt (by positivity), max_eq_right hr0, mul_comm]
        have h2 : Real.sqrt (ε * (max 0 r + ε)⁻¹) * Real.sqrt (ε * (max 0 r + ε)⁻¹) =
            ε * (r + ε)⁻¹ := by rw [← sq, Real.sq_sqrt (by positivity), max_eq_right hr0]
        rw [h1, h2]; have : r + ε ≠ 0 := by linarith
        field_simp; ring
      rw [heq]; exact isPositive_star_mul_self v
    let x' : M.toStarSubalgebra := ⟨u, hNM huN⟩ * x * ⟨u, hNM huN⟩
    have hx'p : x'.1.IsPositive := by
      have hp := isPositive_conj hx u; rw [husa.star_eq] at hp; exact hp
    have hEx' : (E x').1 = u * a * u := congrArg Subtype.val (hEbim ⟨u, huN⟩ ⟨u, huN⟩ x)
    have h1Ex' : (1 - (E x').1).IsPositive := by rw [hEx']; exact h1uau
    have hconj := isPositive_conj (hunit x' hx'p h1Ex') d
    change (star d * (1 - c • (u * x.1 * u)) * d).IsPositive at hconj
    rw [hdsa.star_eq, mul_sub, mul_one, sub_mul, hdd, mul_smul_comm, smul_mul_assoc] at hconj
    have hdud : d * (u * x.1 * u) * d = x.1 := by
      calc d * (u * x.1 * u) * d = (d * u) * x.1 * (u * d) := by simp only [mul_assoc]
        _ = x.1 := by rw [hdu, hud, one_mul, mul_one]
    rwa [hdud] at hconj
  have hgsa : IsSelfAdjoint (a - c • x.1) := by
    rw [real_smul_eq]; change star (a - (c : ℂ) • x.1) = a - (c : ℂ) • x.1
    rw [star_sub, hasa.star_eq, star_smul, hx.isSelfAdjoint.star_eq, Complex.star_def,
      Complex.conj_ofReal]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hgsa, fun ξ => ?_⟩
  by_contra hlt; push Not at hlt
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply, map_zero, inner_zero_left, map_zero,
      lt_self_iff_false] at hlt
  · have hnp : 0 < ‖ξ‖ ^ 2 := by positivity
    let r0 := (inner ℂ ((a - c • x.1) ξ) ξ).re
    have hr0 : r0 < 0 := by
      simpa only [r0, ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex] using hlt
    let ε : ℝ := (-r0) / (2 * ‖ξ‖ ^ 2)
    have hp : 0 ≤ (inner ℂ ((a + ε • (1 : H →L[ℂ] H) - c • x.1) ξ) ξ).re := by
      simpa only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex] using
        (heps ε (div_pos (by linarith) (by positivity))).2 ξ
    have heq : (a + ε • (1 : H →L[ℂ] H) - c • x.1) ξ = (a - c • x.1) ξ + (ε : ℂ) • ξ := by
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_apply, real_smul_eq]; abel
    have hre : (inner ℂ ((ε : ℂ) • ξ) ξ).re = ε * ‖ξ‖ ^ 2 := by
      rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
      have hc : ((‖ξ‖ : ℂ) ^ 2) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by norm_cast
      change ((ε : ℂ) * ((‖ξ‖ : ℂ) ^ 2)).re = _
      rw [hc, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [heq, inner_add_left, Complex.add_re, hre] at hp
    have : ε * ‖ξ‖ ^ 2 = (-r0) / 2 := by dsimp only [ε]; field_simp
    linarith

private theorem isPositive_one_sub_mul_star {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {w : K →L[ℂ] K}
    (h : (1 - star w * w).IsPositive) : (1 - w * star w).IsPositive := by
  have hnw : ‖w‖ ^ 2 ≤ 1 := by
    have h1 := norm_le_of_isPositive_of_le zero_le_one (isPositive_star_mul_self w)
      (by simpa only [one_smul] using h)
    rwa [CStarRing.norm_star_mul_self, ← sq] at h1
  let t : K →L[ℂ] K := (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) • 1
  have ht : (1 - ‖star w‖ ^ 2) • (1 : K →L[ℂ] K) = star t * t := by
    dsimp only [t]; rw [norm_star, star_smul, star_one, smul_mul_smul, mul_one, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by linarith), ← real_smul_eq]
  rw [show (1 : K →L[ℂ] K) - w * star w = star t * t +
      (‖star w‖ ^ 2 • (1 : K →L[ℂ] K) - star (star w) * star w) by
    rw [← ht, star_star, sub_smul, one_smul]; abel]
  exact (isPositive_star_mul_self t).add (isPositive_norm_sq_sub_star_mul_self (star w))

private theorem starAlgEquiv_sub_smul {H K : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    {P : VonNeumannAlgebra H} {Q : VonNeumannAlgebra K}
    (Φ : P.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra)
    (a b : P.toStarSubalgebra) (c : ℂ) :
    (Φ (a - c • b)).1 = (Φ a).1 - c • (Φ b).1 := by
  have h1 : Φ (a - c • b) = Φ a - Φ (c • b) := map_sub Φ a (c • b)
  exact (congrArg Subtype.val h1).trans
    (congrArg ((Φ a).1 - ·) (congrArg Subtype.val (Φ.map_smul' c b)))

private theorem starAlgEquiv_one_sub_smul {H K : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    {P : VonNeumannAlgebra H} {Q : VonNeumannAlgebra K}
    (Φ : P.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra) (b : P.toStarSubalgebra) (c : ℂ) :
    (Φ (1 - c • b)).1 = 1 - c • (Φ b).1 :=
  (starAlgEquiv_sub_smul Φ 1 b c).trans
    (congrArg (· - c • (Φ b).1) (congrArg Subtype.val (map_one Φ)))

private theorem trace_sub {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P : VonNeumannAlgebra H} (τ : NormalFaithfulTracialState P)
    (a b : P.toStarSubalgebra) : τ.toFun (a - b) = τ.toFun a - τ.toFun b :=
  eq_sub_of_add_eq ((τ.toFun.map_add' (a - b) b).symm.trans (congrArg τ.toFun (sub_add_cancel a b)))

private theorem linMap_sub {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P Q : VonNeumannAlgebra H}
    (E : P.toStarSubalgebra →ₗ[ℂ] Q.toStarSubalgebra) (a b : P.toStarSubalgebra) :
    E (a - b) = E a - E b :=
  eq_sub_of_add_eq ((E.map_add' (a - b) b).symm.trans (congrArg E (sub_add_cancel a b)))

private theorem starAlgEquiv_one_sub_smul_pos {H K : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    {P : VonNeumannAlgebra H} {Q : VonNeumannAlgebra K}
    (Φ : P.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra) (x : P.toStarSubalgebra) (r : ℝ)
    (h : (1 - ((r : ℝ) : ℂ) • (Φ x).1).IsPositive) : (1 - r • x.1).IsPositive := by
  have hp : (1 - (r : ℂ) • x.1).IsPositive := (starAlgEquiv_isPositive Φ (1 - (r : ℂ) • x)).mp
    (by rwa [starAlgEquiv_one_sub_smul Φ x])
  rwa [← real_smul_eq r x.1] at hp

private theorem condExp_eq_of_trace {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : VonNeumannAlgebra H} (hAB : A ≤ B)
    (τ : NormalFaithfulTracialState B) (a b : A.toStarSubalgebra)
    (h : ∀ y : A.toStarSubalgebra,
      τ.toFun (⟨y.1, hAB y.2⟩ * ⟨a.1, hAB a.2⟩) = τ.toFun (⟨y.1, hAB y.2⟩ * ⟨b.1, hAB b.2⟩)) :
    a = b := by
  let r : A.toStarSubalgebra := a - b
  refine sub_eq_zero.mp (Subtype.ext (congrArg (fun t : B.toStarSubalgebra => t.1)
    (τ.eq_zero_of_map_star_mul_self ⟨r.1, hAB r.2⟩ ?_)))
  have hsr : star (⟨r.1, hAB r.2⟩ : B.toStarSubalgebra) * ⟨r.1, hAB r.2⟩ =
      ⟨(star r).1, hAB (star r).2⟩ * ⟨a.1, hAB a.2⟩ -
        ⟨(star r).1, hAB (star r).2⟩ * ⟨b.1, hAB b.2⟩ :=
    Subtype.ext (mul_sub (star r.1) a.1 b.1)
  exact (congrArg τ.toFun hsr).trans ((trace_sub τ _ _).trans (sub_eq_zero.mpr (h (star r))))

private theorem basicConstruction_unit_bound {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {N M : VonNeumannAlgebra H} {M₀ M₁ : VonNeumannAlgebra K}
    (hNM : N ≤ M) (hM₀₁ : M₀ ≤ M₁) (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] M₀.toStarSubalgebra)
    {e : K →L[ℂ] K} (heM₁ : e ∈ M₁) (hesa : IsSelfAdjoint e) (heid : e * e = e)
    (hcomm : ∀ (y : H →L[ℂ] H) (hy : y ∈ N), e * (Φ ⟨y, hNM hy⟩).1 = (Φ ⟨y, hNM hy⟩).1 * e)
    (E : M.toStarSubalgebra →ₗ[ℂ] N.toStarSubalgebra)
    (hexe : ∀ x : M.toStarSubalgebra, e * (Φ x).1 * e = (Φ ⟨(E x).1, hNM (E x).2⟩).1 * e)
    {idx : ℝ}
    (E₀ : M₁.toStarSubalgebra →ₗ[ℂ] M₀.toStarSubalgebra)
    (hE₀bim : ∀ (y₁ y₂ : M₀.toStarSubalgebra) (x : M₁.toStarSubalgebra),
      E₀ (⟨y₁.1, hM₀₁ y₁.2⟩ * x * ⟨y₂.1, hM₀₁ y₂.2⟩) = y₁ * E₀ x * y₂)
    (hE₀1 : (E₀ 1).1 = 1) (hE₀pos : ∀ x : M₁.toStarSubalgebra, x.1.IsPositive → (E₀ x).1.IsPositive)
    (hE₀e : (E₀ ⟨e, heM₁⟩).1 = ((idx⁻¹ : ℝ) : ℂ) • 1)
    (x' : M.toStarSubalgebra) (hx'pos : x'.1.IsPositive)
    (h1Ex' : (1 - (E x').1).IsPositive) : (1 - idx⁻¹ • x'.1).IsPositive := by
  obtain ⟨s, hsM, hssa, hssq⟩ := isPositive_exists_sqrt_mem M x'.2 hx'pos
  let sM : M.toStarSubalgebra := ⟨s, hsM⟩
  have hsΦsa : IsSelfAdjoint (Φ sM : K →L[ℂ] K) := by
    have h1 : Φ (star sM) = star (Φ sM) := map_star Φ sM
    rw [show star sM = sM from Subtype.ext hssa.star_eq] at h1
    exact congrArg (fun t : M₀.toStarSubalgebra => t.1) h1.symm
  have hsΦsq : (Φ sM : K →L[ℂ] K) * (Φ sM).1 = (Φ x').1 :=
    (congrArg (fun t : M₀.toStarSubalgebra => t.1) (map_mul Φ sM sM).symm).trans
      (congrArg (fun t : M.toStarSubalgebra => (Φ t).1) (Subtype.ext hssq.symm))
  let w : K →L[ℂ] K := (Φ sM).1 * e
  have h1ww : (1 - star w * w).IsPositive := by
    have hsww : star w * w = (Φ ⟨(E x').1, hNM (E x').2⟩).1 * e := by
      dsimp only [w]; rw [star_mul, hesa.star_eq, hsΦsa.star_eq, mul_assoc,
        show (Φ sM).1 * ((Φ sM).1 * e) = (Φ x').1 * e by rw [← mul_assoc, hsΦsq],
        ← mul_assoc, hexe x']
    let q : M.toStarSubalgebra := 1 - ⟨(E x').1, hNM (E x').2⟩
    have hdec : 1 - star w * w = (1 - e) + star e * (Φ q).1 * e := by
      have hΦq : (Φ q).1 = 1 - (Φ ⟨(E x').1, hNM (E x').2⟩).1 := by
        exact (congrArg Subtype.val (map_sub Φ 1 _)).trans (congrArg (· - (Φ ⟨(E x').1,
          hNM (E x').2⟩).1) (congrArg Subtype.val (map_one Φ)))
      rw [hsww, hesa.star_eq, hΦq, mul_sub, mul_one, sub_mul, hcomm _ (E x').2,
        mul_assoc, heid]; abel
    rw [hdec]
    exact (isPositive_proj_compl hesa heid).2.add
      (isPositive_conj ((starAlgEquiv_isPositive Φ q).mpr h1Ex') e)
  have h1ww' : (1 - w * star w).IsPositive := isPositive_one_sub_mul_star h1ww
  have hwM₁ : w * star w ∈ M₁ := by
    dsimp only [w]; rw [star_mul, hesa.star_eq, hsΦsa.star_eq, mul_assoc, ← mul_assoc e, heid]
    exact M₁.mul_mem (hM₀₁ (Φ sM).2) (M₁.mul_mem heM₁ (hM₀₁ (Φ sM).2))
  refine starAlgEquiv_one_sub_smul_pos Φ x' idx⁻¹ ?_
  have hsub : (⟨1 - w * star w, M₁.sub_mem M₁.one_mem hwM₁⟩ : M₁.toStarSubalgebra) =
      1 - ⟨(Φ sM).1, hM₀₁ (Φ sM).2⟩ * ⟨e, heM₁⟩ * ⟨(Φ sM).1, hM₀₁ (Φ sM).2⟩ := Subtype.ext (by
    change 1 - w * star w = 1 - (Φ sM).1 * e * (Φ sM).1
    dsimp only [w]; rw [star_mul, hesa.star_eq, hsΦsa.star_eq, mul_assoc, ← mul_assoc e, heid,
      mul_assoc])
  have hE₀w : (E₀ ⟨1 - w * star w, M₁.sub_mem M₁.one_mem hwM₁⟩).1 =
      1 - ((idx⁻¹ : ℝ) : ℂ) • (Φ x').1 := by
    rw [hsub, linMap_sub E₀]; change (E₀ 1).1 - (E₀ _).1 = _
    rw [hE₀1, hE₀bim (Φ sM) (Φ sM) ⟨e, heM₁⟩]; change 1 - (Φ sM).1 * (E₀ ⟨e, heM₁⟩).1 * (Φ sM).1 = _
    rw [hE₀e, mul_smul_comm, mul_one, smul_mul_assoc, hsΦsq]
  have hp := hE₀pos ⟨1 - w * star w, M₁.sub_mem M₁.one_mem hwM₁⟩ h1ww'
  rwa [hE₀w] at hp

private theorem jonesProjection_exe {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {N M : VonNeumannAlgebra H} {M₀ : VonNeumannAlgebra K} (hNM : N ≤ M)
    (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] M₀.toStarSubalgebra) (Ω : K)
    (τ : NormalFaithfulTracialState M)
    (htr : ∀ x : M.toStarSubalgebra, inner ℂ Ω ((Φ x : K →L[ℂ] K) Ω) = τ.toFun x)
    (E : M.toStarSubalgebra →ₗ[ℂ] N.toStarSubalgebra)
    (hEtr : ∀ (x : M.toStarSubalgebra) (y : N.toStarSubalgebra),
      τ.toFun (⟨y.1, hNM y.2⟩ * ⟨(E x).1, hNM (E x).2⟩) = τ.toFun (⟨y.1, hNM y.2⟩ * x))
    (hEbim : ∀ (y₁ y₂ : N.toStarSubalgebra) (x : M.toStarSubalgebra),
      E (⟨y₁.1, hNM y₁.2⟩ * x * ⟨y₂.1, hNM y₂.2⟩) = y₁ * E x * y₂)
    (x : M.toStarSubalgebra) :
    let e := jonesProjection N M M₀ Φ Ω
    e * (Φ x : K →L[ℂ] K) * e = (Φ ⟨(E x).1, hNM (E x).2⟩ : K →L[ℂ] K) * e := by
  let U := jonesSubspace N M M₀ Φ Ω
  have : CompleteSpace U := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let e : K →L[ℂ] K := jonesProjection N M M₀ Φ Ω
  let U₀ : Submodule ℂ K := Submodule.span ℂ
    {ξ : K | ∃ w : M.toStarSubalgebra, w.1 ∈ N ∧ ξ = (Φ w : K →L[ℂ] K) Ω}
  have hΦi : ∀ a b : M.toStarSubalgebra,
      inner ℂ ((Φ a : K →L[ℂ] K) Ω) ((Φ b : K →L[ℂ] K) Ω) = τ.toFun (star a * b) := fun a b => by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    change inner ℂ Ω (((star (Φ a : K →L[ℂ] K)) * (Φ b : K →L[ℂ] K)) Ω) = _
    rw [show star (Φ a : K →L[ℂ] K) * (Φ b : K →L[ℂ] K) = (Φ (star a * b) : K →L[ℂ] K) from
      (congrArg₂ (· * ·) (congrArg Subtype.val (Φ.map_star' a)).symm rfl).trans
        (congrArg Subtype.val (Φ.map_mul' (star a) b)).symm, htr]
  have honU₀ : ∀ ξ ∈ U₀, e ((Φ x : K →L[ℂ] K) ξ) =
      (Φ ⟨(E x).1, hNM (E x).2⟩ : K →L[ℂ] K) ξ := fun ξ hξ =>
    Submodule.span_induction
      (by
        rintro _ ⟨y, hyN, rfl⟩
        let exy : M.toStarSubalgebra := ⟨(E (x * y)).1, hNM (E (x * y)).2⟩
        have hexy : exy = ⟨(E x).1, hNM (E x).2⟩ * y := Subtype.ext
          ((congrArg (fun a => (E a).1) (Subtype.ext (by
            change x.1 * y.1 = 1 * x.1 * y.1; rw [one_mul]) :
            x * y = ⟨(1 : N.toStarSubalgebra).1, hNM N.one_mem⟩ * x * y)).trans
            ((congrArg Subtype.val (hEbim 1 ⟨y.1, hyN⟩ x)).trans
              (congrArg (· * y.1) (one_mul (E x).1))))
        have horth : (Φ (x * y) : K →L[ℂ] K) Ω - (Φ exy : K →L[ℂ] K) Ω ∈ Uᗮ := by
          rw [Submodule.mem_orthogonal]
          have hUo : ∀ ζ ∈ U₀, inner ℂ ζ ((Φ (x * y)).1 Ω - (Φ exy).1 Ω) = 0 := fun ζ hζ =>
            Submodule.span_induction
              (by rintro _ ⟨z, hzN, rfl⟩; rw [inner_sub_right, hΦi, hΦi, sub_eq_zero]
                  exact (hEtr (x * y) ⟨star z.1, N.star_mem' hzN⟩).symm)
              (by simp) (fun _ _ _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
              (fun _ _ _ ha => by rw [inner_smul_left, ha, mul_zero]) hζ
          let δ : K := (Φ (x * y)).1 Ω - (Φ exy).1 Ω
          exact fun ζ hζ => closure_minimal (s := (U₀ : Set K)) (t := {w : K | inner ℂ w δ = 0})
            hUo (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hζ
        have hd : (Φ (x * y)).1 Ω = (Φ exy).1 Ω + ((Φ (x * y)).1 Ω - (Φ exy).1 Ω) := by abel
        have hm : (Φ x).1 ((Φ y).1 Ω) = (Φ (x * y)).1 Ω :=
          congrArg (fun S : M₀.toStarSubalgebra => S.1 Ω) (Φ.map_mul' x y).symm
        rw [hm, hd, map_add]
        change U.starProjection _ + U.starProjection _ = _
        rw [Submodule.starProjection_eq_self_iff.mpr (show (Φ exy).1 Ω ∈ U from
            Submodule.le_topologicalClosure U₀ (Submodule.subset_span ⟨exy, (E (x * y)).2, rfl⟩)),
          (Submodule.starProjection_apply_eq_zero_iff U).mpr horth, add_zero, hexy]
        exact congrArg (fun S : M₀.toStarSubalgebra => S.1 Ω) (Φ.map_mul' _ y))
      (by simp) (fun _ _ _ _ ha hb => by simp only [map_add, ha, hb])
      (fun _ _ _ ha => by simp only [map_smul, ha]) hξ
  have honU : ∀ ξ ∈ U, e ((Φ x).1 ξ) = (Φ ⟨(E x).1, hNM (E x).2⟩).1 ξ := fun ξ hξ =>
    closure_minimal (s := (U₀ : Set K))
      (t := {w : K | e ((Φ x).1 w) = (Φ ⟨(E x).1, hNM (E x).2⟩).1 w}) honU₀
      (isClosed_eq (e.continuous.comp (Φ x).1.continuous)
        (Φ ⟨(E x).1, hNM (E x).2⟩).1.continuous) hξ
  exact ContinuousLinearMap.ext fun ξ => honU (e ξ) (Submodule.starProjection_apply_mem U ξ)

private theorem basicConstruction_condExp_jones {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {M₀ M₁ : VonNeumannAlgebra K} (hM₀₁ : M₀ ≤ M₁)
    (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] M₀.toStarSubalgebra) (Ω : K)
    (τ₁ : NormalFaithfulTracialState M₁) {e : K →L[ℂ] K} (heM₁ : e ∈ M₁) {idx : ℝ}
    (hτ₁₀ : ∀ (x : M.toStarSubalgebra) (hx : (Φ x).1 ∈ M₁),
      τ₁.toFun ⟨(Φ x).1, hx⟩ = inner ℂ Ω ((Φ x).1 Ω))
    (hτ₁e : ∀ (x : M.toStarSubalgebra) (hx : (Φ x).1 * e ∈ M₁),
      τ₁.toFun ⟨(Φ x).1 * e, hx⟩ = ((idx⁻¹ : ℝ) : ℂ) * inner ℂ Ω ((Φ x).1 Ω))
    (E₀ : M₁.toStarSubalgebra →ₗ[ℂ] M₀.toStarSubalgebra)
    (hE₀tr : ∀ (x : M₁.toStarSubalgebra) (y : M₀.toStarSubalgebra),
      τ₁.toFun (⟨y.1, hM₀₁ y.2⟩ * ⟨(E₀ x).1, hM₀₁ (E₀ x).2⟩) = τ₁.toFun (⟨y.1, hM₀₁ y.2⟩ * x)) :
    (E₀ ⟨e, heM₁⟩).1 = ((idx⁻¹ : ℝ) : ℂ) • 1 := by
  let c : ℂ := ((idx⁻¹ : ℝ) : ℂ)
  let c0 : M₀.toStarSubalgebra := ⟨c • 1, M₀.smul_mem M₀.one_mem c⟩
  refine congrArg (fun w : M₀.toStarSubalgebra => w.1)
    (condExp_eq_of_trace hM₀₁ τ₁ (E₀ ⟨e, heM₁⟩) c0 fun y => ?_)
  let z := Φ.symm y
  have hz : (Φ z).1 = y.1 := congrArg (fun w : M₀.toStarSubalgebra => w.1) (Φ.apply_symm_apply y)
  have h1 : τ₁.toFun (⟨y.1, hM₀₁ y.2⟩ * ⟨e, heM₁⟩) = c * inner ℂ Ω ((Φ z).1 Ω) :=
    (congrArg τ₁.toFun (Subtype.ext (congrArg (· * e) hz.symm))).trans
      (hτ₁e z (by rw [hz]; exact M₁.mul_mem (hM₀₁ y.2) heM₁))
  have h2 : inner ℂ Ω ((Φ z).1 Ω) = τ₁.toFun ⟨y.1, hM₀₁ y.2⟩ :=
    (hτ₁₀ z (by rw [hz]; exact hM₀₁ y.2)).symm.trans (congrArg τ₁.toFun (Subtype.ext hz))
  have hm : (⟨y.1, hM₀₁ y.2⟩ : M₁.toStarSubalgebra) * ⟨c0.1, hM₀₁ c0.2⟩ =
      c • ⟨y.1, hM₀₁ y.2⟩ :=
    Subtype.ext (by change y.1 * (c • 1) = c • y.1; rw [mul_smul_comm, mul_one])
  have h3 : τ₁.toFun (⟨y.1, hM₀₁ y.2⟩ * ⟨c0.1, hM₀₁ c0.2⟩) = c * τ₁.toFun ⟨y.1, hM₀₁ y.2⟩ :=
    (congrArg τ₁.toFun hm).trans ((τ₁.toFun.map_smul' c _).trans (smul_eq_mul c _))
  exact (hE₀tr ⟨e, heM₁⟩ y).trans ((h1.trans (congrArg (c * ·) h2)).trans h3.symm)

private theorem jonesProjection_comm_sub {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {N M : VonNeumannAlgebra H} {M₀ : VonNeumannAlgebra K}
    (hNM : N ≤ M) (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] M₀.toStarSubalgebra) (Ω : K)
    (y : H →L[ℂ] H) (hy : y ∈ N) :
    jonesProjection N M M₀ Φ Ω * (Φ ⟨y, hNM hy⟩ : K →L[ℂ] K) =
      (Φ ⟨y, hNM hy⟩ : K →L[ℂ] K) * jonesProjection N M M₀ Φ Ω := by
  let U := jonesSubspace N M M₀ Φ Ω
  have : CompleteSpace U := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let e : K →L[ℂ] K := jonesProjection N M M₀ Φ Ω
  have hesa : IsSelfAdjoint e := isSelfAdjoint_starProjection U
  let U₀ : Submodule ℂ K := Submodule.span ℂ
    {ξ : K | ∃ x : M.toStarSubalgebra, (x : H →L[ℂ] H) ∈ N ∧ ξ = (Φ x : K →L[ℂ] K) Ω}
  have hinv : ∀ (z : H →L[ℂ] H) (hz : z ∈ N), ∀ ξ ∈ U, (Φ ⟨z, hNM hz⟩ : K →L[ℂ] K) ξ ∈ U :=
    fun z hz ξ hξ =>
      (U₀.topologicalClosure_minimal (t := U.comap (Φ ⟨z, hNM hz⟩ : K →L[ℂ] K).toLinearMap)
        (fun w hw => Submodule.span_induction
          (by rintro _ ⟨x, hxN, rfl⟩; exact Submodule.le_topologicalClosure U₀
                (Submodule.subset_span ⟨⟨z, hNM hz⟩ * x, N.mul_mem hz hxN,
                  congrArg (fun S : M₀.toStarSubalgebra => (S : K →L[ℂ] K) Ω)
                    (Φ.map_mul' ⟨z, hNM hz⟩ x).symm⟩))
          (Submodule.zero_mem _)
          (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
          (fun c _ _ ha => Submodule.smul_mem _ c ha) hw)
        ((Submodule.isClosed_topologicalClosure U₀).preimage
          (Φ ⟨z, hNM hz⟩ : K →L[ℂ] K).continuous)) hξ
  have h1 : e * (Φ ⟨y, hNM hy⟩ : K →L[ℂ] K) * e = (Φ ⟨y, hNM hy⟩ : K →L[ℂ] K) * e :=
    ContinuousLinearMap.ext fun ξ => Submodule.starProjection_eq_self_iff.mpr
      (hinv y hy (e ξ) (Submodule.starProjection_apply_mem U ξ))
  have h2 : e * (Φ ⟨star y, hNM (N.star_mem' hy)⟩ : K →L[ℂ] K) * e =
      (Φ ⟨star y, hNM (N.star_mem' hy)⟩ : K →L[ℂ] K) * e :=
    ContinuousLinearMap.ext fun ξ => Submodule.starProjection_eq_self_iff.mpr
      (hinv (star y) (N.star_mem' hy) (e ξ) (Submodule.starProjection_apply_mem U ξ))
  rw [show (Φ ⟨star y, hNM (N.star_mem' hy)⟩ : K →L[ℂ] K) = star (Φ ⟨y, hNM hy⟩).1 from
    congrArg Subtype.val (Φ.map_star' ⟨y, hNM hy⟩)] at h2
  have hs := congrArg star h2
  simp only [star_mul, star_star, hesa.star_eq, ← mul_assoc] at hs
  exact hs.symm.trans h1

private theorem standardBasicConstruction_pimsner_popa {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {N M : VonNeumannAlgebra H} {M₀ M₁ : VonNeumannAlgebra K}
    {Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] M₀.toStarSubalgebra} {Ω : K} {idx : ℝ}
    (hB : IsStandardBasicConstruction N M M₀ M₁ Φ Ω idx) :
    let e := jonesProjection N M M₀ Φ Ω
    1 ≤ idx ∧ M₀ ≤ M₁ ∧ e ∈ M₁ ∧ IsSelfAdjoint e ∧ e * e = e ∧
    (∀ (y : H →L[ℂ] H) (hy : y ∈ N),
      e * (Φ ⟨y, hB.2.1 hy⟩ : K →L[ℂ] K) = (Φ ⟨y, hB.2.1 hy⟩ : K →L[ℂ] K) * e) ∧
    (∀ x ∈ M₀, ∃ (y : H →L[ℂ] H) (hy : y ∈ N),
      e * x * e = (Φ ⟨y, hB.2.1 hy⟩ : K →L[ℂ] K) * e) ∧
    (∃ τ : NormalFaithfulTracialState M,
      (∀ x : M.toStarSubalgebra, inner ℂ Ω ((Φ x : K →L[ℂ] K) Ω) = τ.toFun x) ∧
      ∀ (E : M.toStarSubalgebra →ₗ[ℂ] N.toStarSubalgebra),
        (∀ (x : M.toStarSubalgebra) (y : N.toStarSubalgebra),
          τ.toFun (⟨(y : H →L[ℂ] H), hB.2.1 y.2⟩ *
            ⟨(E x : H →L[ℂ] H), hB.2.1 (E x).2⟩) =
          τ.toFun (⟨(y : H →L[ℂ] H), hB.2.1 y.2⟩ * x)) →
        ∀ x : M.toStarSubalgebra, (x : H →L[ℂ] H).IsPositive →
          ((E x : H →L[ℂ] H) - idx⁻¹ • (x : H →L[ℂ] H)).IsPositive) := by
  obtain ⟨hidx, hNM, _, ⟨τ, htr⟩, hgen, _, ⟨τ₁, hτ₁₀, hτ₁e⟩⟩ := hB
  let U := jonesSubspace N M M₀ Φ Ω
  have : CompleteSpace U := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let e : K →L[ℂ] K := jonesProjection N M M₀ Φ Ω
  have hM₀₁ : M₀ ≤ M₁ := fun x hx => by rw [hgen]; exact subset_vonNeumannGenerate _ (Or.inl hx)
  have heM₁ : e ∈ M₁ := by rw [hgen]; exact subset_vonNeumannGenerate _ (Or.inr rfl)
  have hesa : IsSelfAdjoint e := isSelfAdjoint_starProjection U
  have heid : e * e = e := U.isIdempotentElem_starProjection
  have h1e : (Φ 1 : K →L[ℂ] K) * e = e := by
    rw [show (Φ 1 : K →L[ℂ] K) = 1 from congrArg Subtype.val (map_one Φ), one_mul]
  have hτe : τ₁.toFun ⟨e, heM₁⟩ = ((idx⁻¹ : ℝ) : ℂ) := by
    have h := hτ₁e 1 (by rw [h1e]; exact heM₁)
    rw [htr 1, τ.map_one, mul_one] at h
    exact (congrArg τ₁.toFun (Subtype.ext h1e.symm)).trans h
  have h1le : 1 ≤ idx := by
    have hpos := (trace_isPositive_nonneg τ₁
      (x := ⟨1 - e, M₁.sub_mem M₁.one_mem heM₁⟩) (isPositive_proj_compl hesa heid).2).1
    have hsub : (⟨1 - e, M₁.sub_mem M₁.one_mem heM₁⟩ : M₁.toStarSubalgebra) = 1 - ⟨e, heM₁⟩ :=
      rfl
    rw [hsub, trace_sub τ₁, τ₁.map_one, hτe] at hpos
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hpos
    have hi : idx⁻¹ ≤ 1 := by linarith
    have hm := mul_le_mul_of_nonneg_left hi (le_of_lt hidx)
    rwa [mul_inv_cancel₀ (ne_of_gt hidx), mul_one] at hm
  have hcomm := jonesProjection_comm_sub hNM Φ Ω
  obtain ⟨E, _, hEtr, hEbim, _, hEpos, _⟩ := exists_conditional_expectation hNM τ
  have hexe : ∀ x : M.toStarSubalgebra,
      e * (Φ x : K →L[ℂ] K) * e = (Φ ⟨(E x).1, hNM (E x).2⟩ : K →L[ℂ] K) * e :=
    jonesProjection_exe hNM Φ Ω τ htr E hEtr hEbim
  have hcompress : ∀ x ∈ M₀, ∃ (y : H →L[ℂ] H) (hy : y ∈ N),
      e * x * e = (Φ ⟨y, hNM hy⟩ : K →L[ℂ] K) * e := fun x hx => by
    let xm := Φ.symm ⟨x, hx⟩
    refine ⟨(E xm : H →L[ℂ] H), (E xm).2, ?_⟩
    have h := hexe xm
    rwa [show (Φ xm : K →L[ℂ] K) = x from congrArg Subtype.val (Φ.apply_symm_apply ⟨x, hx⟩)] at h
  refine ⟨h1le, hM₀₁, heM₁, hesa, heid, hcomm, hcompress, τ, htr, ?_⟩
  intro E' hE'tr x hx
  have hEE' : E' x = E x :=
    condExp_eq_of_trace hNM τ (E' x) (E x) fun y => (hE'tr x y).trans (hEtr x y).symm
  rw [show (E' x : H →L[ℂ] H) = (E x).1 from congrArg Subtype.val hEE']
  obtain ⟨E₀, hE₀id, hE₀tr, hE₀bim, _, hE₀pos, _⟩ := exists_conditional_expectation hM₀₁ τ₁
  have hE₀e : (E₀ ⟨e, heM₁⟩ : K →L[ℂ] K) = ((idx⁻¹ : ℝ) : ℂ) • 1 :=
    basicConstruction_condExp_jones hM₀₁ Φ Ω τ₁ heM₁ hτ₁₀ hτ₁e E₀ hE₀tr
  have hE₀1 : (E₀ 1).1 = 1 := congrArg (fun w : M₀.toStarSubalgebra => w.1) (hE₀id 1)
  exact pimsner_popa_pos_step hNM E hEbim hEpos
    (basicConstruction_unit_bound hNM hM₀₁ Φ heM₁ hesa heid hcomm E hexe E₀ hE₀bim
      hE₀1 hE₀pos hE₀e) x hx

private theorem factor_relComm_orthProj_bound {K : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {P₀ P : VonNeumannAlgebra K} (hP₀P : P₀ ≤ P) (hfac : IsFactor P₀)
    (τ : NormalFaithfulTracialState P) {c : ℝ} (hc : 0 < c)
    (hpp : ∀ (E : P.toStarSubalgebra →ₗ[ℂ] P₀.toStarSubalgebra),
      (∀ (x : P.toStarSubalgebra) (y : P₀.toStarSubalgebra),
        τ.toFun (⟨y.1, hP₀P y.2⟩ * ⟨(E x).1, hP₀P (E x).2⟩) = τ.toFun (⟨y.1, hP₀P y.2⟩ * x)) →
      ∀ x : P.toStarSubalgebra, x.1.IsPositive → ((E x).1 - c • x.1).IsPositive)
    {r : ℕ} (p : Fin r → K →L[ℂ] K)
    (hp : ∀ i, p i ∈ P ∧ p i ∈ P₀.commutant ∧ p i ≠ 0 ∧ IsSelfAdjoint (p i) ∧ p i * p i = p i)
    (horth : ∀ i j, i ≠ j → p i * p j = 0) :
    r ≤ Nat.floor c⁻¹ := by
  obtain ⟨E, _, hEtr, _, _, _, hEcomm⟩ := exists_conditional_expectation hP₀P τ
  have hone : ∀ i, c ≤ (τ.toFun ⟨p i, (hp i).1⟩).re := fun i => by
    let pi : P.toStarSubalgebra := ⟨p i, (hp i).1⟩
    have hcen : (E pi : K →L[ℂ] K) ∈ P₀.commutant := by
      rw [VonNeumannAlgebra.mem_commutant_iff]
      intro u hu; exact hEcomm pi u hu ((VonNeumannAlgebra.mem_commutant_iff.mp (hp i).2.1) u hu)
    obtain ⟨α, hα⟩ := hfac.2 (E pi).1 (E pi).2 hcen
    have hαeq : α = τ.toFun pi := by
      have h1 := hEtr pi 1
      have h1l : (⟨(1 : P₀.toStarSubalgebra).1, hP₀P P₀.one_mem⟩ : P.toStarSubalgebra) = 1 := rfl
      rw [h1l, one_mul, one_mul] at h1
      have h2 : (⟨(E pi).1, hP₀P (E pi).2⟩ : P.toStarSubalgebra) = α • 1 := Subtype.ext hα
      rw [h2, map_smul, τ.map_one, smul_eq_mul, mul_one] at h1; exact h1
    have hpos := hpp E hEtr pi (isPositive_proj_compl (hp i).2.2.2.1 (hp i).2.2.2.2).1
    rw [hα] at hpos
    have hne : ∃ ξ : K, p i ξ ≠ 0 := by
      by_contra hall; push Not at hall; exact (hp i).2.2.1 (ContinuousLinearMap.ext hall)
    obtain ⟨ξ, hξ⟩ := hne
    let η : K := p i ξ
    have hpη : p i η = η := by
      change (p i * p i) ξ = p i ξ; rw [(hp i).2.2.2.2]
    have hηpos : 0 < ‖η‖ ^ 2 := by positivity
    have hre : 0 ≤ (inner ℂ ((α • (1 : K →L[ℂ] K) - c • p i) η) η).re := by
      simpa only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex] using hpos.2 η
    rw [sub_apply, smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      smul_apply, hpη, real_smul_eq,
      ← sub_smul, inner_smul_left, inner_self_eq_norm_sq_to_K] at hre
    have hre' : 0 ≤ (α.re - c) * ‖η‖ ^ 2 := by
      have : (starRingEnd ℂ (α - (c : ℂ)) * ((‖η‖ : ℂ) ^ 2)).re = (α.re - c) * ‖η‖ ^ 2 := by
        have hcast : ((‖η‖ : ℂ) ^ 2) = ((‖η‖ ^ 2 : ℝ) : ℂ) := by norm_cast
        rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          Complex.conj_re, Complex.sub_re, Complex.ofReal_re]
      rwa [← this]
    have : 0 ≤ α.re - c := nonneg_of_mul_nonneg_left hre' hηpos
    rw [← hαeq]; linarith
  let S : K →L[ℂ] K := ∑ i, p i
  have hSP : S ∈ P := by
    have : (∑ i : Fin r, (⟨p i, (hp i).1⟩ : P.toStarSubalgebra) : P.toStarSubalgebra).1 = S := by
      simp only [AddSubmonoidClass.coe_finsetSum]; rfl
    exact this ▸ Subtype.prop _
  have hSsa : IsSelfAdjoint S := by
    change star (∑ i, p i) = ∑ i, p i
    rw [star_sum]; exact Finset.sum_congr rfl fun i _ => (hp i).2.2.2.1.star_eq
  have hSid : S * S = S := by
    dsimp only [S]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji => horth i j hji.symm)
      (fun hi => absurd (Finset.mem_univ i) hi), (hp i).2.2.2.2]
  have hSle1 : (τ.toFun ⟨S, hSP⟩).re ≤ 1 := by
    have hp1 := (trace_isPositive_nonneg τ (x := ⟨1 - S, P.sub_mem P.one_mem hSP⟩)
      (isPositive_proj_compl hSsa hSid).2).1
    have hs : (⟨1 - S, P.sub_mem P.one_mem hSP⟩ : P.toStarSubalgebra) = 1 - ⟨S, hSP⟩ := rfl
    rw [hs, map_sub, τ.map_one] at hp1
    simp only [Complex.sub_re, Complex.one_re] at hp1; linarith
  have hSsum : (τ.toFun ⟨S, hSP⟩).re = ∑ i, (τ.toFun ⟨p i, (hp i).1⟩).re := by
    have hs : (⟨S, hSP⟩ : P.toStarSubalgebra) = ∑ i, ⟨p i, (hp i).1⟩ :=
      Subtype.ext (by simp only [AddSubmonoidClass.coe_finsetSum]; rfl)
    rw [hs, map_sum, Complex.re_sum]
  have hrc : (r : ℝ) * c ≤ 1 := by
    have h1 : ∑ _i : Fin r, c ≤ ∑ i : Fin r, (τ.toFun ⟨p i, (hp i).1⟩).re :=
      Finset.sum_le_sum fun i _ => hone i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith
  refine Nat.le_floor ?_
  have := mul_le_mul_of_nonneg_right hrc (inv_nonneg.mpr (le_of_lt hc))
  rwa [mul_assoc, mul_inv_cancel₀ (ne_of_gt hc), mul_one, one_mul] at this

/-- Restriction of a faithful normal tracial state to a von Neumann subalgebra. -/
noncomputable def restrictTrace {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : VonNeumannAlgebra H} (hAB : A ≤ B)
    (τ : NormalFaithfulTracialState B) : NormalFaithfulTracialState A where
  toFun :=
    { toFun := fun x => τ.toFun ⟨x.1, hAB x.2⟩
      map_add' := fun a b => τ.toFun.map_add ⟨a.1, hAB a.2⟩ ⟨b.1, hAB b.2⟩
      map_smul' := fun c a => τ.toFun.map_smul c ⟨a.1, hAB a.2⟩ }
  map_one := τ.map_one
  map_star_mul_self_nonneg := fun x => τ.map_star_mul_self_nonneg ⟨x.1, hAB x.2⟩
  eq_zero_of_map_star_mul_self := fun x hx =>
    Subtype.ext (congrArg (fun t : B.toStarSubalgebra => t.1) (τ.eq_zero_of_map_star_mul_self ⟨x.1,
      hAB x.2⟩ hx))
  map_mul_comm := fun a b => τ.map_mul_comm ⟨a.1, hAB a.2⟩ ⟨b.1, hAB b.2⟩
  normal := fun f x hsa hm hl =>
    τ.normal (fun i => ⟨(f i).1, hAB (f i).2⟩) ⟨x.1, hAB x.2⟩ hsa hm hl

private theorem pimsner_popa_step_compose {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Bk Ak : VonNeumannAlgebra H} {B1 S1 A1 : VonNeumannAlgebra K}
    (hBkAk : Bk ≤ Ak) (hB1S : B1 ≤ S1) (hsub1 : S1 ≤ A1) (hB1A : B1 ≤ A1)
    (hfacAk : IsFactor Ak) (τk : NormalFaithfulTracialState Ak)
    (τ1 : NormalFaithfulTracialState A1)
    (Ψ : Ak.toStarSubalgebra ≃⋆ₐ[ℂ] S1.toStarSubalgebra)
    (ΦB : Bk.toStarSubalgebra ≃⋆ₐ[ℂ] B1.toStarSubalgebra)
    (hΦB : ∀ y : Bk.toStarSubalgebra, (ΦB y).1 = (Ψ ⟨y.1, hBkAk y.2⟩).1)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hppk : ∀ (Ek : Ak.toStarSubalgebra →ₗ[ℂ] Bk.toStarSubalgebra),
      (∀ x (y : Bk.toStarSubalgebra),
        τk.toFun (⟨y.1, hBkAk y.2⟩ * ⟨(Ek x).1, hBkAk (Ek x).2⟩) =
          τk.toFun (⟨y.1, hBkAk y.2⟩ * x)) →
      ∀ x : Ak.toStarSubalgebra, x.1.IsPositive → ((Ek x).1 - c₁ • x.1).IsPositive)
    (hpp1 : ∀ (Es : A1.toStarSubalgebra →ₗ[ℂ] S1.toStarSubalgebra),
      (∀ x (y : S1.toStarSubalgebra),
        τ1.toFun (⟨y.1, hsub1 y.2⟩ * ⟨(Es x).1, hsub1 (Es x).2⟩) =
          τ1.toFun (⟨y.1, hsub1 y.2⟩ * x)) →
      ∀ x : A1.toStarSubalgebra, x.1.IsPositive → ((Es x).1 - c₂ • x.1).IsPositive)
    (E : A1.toStarSubalgebra →ₗ[ℂ] B1.toStarSubalgebra)
    (hEtr : ∀ x (y : B1.toStarSubalgebra),
      τ1.toFun (⟨y.1, hB1A y.2⟩ * ⟨(E x).1, hB1A (E x).2⟩) = τ1.toFun (⟨y.1, hB1A y.2⟩ * x))
    (x : A1.toStarSubalgebra) (hx : x.1.IsPositive) :
    ((E x).1 - (c₁ * c₂) • x.1).IsPositive := by
  obtain ⟨Es, _, hEs_tr, _, _, hEs_pos, _⟩ := exists_conditional_expectation hsub1 τ1
  obtain ⟨Ek, _, hEk_tr, _, _, _, _⟩ := exists_conditional_expectation hBkAk τk
  let τS1 := restrictTrace hsub1 τ1
  have hτeq : ∀ w, (starAlgEquivPullbackTrace Ψ τS1).toFun w = τk.toFun w :=
    fun w => DFunLike.congr_fun (unique_trace_of_isFactor hfacAk _ τk) w
  let u := Ψ.symm (Es x)
  have hu : Ψ u = Es x := Ψ.apply_symm_apply (Es x)
  have hup : u.1.IsPositive := (starAlgEquiv_isPositive Ψ u).mp (by rw [hu]; exact hEs_pos x hx)
  let d : Ak.toStarSubalgebra := ⟨(Ek u).1, hBkAk (Ek u).2⟩ - (c₁ : ℂ) • u
  have hd : (Ψ d).1.IsPositive := (starAlgEquiv_isPositive Ψ d).mpr
    (by
        change ((Ek u).1 - (c₁ : ℂ) • u.1).IsPositive; rw [← real_smul_eq]
        exact hppk Ek hEk_tr u hup)
  have hdeq : (Ψ d).1 = (ΦB (Ek u)).1 - c₁ • (Es x).1 :=
    (starAlgEquiv_sub_smul Ψ ⟨(Ek u).1, hBkAk (Ek u).2⟩ u _).trans
      (by rw [← hΦB (Ek u), congrArg Subtype.val hu, ← real_smul_eq])
  rw [hdeq] at hd
  have hEeq : E x = ΦB (Ek u) := condExp_eq_of_trace hB1A τ1 (E x) (ΦB (Ek u)) fun y => by
    let yb := ΦB.symm y
    have hyb : (Ψ ⟨yb.1, hBkAk yb.2⟩).1 = y.1 :=
      (hΦB yb).symm.trans (congrArg Subtype.val (ΦB.apply_symm_apply y))
    have hl : τS1.toFun (Ψ (⟨yb.1, hBkAk yb.2⟩ * ⟨(Ek u).1, hBkAk (Ek u).2⟩)) =
        τS1.toFun (Ψ (⟨yb.1, hBkAk yb.2⟩ * u)) :=
      (hτeq _).trans ((hEk_tr u yb).trans (hτeq _).symm)
    have hm1 : (Ψ (⟨yb.1, hBkAk yb.2⟩ * ⟨(Ek u).1, hBkAk (Ek u).2⟩)).1 = y.1 * (ΦB (Ek u)).1 :=
      (congrArg Subtype.val (Ψ.map_mul' _ _)).trans (congrArg₂ (· * ·) hyb (hΦB (Ek u)).symm)
    have hm2 : (Ψ (⟨yb.1, hBkAk yb.2⟩ * u)).1 = y.1 * (Es x).1 :=
      (congrArg Subtype.val (Ψ.map_mul' _ _)).trans (congrArg₂ (· *
        ·) hyb (congrArg Subtype.val hu))
    have h3 : τ1.toFun (⟨y.1, hB1A y.2⟩ * ⟨(ΦB (Ek u)).1, hB1A (ΦB (Ek u)).2⟩) =
        τ1.toFun (⟨y.1, hB1A y.2⟩ * ⟨(Es x).1, hsub1 (Es x).2⟩) :=
      (congrArg τ1.toFun (Subtype.ext hm1.symm)).trans (hl.trans (congrArg τ1.toFun (Subtype.ext
        hm2)))
    exact (hEtr x y).trans ((hEs_tr x ⟨y.1, hB1S y.2⟩).symm.trans h3.symm)
  have hp1s : (c₁ • (Es x).1 - (c₁ * c₂) • x.1).IsPositive := by
    let p := hpp1 Es hEs_tr x hx
    have h : (c₁ • ((Es x).1 - c₂ • x.1)).IsPositive := by
      refine ⟨fun u v => ?_, fun u => ?_⟩
      · change inner ℂ (c₁ • ((Es x).1 - c₂ • x.1) u) v = inner ℂ u (c₁ • ((Es x).1 - c₂ • x.1) v)
        rw [real_smul_eq c₁, inner_smul_left, real_smul_eq c₁, inner_smul_right,
          Complex.conj_ofReal]
        exact congrArg ((c₁ : ℂ) * ·) (p.1 u v)
      · change 0 ≤ (inner ℂ (c₁ • ((Es x).1 - c₂ • x.1) u) u).re
        rw [real_smul_eq c₁, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
        exact mul_nonneg hc₁ (p.2 u)
    rwa [smul_sub, smul_smul] at h
  have hsum := hd.add hp1s
  rwa [sub_add_sub_cancel, ← congrArg Subtype.val hEeq] at hsum

private theorem tower_level_data {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} {idx : ℝ}
    (hN : IsFactor N) (hM : IsFactor M) (hNM : N ≤ M) (T : JonesTower N M idx) :
    1 ≤ idx ∧ ∀ k : ℕ,
      letI := T.instNormed k; letI := T.instInner k; letI := T.instComplete k
      IsFactor (T.alg k) ∧ IsFactor (T.subAlg k) ∧ T.subAlg k ≤ T.alg k ∧
      ∃ (B : VonNeumannAlgebra (T.space k)) (_ : B ≤ T.subAlg k)
        (hBA : B ≤ T.alg k) (τ : NormalFaithfulTracialState (T.alg k)),
        (B : Set (T.space k →L[ℂ] T.space k)) = T.baseImage k ∧ IsFactor B ∧
        (vnaInter (T.alg k) B.commutant).toStarSubalgebra = T.higherRelativeCommutant k ∧
        (∀ (E : (T.alg k).toStarSubalgebra →ₗ[ℂ] B.toStarSubalgebra),
          (∀ (x : (T.alg k).toStarSubalgebra) (y : B.toStarSubalgebra),
            τ.toFun (⟨y.1, hBA y.2⟩ * ⟨(E x).1, hBA (E x).2⟩) = τ.toFun (⟨y.1, hBA y.2⟩ * x)) →
          ∀ x : (T.alg k).toStarSubalgebra, x.1.IsPositive →
            ((E x).1 - (idx⁻¹) ^ (k + 1) • x.1).IsPositive) ∧
        (∀ (r : ℕ) (p : Fin r → T.space k →L[ℂ] T.space k),
          (∀ i, p i ∈ vnaInter (T.alg k) B.commutant ∧ p i ≠ 0 ∧ IsSelfAdjoint (p i) ∧ p i * p i =
            p i) →
          (∀ i j, i ≠ j → p i * p j = 0) → r ≤ Nat.floor (idx ^ (k + 1))) := by
  have h1le : 1 ≤ idx := by
    let _ := T.instNormed 0; let _ := T.instInner 0; let _ := T.instComplete 0
    let _ := T.instNormed 1; let _ := T.instInner 1; let _ := T.instComplete 1
    exact (standardBasicConstruction_pimsner_popa (T.step_basic 0)).1
  have hidx : 0 < idx := by linarith
  have hrel_eq : ∀ (k : ℕ),
      letI := T.instNormed k; letI := T.instInner k; letI := T.instComplete k
      ∀ (B : VonNeumannAlgebra (T.space k)),
        (B : Set (T.space k →L[ℂ] T.space k)) = T.baseImage k →
        (vnaInter (T.alg k) B.commutant).toStarSubalgebra = T.higherRelativeCommutant k := by
    intro k; let _ := T.instNormed k; let _ := T.instInner k; let _ := T.instComplete k
    intro B hB; ext x
    change (x ∈ T.alg k ∧ x ∈ B.commutant) ↔
      (x ∈ T.alg k ∧ x ∈ StarSubalgebra.centralizer ℂ (T.baseImage k))
    refine and_congr_right fun _ => ?_
    rw [VonNeumannAlgebra.mem_commutant_iff, ← hB, StarSubalgebra.mem_centralizer_iff]
    exact ⟨fun h g hg => ⟨h g hg, h (star g) (B.star_mem' hg)⟩, fun h g hg => (h g hg).1⟩
  refine ⟨h1le, fun k => ?_⟩
  induction k with
  | zero =>
    let _ := T.instNormed 0; let _ := T.instInner 0; let _ := T.instComplete 0
    let _ := T.instNormed 1; let _ := T.instInner 1; let _ := T.instComplete 1
    have hB0 := T.step_basic 0
    have hsub0 : T.subAlg 0 ≤ T.alg 0 := hB0.2.1
    obtain ⟨_, _, _, _, _, _, _, τ₀, _, hpp₀⟩ := standardBasicConstruction_pimsner_popa hB0
    have hnt0 : Nontrivial (T.space 0) := by
      by_contra h; rw [not_nontrivial_iff_subsingleton] at h
      have h10 : (1 : M.toStarSubalgebra) = 0 := T.baseIso.injective
        (Subtype.ext (ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _))
      have := hM.1; obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
      exact hξ (by simpa using congrArg (fun S : H →L[ℂ] H => S ξ) (congrArg Subtype.val h10))
    have hfacA0 : IsFactor (T.alg 0) := isFactor_of_starAlgEquiv hnt0 T.baseIso hM
    let ΦN := restrictStarAlgEquiv (P₀ := N) (Q₀ := T.subAlg 0) hNM hsub0 T.baseIso
      T.baseIso_mem_iff
    have hfacS0 : IsFactor (T.subAlg 0) := isFactor_of_starAlgEquiv hnt0 ΦN hN
    have hpp₀' : ∀ (E : (T.alg 0).toStarSubalgebra →ₗ[ℂ] (T.subAlg 0).toStarSubalgebra),
        (∀ x (y : (T.subAlg 0).toStarSubalgebra), τ₀.toFun (⟨y.1, hsub0 y.2⟩ * ⟨(E x).1,
          hsub0 (E x).2⟩) =
          τ₀.toFun (⟨y.1, hsub0 y.2⟩ * x)) →
        ∀ x : (T.alg 0).toStarSubalgebra, x.1.IsPositive →
          ((E x).1 - (idx⁻¹) ^ 1 • x.1).IsPositive := fun E hE x hx => by
      simpa only [pow_one] using hpp₀ E hE x hx
    refine ⟨hfacA0, hfacS0, hsub0, T.subAlg 0, le_rfl, hsub0, τ₀, rfl, hfacS0,
      hrel_eq 0 (T.subAlg 0) rfl, hpp₀', fun r p hp ho => ?_⟩
    have hb := factor_relComm_orthProj_bound hsub0 hfacS0 τ₀ (c := (idx⁻¹) ^ 1) (by positivity)
      hpp₀' p (fun i => ⟨(hp i).1.1, (hp i).1.2, (hp i).2⟩) ho
    rwa [pow_one, inv_inv, ← pow_one idx] at hb
  | succ k ih =>
    let _ := T.instNormed k; let _ := T.instInner k; let _ := T.instComplete k
    let _ := T.instNormed (k + 1); let _ := T.instInner (k + 1); let _ := T.instComplete (k + 1)
    let _ := T.instNormed (k + 2); let _ := T.instInner (k + 2); let _ := T.instComplete (k + 2)
    obtain ⟨hfacAk, _, _, Bk, _, hBkAk, τk, hBkSet, hfacBk, _, hppk, _⟩ := ih
    have hBk := T.step_basic k
    have hfacA1 : IsFactor (T.alg (k + 1)) := hBk.2.2.2.2.2.1.1
    have hfacS1 : IsFactor (T.subAlg (k + 1)) :=
      isFactor_of_starAlgEquiv hfacA1.1 (T.stepIso k) hfacAk
    have hsub1 : T.subAlg (k + 1) ≤ T.alg (k + 1) :=
      (standardBasicConstruction_pimsner_popa hBk).2.1
    obtain ⟨_, _, _, _, _, _, _, τ1, _, hpp1⟩ :=
      standardBasicConstruction_pimsner_popa (T.step_basic (k + 1))
    let τS1 : NormalFaithfulTracialState (T.subAlg (k + 1)) :=
      { toFun :=
          { toFun := fun y => τ1.toFun ⟨y.1, hsub1 y.2⟩
            map_add' := fun a b => τ1.toFun.map_add ⟨a.1, hsub1 a.2⟩ ⟨b.1, hsub1 b.2⟩
            map_smul' := fun c a => τ1.toFun.map_smul c ⟨a.1, hsub1 a.2⟩ }
        map_one := τ1.map_one
        map_star_mul_self_nonneg := fun y => τ1.map_star_mul_self_nonneg ⟨y.1, hsub1 y.2⟩
        eq_zero_of_map_star_mul_self := fun y hy => Subtype.ext
          (congrArg (fun t : (T.alg (k + 1)).toStarSubalgebra => t.1)
            (τ1.eq_zero_of_map_star_mul_self ⟨y.1, hsub1 y.2⟩ hy))
        map_mul_comm := fun a b => τ1.map_mul_comm ⟨a.1, hsub1 a.2⟩ ⟨b.1, hsub1 b.2⟩
        normal := fun f y hsa hm hl =>
          τ1.normal (fun i => ⟨(f i).1, hsub1 (f i).2⟩) ⟨y.1, hsub1 y.2⟩ hsa hm hl }
    obtain ⟨hB1S, hB1Set'⟩ := starAlgEquiv_map_subVNA hBkAk (T.stepIso k) τS1
    let B1 : VonNeumannAlgebra (T.space (k + 1)) := vonNeumannGenerate
      {y | ∃ x : (T.alg k).toStarSubalgebra, x.1 ∈ Bk ∧ y = (T.stepIso k x).1}
    have hB1Set : (B1 : Set (T.space (k + 1) →L[ℂ] T.space (k + 1))) = T.baseImage (k + 1) := by
      have h' : (B1 : Set _) =
        {y | ∃ x : (T.alg k).toStarSubalgebra, x.1 ∈ Bk ∧ y = (T.stepIso k x).1} := hB1Set'
      rw [h']; ext y
      exact ⟨fun ⟨x, hx, hy⟩ => ⟨x, hBkSet ▸ (hx : x.1 ∈ (Bk : Set _)), hy⟩,
        fun ⟨x, hx, hy⟩ => ⟨x, SetLike.mem_coe.mp (hBkSet.symm ▸ hx), hy⟩⟩
    have hB1A : B1 ≤ T.alg (k + 1) := le_trans hB1S hsub1
    let ΦB := restrictStarAlgEquiv (P₀ := Bk) (Q₀ := B1) hBkAk hB1S (T.stepIso k) fun x =>
      ⟨fun hx => subset_vonNeumannGenerate _ ⟨x, hx, rfl⟩, fun hx => by
        have hx' : (T.stepIso k x).1 ∈ (B1 : Set _) := hx
        rw [hB1Set'] at hx'; obtain ⟨x', hxB, he⟩ := hx'
        have hxx : x = x' := (T.stepIso k).injective
          (Subtype.ext (show (T.stepIso k x).1 = (T.stepIso k x').1 from he))
        exact hxx ▸ hxB⟩
    have hfacB1 : IsFactor B1 := isFactor_of_starAlgEquiv hfacA1.1 ΦB hfacBk
    have hpp_step : ∀ (E : (T.alg (k + 1)).toStarSubalgebra →ₗ[ℂ] B1.toStarSubalgebra),
        (∀ x (y : B1.toStarSubalgebra), τ1.toFun (⟨y.1, hB1A y.2⟩ * ⟨(E x).1, hB1A (E x).2⟩) =
          τ1.toFun (⟨y.1, hB1A y.2⟩ * x)) →
        ∀ x : (T.alg (k + 1)).toStarSubalgebra, x.1.IsPositive →
          ((E x).1 - (idx⁻¹) ^ (k + 2) • x.1).IsPositive := by
      intro E hEtr x hx
      rw [pow_succ]
      exact pimsner_popa_step_compose hBkAk hB1S hsub1 hB1A hfacAk τk τ1 (T.stepIso k) ΦB
        (fun _ => rfl) (pow_nonneg (inv_nonneg.mpr (le_of_lt hidx)) _) hppk hpp1 E hEtr x hx
    refine ⟨hfacA1, hfacS1, hsub1, B1, hB1S, hB1A, τ1, hB1Set, hfacB1, hrel_eq (k + 1) B1 hB1Set,
      hpp_step, fun r p hp ho => ?_⟩
    have hb := factor_relComm_orthProj_bound hB1A hfacB1 τ1 (c := (idx⁻¹) ^ (k + 2))
      (by positivity) hpp_step p (fun i => ⟨(hp i).1.1, (hp i).1.2, (hp i).2⟩) ho
    rwa [inv_pow, inv_inv] at hb

private structure FinDecomp {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : VonNeumannAlgebra H) where
  z : ℕ
  hz : 0 < z
  q : Fin z → H →L[ℂ] H
  hqA : ∀ s, q s ∈ A
  hq0 : ∀ s, q s ≠ 0
  hqsa : ∀ s, IsSelfAdjoint (q s)
  hqid : ∀ s, q s * q s = q s
  hqmin : ∀ s, ∀ x ∈ A, q s * x = x → x * q s = x → ∃ c : ℂ, x = c • q s
  zc : Fin z → H →L[ℂ] H
  hzcA : ∀ s, zc s ∈ A
  hzcC : ∀ s, ∀ x ∈ A, zc s * x = x * zc s
  hzc0 : ∀ s, zc s ≠ 0
  hzcorth : ∀ s s', s ≠ s' → zc s * zc s' = 0
  hzcsum : ∑ s, zc s = 1
  hzcq : ∀ s, zc s * q s = q s
  block : ∀ s, ∃ (d : ℕ) (v : Fin d → H →L[ℂ] H),
    (∀ a, v a ∈ A ∧ v a * q s = v a ∧ star (v a) * v a = q s) ∧
    (∀ a b, a ≠ b → star (v a) * v b = 0) ∧
    ∑ a, v a * star (v a) = zc s

private noncomputable def FinDecomp.t {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : VonNeumannAlgebra H} (D : FinDecomp A)
    (τ : NormalFaithfulTracialState A) (s : Fin D.z) : ℝ :=
  (τ.toFun ⟨D.q s, D.hqA s⟩).re

private theorem FinDecomp.t_pos {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : VonNeumannAlgebra H} (D : FinDecomp A)
    (τ : NormalFaithfulTracialState A) (s : Fin D.z) : 0 < D.t τ s := by
  let qs : A.toStarSubalgebra := ⟨D.q s, D.hqA s⟩
  have hsq : star qs * qs = qs :=
    Subtype.ext (by change star (D.q s) * D.q s = D.q s; rw [(D.hqsa s).star_eq, D.hqid s])
  have hnn := τ.map_star_mul_self_nonneg qs
  rw [hsq] at hnn
  refine lt_of_le_of_ne hnn.1 fun heq => D.hq0 s ?_
  have h0 : τ.toFun (star qs * qs) = 0 := by rw [hsq]; exact Complex.ext heq.symm hnn.2
  exact congrArg Subtype.val (τ.eq_zero_of_map_star_mul_self qs h0)

private theorem FinDecomp.finrank_center {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : VonNeumannAlgebra H} (D : FinDecomp A) :
    Module.finrank ℂ (Subalgebra.center ℂ A.toStarSubalgebra.toSubalgebra) = D.z := by
  let C := Subalgebra.center ℂ A.toStarSubalgebra.toSubalgebra
  let b : Fin D.z → C := fun s => ⟨⟨D.zc s, D.hzcA s⟩, Subalgebra.mem_center_iff.mpr
    fun x => Subtype.ext (D.hzcC s x.1 x.2).symm⟩
  let _ : AddCommGroup C := C.toSubmodule.addCommGroup
  let _ : Module ℂ C := C.toSubmodule.module
  have hli : LinearIndependent ℂ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have h0 : ∑ s', c s' • D.zc s' = 0 := by
      have := congrArg (fun w : C => w.1.1) hc
      rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum] at this
      exact this
    have hm := congrArg (D.zc s * ·) h0
    have hzcid : D.zc s * D.zc s = D.zc s := by
      have : D.zc s * (∑ s', D.zc s') = D.zc s := by rw [D.hzcsum, mul_one]
      rwa [Finset.mul_sum, Finset.sum_eq_single s (fun s' _ hs' => D.hzcorth s s' hs'.symm)
        (fun hs => absurd (Finset.mem_univ s) hs)] at this
    rw [mul_zero, Finset.mul_sum, Finset.sum_eq_single s
      (fun s' _ hs' => by rw [mul_smul_comm, D.hzcorth s s' hs'.symm, smul_zero])
      (fun hs => absurd (Finset.mem_univ s) hs), mul_smul_comm, hzcid] at hm
    exact (smul_eq_zero.mp hm).resolve_right (D.hzc0 s)
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range b) := by
    rintro ⟨x, hxC⟩ _
    have hxc : ∀ y ∈ A, y * x.1 = x.1 * y := fun y hy =>
      congrArg Subtype.val ((Subalgebra.mem_center_iff.mp hxC) ⟨y, hy⟩)
    have hcs : ∀ s, ∃ c : ℂ, x.1 * D.zc s = c • D.zc s := fun s => by
      obtain ⟨c, hc⟩ := D.hqmin s (D.q s * x.1 * D.q s)
        (A.mul_mem (A.mul_mem (D.hqA s) x.2) (D.hqA s))
        (by rw [← mul_assoc, ← mul_assoc, D.hqid s])
        (by rw [mul_assoc, D.hqid s])
      have hqx : D.q s * x.1 = c • D.q s := by
        rw [← hc, mul_assoc, ← hxc (D.q s) (D.hqA s), ← mul_assoc, D.hqid s]
      refine ⟨c, ?_⟩
      obtain ⟨d, v, hv, _, hvsum⟩ := D.block s
      rw [← hvsum, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_assoc, ← hxc (v a) (hv a).1, ← (hv a).2.1, mul_assoc (v a) (D.q s) x.1, hqx,
        mul_smul_comm, smul_mul_assoc, (hv a).2.1]
    choose c hc using hcs
    have hsum : (⟨x, hxC⟩ : C) = ∑ s, c s • b s := Subtype.ext (Subtype.ext (by
      have h1 : x.1 = ∑ s, c s • D.zc s := by
        conv_lhs => rw [← mul_one x.1, ← D.hzcsum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => hc s
      rw [h1, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]; rfl))
    rw [hsum]
    exact Submodule.sum_mem _ fun s _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]

private theorem FinDecomp.finiteDimensional {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : VonNeumannAlgebra H} (D : FinDecomp A) :
    FiniteDimensional ℂ A.toStarSubalgebra := by
  classical
  choose d v hv _ hvsum using D.block
  let S : Finset A.toStarSubalgebra := Finset.univ.biUnion fun s : Fin D.z =>
    (Finset.univ : Finset (Fin (d s) × Fin (d s))).image fun ab =>
      ⟨v s ab.1 * star (v s ab.2), A.mul_mem (hv s ab.1).1 (A.star_mem' (hv s ab.2).1)⟩
  exact Module.Finite.of_fg_top ⟨S, le_antisymm le_top fun x _ => by
  have hx1 : x.1 = ∑ s : Fin D.z, ∑ s' : Fin D.z, D.zc s * x.1 * D.zc s' := by
    calc x.1 = ((∑ s : Fin D.z, D.zc s) * x.1) * (∑ s' : Fin D.z, D.zc s') := by
          rw [D.hzcsum, one_mul, mul_one]
      _ = (∑ s : Fin D.z, D.zc s * x.1) * (∑ s' : Fin D.z, D.zc s') := by rw [Finset.sum_mul]
      _ = ∑ s : Fin D.z, (D.zc s * x.1) * (∑ s' : Fin D.z, D.zc s') := by rw [Finset.sum_mul]
      _ = _ := Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
  have hdiag : ∀ s s', s ≠ s' → D.zc s * x.1 * D.zc s' = 0 := fun s s' hne => by
    rw [mul_assoc, ← D.hzcC s' x.1 x.2, ← mul_assoc, D.hzcorth s s' hne, zero_mul]
  have hx2 : x.1 = ∑ s, D.zc s * x.1 * D.zc s :=
    hx1.trans <| Finset.sum_congr rfl fun s _ =>
      Finset.sum_eq_single s (fun s' _ hs' => hdiag s s' hs'.symm)
        (fun hs => absurd (Finset.mem_univ s) hs)
  have hblk : ∀ s (a b : Fin (d s)), ∃ c : ℂ,
      v s a * star (v s a) * x.1 * (v s b * star (v s b)) = c • (v s a * star (v s b)) := by
    intro s a b
    let mid : H →L[ℂ] H := D.q s * (star (v s a) * x.1 * v s b) * D.q s
    obtain ⟨c, hc⟩ := D.hqmin s mid
      (A.mul_mem (A.mul_mem (D.hqA s)
        (A.mul_mem (A.mul_mem (A.star_mem' (hv s a).1) x.2) (hv s b).1)) (D.hqA s))
      (by dsimp only [mid]; rw [← mul_assoc, ← mul_assoc, D.hqid s])
      (by dsimp only [mid]; rw [mul_assoc, D.hqid s])
    refine ⟨c, ?_⟩
    have hveq : v s a * mid * star (v s b) =
        v s a * star (v s a) * x.1 * (v s b * star (v s b)) := by
      dsimp only [mid]
      have hsv : D.q s * star (v s b) = star (v s b) := by
        have := congrArg star (hv s b).2.1
        rwa [star_mul, (D.hqsa s).star_eq] at this
      simp only [← mul_assoc, (hv s a).2.1]
      simp only [mul_assoc, hsv]
    rw [← hveq, hc, mul_smul_comm, smul_mul_assoc, (hv s a).2.1]
  choose c hc using hblk
  have hxeq : x = ∑ s, ∑ a : Fin (d s), ∑ b : Fin (d s), c s a b •
      (⟨v s a * star (v s b), A.mul_mem (hv s a).1 (A.star_mem' (hv s b).1)⟩ :
        A.toStarSubalgebra) := Subtype.ext (by
    have h3 : x.1 = ∑ s, ∑ a : Fin (d s), ∑ b : Fin (d s),
        c s a b • (v s a * star (v s b)) := by
      rw [hx2]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [← hvsum s, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => hc s a b
    rw [h3]; simp only [AddSubmonoidClass.coe_finsetSum]; rfl)
  rw [hxeq]
  exact Submodule.sum_mem _ fun s _ => Submodule.sum_mem _ fun a _ =>
    Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨s, Finset.mem_univ s, Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩⟩)))⟩

private theorem exists_norm_partIso {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : VonNeumannAlgebra H} (τ : NormalFaithfulTracialState A)
    {p q : H →L[ℂ] H} (_hpA : p ∈ A) (hpsa : IsSelfAdjoint p) (hpid : p * p = p)
    (hpmin : ∀ x ∈ A, p * x = x → x * p = x → ∃ c : ℂ, x = c • p)
    (hqA : q ∈ A) (hq0 : q ≠ 0) (hqsa : IsSelfAdjoint q) (hqid : q * q = q)
    (hqmin : ∀ x ∈ A, q * x = x → x * q = x → ∃ c : ℂ, x = c • q)
    {w : H →L[ℂ] H} (hwA : w ∈ A) (hw0 : w ≠ 0) (hpw : p * w = w) (hwq : w * q = w) :
    ∃ v ∈ A, p * v = v ∧ v * q = v ∧ star v * v = q ∧ v * star v = p := by
  have hswwA : star w * w ∈ A := A.mul_mem (A.star_mem' hwA) hwA
  obtain ⟨c, hc⟩ := hqmin (star w * w) hswwA
    (by rw [← mul_assoc, show q * star w = star w by
      simpa only [star_mul, hqsa.star_eq] using congrArg star hwq])
    (by rw [mul_assoc, hwq])
  let ws : A.toStarSubalgebra := ⟨w, hwA⟩
  let qs : A.toStarSubalgebra := ⟨q, hqA⟩
  have htr : τ.toFun (star ws * ws) = c * τ.toFun qs := by
    rw [show star ws * ws = c • qs from Subtype.ext hc, map_smul, smul_eq_mul]
  have hqsq : star qs * qs = qs :=
    Subtype.ext (by change star q * q = q; rw [hqsa.star_eq, hqid])
  have hqnn := τ.map_star_mul_self_nonneg qs; rw [hqsq] at hqnn
  have hqpos : 0 < (τ.toFun qs).re := lt_of_le_of_ne hqnn.1 fun he => hq0
    (congrArg Subtype.val (τ.eq_zero_of_map_star_mul_self qs
      (by rw [hqsq]; exact Complex.ext he.symm hqnn.2)))
  have hwnn := τ.map_star_mul_self_nonneg ws
  have hwpos : 0 < (τ.toFun (star ws * ws)).re := lt_of_le_of_ne hwnn.1 fun he => hw0
    (congrArg Subtype.val (τ.eq_zero_of_map_star_mul_self ws (Complex.ext he.symm hwnn.2)))
  have hcim : c.im = 0 := by
    have him := congrArg Complex.im htr
    rw [hwnn.2, Complex.mul_im, hqnn.2, mul_zero, zero_add] at him
    exact (mul_eq_zero.mp him.symm).resolve_right (ne_of_gt hqpos)
  have hcre : 0 < c.re := by
    have hre := congrArg Complex.re htr
    rw [Complex.mul_re, hqnn.2, mul_zero, sub_zero] at hre
    exact pos_of_mul_pos_left (hre ▸ hwpos) (le_of_lt hqpos)
  have hceq : c = (c.re : ℂ) := Complex.ext rfl hcim
  let v : H →L[ℂ] H := (((Real.sqrt c.re)⁻¹ : ℝ) : ℂ) • w
  have hvA : v ∈ A := A.toStarSubalgebra.smul_mem hwA _
  have hpv : p * v = v := by dsimp only [v]; rw [mul_smul_comm, hpw]
  have hvq : v * q = v := by dsimp only [v]; rw [smul_mul_assoc, hwq]
  have hsvv : star v * v = q := by
    have h1 : (((Real.sqrt c.re)⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt c.re)⁻¹ : ℝ) : ℂ) * (c.re : ℂ) = 1 := by
      exact_mod_cast (show (Real.sqrt c.re)⁻¹ * (Real.sqrt c.re)⁻¹ * c.re = 1 by
        rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hcre), inv_mul_cancel₀ (ne_of_gt hcre)])
    dsimp only [v]
    rw [star_smul, smul_mul_smul, Complex.star_def, Complex.conj_ofReal, hc, hceq, smul_smul]
    exact (congrArg (· • q) h1).trans (one_smul ℂ q)
  have hvvs : v * star v = p := by
    let f : H →L[ℂ] H := v * star v
    obtain ⟨α, hα⟩ := hpmin f (A.mul_mem hvA (A.star_mem' hvA))
      (by dsimp only [f]; rw [← mul_assoc, hpv])
      (by dsimp only [f]; rw [mul_assoc,
        show star v * p = star v by simpa only [star_mul, hpsa.star_eq] using congrArg star hpv])
    have hfid : f * f = f := by
      dsimp only [f]; rw [mul_assoc, ← mul_assoc (star v), hsvv, ← mul_assoc, hvq]
    have hf0 : f ≠ 0 := fun h0 => hq0 (by
      have : star v * f * v = 0 := by rw [h0, mul_zero, zero_mul]
      rwa [show star v * f * v = q by
        dsimp only [f]; rw [← mul_assoc, hsvv, mul_assoc, hsvv, hqid]] at this)
    have hα2 : (α * α - α) • p = 0 := by
      have hff : (α * α) • p = α • p := by
        calc (α * α) • p = (α • p) * (α • p) := by rw [smul_mul_smul, hpid]
          _ = f * f := by rw [← hα]
          _ = α • p := hfid.trans hα
      rw [sub_smul, hff, sub_self]
    have hp0 : p ≠ 0 := fun h0 => hf0 (by rw [hα, h0, smul_zero])
    have hα1 : α = 1 := by
      have hmul : α * (α - 1) = 0 := by
        have := (smul_eq_zero.mp hα2).resolve_right hp0; linear_combination this
      rcases mul_eq_zero.mp hmul with rfl | h1
      · exact False.elim (hf0 (by rw [hα, zero_smul]))
      · exact sub_eq_zero.mp h1
    exact hα.trans (by rw [hα1, one_smul])
  exact ⟨v, hvA, hpv, hvq, hsvv, hvvs⟩

private theorem exists_finDecomp {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (A : VonNeumannAlgebra H) (τ : NormalFaithfulTracialState A)
    {B : ℕ} (hB : ∀ (r : ℕ) (p : Fin r → H →L[ℂ] H),
      (∀ i, p i ∈ A ∧ p i ≠ 0 ∧ IsSelfAdjoint (p i) ∧ p i * p i = p i) →
      (∀ i j, i ≠ j → p i * p j = 0) → r ≤ B) :
    ∃ D : FinDecomp A, D.z ≤ B := by
  let IsOrthPart (r : ℕ) (p : Fin r → H →L[ℂ] H) : Prop :=
    (∀ i, p i ∈ A ∧ p i ≠ 0 ∧ IsSelfAdjoint (p i) ∧ p i * p i = p i) ∧
    (∀ i j, i ≠ j → p i * p j = 0) ∧ ∑ i, p i = 1
  have h1ne : (1 : H →L[ℂ] H) ≠ 0 := by
    obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
    intro h0; exact hξ (by simpa using congrArg (fun L : H →L[ℂ] H => L ξ) h0)
  have hrefine : ∀ (k r : ℕ) (p : Fin r → H →L[ℂ] H), 0 < r → B - r ≤ k → IsOrthPart r p →
      ∃ (r' : ℕ) (p' : Fin r' → H →L[ℂ] H), 0 < r' ∧ IsOrthPart r' p' ∧
        ∀ i, ∀ f ∈ A, IsSelfAdjoint f → f * f = f → p' i * f = f → f * p' i = f →
          f = 0 ∨ f = p' i := by
    intro k; induction k with
    | zero =>
      intro r p hr hk hpart
      refine ⟨r, p, hr, hpart, fun i f hfA hfsa hfid hpf hfp => ?_⟩
      by_contra hnot; push Not at hnot
      have hrle : r ≤ B := hB r p hpart.1 hpart.2.1
      let g : H →L[ℂ] H := p i - f
      have hg0 : g ≠ 0 := sub_ne_zero.mpr (Ne.symm hnot.2)
      have hgsa : IsSelfAdjoint g := (hpart.1 i).2.2.1.sub hfsa
      have hgid : g * g = g := by
        dsimp only [g]; rw [sub_mul, mul_sub, mul_sub, (hpart.1 i).2.2.2, hpf, hfp, hfid]; abel
      let q : Fin (r + 1) → H →L[ℂ] H := Fin.snoc (Function.update p i f) g
      have hq : ∀ a, q a ∈ A ∧ q a ≠ 0 ∧ IsSelfAdjoint (q a) ∧ q a * q a = q a := by
        intro a; refine Fin.lastCases ?_ (fun j => ?_) a
        · simp only [q, Fin.snoc_last]; exact ⟨A.sub_mem (hpart.1 i).1 hfA, hg0, hgsa, hgid⟩
        · simp only [q, Fin.snoc_castSucc]
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self]; exact ⟨hfA, hnot.1, hfsa, hfid⟩
          · simp only [Function.update_of_ne hji]; exact hpart.1 j
      have hqo : ∀ a b, a ≠ b → q a * q b = 0 := by
        intro a b hab
        revert hab
        refine Fin.lastCases ?_ (fun ja => ?_) a <;> refine Fin.lastCases ?_ (fun jb =>
          ?_) b <;> intro hab
        · exact absurd rfl hab
        · simp only [q, Fin.snoc_last, Fin.snoc_castSucc]
          by_cases hjb : jb = i
          · subst hjb; simp only [Function.update_self, g, sub_mul, hpf, hfid, sub_self]
          · simp only [Function.update_of_ne hjb, g, sub_mul]
            rw [hpart.2.1 i jb (Ne.symm hjb), ← hfp, mul_assoc, hpart.2.1 i jb (Ne.symm hjb),
              mul_zero, sub_self]
        · simp only [q, Fin.snoc_last, Fin.snoc_castSucc]
          by_cases hja : ja = i
          · subst hja; simp only [Function.update_self, g, mul_sub, hfp, hfid, sub_self]
          · simp only [Function.update_of_ne hja, g, mul_sub]
            rw [hpart.2.1 ja i hja, ← hpf, ← mul_assoc, hpart.2.1 ja i hja, zero_mul, sub_self]
        · have hjab : ja ≠ jb := fun h => hab (congrArg Fin.castSucc h)
          simp only [q, Fin.snoc_castSucc]
          by_cases hja : ja = i <;> by_cases hjb : jb = i
          · exact absurd (hja.trans hjb.symm) hjab
          · subst hja; simp only [Function.update_self, Function.update_of_ne hjb]
            rw [← hfp, mul_assoc, hpart.2.1 ja jb hjab, mul_zero]
          · subst hjb; simp only [Function.update_self, Function.update_of_ne hja]
            rw [← hpf, ← mul_assoc, hpart.2.1 ja jb hjab, zero_mul]
          · simp only [Function.update_of_ne hja, Function.update_of_ne hjb]
            exact hpart.2.1 ja jb hjab
      have hrb1 : r + 1 ≤ B := hB (r + 1) q hq hqo
      omega
    | succ k ih =>
      intro r p hr hk hpart
      by_cases hall : ∀ i, ∀ f ∈ A, IsSelfAdjoint f → f * f = f → p i * f = f → f * p i = f →
          f = 0 ∨ f = p i
      · exact ⟨r, p, hr, hpart, hall⟩
      · push Not at hall
        obtain ⟨i, f, hfA, hfsa, hfid, hpf, hfp, hf0, hfpi⟩ := hall
        have hrle : r ≤ B := hB r p hpart.1 hpart.2.1
        let g : H →L[ℂ] H := p i - f
        have hgsa : IsSelfAdjoint g := (hpart.1 i).2.2.1.sub hfsa
        have hgid : g * g = g := by
          dsimp only [g]; rw [sub_mul, mul_sub, mul_sub, (hpart.1 i).2.2.2, hpf, hfp, hfid]; abel
        let q : Fin (r + 1) → H →L[ℂ] H := Fin.snoc (Function.update p i f) g
        have hq : ∀ a, q a ∈ A ∧ q a ≠ 0 ∧ IsSelfAdjoint (q a) ∧ q a * q a = q a := by
          intro a; refine Fin.lastCases ?_ (fun j => ?_) a
          · simp only [q, Fin.snoc_last]
            exact ⟨A.sub_mem (hpart.1 i).1 hfA, sub_ne_zero.mpr (Ne.symm hfpi), hgsa, hgid⟩
          · simp only [q, Fin.snoc_castSucc]
            by_cases hji : j = i
            · subst hji; simp only [Function.update_self]; exact ⟨hfA, hf0, hfsa, hfid⟩
            · simp only [Function.update_of_ne hji]; exact hpart.1 j
        have hqo : ∀ a b, a ≠ b → q a * q b = 0 := by
          intro a b hab
          revert hab
          refine Fin.lastCases ?_ (fun ja => ?_) a <;> refine Fin.lastCases ?_ (fun jb =>
            ?_) b <;> intro hab
          · exact absurd rfl hab
          · simp only [q, Fin.snoc_last, Fin.snoc_castSucc]
            by_cases hjb : jb = i
            · subst hjb; simp only [Function.update_self, g, sub_mul, hpf, hfid, sub_self]
            · simp only [Function.update_of_ne hjb, g, sub_mul]
              rw [hpart.2.1 i jb (Ne.symm hjb), ← hfp, mul_assoc, hpart.2.1 i jb (Ne.symm hjb),
                mul_zero, sub_self]
          · simp only [q, Fin.snoc_last, Fin.snoc_castSucc]
            by_cases hja : ja = i
            · subst hja; simp only [Function.update_self, g, mul_sub, hfp, hfid, sub_self]
            · simp only [Function.update_of_ne hja, g, mul_sub]
              rw [hpart.2.1 ja i hja, ← hpf, ← mul_assoc, hpart.2.1 ja i hja, zero_mul, sub_self]
          · have hjab : ja ≠ jb := fun h => hab (congrArg Fin.castSucc h)
            simp only [q, Fin.snoc_castSucc]
            by_cases hja : ja = i <;> by_cases hjb : jb = i
            · exact absurd (hja.trans hjb.symm) hjab
            · subst hja; simp only [Function.update_self, Function.update_of_ne hjb]
              rw [← hfp, mul_assoc, hpart.2.1 ja jb hjab, mul_zero]
            · subst hjb; simp only [Function.update_self, Function.update_of_ne hja]
              rw [← hpf, ← mul_assoc, hpart.2.1 ja jb hjab, zero_mul]
            · simp only [Function.update_of_ne hja, Function.update_of_ne hjb]
              exact hpart.2.1 ja jb hjab
        have hqsum : ∑ a, q a = 1 := by
          rw [Fin.sum_univ_castSucc]; simp only [q, Fin.snoc_castSucc, Fin.snoc_last]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
          have her : ∑ x ∈ Finset.univ.erase i, Function.update p i f x =
              ∑ x ∈ Finset.univ.erase i, p x := Finset.sum_congr rfl fun x hx =>
            Function.update_of_ne (Finset.ne_of_mem_erase hx) f p
          rw [her, show f + (∑ x ∈ Finset.univ.erase i, p x) + g =
            p i + ∑ x ∈ Finset.univ.erase i, p x by dsimp only [g]; abel,
            Finset.add_sum_erase _ _ (Finset.mem_univ i), hpart.2.2]
        have hrb1 : r + 1 ≤ B := hB (r + 1) q hq hqo
        exact ih (r + 1) q (Nat.succ_pos r) (by omega) ⟨hq, hqo, hqsum⟩
  obtain ⟨r, p, hr, ⟨hp, hpo, hpsum⟩, hpmin0⟩ := hrefine B 1 (fun _ => 1) Nat.one_pos (by omega)
    ⟨fun _ => ⟨A.one_mem, h1ne, IsSelfAdjoint.one _, mul_one 1⟩,
      fun i j hij => absurd (Subsingleton.elim i j) hij, by simp⟩
  have hrB : r ≤ B := hB r p hp hpo
  have hpmin : ∀ i, ∀ x ∈ A, p i * x = x → x * p i = x → ∃ c : ℂ, x = c • p i := fun i x hx l r0 =>
    minimal_proj_corner_eq_scalar A (hp i).1 (hp i).2.1 (hp i).2.2.1 (hp i).2.2.2 (hpmin0 i) hx l r0
  let rel : Fin r → Fin r → Prop := fun i j =>
    ∃ v ∈ A, p i * v = v ∧ v * p j = v ∧ star v * v = p j ∧ v * star v = p i
  let hs : Setoid (Fin r) :=
    { r := rel
      iseqv :=
        ⟨fun i => ⟨p i, (hp i).1, (hp i).2.2.2, (hp i).2.2.2,
          by rw [(hp i).2.2.1.star_eq, (hp i).2.2.2],
          by rw [(hp i).2.2.1.star_eq, (hp i).2.2.2]⟩,
         fun ⟨v, hvA, hpv, hvq, h1, h2⟩ => ⟨star v, A.star_mem' hvA,
          by simpa only [star_mul, (hp _).2.2.1.star_eq] using congrArg star hvq,
          by simpa only [star_mul, (hp _).2.2.1.star_eq] using congrArg star hpv,
          by rwa [star_star], by rwa [star_star]⟩,
         fun ⟨v₁, h1A, h1l, h1r, h1s, h1t⟩ ⟨v₂, h2A, h2l, h2r, h2s, h2t⟩ =>
          ⟨v₁ * v₂, A.mul_mem h1A h2A, by rw [← mul_assoc, h1l], by rw [mul_assoc, h2r],
           by rw [star_mul, mul_assoc, ← mul_assoc (star v₁), h1s, h2l, h2s],
           by rw [star_mul, mul_assoc, ← mul_assoc v₂, h2t, ← mul_assoc, h1r, h1t]⟩⟩ }
  have hlink : ∀ i j, ∀ x ∈ A, p i * x * p j ≠ 0 → rel i j := fun i j x hx hne =>
    exists_norm_partIso τ (hp i).1 (hp i).2.2.1 (hp i).2.2.2 (hpmin i)
      (hp j).1 (hp j).2.1 (hp j).2.2.1 (hp j).2.2.2 (hpmin j)
      (A.mul_mem (A.mul_mem (hp i).1 hx) (hp j).1) hne
      (by rw [← mul_assoc, ← mul_assoc, (hp i).2.2.2]) (by rw [mul_assoc, (hp j).2.2.2])
  classical
  let Q := Quotient hs
  let _ : Fintype Q := Fintype.ofFinite Q
  have hQne : Nonempty Q := ⟨Quotient.mk hs ⟨0, hr⟩⟩
  let z : ℕ := Fintype.card Q
  have hz : 0 < z := Fintype.card_pos
  have hzle : z ≤ B := le_trans (Fintype.card_le_of_surjective (Quotient.mk hs)
    Quotient.mk_surjective) (by simpa using hrB)
  let eQ : Fin z ≃ Q := (Fintype.equivFin Q).symm
  have hrep : ∀ s : Fin z, ∃ i : Fin r, Quotient.mk hs i = eQ s := fun s =>
    Quotient.exists_rep (eQ s)
  choose rep hrep using hrep
  let cls : Fin z → Finset (Fin r) := fun s => Finset.univ.filter fun i => Quotient.mk hs i = eQ s
  let zc : Fin z → H →L[ℂ] H := fun s => ∑ i ∈ cls s, p i
  have hzcA : ∀ s, zc s ∈ A := fun s => by
    have : (∑ i ∈ cls s, (⟨p i, (hp i).1⟩ : A.toStarSubalgebra) : A.toStarSubalgebra).1 = zc s := by
      simp only [AddSubmonoidClass.coe_finsetSum]; rfl
    exact this ▸ Subtype.prop _
  have hrep_mem : ∀ s, rep s ∈ cls s := fun s => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep s⟩
  have hzcq : ∀ s, zc s * p (rep s) = p (rep s) := fun s => by
    dsimp only [zc]; rw [Finset.sum_mul, Finset.sum_eq_single (rep s)
      (fun i _ hi => hpo i (rep s) hi) (fun h => absurd (hrep_mem s) h), (hp (rep s)).2.2.2]
  have hzc0 : ∀ s, zc s ≠ 0 := fun s h0 => (hp (rep s)).2.1 (by rw [← hzcq s, h0, zero_mul])
  have hzcorth : ∀ s s', s ≠ s' → zc s * zc s' = 0 := fun s s' hne => by
    dsimp only [zc]; rw [Finset.sum_mul]; refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun j hj => hpo i j fun hij => hne (eQ.injective
      ((Finset.mem_filter.mp hi).2.symm.trans (hij ▸ (Finset.mem_filter.mp hj).2)))
  have hzcsum : ∑ s, zc s = 1 := by
    rw [← hpsum]; dsimp only [zc]
    symm; refine (Finset.sum_fiberwise_of_maps_to (g := fun i => eQ.symm (Quotient.mk hs i))
      (fun _ _ => Finset.mem_univ _) p).symm.trans (Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr (by ext i; simp [cls, Equiv.symm_apply_eq]) fun _ _ => rfl)
  have hzcC : ∀ s, ∀ x ∈ A, zc s * x = x * zc s := fun s x hx => by
    have hl : zc s * x = zc s * x * zc s := by
      conv_lhs => rw [← mul_one (zc s * x), ← hpsum, Finset.mul_sum]
      dsimp only [zc]; rw [Finset.mul_sum]
      symm; refine Finset.sum_subset (Finset.subset_univ (cls s)) fun j _ hj => ?_
      rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_eq_zero fun i hi => ?_
      by_contra hne
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        (@Quotient.sound (Fin r) hs i j (by
            exact hlink i j x hx hne)).symm.trans (Finset.mem_filter.mp hi).2⟩)
    have hr' : x * zc s = zc s * x * zc s := by
      conv_lhs => rw [← one_mul (x * zc s), ← hpsum, Finset.sum_mul]
      dsimp only [zc]; rw [Finset.sum_mul, Finset.sum_mul]
      symm; refine Finset.sum_subset (Finset.subset_univ (cls s)) fun i _ hi => ?_
      rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun j hj => ?_
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        (@Quotient.sound (Fin r) hs i j (by
            exact hlink i j x hx hne)).trans (Finset.mem_filter.mp hj).2⟩)
    exact hl.trans hr'.symm
  have hblk : ∀ s, ∃ (d : ℕ) (v : Fin d → H →L[ℂ] H),
      (∀ a, v a ∈ A ∧ v a * p (rep s) = v a ∧ star (v a) * v a = p (rep s)) ∧
      (∀ a b, a ≠ b → star (v a) * v b = 0) ∧ ∑ a, v a * star (v a) = zc s := fun s => by
    let eS : Fin (cls s).card ≃ {i : Fin r // i ∈ cls s} := (Fintype.equivFinOfCardEq
      (Fintype.card_coe (cls s))).symm
    have hex : ∀ a : Fin (cls s).card, rel (eS a).1 (rep s) := fun a =>
      @Quotient.exact (Fin r) hs (eS a).1 (rep s)
        ((Finset.mem_filter.mp (eS a).2).2.trans (hrep s).symm)
    choose v hvA hvl hvr hvs hvt using hex
    refine ⟨(cls s).card, v, fun a => ⟨hvA a, hvr a, hvs a⟩, fun a b hab => ?_, ?_⟩
    · have hij : (eS a).1 ≠ (eS b).1 := fun h => hab (eS.injective (Subtype.ext h))
      have hsa : star (v a) * p (eS a).1 = star (v a) := by
        simpa only [star_mul, (hp _).2.2.1.star_eq] using congrArg star (hvl a)
      rw [← hsa, ← hvl b, mul_assoc, ← mul_assoc (p (eS a).1), hpo _ _ hij, zero_mul, mul_zero]
    · simp_rw [hvt]; dsimp only [zc]
      rw [← Finset.sum_coe_sort (cls s)]
      exact Fintype.sum_equiv eS _ (fun x => p x.1) fun _ => rfl
  exact ⟨⟨z, hz, fun s => p (rep s), fun s => (hp (rep s)).1, fun s => (hp (rep s)).2.1,
    fun s => (hp (rep s)).2.2.1, fun s => (hp (rep s)).2.2.2, fun s => hpmin (rep s),
    zc, hzcA, hzcC, hzc0, hzcorth, hzcsum, hzcq, hblk⟩, hzle⟩

private noncomputable def finDecompOfFactor {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : VonNeumannAlgebra H}
    (hA : IsFactor A) (hscalar : ∀ x ∈ A, ∃ c : ℂ, x = c • (1 : H →L[ℂ] H)) : FinDecomp A :=
  have h1ne : (1 : H →L[ℂ] H) ≠ 0 := by
    have := hA.1; obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
    exact fun h0 => hξ (by simpa using congrArg (fun L : H →L[ℂ] H => L ξ) h0)
  { z := 1, hz := Nat.one_pos, q := fun _ => 1, hqA := fun _ => A.one_mem,
    hq0 := fun _ => h1ne, hqsa := fun _ => IsSelfAdjoint.one _, hqid := fun _ => mul_one 1,
    hqmin := fun _ x hx _ _ => hscalar x hx, zc := fun _ => 1, hzcA := fun _ => A.one_mem,
    hzcC := fun _ x _ => by rw [one_mul, mul_one], hzc0 := fun _ => h1ne,
    hzcorth := fun s s' h => absurd (Subsingleton.elim s s') h, hzcsum := by simp,
    hzcq := fun _ => mul_one 1,
    block := fun _ => ⟨1, fun _ => 1, fun _ => ⟨A.one_mem, mul_one 1, by rw [star_one, mul_one]⟩,
      fun a b h => absurd (Subsingleton.elim a b) h, by simp⟩ }

private noncomputable def mapFinDecomp {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : VonNeumannAlgebra H} {A' : VonNeumannAlgebra K} (D : FinDecomp A)
    (Φ : A.toStarSubalgebra ≃⋆ₐ[ℂ] A'.toStarSubalgebra) : FinDecomp A' :=
  let φ : A.toStarSubalgebra → K →L[ℂ] K := fun a => (Φ a).1
  have hmul : ∀ a b, φ a * φ b = φ (a * b) := fun a b =>
    congrArg (fun t : A'.toStarSubalgebra => t.1) (map_mul Φ a b).symm
  have hst : ∀ a, star (φ a) = φ (star a) := fun a =>
    congrArg (fun t : A'.toStarSubalgebra => t.1) (map_star Φ a).symm
  have hinj : ∀ a b, φ a = φ b → a = b := fun a b h => Φ.injective (Subtype.ext h)
  have h0 : ∀ a, a.1 ≠ 0 → φ a ≠ 0 := fun a ha h => ha (congrArg (fun t : A.toStarSubalgebra => t.1)
    (hinj a 0 (h.trans (congrArg (fun t : A'.toStarSubalgebra => t.1) (map_zero Φ).symm))))
  let qs : Fin D.z → A.toStarSubalgebra := fun s => ⟨D.q s, D.hqA s⟩
  let zs : Fin D.z → A.toStarSubalgebra := fun s => ⟨D.zc s, D.hzcA s⟩
  { z := D.z, hz := D.hz,
    q := fun s => φ (qs s), hqA := fun s => (Φ (qs s)).2, hq0 := fun s => h0 (qs s) (D.hq0 s),
    hqsa := fun s => (hst (qs s)).trans (congrArg φ (Subtype.ext (D.hqsa s).star_eq)),
    hqid := fun s => (hmul (qs s) (qs s)).trans (congrArg φ (Subtype.ext (D.hqid s))),
    hqmin := fun s y hy hl hr => by
      let x := Φ.symm ⟨y, hy⟩
      have hx : φ x = y := congrArg (fun t : A'.toStarSubalgebra => t.1) (Φ.apply_symm_apply ⟨y,
        hy⟩)
      obtain ⟨c, hc⟩ := D.hqmin s x.1 x.2
        (congrArg (fun t : A.toStarSubalgebra => t.1) (hinj (qs s * x) x
          ((hmul (qs s) x).symm.trans ((congrArg (φ (qs s) * ·) hx).trans (hl.trans hx.symm)))))
        (congrArg (fun t : A.toStarSubalgebra => t.1) (hinj (x * qs s) x
          ((hmul x (qs s)).symm.trans ((congrArg (· * φ (qs s)) hx).trans (hr.trans hx.symm)))))
      have hxs : x = c • qs s := Subtype.ext hc
      exact ⟨c, hx.symm.trans (by change (Φ x).1 = _; rw [hxs, map_smul]; rfl)⟩,
    zc := fun s => φ (zs s), hzcA := fun s => (Φ (zs s)).2,
    hzcC := fun s y hy => by
      let x := Φ.symm ⟨y, hy⟩
      have hx : φ x = y := congrArg (fun t : A'.toStarSubalgebra => t.1) (Φ.apply_symm_apply ⟨y,
        hy⟩)
      rw [← hx, hmul, hmul]; exact congrArg φ (Subtype.ext (D.hzcC s x.1 x.2)),
    hzc0 := fun s => h0 (zs s) (D.hzc0 s),
    hzcorth := fun s s' h => (hmul (zs s) (zs s')).trans
      ((congrArg φ (Subtype.ext (D.hzcorth s s' h))).trans
        (congrArg (fun t : A'.toStarSubalgebra => t.1) (map_zero Φ))),
    hzcsum := by
      have hs : ∑ s, zs s = 1 := Subtype.ext ((AddSubmonoidClass.coe_finsetSum _ _).trans D.hzcsum)
      have hm : (Φ (∑ s, zs s)).1 = 1 := by rw [hs, map_one]; rfl
      rw [map_sum Φ] at hm; exact (AddSubmonoidClass.coe_finsetSum _ _).symm.trans hm,
    hzcq := fun s => (hmul (zs s) (qs s)).trans (congrArg φ (Subtype.ext (D.hzcq s))),
    block := fun s => by
      obtain ⟨d, v, hv, hvo, hvsum⟩ := D.block s
      let vs : Fin d → A.toStarSubalgebra := fun a => ⟨v a, (hv a).1⟩
      refine ⟨d, fun a => φ (vs a), fun a => ⟨(Φ (vs a)).2,
        (hmul (vs a) (qs s)).trans (congrArg φ (Subtype.ext (hv a).2.1)),
        by rw [hst, hmul]; exact congrArg φ (Subtype.ext (hv a).2.2)⟩,
        fun a b hab => by
          rw [hst, hmul]; exact (congrArg φ (Subtype.ext (hvo a b hab))).trans
            (congrArg (fun t : A'.toStarSubalgebra => t.1) (map_zero Φ)), ?_⟩
      have hs : ∑ a, vs a * star (vs a) = zs s :=
        Subtype.ext ((AddSubmonoidClass.coe_finsetSum _ _).trans hvsum)
      have hm : (Φ (∑ a, vs a * star (vs a))).1 = φ (zs s) := congrArg φ hs
      rw [map_sum Φ] at hm
      exact (Finset.sum_congr rfl fun a _ => by rw [hst, hmul]).trans
        ((AddSubmonoidClass.coe_finsetSum _ _).symm.trans hm) }

private theorem FinDecomp.classify_minProj {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : VonNeumannAlgebra H} (D : FinDecomp A)
    (τ : NormalFaithfulTracialState A) {f : H →L[ℂ] H}
    (hfA : f ∈ A) (hf0 : f ≠ 0) (hfsa : IsSelfAdjoint f) (hfid : f * f = f)
    (hfmin : ∀ x ∈ A, f * x = x → x * f = x → ∃ c : ℂ, x = c • f) :
    ∃ s : Fin D.z, D.t τ s = (τ.toFun ⟨f, hfA⟩).re ∧
      ∃ v ∈ A, f * v = v ∧ v * D.q s = v ∧ star v * v = D.q s ∧ v * star v = f := by
  have hex : ∃ s, f * D.zc s ≠ 0 := by
    by_contra hall; push Not at hall; apply hf0
    rw [← mul_one f, ← D.hzcsum, Finset.mul_sum]; exact Finset.sum_eq_zero fun s _ => hall s
  obtain ⟨s, hs⟩ := hex
  obtain ⟨d, u, hu, _, husum⟩ := D.block s
  have hexa : ∃ a, f * u a ≠ 0 := by
    by_contra hall; push Not at hall; apply hs
    rw [← husum, Finset.mul_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [← mul_assoc, hall a, zero_mul]
  obtain ⟨a, ha⟩ := hexa
  obtain ⟨v, hvA, hfv, hvq, hsvv, hvvs⟩ := exists_norm_partIso τ hfA hfsa hfid hfmin
    (D.hqA s) (D.hq0 s) (D.hqsa s) (D.hqid s) (D.hqmin s)
    (A.mul_mem hfA (hu a).1) ha (by rw [← mul_assoc, hfid]) (by rw [mul_assoc, (hu a).2.1])
  have htr : τ.toFun ⟨D.q s, D.hqA s⟩ = τ.toFun ⟨f, hfA⟩ := by
    let vs : A.toStarSubalgebra := ⟨v, hvA⟩
    rw [show (⟨D.q s, D.hqA s⟩ : A.toStarSubalgebra) = star vs * vs from Subtype.ext hsvv.symm,
      τ.map_mul_comm, show vs * star vs = ⟨f, hfA⟩ from Subtype.ext hvvs]
  exact ⟨s, congrArg Complex.re htr, v, hvA, hfv, hvq, hsvv, hvvs⟩

private def cornerSub {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : VonNeumannAlgebra H) (p q : H →L[ℂ] H) : Submodule ℂ (H →L[ℂ] H) where
  carrier := {x | x ∈ B ∧ p * x = x ∧ x * q = x}
  add_mem' := fun ha hb => ⟨B.add_mem ha.1 hb.1,
    by rw [mul_add, ha.2.1, hb.2.1], by rw [add_mul, ha.2.2, hb.2.2]⟩
  zero_mem' := ⟨B.zero_mem, mul_zero p, zero_mul q⟩
  smul_mem' := fun c _ ha => ⟨B.toStarSubalgebra.smul_mem ha.1 c,
    by rw [mul_smul_comm, ha.2.1], by rw [smul_mul_assoc, ha.2.2]⟩

private noncomputable def inclMat {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : VonNeumannAlgebra H} (B : VonNeumannAlgebra H)
    (DA : FinDecomp A) (DB : FinDecomp B) : Matrix (Fin DA.z) (Fin DB.z) ℕ :=
  fun s u => Module.finrank ℂ (cornerSub B (DA.q s) (DB.q u))

private theorem cornerSub_finrank_star {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (B : VonNeumannAlgebra H) {p q : H →L[ℂ] H}
    (hpsa : IsSelfAdjoint p) (hqsa : IsSelfAdjoint q) :
    Module.finrank ℂ (cornerSub B p q) = Module.finrank ℂ (cornerSub B q p) := by
  let e : cornerSub B p q ≃ₛₗ[starRingEnd ℂ] cornerSub B q p :=
    { toFun := fun x => ⟨star x.1, B.star_mem' x.2.1,
        by simpa only [star_mul, hqsa.star_eq] using congrArg star x.2.2.2,
        by simpa only [star_mul, hpsa.star_eq] using congrArg star x.2.2.1⟩
      invFun := fun y => ⟨star y.1, B.star_mem' y.2.1,
        by simpa only [star_mul, hpsa.star_eq] using congrArg star y.2.2.2,
        by simpa only [star_mul, hqsa.star_eq] using congrArg star y.2.2.1⟩
      left_inv := fun x => Subtype.ext (star_star x.1)
      right_inv := fun y => Subtype.ext (star_star y.1)
      map_add' := fun a b => Subtype.ext (star_add a.1 b.1)
      map_smul' := fun c a => Subtype.ext (star_smul c a.1) }
  by_cases h1 : FiniteDimensional ℂ (cornerSub B p q)
  · let b := Module.finBasis ℂ (cornerSub B p q)
    let g := fun i => e (b i)
    have hli : LinearIndependent ℂ g := Fintype.linearIndependent_iff.mpr fun c hc i => by
      have he : e.symm (∑ j, c j • g j) = ∑ j, star (c j) • b j :=
        (map_sum e.symm _ _).trans (Finset.sum_congr rfl fun j _ => by
          rw [e.symm.map_smulₛₗ]; change star (c j) • e.symm (e (b j)) = _
          rw [e.symm_apply_apply])
      rw [hc, map_zero] at he
      exact star_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent _ he.symm i)
    have hsp : ⊤ ≤ Submodule.span ℂ (Set.range g) := fun y _ => by
      have hy : y = ∑ i, star (b.repr (e.symm y) i) • g i := by
        conv_lhs => rw [← e.apply_symm_apply y, ← b.sum_repr (e.symm y), map_sum e]
        exact Finset.sum_congr rfl fun i _ => by rw [e.map_smulₛₗ]; rfl
      rw [hy]; exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]
  · have h2 : ¬ FiniteDimensional ℂ (cornerSub B q p) := fun h2 => h1 (by
      classical
      let b := Module.finBasis ℂ (cornerSub B q p)
      exact Module.Finite.of_fg_top ⟨Finset.univ.image fun i => e.symm (b i),
        le_antisymm le_top fun y _ => by
          have hy : y = ∑ i, star (b.repr (e y) i) • e.symm (b i) := by
            conv_lhs => rw [← e.symm_apply_apply y, ← b.sum_repr (e y), map_sum e.symm]
            exact Finset.sum_congr rfl fun i _ => by rw [e.symm.map_smulₛₗ]; rfl
          rw [hy]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
            (Submodule.subset_span (Finset.mem_coe.mpr
              (Finset.mem_image_of_mem _ (Finset.mem_univ i))))⟩)
    rw [Module.finrank_of_not_finite h1, Module.finrank_of_not_finite h2]

private theorem inclMat_map {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A B : VonNeumannAlgebra H} {A' B' : VonNeumannAlgebra K}
    (DA : FinDecomp A) (DB : FinDecomp B)
    (ΦA : A.toStarSubalgebra ≃⋆ₐ[ℂ] A'.toStarSubalgebra)
    (ΦB : B.toStarSubalgebra ≃⋆ₐ[ℂ] B'.toStarSubalgebra)
    (hAB : A ≤ B) (hcomp : ∀ x : A.toStarSubalgebra, (ΦA x).1 = (ΦB ⟨x.1, hAB x.2⟩).1) :
    inclMat B' (mapFinDecomp DA ΦA) (mapFinDecomp DB ΦB) = inclMat B DA DB := by
  ext s u
  let e : cornerSub B (DA.q s) (DB.q u) ≃ₗ[ℂ]
      cornerSub B' ((mapFinDecomp DA ΦA).q s) ((mapFinDecomp DB ΦB).q u) :=
    { toFun := fun x => ⟨(ΦB ⟨x.1, x.2.1⟩).1, (ΦB ⟨x.1, x.2.1⟩).2, by
        change (ΦA ⟨DA.q s, DA.hqA s⟩).1 * _ = _
        rw [hcomp]; exact (congrArg Subtype.val (map_mul ΦB _ _).symm).trans
          (congrArg (fun t => (ΦB t).1) (Subtype.ext x.2.2.1)),
        (congrArg Subtype.val (map_mul ΦB _ _).symm).trans
          (congrArg (fun t => (ΦB t).1) (Subtype.ext x.2.2.2))⟩
      invFun := fun y =>
        let x := ΦB.symm ⟨y.1, y.2.1⟩
        have hx : (ΦB x).1 = y.1 := congrArg Subtype.val (ΦB.apply_symm_apply ⟨y.1, y.2.1⟩)
        ⟨x.1, x.2,
          congrArg (fun t : B.toStarSubalgebra => t.1) (ΦB.injective (Subtype.ext (by
            change (ΦB (⟨DA.q s, hAB (DA.hqA s)⟩ * x)).1 = (ΦB x).1
            rw [map_mul]; change (ΦB ⟨DA.q s, hAB (DA.hqA s)⟩).1 * (ΦB x).1 = (ΦB x).1
            rw [← hcomp ⟨DA.q s, DA.hqA s⟩, hx]; exact y.2.2.1))),
          congrArg (fun t : B.toStarSubalgebra => t.1) (ΦB.injective (Subtype.ext (by
            change (ΦB (x * ⟨DB.q u, DB.hqA u⟩)).1 = (ΦB x).1
            rw [map_mul]; change (ΦB x).1 * (ΦB ⟨DB.q u, DB.hqA u⟩).1 = (ΦB x).1
            rw [hx]; exact y.2.2.2)))⟩
      left_inv := fun x => Subtype.ext (congrArg (fun t : B.toStarSubalgebra => t.1)
        (ΦB.symm_apply_apply ⟨x.1, x.2.1⟩))
      right_inv := fun y => Subtype.ext (congrArg (fun t : B'.toStarSubalgebra => t.1)
        (ΦB.apply_symm_apply ⟨y.1, y.2.1⟩))
      map_add' := fun a b => Subtype.ext (by
        change (ΦB (⟨a.1, a.2.1⟩ + ⟨b.1, b.2.1⟩)).1 = _; rw [map_add]; rfl)
      map_smul' := fun c a => Subtype.ext (by
        change (ΦB (c • ⟨a.1, a.2.1⟩)).1 = c • (ΦB ⟨a.1, a.2.1⟩).1; rw [map_smul]; rfl) }
  exact e.symm.finrank_eq

private theorem inclMat_trace_and_col_pos {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : VonNeumannAlgebra H} (hAB : A ≤ B)
    (τA : NormalFaithfulTracialState A) (τB : NormalFaithfulTracialState B)
    (hτ : ∀ x : A.toStarSubalgebra, τA.toFun x = τB.toFun ⟨x.1, hAB x.2⟩)
    (DA : FinDecomp A) (DB : FinDecomp B) {M_bd : ℕ}
    (hbd : ∀ (r : ℕ) (p : Fin r → H →L[ℂ] H),
      (∀ i, p i ∈ B ∧ p i ≠ 0 ∧ IsSelfAdjoint (p i) ∧ p i * p i = p i) →
      (∀ i j, i ≠ j → p i * p j = 0) → r ≤ M_bd) :
    (∀ s : Fin DA.z, DA.t τA s = ∑ u : Fin DB.z, (inclMat B DA DB s u : ℝ) * DB.t τB u) ∧
    (∀ u : Fin DB.z, ∃ s : Fin DA.z, 1 ≤ inclMat B DA DB s u) := by
  have horth_basis : ∀ (p : H →L[ℂ] H) (hpB : p ∈ B) (hpsa : IsSelfAdjoint p)
      (hpid : p * p = p) (u : Fin DB.z),
      let qu := DB.q u
      ∃ (m : ℕ) (w : Fin m → cornerSub B p qu),
        (∀ a, star (w a).1 * (w a).1 = qu) ∧
        (∀ a b, a ≠ b → star (w a).1 * (w b).1 = 0) ∧
        Module.finrank ℂ (cornerSub B p qu) = m ∧
        ∑ a, (w a).1 * star (w a).1 = p * DB.zc u := by
    intro p hpB hpsa hpid u qu
    let IsON (m : ℕ) (w : Fin m → cornerSub B p qu) : Prop :=
      (∀ a, star (w a).1 * (w a).1 = qu) ∧ (∀ a b, a ≠ b → star (w a).1 * (w b).1 = 0)
    have hON_le : ∀ m w, IsON m w → m ≤ M_bd := fun m w ⟨h1, h2⟩ =>
      hbd m (fun a => (w a).1 * star (w a).1)
        (fun a => ⟨B.mul_mem (w a).2.1 (B.star_mem' (w a).2.1),
          fun h0 => DB.hq0 u (by
            have : star (w a).1 * ((w a).1 * star (w a).1) * (w a).1 = 0 := by
              rw [h0, mul_zero, zero_mul]
            rwa [← mul_assoc, h1 a, mul_assoc, h1 a, DB.hqid u] at this),
          by change star _ = _; rw [star_mul, star_star],
          by rw [mul_assoc, ← mul_assoc (star (w a).1), h1 a, ← mul_assoc, (w a).2.2.2]⟩)
        (fun a b hab => by
          rw [mul_assoc, ← mul_assoc (star (w a).1), h2 a b hab, zero_mul, mul_zero])
    have hnorm : ∀ y : cornerSub B p qu, y.1 ≠ 0 →
        ∃ v : cornerSub B p qu, ∃ c : ℝ, 0 < c ∧ y.1 = (c : ℂ) • v.1 ∧ star v.1 * v.1 = qu := by
      intro y hy0
      obtain ⟨c, hc⟩ := DB.hqmin u (star y.1 * y.1) (B.mul_mem (B.star_mem' y.2.1) y.2.1)
        (by rw [← mul_assoc, show qu * star y.1 = star y.1 by
          simpa only [star_mul, (show star qu = qu from (DB.hqsa u).star_eq)] using congrArg star
            y.2.2.2])
        (by rw [mul_assoc, y.2.2.2])
      let ys : B.toStarSubalgebra := ⟨y.1, y.2.1⟩
      have htr : τB.toFun (star ys * ys) = c * τB.toFun ⟨qu, DB.hqA u⟩ := by
        rw [show star ys * ys = c • ⟨qu, DB.hqA u⟩ from Subtype.ext hc, map_smul, smul_eq_mul]
      have hqpos : 0 < DB.t τB u := DB.t_pos τB u
      have hqim : (τB.toFun ⟨qu, DB.hqA u⟩).im = 0 := by
        have h := (τB.map_star_mul_self_nonneg ⟨qu, DB.hqA u⟩).2
        rwa [show star (⟨qu, DB.hqA u⟩ : B.toStarSubalgebra) * ⟨qu, DB.hqA u⟩ = ⟨qu, DB.hqA u⟩ from
          Subtype.ext (by
              change star qu * qu = qu
              rw [(show star qu = qu from (DB.hqsa u).star_eq), DB.hqid u])] at h
      have hynn := τB.map_star_mul_self_nonneg ys
      have hypos : 0 < (τB.toFun (star ys * ys)).re := lt_of_le_of_ne hynn.1 fun he => hy0
        (congrArg Subtype.val (τB.eq_zero_of_map_star_mul_self ys (Complex.ext he.symm hynn.2)))
      have hcim : c.im = 0 := by
        have him := congrArg Complex.im htr
        rw [hynn.2, Complex.mul_im, hqim, mul_zero, zero_add] at him
        exact (mul_eq_zero.mp him.symm).resolve_right (ne_of_gt hqpos)
      have hcre : 0 < c.re := by
        have hre := congrArg Complex.re htr
        rw [Complex.mul_re, hqim, mul_zero, sub_zero] at hre
        exact pos_of_mul_pos_left (hre ▸ hypos) (le_of_lt hqpos)
      let s := Real.sqrt c.re
      have hs0 : 0 < s := Real.sqrt_pos.mpr hcre
      let v : cornerSub B p qu := ((s⁻¹ : ℝ) : ℂ) • y
      refine ⟨v, s, hs0, ?_, ?_⟩
      · change y.1 = (s : ℂ) • (((s⁻¹ : ℝ) : ℂ) • y.1)
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hs0),
          Complex.ofReal_one, one_smul]
      · change star (((s⁻¹ : ℝ) : ℂ) • y.1) * (((s⁻¹ : ℝ) : ℂ) • y.1) = qu
        rw [star_smul, smul_mul_smul, Complex.star_def, Complex.conj_ofReal, hc,
          show c = (c.re : ℂ) from Complex.ext rfl hcim, smul_smul, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul, show s⁻¹ * s⁻¹ * c.re = 1 by
            rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hcre), inv_mul_cancel₀ (ne_of_gt hcre)],
          Complex.ofReal_one, one_smul]
    have hmax : ∀ (k m : ℕ) (w : Fin m → cornerSub B p qu), M_bd - m ≤ k → IsON m w →
        ∃ (m' : ℕ) (w' : Fin m' → cornerSub B p qu), IsON m' w' ∧
          ∀ y : cornerSub B p qu, (∀ a, star (w' a).1 * y.1 = 0) → y = 0 := by
      intro k; induction k using Nat.strongRecOn with
      | ind k ih =>
        intro m w hk hon
        by_cases hall : ∀ y : cornerSub B p qu, (∀ a, star (w a).1 * y.1 = 0) → y = 0
        · exact ⟨m, w, hon, hall⟩
        · push Not at hall; obtain ⟨y, hy, hne⟩ := hall
          obtain ⟨v, c, hc, hyv, hvv⟩ := hnorm y fun h => hne (Subtype.ext h)
          have hvo : ∀ a, star (w a).1 * v.1 = 0 := fun a => by
            have := hy a; rw [hyv, mul_smul_comm] at this
            exact (smul_eq_zero.mp this).resolve_left (Complex.ofReal_ne_zero.mpr (ne_of_gt hc))
          let w' : Fin (m + 1) → cornerSub B p qu := Fin.snoc w v
          have hon' : IsON (m + 1) w' :=
            ⟨fun a => Fin.lastCases (by simp [w', hvv]) (fun j => by simp [w', hon.1 j]) a,
             fun a b hab => by
              revert hab
              refine Fin.lastCases ?_ (fun ja => ?_) a <;>
                refine Fin.lastCases ?_ (fun jb => ?_) b <;> intro hab
              · exact absurd rfl hab
              · simp only [w', Fin.snoc_last, Fin.snoc_castSucc]
                simpa only [star_mul, star_star, star_zero] using congrArg star (hvo jb)
              · simp only [w', Fin.snoc_last, Fin.snoc_castSucc]; exact hvo ja
              · simp only [w', Fin.snoc_castSucc]
                exact hon.2 ja jb fun h => hab (congrArg Fin.castSucc h)⟩
          have := hON_le (m + 1) w' hon'; have := hON_le m w hon
          exact ih (M_bd - (m + 1)) (by omega) (m + 1) w' le_rfl hon'
    obtain ⟨m, w, ⟨hw1, hw2⟩, hfull⟩ := hmax M_bd 0 Fin.elim0 (by omega)
      ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
    have hli : LinearIndependent ℂ w := by
      rw [Fintype.linearIndependent_iff]; intro c hc a
      have h0 : star (w a).1 * (∑ b, c b • (w b).1) = 0 := by
        have h0' : ∑ b, c b • (w b).1 = 0 :=
          (AddSubmonoidClass.coe_finsetSum (fun b => c b • w b) Finset.univ).symm.trans
            (congrArg Subtype.val hc)
        rw [h0', mul_zero]
      rw [Finset.mul_sum, Finset.sum_eq_single a
        (fun b _ hba => by rw [mul_smul_comm, hw2 a b hba.symm, smul_zero])
        (fun ha => absurd (Finset.mem_univ a) ha), mul_smul_comm, hw1 a] at h0
      exact (smul_eq_zero.mp h0).resolve_right (DB.hq0 u)
    have hsp : ⊤ ≤ Submodule.span ℂ (Set.range w) := by
      intro x _
      have hca : ∀ a, ∃ c : ℂ, star (w a).1 * x.1 = c • qu := fun a =>
        DB.hqmin u (star (w a).1 * x.1) (B.mul_mem (B.star_mem' (w a).2.1) x.2.1)
          (by rw [← mul_assoc, show qu * star (w a).1 = star (w a).1 by
            simpa only [star_mul, (show star qu = qu from (DB.hqsa u).star_eq)] using congrArg star
              (w a).2.2.2])
          (by rw [mul_assoc, x.2.2.2])
      choose c hc using hca
      have h0 : x - ∑ a, c a • w a = 0 := hfull _ fun a => by
        have hcs : (∑ b, c b • w b : cornerSub B p qu).1 = ∑ b, c b • (w b).1 := by
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
        change star (w a).1 * (x.1 - (∑ b, c b • w b : cornerSub B p qu).1) = 0
        rw [hcs, mul_sub, hc a, Finset.mul_sum,
          Finset.sum_eq_single a (fun b _ hba => by
          change star (w a).1 * (c b • (w b).1) = 0
          rw [mul_smul_comm, hw2 a b hba.symm, smul_zero])
          (fun ha => absurd (Finset.mem_univ a) ha)]
        change c a • qu - star (w a).1 * (c a • (w a).1) = 0
        rw [mul_smul_comm, hw1 a, sub_self]
      rw [sub_eq_zero.mp h0]
      exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    have hrk : Module.finrank ℂ (cornerSub B p qu) = m := by
      rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]
    refine ⟨m, w, hw1, hw2, hrk, ?_⟩
    let P : H →L[ℂ] H := ∑ a, (w a).1 * star (w a).1
    have hPz : P * DB.zc u = P := by
      dsimp only [P]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
      calc (w a).1 * star (w a).1 * DB.zc u
          = (w a).1 * (qu * (star (w a).1 * DB.zc u)) := by
            conv_lhs => arg 1; arg 1; rw [← (w a).2.2.2]
            simp only [mul_assoc]
        _ = (w a).1 * (qu * (DB.zc u * star (w a).1)) := by
            rw [← DB.hzcC u _ (B.star_mem' (w a).2.1)]
        _ = (w a).1 * ((DB.zc u * qu) * star (w a).1) := by
            rw [← mul_assoc qu, ← DB.hzcC u qu (DB.hqA u)]
        _ = (w a).1 * star (w a).1 := by rw [DB.hzcq u, ← mul_assoc, (w a).2.2.2]
    obtain ⟨d, v, hv, _, hvsum⟩ := DB.block u
    have hrem : (p - P) * DB.zc u = 0 := by
      rw [← hvsum, Finset.mul_sum]; refine Finset.sum_eq_zero fun j _ => ?_
      have hPB : P ∈ B := by
        have : (∑ a, (⟨(w a).1 * star (w a).1,
            B.mul_mem (w a).2.1 (B.star_mem' (w a).2.1)⟩ : B.toStarSubalgebra)).1 = P := by
          simp only [AddSubmonoidClass.coe_finsetSum]; rfl
        exact this ▸ Subtype.prop _
      have hpP : p * P = P := by
        dsimp only [P]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [← mul_assoc, (w a).2.2.1]
      let y : cornerSub B p qu := ⟨(p - P) * v j,
        B.mul_mem (B.sub_mem hpB hPB) (hv j).1,
        by rw [← mul_assoc, mul_sub, hpid, hpP], by rw [mul_assoc, (hv j).2.1]⟩
      have hy0 : y = 0 := hfull y fun a => by
        change star (w a).1 * ((p - P) * v j) = 0
        have hswp : star (w a).1 * p = star (w a).1 := by
          simpa only [star_mul, hpsa.star_eq] using congrArg star (w a).2.2.1
        have hswP : star (w a).1 * P = star (w a).1 := by
          dsimp only [P]; rw [Finset.mul_sum, Finset.sum_eq_single a
            (fun b _ hba => by rw [← mul_assoc, hw2 a b hba.symm, zero_mul])
            (fun ha => absurd (Finset.mem_univ a) ha), ← mul_assoc, hw1 a]
          simpa only [star_mul, (show star qu = qu from (DB.hqsa u).star_eq)] using congrArg star (w
            a).2.2.2
        rw [← mul_assoc, mul_sub, hswp, hswP, sub_self, zero_mul]
      rw [← mul_assoc, show (p - P) * v j = 0 from congrArg Subtype.val hy0, zero_mul]
    rw [sub_mul] at hrem; exact hPz.symm.trans (sub_eq_zero.mp hrem).symm
  refine ⟨fun s => ?_, fun u => ?_⟩
  · have hpart : ∀ u, (τB.toFun ⟨DA.q s * DB.zc u,
        B.mul_mem (hAB (DA.hqA s)) (DB.hzcA u)⟩).re =
        (inclMat B DA DB s u : ℝ) * DB.t τB u := fun u => by
      obtain ⟨m, w, hw1, _, hrk, hsum⟩ :=
        horth_basis (DA.q s) (hAB (DA.hqA s)) (DA.hqsa s) (DA.hqid s) u
      have hseq : (⟨DA.q s * DB.zc u, B.mul_mem (hAB (DA.hqA s)) (DB.hzcA u)⟩ :
          B.toStarSubalgebra) = ∑ a, ⟨(w a).1, (w a).2.1⟩ * star ⟨(w a).1, (w a).2.1⟩ :=
        Subtype.ext (by
          have hc : (∑ a : Fin m, (⟨(w a).1, (w a).2.1⟩ : B.toStarSubalgebra) *
              star ⟨(w a).1, (w a).2.1⟩).1 = ∑ a : Fin m, (w a).1 * star (w a).1 :=
            by simp only [AddSubmonoidClass.coe_finsetSum]; rfl
          exact hsum.symm.trans hc.symm)
      rw [hseq, map_sum, Complex.re_sum, show ∑ a : Fin m,
          (τB.toFun (⟨(w a).1, (w a).2.1⟩ * star ⟨(w a).1, (w a).2.1⟩)).re =
          ∑ _a : Fin m, DB.t τB u from Finset.sum_congr rfl fun a _ => by
            rw [τB.map_mul_comm, show star (⟨(w a).1, (w a).2.1⟩ : B.toStarSubalgebra) *
              ⟨(w a).1, (w a).2.1⟩ = ⟨DB.q u, DB.hqA u⟩ from Subtype.ext (hw1 a)]; rfl,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [inclMat, hrk]
    have hqsum : (⟨DA.q s, hAB (DA.hqA s)⟩ : B.toStarSubalgebra) =
        ∑ u, ⟨DA.q s * DB.zc u, B.mul_mem (hAB (DA.hqA s)) (DB.hzcA u)⟩ := Subtype.ext (by
      have : DA.q s = ∑ u, DA.q s * DB.zc u := by
        conv_lhs => rw [← mul_one (DA.q s), ← DB.hzcsum, Finset.mul_sum]
      simpa only [AddSubmonoidClass.coe_finsetSum] using this)
    dsimp only [FinDecomp.t]
    rw [hτ ⟨DA.q s, DA.hqA s⟩, hqsum, map_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun u _ => hpart u
  · have hex : ∃ s, DA.zc s * DB.q u ≠ 0 := by
      by_contra hall; push Not at hall; apply DB.hq0 u
      rw [← one_mul (DB.q u), ← DA.hzcsum, Finset.sum_mul]
      exact Finset.sum_eq_zero fun s _ => hall s
    obtain ⟨s, hs⟩ := hex
    obtain ⟨d, v, hv, _, hvsum⟩ := DA.block s
    have hexa : ∃ a, star (v a) * DB.q u ≠ 0 := by
      by_contra hall; push Not at hall; apply hs
      rw [← hvsum, Finset.sum_mul]
      exact Finset.sum_eq_zero fun a _ => by rw [mul_assoc, hall a, mul_zero]
    obtain ⟨a, ha⟩ := hexa
    obtain ⟨m, _, _, _, hrk, _⟩ :=
      horth_basis (DA.q s) (hAB (DA.hqA s)) (DA.hqsa s) (DA.hqid s) u
    refine ⟨s, ?_⟩
    change 1 ≤ Module.finrank ℂ (cornerSub B (DA.q s) (DB.q u))
    have hne : (⟨star (v a) * DB.q u, B.mul_mem (hAB (A.star_mem' (hv a).1)) (DB.hqA u),
        by rw [← mul_assoc, show DA.q s * star (v a) = star (v a) by
          simpa only [star_mul, (DA.hqsa s).star_eq] using congrArg star (hv a).2.1],
        by rw [mul_assoc, DB.hqid u]⟩ : cornerSub B (DA.q s) (DB.q u)) ≠ 0 :=
      fun h => ha (congrArg Subtype.val h)
    have : Nontrivial (cornerSub B (DA.q s) (DB.q u)) := ⟨⟨_, 0, hne⟩⟩
    have : Module.finrank ℂ (cornerSub B (DA.q s) (DB.q u)) ≠ 0 := fun h0 => by
      have : FiniteDimensional ℂ (cornerSub B (DA.q s) (DB.q u)) := by
        let emb : cornerSub B (DA.q s) (DB.q u) →ₗ[ℂ] B.toStarSubalgebra :=
          ⟨⟨fun x => ⟨x.1, x.2.1⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
        have := DB.finiteDimensional
        exact FiniteDimensional.of_injective emb fun x y h =>
          Subtype.ext (congrArg (fun t : B.toStarSubalgebra => t.1) h)
      exact not_subsingleton _ (Module.finrank_zero_iff.mp h0)
    omega

private theorem bratteli_reflection {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {B Pprev P₀ P₁ : VonNeumannAlgebra K}
    (hBP : B ≤ Pprev) (hprev : Pprev ≤ P₀) (h₀₁ : P₀ ≤ P₁)
    (τ₁ : NormalFaithfulTracialState P₁) {idx : ℝ} (hidx : 0 < idx)
    (e : K →L[ℂ] K) (heP₁ : e ∈ P₁) (hesa : IsSelfAdjoint e) (heid : e * e = e)
    (hgen : P₁ = vonNeumannGenerate ((P₀ : Set (K →L[ℂ] K)) ∪ {e}))
    (hmarkov : ∀ (x : K →L[ℂ] K) (hx : x ∈ P₀),
      τ₁.toFun ⟨x * e, P₁.mul_mem (h₀₁ hx) heP₁⟩ = ((idx⁻¹ : ℝ) : ℂ) * τ₁.toFun ⟨x, h₀₁ hx⟩)
    (hcomm : ∀ y ∈ Pprev, e * y = y * e)
    (hcompress : ∀ x ∈ P₀, ∃ y ∈ Pprev, e * x * e = y * e)
    (Dm : FinDecomp (vnaInter Pprev B.commutant)) (D₀ : FinDecomp (vnaInter P₀ B.commutant))
    (D₁ : FinDecomp (vnaInter P₁ B.commutant))
    (τm : NormalFaithfulTracialState (vnaInter Pprev B.commutant))
    (τ₁A : NormalFaithfulTracialState (vnaInter P₁ B.commutant))
    (hτm : ∀ x : (vnaInter Pprev B.commutant).toStarSubalgebra,
      τm.toFun x = τ₁.toFun ⟨x.1, h₀₁ (hprev x.2.1)⟩)
    (hτ₁A : ∀ x : (vnaInter P₁ B.commutant).toStarSubalgebra, τ₁A.toFun x = τ₁.toFun ⟨x.1, x.2.1⟩) :
    ∃ ν : Fin Dm.z → Fin D₁.z, Function.Injective ν ∧
      (∀ s, D₁.t τ₁A (ν s) = idx⁻¹ * Dm.t τm s) ∧
      (∀ s u, inclMat (vnaInter P₁ B.commutant) D₀ D₁ u (ν s) =
        inclMat (vnaInter P₀ B.commutant) Dm D₀ s u) := by
  let Am := vnaInter Pprev B.commutant; let A₀ := vnaInter P₀ B.commutant
  let A₁ := vnaInter P₁ B.commutant
  obtain ⟨hpull, hcor, hainj⟩ :=
    markov_pulldown_and_corner hprev h₀₁ τ₁ hidx e heP₁ hesa heid hgen hmarkov hcompress
  have heBc : e ∈ B.commutant := VonNeumannAlgebra.mem_commutant_iff.mpr
    fun u hu => (hcomm u (hBP hu)).symm
  have heA₁ : e ∈ A₁ := ⟨heP₁, heBc⟩
  let f : Fin Dm.z → K →L[ℂ] K := fun s => Dm.q s * e
  have hqe : ∀ s, e * Dm.q s = Dm.q s * e := fun s => hcomm _ (Dm.hqA s).1
  have hfA₁ : ∀ s, f s ∈ A₁ := fun s =>
    A₁.mul_mem ⟨h₀₁ (hprev (Dm.hqA s).1), (Dm.hqA s).2⟩ heA₁
  have hf0 : ∀ s, f s ≠ 0 := fun s h0 => Dm.hq0 s (hainj _ (hprev (Dm.hqA s).1) h0)
  have hfsa : ∀ s, IsSelfAdjoint (f s) := fun s => by
    change star (Dm.q s * e) = Dm.q s * e
    rw [star_mul, hesa.star_eq, (Dm.hqsa s).star_eq, hqe s]
  have hfid : ∀ s, f s * f s = f s := fun s => by
    dsimp only [f]; rw [mul_assoc, ← mul_assoc e, hqe s, mul_assoc, heid, ← mul_assoc, Dm.hqid s]
  have hcorA : ∀ z ∈ A₁, ∃ y ∈ Am, e * z * e = y * e := fun z hz => by
    obtain ⟨y, hyP, hye, hyc⟩ := hcor z hz.1
    refine ⟨y, ⟨hyP, VonNeumannAlgebra.mem_commutant_iff.mpr fun u hu => hyc u (hBP hu) ?_⟩,
      hye⟩
    have hzu := (VonNeumannAlgebra.mem_commutant_iff.mp hz.2) u hu
    have heu := hcomm u (hBP hu)
    have h1 : e * z * e * u = e * (z * u) * e := by
      rw [mul_assoc (e * z), heu]; simp only [mul_assoc]
    have h2 : e * (z * u) * e = u * (e * z * e) := by
      rw [← hzu, ← mul_assoc e, heu]; simp only [mul_assoc]
    exact (h1.trans h2).symm
  have hfmin : ∀ s, ∀ z ∈ A₁, f s * z = z → z * f s = z → ∃ c : ℂ, z = c • f s :=
    fun s z hz hl hr => by
      obtain ⟨y, hyAm, hye⟩ := hcorA z hz
      have hfz : z = Dm.q s * y * Dm.q s * e := by
        calc z = f s * z * f s := by rw [hl, hr]
          _ = Dm.q s * (e * z * e) * Dm.q s * e := by
              dsimp only [f]
              have hq1 : Dm.q s * e = e * Dm.q s * e := by rw [hqe s, mul_assoc, heid]
              calc Dm.q s * e * z * (Dm.q s * e)
                  = Dm.q s * e * z * (e * Dm.q s * e) := by rw [hq1]
                _ = Dm.q s * (e * z * e) * Dm.q s * e := by simp only [mul_assoc]
          _ = Dm.q s * y * Dm.q s * e := by
              rw [hye]; simp only [mul_assoc]; congr 2
              rw [← mul_assoc e, hqe s, mul_assoc, heid]
      obtain ⟨c, hc⟩ := Dm.hqmin s (Dm.q s * y * Dm.q s)
        (Am.mul_mem (Am.mul_mem (Dm.hqA s) hyAm) (Dm.hqA s))
        (by rw [← mul_assoc, ← mul_assoc, Dm.hqid s]) (by rw [mul_assoc, Dm.hqid s])
      exact ⟨c, by rw [hfz, hc, smul_mul_assoc]⟩
  choose ν hνt v hvA₁ hfv hvq hsvv hvvs using
    fun s => D₁.classify_minProj τ₁A (hfA₁ s) (hf0 s) (hfsa s) (hfid s) (hfmin s)
  have hνinj : Function.Injective ν := fun s₁ s₂ h => by
    by_contra hne
    let g : K →L[ℂ] K := v s₁ * star (v s₂)
    have hgA₁ : g ∈ A₁ := A₁.mul_mem (hvA₁ s₁) (A₁.star_mem' (hvA₁ s₂))
    have hgl : f s₁ * g = g := by dsimp only [g]; rw [← mul_assoc, hfv s₁]
    have hgr : g * f s₂ = g := by
      dsimp only [g]; rw [mul_assoc]
      rw [show star (v s₂) * f s₂ = star (v s₂) by
        simpa only [star_mul, (hfsa s₂).star_eq] using congrArg star (hfv s₂)]
    have hg0 : g ≠ 0 := fun h0 => hf0 s₁ (by
      have : g * star g = 0 := by rw [h0, zero_mul]
      have hgs : g * star g = f s₁ := by
        dsimp only [g]; rw [star_mul, star_star, mul_assoc, ← mul_assoc (star (v s₂)),
          hsvv s₂, ← h, ← mul_assoc, hvq s₁, hvvs s₁]
      exact hgs ▸ this)
    obtain ⟨y, hyAm, hye⟩ := hcorA g hgA₁
    have hgeq : g = Dm.q s₁ * y * Dm.q s₂ * e := by
      calc g = f s₁ * g * f s₂ := by rw [hgl, hgr]
        _ = Dm.q s₁ * (e * g * e) * Dm.q s₂ * e := by
            dsimp only [f]
            have hq2 : Dm.q s₂ * e = e * Dm.q s₂ * e := by rw [hqe s₂, mul_assoc, heid]
            calc Dm.q s₁ * e * g * (Dm.q s₂ * e)
                = Dm.q s₁ * e * g * (e * Dm.q s₂ * e) := by rw [hq2]
              _ = Dm.q s₁ * (e * g * e) * Dm.q s₂ * e := by simp only [mul_assoc]
        _ = Dm.q s₁ * y * Dm.q s₂ * e := by
            rw [hye]; simp only [mul_assoc]; congr 2
            rw [← mul_assoc e, hqe s₂, mul_assoc, heid]
    have hq0 : Dm.q s₁ * y * Dm.q s₂ = 0 := by
      calc Dm.q s₁ * y * Dm.q s₂
          = (Dm.q s₁ * Dm.zc s₁) * y * (Dm.zc s₂ * Dm.q s₂) := by
            rw [← Dm.hzcC s₁ _ (Dm.hqA s₁), Dm.hzcq s₁, Dm.hzcq s₂]
        _ = (Dm.q s₁ * y) * ((Dm.zc s₁ * Dm.zc s₂) * Dm.q s₂) := by
            rw [mul_assoc (Dm.q s₁), Dm.hzcC s₁ y hyAm]; simp only [mul_assoc]
        _ = 0 := by rw [Dm.hzcorth s₁ s₂ hne, zero_mul, mul_zero]
    exact hg0 (by rw [hgeq, hq0, zero_mul])
  refine ⟨ν, hνinj, fun s => ?_, fun s u => ?_⟩
  · rw [hνt s, hτ₁A ⟨f s, hfA₁ s⟩, hmarkov (Dm.q s) (hprev (Dm.hqA s).1)]
    dsimp only [FinDecomp.t]; rw [hτm ⟨Dm.q s, Dm.hqA s⟩]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · let L₁ : cornerSub A₀ (D₀.q u) (Dm.q s) →ₗ[ℂ] cornerSub A₁ (D₀.q u) (f s) :=
      { toFun := fun x => ⟨x.1 * e, A₁.mul_mem ⟨h₀₁ x.2.1.1, x.2.1.2⟩ heA₁,
          by rw [← mul_assoc, x.2.2.1],
          by dsimp only [f]; rw [mul_assoc, ← mul_assoc e, hqe s, mul_assoc, heid, ← mul_assoc,
            x.2.2.2]⟩
        map_add' := fun a b => Subtype.ext (add_mul a.1 b.1 e)
        map_smul' := fun c a => Subtype.ext (smul_mul_assoc c a.1 e) }
    have hL₁bij : Function.Bijective L₁ :=
      ⟨fun a b h => Subtype.ext (sub_eq_zero.mp (hainj (a.1 - b.1)
        (P₀.sub_mem a.2.1.1 b.2.1.1) (by
            rw [sub_mul]; exact sub_eq_zero.mpr (congrArg Subtype.val h)))),
       fun z => by
        have hze : z.1 * e = z.1 := by
          calc z.1 * e = (z.1 * (Dm.q s * e)) * e := by rw [z.2.2.2]
            _ = z.1 * (Dm.q s * e) := by rw [mul_assoc, mul_assoc, heid]
            _ = z.1 := z.2.2.2
        obtain ⟨a, haP₀, hae, hac⟩ := hpull z.1 z.2.1.1
        have haez : a * e = z.1 := hae.symm.trans hze
        have haBc : a ∈ B.commutant := VonNeumannAlgebra.mem_commutant_iff.mpr fun w hw =>
          hac w (hprev (hBP hw)) (by
            rw [hze]; exact (VonNeumannAlgebra.mem_commutant_iff.mp z.2.1.2) w hw)
        have hal : D₀.q u * a = a := sub_eq_zero.mp (hainj _
          (P₀.sub_mem (P₀.mul_mem (D₀.hqA u).1 haP₀) haP₀)
          (by rw [sub_mul, mul_assoc, haez, z.2.2.1, sub_self]))
        have har : a * Dm.q s = a := sub_eq_zero.mp (hainj _
          (P₀.sub_mem (P₀.mul_mem haP₀ (hprev (Dm.hqA s).1)) haP₀)
          (by rw [sub_mul, mul_assoc, ← hqe s, ← mul_assoc, haez]
              exact sub_eq_zero.mpr (by
                calc z.1 * Dm.q s = (z.1 * e) * Dm.q s := by rw [hze]
                  _ = z.1 * (Dm.q s * e) := by rw [mul_assoc, hqe s]
                  _ = z.1 := z.2.2.2)))
        exact ⟨⟨a, ⟨haP₀, haBc⟩, hal, har⟩, Subtype.ext haez⟩⟩
    let e₂ : cornerSub A₁ (D₀.q u) (f s) ≃ₗ[ℂ] cornerSub A₁ (D₀.q u) (D₁.q (ν s)) :=
      { toFun := fun z => ⟨z.1 * v s, A₁.mul_mem z.2.1 (hvA₁ s),
          by rw [← mul_assoc, z.2.2.1], by rw [mul_assoc, hvq s]⟩
        invFun := fun z => ⟨z.1 * star (v s), A₁.mul_mem z.2.1 (A₁.star_mem' (hvA₁ s)),
          by rw [← mul_assoc, z.2.2.1],
          by rw [mul_assoc, show star (v s) * f s = star (v s) by
            simpa only [star_mul, (hfsa s).star_eq] using congrArg star (hfv s)]⟩
        left_inv := fun z => Subtype.ext (by
          change z.1 * v s * star (v s) = z.1; rw [mul_assoc, hvvs s, z.2.2.2])
        right_inv := fun z => Subtype.ext (by
          change z.1 * star (v s) * v s = z.1; rw [mul_assoc, hsvv s, z.2.2.2])
        map_add' := fun a b => Subtype.ext (add_mul a.1 b.1 (v s))
        map_smul' := fun c a => Subtype.ext (smul_mul_assoc c a.1 (v s)) }
    change Module.finrank ℂ (cornerSub A₁ (D₀.q u) (D₁.q (ν s))) =
      Module.finrank ℂ (cornerSub A₀ (Dm.q s) (D₀.q u))
    rw [← ((LinearEquiv.ofBijective L₁ hL₁bij).trans e₂).finrank_eq]
    exact cornerSub_finrank_star A₀ (D₀.hqsa u) (Dm.hqsa s)

private theorem inclMat_le_one_of_scalar {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {A B : VonNeumannAlgebra H} (DA : FinDecomp A) (DB : FinDecomp B)
    (hscal : ∀ y ∈ B, ∃ c : ℂ, y = c • (1 : H →L[ℂ] H)) (s : Fin DA.z) (u : Fin DB.z) :
    inclMat B DA DB s u ≤ 1 := by
  have h10 : (1 : B.toStarSubalgebra) ≠ 0 := by
    obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
    exact fun h => hξ (by simpa using congrArg (fun w : B.toStarSubalgebra => w.1 ξ) h)
  have hli : LinearIndependent ℂ (fun _ : Fin 1 => (1 : B.toStarSubalgebra)) :=
    Fintype.linearIndependent_iff.mpr fun c hc i => by
      rw [Fin.sum_univ_one] at hc; rw [Subsingleton.elim i ⟨0, Nat.one_pos⟩]
      exact (smul_eq_zero.mp hc).resolve_right h10
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range fun _ : Fin 1 => (1 : B.toStarSubalgebra)) :=
    fun w _ => by
      obtain ⟨c, hc⟩ := hscal w.1 w.2
      rw [show w = c • (1 : B.toStarSubalgebra) from Subtype.ext hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, Nat.one_pos⟩, rfl⟩)
  have hfr1 : Module.finrank ℂ B.toStarSubalgebra = 1 := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]
  have : FiniteDimensional ℂ B.toStarSubalgebra := Module.finite_of_finrank_eq_succ hfr1
  let f : cornerSub B (DA.q s) (DB.q u) →ₗ[ℂ] B.toStarSubalgebra :=
    ⟨⟨fun x => ⟨x.1, x.2.1⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact (LinearMap.finrank_le_finrank_of_injective (f := f) fun _ _ h =>
    Subtype.ext (congrArg (fun w : B.toStarSubalgebra => w.1) h)).trans_eq hfr1

private theorem tower_centerDim_zero {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} {idx : ℝ}
    (hN : IsFactor N) (T : JonesTower N M idx) : T.centerDim 0 = 1 := by
  have : Nontrivial H := hN.1
  let D := finDecompOfFactor (A := vnaInter N N.commutant)
    ⟨hN.1, fun z hz _ => hN.2 z hz.1 hz.2⟩ fun z hz => hN.2 z hz.1 hz.2
  have hC : Module.finrank ℂ (Subalgebra.center ℂ N.toStarSubalgebra.toSubalgebra) =
      Module.finrank ℂ (Subalgebra.center ℂ (vnaInter N N.commutant).toStarSubalgebra.toSubalgebra)
        :=
    LinearEquiv.finrank_eq
      { toFun := fun z => ⟨⟨z.1.1, z.1.2, VonNeumannAlgebra.mem_commutant_iff.mpr fun y hy =>
            congrArg Subtype.val (Subalgebra.mem_center_iff.mp z.2 ⟨y, hy⟩)⟩,
          Subalgebra.mem_center_iff.mpr fun y => Subtype.ext
            (congrArg (fun w : N.toStarSubalgebra => w.1)
              (Subalgebra.mem_center_iff.mp z.2 ⟨y.1, y.2.1⟩))⟩
        invFun := fun z => ⟨⟨z.1.1, z.1.2.1⟩, Subalgebra.mem_center_iff.mpr fun y => Subtype.ext
          (VonNeumannAlgebra.mem_commutant_iff.mp z.1.2.2 y.1 y.2)⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact hC.trans D.finrank_center

private theorem tower_step_markov_data {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} {idx : ℝ}
    (T : JonesTower N M idx) (k : ℕ)
    (hfac1 : letI := T.instNormed (k + 1); letI := T.instInner (k + 1); letI := T.instComplete (k +
      1)
      IsFactor (T.alg (k + 1)))
    (hsub0 : letI := T.instNormed k; letI := T.instInner k; letI := T.instComplete k
      T.subAlg k ≤ T.alg k)
    (τ1 : letI := T.instNormed (k + 1); letI := T.instInner (k + 1); letI := T.instComplete (k + 1)
      NormalFaithfulTracialState (T.alg (k + 1))) :
    letI := T.instNormed k; letI := T.instInner k; letI := T.instComplete k
    letI := T.instNormed (k + 1); letI := T.instInner (k + 1); letI := T.instComplete (k + 1)
    let e := jonesProjection (T.subAlg k) (T.alg k) (T.subAlg (k + 1)) (T.stepIso k) (T.cyclicVec k)
    ∃ (Pprev : VonNeumannAlgebra (T.space (k + 1))) (_ : Pprev ≤ T.subAlg (k + 1))
      (hsub1 : T.subAlg (k + 1) ≤ T.alg (k + 1)) (heM₁ : e ∈ T.alg (k + 1)),
      IsSelfAdjoint e ∧ e * e = e ∧
      T.alg (k + 1) = vonNeumannGenerate ((T.subAlg (k + 1) : Set _) ∪ {e}) ∧
      (∀ (x : T.space (k + 1) →L[ℂ] T.space (k + 1)) (hx : x ∈ T.subAlg (k + 1)),
        τ1.toFun ⟨x * e, (T.alg (k + 1)).mul_mem (hsub1 hx) heM₁⟩ =
          ((idx⁻¹ : ℝ) : ℂ) * τ1.toFun ⟨x, hsub1 hx⟩) ∧
      (∀ y ∈ Pprev, e * y = y * e) ∧
      (∀ x ∈ T.subAlg (k + 1), ∃ y ∈ Pprev, e * x * e = y * e) ∧
      (∀ x : (T.alg k).toStarSubalgebra, x.1 ∈ T.subAlg k ↔ (T.stepIso k x).1 ∈ Pprev) := by
  let _ := T.instNormed k; let _ := T.instInner k; let _ := T.instComplete k
  let _ := T.instNormed (k + 1); let _ := T.instInner (k + 1); let _ := T.instComplete (k + 1)
  have hBk := T.step_basic k
  obtain ⟨_, hsub1, heM₁, hesa, heid, hcomm0, hcomp0, _, _, _⟩ :=
    standardBasicConstruction_pimsner_popa hBk
  let e := jonesProjection (T.subAlg k) (T.alg k) (T.subAlg (k + 1)) (T.stepIso k) (T.cyclicVec k)
  obtain ⟨_, _, _, _, hgen, _, ⟨τ₁b, hτ₁b₀, hτ₁be⟩⟩ := hBk
  have hτ1eq : ∀ z, τ1.toFun z = τ₁b.toFun z :=
    fun z => DFunLike.congr_fun (unique_trace_of_isFactor hfac1 τ1 τ₁b) z
  obtain ⟨hPprev, hPset⟩ := starAlgEquiv_map_subVNA hsub0 (T.stepIso k) (restrictTrace hsub1 τ1)
  let Pprev : VonNeumannAlgebra (T.space (k + 1)) := vonNeumannGenerate
    {y | ∃ x : (T.alg k).toStarSubalgebra, x.1 ∈ T.subAlg k ∧ y = (T.stepIso k x).1}
  refine ⟨Pprev, hPprev, hsub1, heM₁, hesa, heid, hgen, fun x hx => ?_,
    fun y hy => by
      have hy' : y ∈ (Pprev : Set _) := hy; rw [hPset] at hy'
      obtain ⟨x, hx, rfl⟩ := hy'; exact hcomm0 x.1 hx,
    fun x hx => by
      obtain ⟨y, hy, hye⟩ := hcomp0 x hx
      exact ⟨(T.stepIso k ⟨y, hsub0 hy⟩).1,
        subset_vonNeumannGenerate _ ⟨⟨y, hsub0 hy⟩, hy, rfl⟩, hye⟩,
    fun x => ⟨fun hx => subset_vonNeumannGenerate _ ⟨x, hx, rfl⟩, fun hx => by
      have hx' : (T.stepIso k x).1 ∈ (Pprev : Set _) := hx; rw [hPset] at hx'
      obtain ⟨u, hu, hux⟩ := hx'
      exact ((T.stepIso k).injective (Subtype.ext hux)) ▸ hu⟩⟩
  let z := (T.stepIso k).symm ⟨x, hx⟩
  have hz : (T.stepIso k z).1 = x := congrArg Subtype.val ((T.stepIso k).apply_symm_apply ⟨x, hx⟩)
  have hze : (T.stepIso k z).1 * e ∈ T.alg (k + 1) := by
    rw [hz]; exact (T.alg (k + 1)).mul_mem (hsub1 hx) heM₁
  have hz1 : (T.stepIso k z).1 ∈ T.alg (k + 1) := by rw [hz]; exact hsub1 hx
  exact (hτ1eq _).trans ((congrArg τ₁b.toFun (Subtype.ext (congrArg (· * e) hz.symm))).trans
    ((hτ₁be z hze).trans (congrArg (((idx⁻¹ : ℝ) : ℂ) * ·)
      ((hτ₁b₀ z hz1).symm.trans ((congrArg τ₁b.toFun (Subtype.ext hz)).trans (hτ1eq _).symm)))))

private theorem starAlgEquiv_apply_eq_one {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {P : VonNeumannAlgebra H} {Q : VonNeumannAlgebra K}
    (Φ : P.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra) (x : P.toStarSubalgebra)
    (hx : x.1 = 1) : (Φ x).1 = 1 :=
  (congrArg (fun z : P.toStarSubalgebra => (Φ z).1) (Subtype.ext hx : x = 1)).trans
    (congrArg (fun w : Q.toStarSubalgebra => w.1) (map_one Φ))

private theorem finDecomp_t_eq_one {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : VonNeumannAlgebra H} (D : FinDecomp A)
    (τ : NormalFaithfulTracialState A) (s : Fin D.z) (hq : D.q s = 1) : D.t τ s = 1 :=
  (congrArg (fun z => (τ.toFun z).re)
    (Subtype.ext hq : (⟨D.q s, D.hqA s⟩ : A.toStarSubalgebra) = 1)).trans
    ((congrArg Complex.re τ.map_one).trans Complex.one_re)

private theorem fin_cast_comp_inj {a b c d : ℕ} (h1 : a = b) (h2 : c = d)
    {f : Fin b → Fin c} (hf : Function.Injective f) :
    Function.Injective (fun s : Fin a => (f (s.cast h1)).cast h2) :=
  fun _ _ h => by
    have h' := hf (Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val h))
    exact Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val h')

private theorem inclMat_cast_step {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : VonNeumannAlgebra H} (hAB : A ≤ B)
    (τA : NormalFaithfulTracialState A) (τB : NormalFaithfulTracialState B)
    (hτ : ∀ x : A.toStarSubalgebra, τA.toFun x = τB.toFun ⟨x.1, hAB x.2⟩)
    (DA : FinDecomp A) (DB : FinDecomp B) {N : ℕ}
    (hbd : ∀ (r : ℕ) (p : Fin r → H →L[ℂ] H),
      (∀ i, p i ∈ B ∧ p i ≠ 0 ∧ IsSelfAdjoint (p i) ∧ p i * p i = p i) →
      (∀ i j, i ≠ j → p i * p j = 0) → r ≤ N)
    {zA zB : ℕ} (hA : DA.z = zA) (hB : DB.z = zB)
    {tA : Fin zA → ℝ} {tB : Fin zB → ℝ} {L : Matrix (Fin zA) (Fin zB) ℕ}
    (htA : ∀ s, DA.t τA (s.cast hA.symm) = tA s)
    (htB : ∀ u, tB u = DB.t τB (u.cast hB.symm))
    (hL : ∀ s u, L s u = inclMat B DA DB (s.cast hA.symm) (u.cast hB.symm)) :
    (∀ s, tA s = ∑ u, (L s u : ℝ) * tB u) ∧ (∀ u, ∃ s, 1 ≤ L s u) := by
  obtain ⟨htr, hcp⟩ := inclMat_trace_and_col_pos hAB τA τB hτ DA DB hbd
  refine ⟨fun s => ((htA s).symm.trans (htr (s.cast hA.symm))).trans
    (Fintype.sum_equiv (finCongr hB) _ _ fun u' => by
      have hv : (finCongr hB u').cast hB.symm = u' := Fin.ext rfl
      exact congrArg₂ (fun (a : ℕ) (b : ℝ) => (a : ℝ) * b)
        ((congrArg (inclMat B DA DB _) hv.symm).trans (hL s (finCongr hB u')).symm)
        ((congrArg (DB.t τB) hv.symm).trans (htB (finCongr hB u')).symm)),
    fun u => by
      obtain ⟨s, hs⟩ := hcp (u.cast hB.symm)
      exact ⟨s.cast hA, le_of_le_of_eq hs
        ((hL (s.cast hA) u).trans (congrArg (fun a => inclMat B DA DB a _) (Fin.ext rfl))).symm⟩⟩

private theorem bratteli_refl_cast {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {B Pprev P₀ P₁ : VonNeumannAlgebra K}
    (hBP : B ≤ Pprev) (hprev : Pprev ≤ P₀) (h₀₁ : P₀ ≤ P₁)
    (τ₁ : NormalFaithfulTracialState P₁) {idx : ℝ} (hidx : 0 < idx)
    (e : K →L[ℂ] K) (heP₁ : e ∈ P₁) (hesa : IsSelfAdjoint e) (heid : e * e = e)
    (hgen : P₁ = vonNeumannGenerate ((P₀ : Set (K →L[ℂ] K)) ∪ {e}))
    (hmarkov : ∀ (x : K →L[ℂ] K) (hx : x ∈ P₀),
      τ₁.toFun ⟨x * e, P₁.mul_mem (h₀₁ hx) heP₁⟩ = ((idx⁻¹ : ℝ) : ℂ) * τ₁.toFun ⟨x, h₀₁ hx⟩)
    (hcomm : ∀ y ∈ Pprev, e * y = y * e)
    (hcompress : ∀ x ∈ P₀, ∃ y ∈ Pprev, e * x * e = y * e)
    (Dm : FinDecomp (vnaInter Pprev B.commutant))
    (D₀ : FinDecomp (vnaInter P₀ B.commutant))
    (D₁ : FinDecomp (vnaInter P₁ B.commutant))
    {zm z0 z1 : ℕ} (hzm : Dm.z = zm) (hz0 : D₀.z = z0) (hz1 : D₁.z = z1)
    {tm : Fin zm → ℝ} {t1 : Fin z1 → ℝ}
    {Lprev : Matrix (Fin zm) (Fin z0) ℕ} {Lnext : Matrix (Fin z0) (Fin z1) ℕ}
    (htm : ∀ s, Dm.t (restrictTrace (fun _ hx => h₀₁ (hprev hx.1)) τ₁) (s.cast hzm.symm) = tm s)
    (ht1 : ∀ w, t1 w = D₁.t (restrictTrace (fun _ hx => hx.1) τ₁) (w.cast hz1.symm))
    (hLp : ∀ s u, inclMat (vnaInter P₀ B.commutant) Dm D₀ (s.cast hzm.symm) (u.cast hz0.symm) =
      Lprev s u)
    (hLn : ∀ u w, Lnext u w =
      inclMat (vnaInter P₁ B.commutant) D₀ D₁ (u.cast hz0.symm) (w.cast hz1.symm)) :
    ∃ ν : Fin zm → Fin z1, Function.Injective ν ∧
      (∀ s, t1 (ν s) = idx⁻¹ * tm s) ∧ (∀ s u, Lnext u (ν s) = Lprev s u) := by
  let τm := restrictTrace (A := vnaInter Pprev B.commutant) (fun _ hx => h₀₁ (hprev hx.1)) τ₁
  let τa := restrictTrace (A := vnaInter P₁ B.commutant) (fun _ hx => hx.1) τ₁
  obtain ⟨ν, hνi, hνt, hνΛ⟩ := bratteli_reflection hBP hprev h₀₁ τ₁ hidx e heP₁ hesa heid hgen
    hmarkov hcomm hcompress Dm D₀ D₁ τm τa (fun _ => rfl) (fun _ => rfl)
  refine ⟨fun s => (ν (s.cast hzm.symm)).cast hz1, fin_cast_comp_inj _ _ hνi, fun s => ?_,
    fun s u => ?_⟩
  · let sm := s.cast hzm.symm
    exact (ht1 _).trans ((congrArg (D₁.t τa) (Fin.ext rfl)).trans
      ((hνt sm).trans (congrArg (idx⁻¹ * ·) (htm s))))
  · let sm := s.cast hzm.symm; let u0 := u.cast hz0.symm
    exact (hLn u _).trans ((congrArg (inclMat (vnaInter P₁ B.commutant) D₀ D₁ u0) (Fin.ext
      rfl)).trans
      ((hνΛ sm u0).trans (hLp s u)))

private theorem mapFinDecomp_two_t {H₀ H₁ H₂ : Type}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {A₀ B₀ : VonNeumannAlgebra H₀} {A₁ S₁ B₁ : VonNeumannAlgebra H₁}
    {A₂ S₂ B₂ : VonNeumannAlgebra H₂}
    (h₀ : A₀ ≤ B₀) (h₁ : A₁ ≤ B₁) (hs₁ : S₁ ≤ B₁) (h₂ : A₂ ≤ B₂) (hs₂ : S₂ ≤ B₂)
    (τ₀ : NormalFaithfulTracialState B₀) (τ₁ : NormalFaithfulTracialState B₁)
    (τ₂ : NormalFaithfulTracialState B₂)
    (Φ₀ : B₀.toStarSubalgebra ≃⋆ₐ[ℂ] S₁.toStarSubalgebra)
    (Φ₁ : B₁.toStarSubalgebra ≃⋆ₐ[ℂ] S₂.toStarSubalgebra)
    (htr₀ : ∀ x : B₀.toStarSubalgebra, τ₀.toFun x = τ₁.toFun ⟨(Φ₀ x).1, hs₁ (Φ₀ x).2⟩)
    {hs₂' : S₂ ≤ B₂}
    (htr₁ : ∀ x : B₁.toStarSubalgebra, τ₁.toFun x = τ₂.toFun ⟨(Φ₁ x).1, hs₂' (Φ₁ x).2⟩)
    (D : FinDecomp A₀) (Ψ₀ : A₀.toStarSubalgebra ≃⋆ₐ[ℂ] A₁.toStarSubalgebra)
    (Ψ₁ : A₁.toStarSubalgebra ≃⋆ₐ[ℂ] A₂.toStarSubalgebra)
    (hΨ₀ : ∀ x : A₀.toStarSubalgebra, (Ψ₀ x).1 = (Φ₀ ⟨x.1, h₀ x.2⟩).1)
    (hΨ₁ : ∀ x : A₁.toStarSubalgebra, (Ψ₁ x).1 = (Φ₁ ⟨x.1, h₁ x.2⟩).1)
    (s : Fin D.z) :
    (mapFinDecomp (mapFinDecomp D Ψ₀) Ψ₁).t (restrictTrace h₂ τ₂) s =
      D.t (restrictTrace h₀ τ₀) s := by
  let x0 : A₀.toStarSubalgebra := ⟨D.q s, D.hqA s⟩
  let b0 : B₀.toStarSubalgebra := ⟨D.q s, h₀ (D.hqA s)⟩
  let b1 : B₁.toStarSubalgebra := ⟨(Φ₀ b0).1, hs₁ (Φ₀ b0).2⟩
  have h1 : (⟨(Ψ₀ x0).1, h₁ (Ψ₀ x0).2⟩ : B₁.toStarSubalgebra) = b1 := Subtype.ext (hΨ₀ x0)
  have h2 : (⟨(Ψ₁ (Ψ₀ x0)).1, h₂ (Ψ₁ (Ψ₀ x0)).2⟩ : B₂.toStarSubalgebra) =
      ⟨(Φ₁ b1).1, hs₂ (Φ₁ b1).2⟩ :=
    Subtype.ext ((hΨ₁ (Ψ₀ x0)).trans (congrArg (fun z => (Φ₁ z).1) h1))
  have h2' : (⟨(Ψ₁ (Ψ₀ x0)).1, h₂ (Ψ₁ (Ψ₀ x0)).2⟩ : B₂.toStarSubalgebra) =
      ⟨(Φ₁ b1).1, hs₂' (Φ₁ b1).2⟩ := Subtype.ext (congrArg Subtype.val h2)
  exact (congrArg (fun z => (τ₂.toFun z).re) h2').trans
    (congrArg Complex.re ((htr₁ b1).symm.trans (htr₀ b0).symm))

private theorem relComm_stepIso {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {B₀ A₀ : VonNeumannAlgebra H} {B₁ S₁ : VonNeumannAlgebra K}
    (hBA₀ : B₀ ≤ A₀) (Φ : A₀.toStarSubalgebra ≃⋆ₐ[ℂ] S₁.toStarSubalgebra)
    (hset : (B₁ : Set (K →L[ℂ] K)) = {(Φ u).1 | (u : A₀.toStarSubalgebra) (_ : u.1 ∈ B₀)}) :
    ∃ Ψ : (vnaInter A₀ B₀.commutant).toStarSubalgebra ≃⋆ₐ[ℂ]
        (vnaInter S₁ B₁.commutant).toStarSubalgebra,
      ∀ x : (vnaInter A₀ B₀.commutant).toStarSubalgebra, (Ψ x).1 = (Φ ⟨x.1, x.2.1⟩).1 := by
  have hiff : ∀ x : A₀.toStarSubalgebra, x.1 ∈ B₀.commutant ↔ (Φ x).1 ∈ B₁.commutant := fun x => by
    rw [VonNeumannAlgebra.mem_commutant_iff, VonNeumannAlgebra.mem_commutant_iff]
    refine ⟨fun hx v hv => ?_, fun hx u hu => ?_⟩
    · have hv' : v ∈ (B₁ : Set (K →L[ℂ] K)) := hv
      rw [hset] at hv'; rcases hv' with ⟨u, hu, rfl⟩
      exact (congrArg Subtype.val (Φ.map_mul' u x).symm).trans
        ((congrArg (fun w => (Φ w).1) (Subtype.ext (hx u.1 hu))).trans
          (congrArg Subtype.val (Φ.map_mul' x u)))
    · have hm := hx (Φ ⟨u, hBA₀ hu⟩).1 (SetLike.mem_coe.mp (hset.symm ▸ ⟨⟨u, hBA₀ hu⟩, hu, rfl⟩))
      exact congrArg Subtype.val (Φ.injective (Subtype.ext
        ((congrArg Subtype.val (Φ.map_mul' ⟨u, hBA₀ hu⟩ x)).trans
          (hm.trans (congrArg Subtype.val (Φ.map_mul' x ⟨u, hBA₀ hu⟩).symm)))))
  exact ⟨restrictStarAlgEquiv (P := A₀) (Q := S₁)
    (P₀ := vnaInter A₀ B₀.commutant) (Q₀ := vnaInter S₁ B₁.commutant)
    (fun _ hx => hx.1) (fun _ hx => hx.1) Φ
    (fun x => ⟨fun hx => ⟨(Φ x).2, (hiff x).mp hx.2⟩, fun hx => ⟨x.2, (hiff x).mpr hx.2⟩⟩),
    fun _ => rfl⟩

private theorem tower_bratteli_refl_zero {H₀ H₁ : Type}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {B₀ S₀ A₀ : VonNeumannAlgebra H₀} {B₁ Pprev S₁ A₁ : VonNeumannAlgebra H₁}
    (hB₀S : B₀ ≤ S₀) (hB₀eq : B₀ = S₀) (hS₀A : S₀ ≤ A₀)
    (hB₁P : B₁ ≤ Pprev) (hPprev : Pprev ≤ S₁) (hS₁A : S₁ ≤ A₁)
    (τ₁ : NormalFaithfulTracialState A₁)
    {idx : ℝ} (hidx : 0 < idx)
    (e : H₁ →L[ℂ] H₁) (heA₁ : e ∈ A₁) (hesa : IsSelfAdjoint e) (heid : e * e = e)
    (hgen : A₁ = vonNeumannGenerate ((S₁ : Set (H₁ →L[ℂ] H₁)) ∪ {e}))
    (hmarkov : ∀ (x : H₁ →L[ℂ] H₁) (hx : x ∈ S₁),
      τ₁.toFun ⟨x * e, A₁.mul_mem (hS₁A hx) heA₁⟩ = ((idx⁻¹ : ℝ) : ℂ) * τ₁.toFun ⟨x, hS₁A hx⟩)
    (hcomm : ∀ y ∈ Pprev, e * y = y * e)
    (hcomp : ∀ x ∈ S₁, ∃ y ∈ Pprev, e * x * e = y * e)
    (Φ₀ : A₀.toStarSubalgebra ≃⋆ₐ[ℂ] S₁.toStarSubalgebra)
    (hPiff : ∀ x : A₀.toStarSubalgebra, x.1 ∈ S₀ ↔ (Φ₀ x).1 ∈ Pprev)
    (D00 : FinDecomp (vnaInter B₀ B₀.commutant))
    (D₀ : FinDecomp (vnaInter A₀ B₀.commutant))
    (D₁ : FinDecomp (vnaInter A₁ B₁.commutant))
    (hD00q : ∀ s, D00.q s = 1)
    (Ψ₀ : (vnaInter A₀ B₀.commutant).toStarSubalgebra ≃⋆ₐ[ℂ]
      (vnaInter S₁ B₁.commutant).toStarSubalgebra)
    (hΨ₀ : ∀ x : (vnaInter A₀ B₀.commutant).toStarSubalgebra, (Ψ₀ x).1 = (Φ₀ ⟨x.1, x.2.1⟩).1)
    {z00 z0 z1 : ℕ} (hz00 : D00.z = z00) (hz0 : D₀.z = z0) (hz1 : D₁.z = z1)
    {t0 : Fin z00 → ℝ} {t2 : Fin z1 → ℝ}
    {L0 : Matrix (Fin z00) (Fin z0) ℕ} {L1 : Matrix (Fin z0) (Fin z1) ℕ}
    (ht0 : ∀ s, t0 s = 1)
    (ht2 : ∀ w, t2 w = D₁.t (restrictTrace (fun _ hx => hx.1) τ₁) (w.cast hz1.symm))
    (hL0 : ∀ s u, L0 s u = inclMat (vnaInter A₀ B₀.commutant)
      D00 D₀ (s.cast hz00.symm) (u.cast hz0.symm))
    (hL1 : ∀ u w, L1 u w = inclMat (vnaInter A₁ B₁.commutant)
      (mapFinDecomp D₀ Ψ₀) D₁ (u.cast hz0.symm) (w.cast hz1.symm)) :
    ∃ ν : Fin z00 → Fin z1, Function.Injective ν ∧
      (∀ s, t2 (ν s) = idx⁻¹ * t0 s) ∧ (∀ s u, L1 u (ν s) = L0 s u) := by
  let Φ00 := restrictStarAlgEquiv
    (P := vnaInter A₀ B₀.commutant) (Q := vnaInter S₁ B₁.commutant)
    (P₀ := vnaInter B₀ B₀.commutant) (Q₀ := vnaInter Pprev B₁.commutant)
    (fun _ hx => ⟨hS₀A (hB₀S hx.1), hx.2⟩) (fun _ hx => ⟨hPprev hx.1, hx.2⟩) Ψ₀
    fun x => ⟨fun hx => ⟨Set.mem_of_eq_of_mem (hΨ₀ x)
        ((hPiff ⟨x.1, x.2.1⟩).mp (hB₀S hx.1)), (Ψ₀ x).2.2⟩,
      fun hx => ⟨(SetLike.ext_iff.mp hB₀eq x.1).mpr ((hPiff ⟨x.1, x.2.1⟩).mpr
        (Set.mem_of_eq_of_mem (hΨ₀ x).symm hx.1)), x.2.2⟩⟩
  exact bratteli_refl_cast (B := B₁) (Pprev := Pprev) (P₀ := S₁) (P₁ := A₁)
    hB₁P hPprev hS₁A τ₁ hidx e heA₁ hesa heid hgen
    hmarkov hcomm hcomp (mapFinDecomp D00 Φ00) (mapFinDecomp D₀ Ψ₀) D₁
    hz00 hz0 hz1 (tm := t0) (t1 := t2) (Lprev := L0) (Lnext := L1)
    (fun s => (finDecomp_t_eq_one (mapFinDecomp D00 Φ00) _ (s.cast hz00.symm)
      ((hΨ₀ ⟨D00.q _, hS₀A (hB₀S (D00.hqA _).1), (D00.hqA _).2⟩).trans
        (starAlgEquiv_apply_eq_one Φ₀ _ (hD00q _)))).trans (ht0 s).symm)
    ht2
    (fun s u => (congrFun (congrFun (inclMat_map
      (A := vnaInter B₀ B₀.commutant) (B := vnaInter A₀ B₀.commutant)
      (A' := vnaInter Pprev B₁.commutant) (B' := vnaInter S₁ B₁.commutant)
      D00 D₀ Φ00 Ψ₀
      (fun _ hx => ⟨hS₀A (hB₀S hx.1), hx.2⟩) (fun _ => rfl)) _) _).trans
      (hL0 s u).symm)
    hL1

private theorem tower_bratteli_refl_succ {H₀ H₁ H₂ : Type}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {B₀ A₀ : VonNeumannAlgebra H₀} {B₁ S₁ A₁ : VonNeumannAlgebra H₁}
    {B₂ Pprev S₂ A₂ : VonNeumannAlgebra H₂}
    (hS₁ : S₁ ≤ A₁) (hB₂P : B₂ ≤ Pprev) (hPprev : Pprev ≤ S₂) (hS₂ : S₂ ≤ A₂)
    (τ₀ : NormalFaithfulTracialState A₀) (τ₁ : NormalFaithfulTracialState A₁)
    (τ₂ : NormalFaithfulTracialState A₂)
    {idx : ℝ} (hidx : 0 < idx)
    (e : H₂ →L[ℂ] H₂) (heA₂ : e ∈ A₂) (hesa : IsSelfAdjoint e) (heid : e * e = e)
    (hgen : A₂ = vonNeumannGenerate ((S₂ : Set (H₂ →L[ℂ] H₂)) ∪ {e}))
    (hmarkov : ∀ (x : H₂ →L[ℂ] H₂) (hx : x ∈ S₂),
      τ₂.toFun ⟨x * e, A₂.mul_mem (hS₂ hx) heA₂⟩ = ((idx⁻¹ : ℝ) : ℂ) * τ₂.toFun ⟨x, hS₂ hx⟩)
    (hcomm : ∀ y ∈ Pprev, e * y = y * e)
    (hcomp : ∀ x ∈ S₂, ∃ y ∈ Pprev, e * x * e = y * e)
    (Φ₀ : A₀.toStarSubalgebra ≃⋆ₐ[ℂ] S₁.toStarSubalgebra)
    (Φ₁ : A₁.toStarSubalgebra ≃⋆ₐ[ℂ] S₂.toStarSubalgebra)
    (hPiff : ∀ x : A₁.toStarSubalgebra, x.1 ∈ S₁ ↔ (Φ₁ x).1 ∈ Pprev)
    (htr₀ : ∀ x : A₀.toStarSubalgebra, τ₀.toFun x = τ₁.toFun ⟨(Φ₀ x).1, hS₁ (Φ₀ x).2⟩)
    {hS₂' : S₂ ≤ A₂}
    (htr₁ : ∀ x : A₁.toStarSubalgebra, τ₁.toFun x = τ₂.toFun ⟨(Φ₁ x).1, hS₂' (Φ₁ x).2⟩)
    (D₀ : FinDecomp (vnaInter A₀ B₀.commutant))
    (D₁ : FinDecomp (vnaInter A₁ B₁.commutant))
    (D₂ : FinDecomp (vnaInter A₂ B₂.commutant))
    (Ψ₀ : (vnaInter A₀ B₀.commutant).toStarSubalgebra ≃⋆ₐ[ℂ]
      (vnaInter S₁ B₁.commutant).toStarSubalgebra)
    (Ψ₁ : (vnaInter A₁ B₁.commutant).toStarSubalgebra ≃⋆ₐ[ℂ]
      (vnaInter S₂ B₂.commutant).toStarSubalgebra)
    (hΨ₀ : ∀ x : (vnaInter A₀ B₀.commutant).toStarSubalgebra, (Ψ₀ x).1 = (Φ₀ ⟨x.1, x.2.1⟩).1)
    (hΨ₁ : ∀ x : (vnaInter A₁ B₁.commutant).toStarSubalgebra, (Ψ₁ x).1 = (Φ₁ ⟨x.1, x.2.1⟩).1)
    {z0 z1 z2 : ℕ} (hz0 : D₀.z = z0) (hz1 : D₁.z = z1) (hz2 : D₂.z = z2)
    {t0 : Fin z0 → ℝ} {t2 : Fin z2 → ℝ}
    {L01 : Matrix (Fin z0) (Fin z1) ℕ} {L12 : Matrix (Fin z1) (Fin z2) ℕ}
    (ht0 : ∀ s, t0 s = D₀.t (restrictTrace (fun _ hx => hx.1) τ₀) (s.cast hz0.symm))
    (ht2 : ∀ w, t2 w = D₂.t (restrictTrace (fun _ hx => hx.1) τ₂) (w.cast hz2.symm))
    (hL01 : ∀ s u, L01 s u = inclMat (vnaInter A₁ B₁.commutant)
      (mapFinDecomp D₀ Ψ₀) D₁ (s.cast hz0.symm) (u.cast hz1.symm))
    (hL12 : ∀ u w, L12 u w = inclMat (vnaInter A₂ B₂.commutant)
      (mapFinDecomp D₁ Ψ₁) D₂ (u.cast hz1.symm) (w.cast hz2.symm)) :
    ∃ ν : Fin z0 → Fin z2, Function.Injective ν ∧
      (∀ s, t2 (ν s) = idx⁻¹ * t0 s) ∧ (∀ s u, L12 u (ν s) = L01 s u) := by
  let Φm := restrictStarAlgEquiv
    (P := vnaInter A₁ B₁.commutant) (Q := vnaInter S₂ B₂.commutant)
    (P₀ := vnaInter S₁ B₁.commutant) (Q₀ := vnaInter Pprev B₂.commutant)
    (fun _ hx => ⟨hS₁ hx.1, hx.2⟩) (fun _ hx => ⟨hPprev hx.1, hx.2⟩) Ψ₁
    fun x => ⟨fun hx => ⟨Set.mem_of_eq_of_mem (hΨ₁ x) ((hPiff ⟨x.1, x.2.1⟩).mp hx.1), (Ψ₁ x).2.2⟩,
      fun hx => ⟨(hPiff ⟨x.1, x.2.1⟩).mpr (Set.mem_of_eq_of_mem (hΨ₁ x).symm hx.1), x.2.2⟩⟩
  have hΦm : ∀ x : (vnaInter S₁ B₁.commutant).toStarSubalgebra,
      (Φm x).1 = (Φ₁ ⟨x.1, hS₁ x.2.1⟩).1 := fun x => hΨ₁ ⟨x.1, hS₁ x.2.1, x.2.2⟩
  have hincm := inclMat_map
    (A := vnaInter S₁ B₁.commutant) (B := vnaInter A₁ B₁.commutant)
    (A' := vnaInter Pprev B₂.commutant) (B' := vnaInter S₂ B₂.commutant)
    (mapFinDecomp D₀ Ψ₀) D₁ Φm Ψ₁ (fun _ hx => ⟨hS₁ hx.1, hx.2⟩) (fun _ => rfl)
  exact bratteli_refl_cast (B := B₂) (Pprev := Pprev) (P₀ := S₂) (P₁ := A₂)
    hB₂P hPprev hS₂ τ₂ hidx e heA₂ hesa heid hgen hmarkov hcomm hcomp
    (mapFinDecomp (mapFinDecomp D₀ Ψ₀) Φm) (mapFinDecomp D₁ Ψ₁) D₂
    hz0 hz1 hz2 (tm := t0) (t1 := t2) (Lprev := L01) (Lnext := L12)
    (fun s => (@mapFinDecomp_two_t H₀ H₁ H₂ _ _ _ _ _ _ _ _ _
      (vnaInter A₀ B₀.commutant) A₀
      (vnaInter S₁ B₁.commutant) S₁ A₁
      (vnaInter Pprev B₂.commutant) S₂ A₂
      (fun _ hx => hx.1) (fun _ hx => hS₁ hx.1) hS₁
      (fun _ hx => hS₂ (hPprev hx.1)) hS₂ τ₀ τ₁ τ₂ Φ₀ Φ₁ htr₀ hS₂' htr₁
      D₀ Ψ₀ Φm hΨ₀ hΦm (s.cast hz0.symm)).trans (ht0 s).symm)
    ht2
    (fun s u => (congrFun (congrFun hincm (s.cast hz0.symm)) (u.cast hz1.symm)).trans
      (hL01 s u).symm)
    hL12

theorem tower_bratteli_package {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} {idx : ℝ}
    (hN : IsFactor N) (hM : IsFactor M) (hNM : N ≤ M) (T : JonesTower N M idx) :
    1 ≤ idx ∧ T.centerDim 0 = 1 ∧
    (∀ k : ℕ, 1 ≤ T.centerDim k ∧ T.centerDim k ≤ Nat.floor (idx ^ k)) ∧
    (∀ k : ℕ,
      letI := T.instNormed k; letI := T.instInner k; letI := T.instComplete k
      FiniteDimensional ℂ (T.higherRelativeCommutant k)) ∧
    ∃ (t : (k : ℕ) → Fin (T.centerDim k) → ℝ)
      (Λ : (k : ℕ) → Matrix (Fin (T.centerDim k)) (Fin (T.centerDim (k + 1))) ℕ),
      (∀ s, t 0 s = 1) ∧
      ((letI := T.instNormed 0; letI := T.instInner 0; letI := T.instComplete 0
        ∀ x ∈ T.higherRelativeCommutant 0, ∃ c : ℂ, x = c • (1 : T.space 0 →L[ℂ] T.space 0)) →
        ∀ s u, Λ 0 s u = 1) ∧
      (∀ k s, 0 < t k s) ∧
      (∀ k s, t k s = ∑ u, (Λ k s u : ℝ) * t (k + 1) u) ∧
      (∀ k u, ∃ s, 1 ≤ Λ k s u) ∧
      (∀ k, ∃ ν : Fin (T.centerDim k) → Fin (T.centerDim (k + 2)),
        Function.Injective ν ∧
        (∀ s, t (k + 2) (ν s) = idx⁻¹ * t k s) ∧
        (∀ s u, Λ (k + 1) u (ν s) = Λ k s u)) := by
  obtain ⟨h1le, hlvl⟩ := tower_level_data hN hM hNM T
  have hidx : 0 < idx := by linarith
  have hz0 : T.centerDim 0 = 1 := tower_centerDim_zero hN T
  have hdec : ∀ k : ℕ,
      letI := T.instNormed k; letI := T.instInner k; letI := T.instComplete k
      let B := Classical.choose (hlvl k).2.2.2
      ∃ D : FinDecomp (vnaInter (T.alg k) B.commutant),
        D.z = T.centerDim (k + 1) ∧ D.z ≤ Nat.floor (idx ^ (k + 1)) := by
    intro k; let _ := T.instNormed k; let _ := T.instInner k; let _ := T.instComplete k
    have hsp := Classical.choose_spec (hlvl k).2.2.2
    let B := Classical.choose (hlvl k).2.2.2
    obtain ⟨_, hBA, τk, _, _, hrel, _, hbd⟩ := hsp
    have : Nontrivial (T.space k) := (hlvl k).1.1
    obtain ⟨D, hDle⟩ := exists_finDecomp (vnaInter (T.alg k) B.commutant)
      (restrictTrace (fun _ hx => hx.1) τk) hbd
    have hDz : D.z = T.centerDim (k + 1) := by
      rw [← D.finrank_center]
      change Module.finrank ℂ (Subalgebra.center ℂ (vnaInter (T.alg k)
        B.commutant).toStarSubalgebra.toSubalgebra) =
        Module.finrank ℂ (Subalgebra.center ℂ (T.higherRelativeCommutant k).toSubalgebra)
      rw [hrel]
    exact ⟨D, hDz, hDle⟩
  choose Dk hDkz hDkle using hdec
  have hzbd : ∀ k, 1 ≤ T.centerDim k ∧ T.centerDim k ≤ Nat.floor (idx ^ k) := fun k => by
    cases k with
    | zero => simp [hz0]
    | succ k =>
      let _ := T.instNormed k; let _ := T.instInner k; let _ := T.instComplete k
      rw [← hDkz k]; exact ⟨(Dk k).hz, hDkle k⟩
  have hfd : ∀ k,
      letI := T.instNormed k; letI := T.instInner k; letI := T.instComplete k
      FiniteDimensional ℂ (T.higherRelativeCommutant k) := by
    intro k; let _ := T.instNormed k; let _ := T.instInner k; let _ := T.instComplete k
    have hrel := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hlvl k).2.2.2)))).2.2.1
    rw [← hrel]; exact (Dk k).finiteDimensional
  obtain ⟨τAk, _⟩ : ∃ τAk : (k : ℕ) →
      (letI := T.instNormed k; letI := T.instInner k; letI := T.instComplete k
       NormalFaithfulTracialState (T.alg k)), True :=
    ⟨fun k => by
      let _ := T.instNormed k; let _ := T.instInner k; let _ := T.instComplete k
      exact Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hlvl k).2.2.2))), trivial⟩
  have ht_ex : ∃ t : (k : ℕ) → Fin (T.centerDim k) → ℝ,
      (∀ s, t 0 s = 1) ∧ ∀ k s, t (k + 1) s = (by
        let _ := T.instNormed k; let _ := T.instInner k; let _ := T.instComplete k
        exact (Dk k).t (restrictTrace (fun _ hx => hx.1) (τAk k)) (s.cast (hDkz k).symm)) :=
    ⟨fun k => match k with
      | 0 => fun _ => 1
      | k + 1 => fun s => by
          let _ := T.instNormed k; let _ := T.instInner k; let _ := T.instComplete k
          exact (Dk k).t (restrictTrace (fun _ hx => hx.1) (τAk k)) (s.cast (hDkz k).symm),
     fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨t, ht0_def, hts_def⟩ := ht_ex
  have htpos : ∀ k s, 0 < t k s := fun k s => by
    cases k with
    | zero => rw [ht0_def]; exact zero_lt_one
    | succ k =>
      let _ := T.instNormed k; let _ := T.instInner k; let _ := T.instComplete k
      rw [hts_def]; exact (Dk k).t_pos _ _
  have hstep_iso : ∀ k : ℕ,
      letI := T.instNormed k; letI := T.instInner k; letI := T.instComplete k
      letI := T.instNormed (k + 1); letI := T.instInner (k + 1); letI := T.instComplete (k + 1)
      let Bk := Classical.choose (hlvl k).2.2.2
      let B1 := Classical.choose (hlvl (k + 1)).2.2.2
      ∃ Ψ : (vnaInter (T.alg k) Bk.commutant).toStarSubalgebra ≃⋆ₐ[ℂ]
          (vnaInter (T.subAlg (k + 1)) B1.commutant).toStarSubalgebra,
        ∀ x : (vnaInter (T.alg k) Bk.commutant).toStarSubalgebra,
          (Ψ x).1 = (T.stepIso k ⟨x.1, x.2.1⟩).1 := by
    intro k
    let _ := T.instNormed k; let _ := T.instInner k; let _ := T.instComplete k
    let _ := T.instNormed (k + 1); let _ := T.instInner (k + 1); let _ := T.instComplete (k + 1)
    let Bk := Classical.choose (hlvl k).2.2.2
    let B1 := Classical.choose (hlvl (k + 1)).2.2.2
    have hBkSet : (Bk : Set _) = T.baseImage k := (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hlvl k).2.2.2)))).1
    have hB1Set : (B1 : Set _) = T.baseImage (k + 1) := (Classical.choose_spec
      (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hlvl (k + 1)).2.2.2)))).1
    have hBAk : Bk ≤ T.alg k := Classical.choose
      (Classical.choose_spec (Classical.choose_spec (hlvl k).2.2.2))
    exact relComm_stepIso hBAk (T.stepIso k) (Set.ext fun y =>
      ⟨fun hy => by
        obtain ⟨x, hx, rfl⟩ : y ∈ T.baseImage (k + 1) := hB1Set ▸ (hy : y ∈ (B1 : Set _))
        exact ⟨x, SetLike.mem_coe.mp (hBkSet.symm ▸ hx), rfl⟩,
       fun ⟨x, hx, hy⟩ => SetLike.mem_coe.mp (hB1Set.symm ▸ ⟨x, hBkSet ▸ (hx : x.1 ∈ (Bk : Set _)),
         hy.symm⟩)⟩)
  choose Ψk hΨk using hstep_iso
  have hD00 :
      letI := T.instNormed 0; letI := T.instInner 0; letI := T.instComplete 0
      let B0 := Classical.choose (hlvl 0).2.2.2
      ∃ D : FinDecomp (vnaInter B0 B0.commutant),
        D.z = T.centerDim 0 ∧ ∀ s, D.q s = 1 := by
    let _ := T.instNormed 0; let _ := T.instInner 0; let _ := T.instComplete 0
    have hfacB0 := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hlvl 0).2.2.2)))).2.1
    exact ⟨finDecompOfFactor ⟨hfacB0.1, fun z hz _ => hfacB0.2 z hz.1 hz.2⟩
      fun z hz => hfacB0.2 z hz.1 hz.2, hz0.symm, fun _ => rfl⟩
  obtain ⟨D00, hD00z, hD00q⟩ := hD00
  have hΛ_ex : ∃ Λ : (k : ℕ) → Matrix (Fin (T.centerDim k)) (Fin (T.centerDim (k + 1))) ℕ,
      (∀ s u, Λ 0 s u = (by
        let _ := T.instNormed 0; let _ := T.instInner 0; let _ := T.instComplete 0
        exact inclMat (vnaInter (T.alg 0) (Classical.choose (hlvl 0).2.2.2).commutant) D00 (Dk 0)
          (s.cast hD00z.symm) (u.cast (hDkz 0).symm))) ∧
      (∀ k s u, Λ (k + 1) s u = (by
        let _ := T.instNormed k; let _ := T.instInner k; let _ := T.instComplete k
        let _ := T.instNormed (k + 1); let _ := T.instInner (k + 1); let _ := T.instComplete (k + 1)
        exact inclMat (vnaInter (T.alg (k + 1)) (Classical.choose (hlvl (k + 1)).2.2.2).commutant)
          (mapFinDecomp (Dk k) (Ψk k)) (Dk (k + 1))
          (s.cast (hDkz k).symm) (u.cast (hDkz (k + 1)).symm))) :=
    ⟨fun k => match k with
      | 0 => fun s u => by
          let _ := T.instNormed 0; let _ := T.instInner 0; let _ := T.instComplete 0
          exact inclMat (vnaInter (T.alg 0) (Classical.choose (hlvl 0).2.2.2).commutant) D00 (Dk 0)
            (s.cast hD00z.symm) (u.cast (hDkz 0).symm)
      | k + 1 => fun s u => by
          let _ := T.instNormed k; let _ := T.instInner k; let _ := T.instComplete k
          let _ := T.instNormed (k + 1); let _ := T.instInner (k + 1)
          let _ := T.instComplete (k + 1)
          exact inclMat (vnaInter (T.alg (k + 1)) (Classical.choose (hlvl (k + 1)).2.2.2).commutant)
            (mapFinDecomp (Dk k) (Ψk k)) (Dk (k + 1))
            (s.cast (hDkz k).symm) (u.cast (hDkz (k + 1)).symm),
     fun _ _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨Λ, hΛ0_def, hΛs_def⟩ := hΛ_ex
  have hstep_tr : ∀ (k : ℕ),
      letI := T.instNormed k; letI := T.instInner k; letI := T.instComplete k
      letI := T.instNormed (k + 1); letI := T.instInner (k + 1); letI := T.instComplete (k + 1)
      ∀ x : (T.alg k).toStarSubalgebra,
        (τAk k).toFun x = (τAk (k + 1)).toFun ⟨(T.stepIso k x).1, (hlvl (k +
          1)).2.2.1 (T.stepIso k x).2⟩ := by
    intro k
    let _ := T.instNormed k; let _ := T.instInner k; let _ := T.instComplete k
    let _ := T.instNormed (k + 1); let _ := T.instInner (k + 1); let _ := T.instComplete (k + 1)
    exact fun x => DFunLike.congr_fun (unique_trace_of_isFactor (hlvl k).1 (τAk k)
      (starAlgEquivPullbackTrace (T.stepIso k) (restrictTrace (hlvl (k + 1)).2.2.1 (τAk (k +
        1))))) x
  have hΛ_tr_pos : (∀ k s, t k s = ∑ u, (Λ k s u : ℝ) * t (k + 1) u) ∧
      (∀ k u, ∃ s, 1 ≤ Λ k s u) := by
    have hboth : ∀ k, (∀ s, t k s = ∑ u, (Λ k s u : ℝ) * t (k + 1) u) ∧
        (∀ u, ∃ s, 1 ≤ Λ k s u) := fun k => by
      cases k with
      | zero =>
        let _ := T.instNormed 0; let _ := T.instInner 0; let _ := T.instComplete 0
        have hBA0 : Classical.choose (hlvl 0).2.2.2 ≤ T.alg 0 :=
          Classical.choose (Classical.choose_spec (Classical.choose_spec (hlvl 0).2.2.2))
        have hbd0 := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (hlvl 0).2.2.2)))).2.2.2.2
        exact inclMat_cast_step
          (A := vnaInter (Classical.choose (hlvl 0).2.2.2) (Classical.choose (hlvl
            0).2.2.2).commutant)
          (B := vnaInter (T.alg 0) (Classical.choose (hlvl 0).2.2.2).commutant)
          (fun _ hx => ⟨hBA0 hx.1, hx.2⟩)
          (restrictTrace (fun _ hx => hBA0 hx.1) (τAk 0))
          (restrictTrace (fun _ hx => hx.1) (τAk 0)) (fun _ => rfl) D00 (Dk 0) hbd0
          hD00z (hDkz 0) (fun s => (finDecomp_t_eq_one D00 _ _ (hD00q _)).trans (ht0_def s).symm)
          (hts_def 0) hΛ0_def
      | succ k =>
        let _ := T.instNormed k; let _ := T.instInner k; let _ := T.instComplete k
        let _ := T.instNormed (k + 1); let _ := T.instInner (k + 1); let _ := T.instComplete (k + 1)
        let B1 := Classical.choose (hlvl (k + 1)).2.2.2
        have hsub1 : T.subAlg (k + 1) ≤ T.alg (k + 1) := (hlvl (k + 1)).2.2.1
        have hbd1 := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (hlvl (k + 1)).2.2.2)))).2.2.2.2
        refine inclMat_cast_step
          (A := vnaInter (T.subAlg (k + 1)) B1.commutant)
          (B := vnaInter (T.alg (k + 1)) B1.commutant)
          (fun _ hx => ⟨hsub1 hx.1, hx.2⟩)
          (restrictTrace (fun _ hx => hsub1 hx.1) (τAk (k + 1)))
          (restrictTrace (fun _ hx => hx.1) (τAk (k + 1))) (fun _ => rfl)
          (mapFinDecomp (Dk k) (Ψk k)) (Dk (k + 1)) hbd1 (hDkz k) (hDkz (k + 1))
          (fun s => ?_) (hts_def (k + 1)) (hΛs_def k)
        let sk := s.cast (hDkz k).symm
        let qk : (T.alg k).toStarSubalgebra := ⟨(Dk k).q sk, ((Dk k).hqA sk).1⟩
        have hq := hΨk k ⟨(Dk k).q sk, (Dk k).hqA sk⟩
        exact ((congrArg (fun z => ((τAk (k + 1)).toFun z).re) (Subtype.ext hq :
          (⟨(mapFinDecomp (Dk k) (Ψk k)).q sk, hsub1 ((mapFinDecomp (Dk k) (Ψk k)).hqA sk).1⟩ :
            (T.alg (k + 1)).toStarSubalgebra) =
          ⟨(T.stepIso k qk).1, hsub1 (T.stepIso k qk).2⟩)).trans
          (congrArg Complex.re (hstep_tr k qk).symm)).trans (hts_def k s).symm
    exact ⟨fun k => (hboth k).1, fun k => (hboth k).2⟩
  refine ⟨h1le, hz0, hzbd, hfd, t, Λ, ht0_def, fun hirr0 s u => by
    let _ := T.instNormed 0; let _ := T.instInner 0; let _ := T.instComplete 0
    obtain ⟨s', hs'⟩ := hΛ_tr_pos.2 0 u
    have hss : s' = s := Fin.ext (by have := s'.2; have := s.2; omega)
    have hge : 1 ≤ Λ 0 s u := by rwa [← hss]
    have hle : Λ 0 s u ≤ 1 := by
      have : Nontrivial (T.space 0) := (hlvl 0).1.1
      have hrel := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hlvl 0).2.2.2)))).2.2.1
      exact le_of_eq_of_le (hΛ0_def s u) (inclMat_le_one_of_scalar D00 (Dk 0)
        (fun y hy => hirr0 y ((SetLike.ext_iff.mp hrel y).mp hy)) _ _)
    omega, htpos, hΛ_tr_pos.1, hΛ_tr_pos.2, fun k => ?_⟩
  let _ := T.instNormed k; let _ := T.instInner k; let _ := T.instComplete k
  let _ := T.instNormed (k + 1); let _ := T.instInner (k + 1); let _ := T.instComplete (k + 1)
  let e := jonesProjection (T.subAlg k) (T.alg k) (T.subAlg (k + 1)) (T.stepIso k) (T.cyclicVec k)
  obtain ⟨Pprev, hPprev, hsub1, heM₁, hesa, heid, hgen, hmarkov, hcomm, hcomp, hPiff⟩ :=
    tower_step_markov_data T k (hlvl (k + 1)).1 (hlvl k).2.2.1 (τAk (k + 1))
  let B1 := Classical.choose (hlvl (k + 1)).2.2.2
  have hB1Set : (B1 : Set _) = T.baseImage (k + 1) := (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hlvl (k + 1)).2.2.2)))).1
  have hB1P : B1 ≤ Pprev := fun y hy => by
    obtain ⟨x, hx, rfl⟩ : y ∈ T.baseImage (k + 1) := hB1Set ▸ (hy : y ∈ (B1 : Set _))
    have hBkSub : Classical.choose (hlvl k).2.2.2 ≤ T.subAlg k :=
      Classical.choose (Classical.choose_spec (hlvl k).2.2.2)
    let Bk0 : VonNeumannAlgebra (T.space k) := Classical.choose (hlvl k).2.2.2
    have hBkSet : (Bk0 : Set (T.space k →L[ℂ] T.space k)) = T.baseImage k :=
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hlvl k).2.2.2)))).1
    have hxB : x.1 ∈ Bk0 := SetLike.mem_coe.mp (by rw [hBkSet]; exact hx)
    exact (hPiff x).mp (hBkSub hxB)
  cases k with
  | zero =>
    let B0 := Classical.choose (hlvl 0).2.2.2
    have hB0sub : B0 ≤ T.subAlg 0 := Classical.choose (Classical.choose_spec (hlvl 0).2.2.2)
    have hB0eq : B0 = T.subAlg 0 := SetLike.coe_injective
      ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hlvl 0).2.2.2)))).1)
    exact @tower_bratteli_refl_zero
      (T.space 0) (T.space 1)
      (T.instNormed 0) (T.instInner 0) (T.instComplete 0)
      (T.instNormed 1) (T.instInner 1) (T.instComplete 1)
      B0 (T.subAlg 0) (T.alg 0)
      B1 Pprev (T.subAlg 1) (T.alg 1)
      hB0sub hB0eq (hlvl 0).2.2.1 hB1P hPprev hsub1
      (τAk 1) idx hidx e heM₁ hesa heid hgen hmarkov hcomm hcomp
      (T.stepIso 0) hPiff D00 (Dk 0) (Dk 1) hD00q
      (Ψk 0) (hΨk 0) (T.centerDim 0) (T.centerDim 1) (T.centerDim 2)
      hD00z (hDkz 0) (hDkz 1) (t 0) (t 2) (Λ 0) (Λ 1)
      ht0_def (hts_def 1) hΛ0_def (hΛs_def 0)
  | succ m =>
    let _ := T.instNormed m; let _ := T.instInner m; let _ := T.instComplete m
    let Bm1 := Classical.choose (hlvl (m + 1)).2.2.2
    exact @tower_bratteli_refl_succ
      (T.space m) (T.space (m + 1)) (T.space (m + 2))
      (T.instNormed m) (T.instInner m) (T.instComplete m)
      (T.instNormed (m + 1)) (T.instInner (m + 1)) (T.instComplete (m + 1))
      (T.instNormed (m + 2)) (T.instInner (m + 2)) (T.instComplete (m + 2))
      (Classical.choose (hlvl m).2.2.2) (T.alg m)
      Bm1 (T.subAlg (m + 1)) (T.alg (m + 1))
      B1 Pprev (T.subAlg (m + 2)) (T.alg (m + 2))
      (hlvl (m + 1)).2.2.1 hB1P hPprev hsub1
      (τAk m) (τAk (m + 1)) (τAk (m + 2))
      idx hidx e heM₁ hesa heid hgen hmarkov hcomm hcomp
      (T.stepIso m) (T.stepIso (m + 1)) hPiff (hstep_tr m) (hlvl (m + 2)).2.2.1 (hstep_tr (m + 1))
      (Dk m) (Dk (m + 1)) (Dk (m + 2))
      (Ψk m) (Ψk (m + 1)) (hΨk m) (hΨk (m + 1))
      (T.centerDim (m + 1)) (T.centerDim (m + 2)) (T.centerDim (m + 3))
      (hDkz m) (hDkz (m + 1)) (hDkz (m + 2))
      (t (m + 1)) (t (m + 3)) (Λ (m + 1)) (Λ (m + 2))
      (hts_def m) (hts_def (m + 2)) (hΛs_def m) (hΛs_def (m + 1))

private theorem depth_perron_frobenius {n : ℕ} (hn : 1 ≤ n) {idx : ℝ}
    (hidx : idx ∈ IrreducibleDepthIndexSet n) :
    1 ≤ idx ∧
    ∃ (z₁ z₂ : ℕ) (Λ : Matrix (Fin z₁) (Fin z₂) ℕ) (t : Fin z₁ → ℝ),
      1 ≤ z₁ ∧ z₁ ≤ Nat.floor (idx ^ (n - 1)) ∧
      1 ≤ z₂ ∧ z₂ ≤ Nat.floor (idx ^ n) ∧
      (∀ s, 0 < t s) ∧
      (∀ s, idx * t s = ∑ s', (∑ u, (Λ s u : ℝ) * (Λ s' u : ℝ)) * t s') ∧
      (∀ u, ∃ s, 1 ≤ Λ s u) ∧
      (n = 1 → z₁ = 1 ∧ z₂ = 1 ∧ ∀ s u, Λ s u = 1) ∧
      (n = 2 → z₁ = 1 ∧ 2 ≤ z₂) ∧
      (n = 3 → 2 ≤ z₁ ∧ 2 ≤ z₂ ∧ ∃ u₀ : Fin z₂, ∀ s : Fin z₁, 1 ≤ Λ s u₀) := by
  obtain ⟨H, iN, iI, iC, N, M, ⟨hN, hM, hNM, hirr⟩, hJI, _, _, _, _, idx', T, hzeq, hzne⟩ := hidx
  let _ := iN; let _ := iI; let _ := iC
  have hidxeq : idx = idx' :=
    (hasJonesIndex_unique (hasJonesIndex_of_jonesTower hN hM hNM T) hJI).symm
  subst hidxeq
  obtain ⟨h1le, hz0, hzbd, _, t, Λ, ht0, hΛ0irr, htpos, htΛ, hcol, hrefl⟩ :=
    tower_bratteli_package hN.1 hM.1 hNM T
  have hidx_pos : 0 < idx := by linarith
  obtain ⟨ν, hνinj, hνt, hνΛ⟩ := hrefl (n - 1)
  have hn1 : n - 1 + 2 = n + 1 := by omega
  have hn0 : n - 1 + 1 = n := by omega
  let eν : Fin (T.centerDim (n - 1)) ≃ Fin (T.centerDim (n - 1 + 2)) :=
    Equiv.ofBijective ν ((Fintype.bijective_iff_injective_and_card ν).mpr
      ⟨hνinj, by simp [hn1, hzeq]⟩)
  have hpf : ∀ s : Fin (T.centerDim (n - 1)), idx * t (n - 1) s =
      ∑ s', (∑ u, (Λ (n - 1) s u : ℝ) * (Λ (n - 1) s' u : ℝ)) * t (n - 1) s' := fun s => by
    have h1 : t (n - 1) s = idx⁻¹ * ∑ s', (∑ u, (Λ (n - 1) s u : ℝ) * (Λ (n - 1) s' u : ℝ)) *
        t (n - 1) s' := by
      rw [htΛ (n - 1) s]
      have h2 : ∀ u, t (n - 1 + 1) u = idx⁻¹ * ∑ s', (Λ (n - 1) s' u : ℝ) * t (n - 1) s' :=
        fun u => by
          rw [htΛ (n - 1 + 1) u, ← eν.sum_comp, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s' _ => ?_
          change (Λ (n - 1 + 1) u (ν s') : ℝ) * t (n - 1 + 2) (ν s') = _
          rw [hνΛ s' u, hνt s']; ring
      simp_rw [h2, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s' _ => ?_
      calc ∑ u, (Λ (n - 1) s u : ℝ) * (idx⁻¹ * ((Λ (n - 1) s' u : ℝ) * t (n - 1) s'))
          = ∑ u, (idx⁻¹ * ((Λ (n - 1) s u : ℝ) * (Λ (n - 1) s' u : ℝ))) * t (n - 1) s' :=
            Finset.sum_congr rfl fun u _ => by ring
        _ = (∑ u, idx⁻¹ * ((Λ (n - 1) s u : ℝ) * (Λ (n - 1) s' u : ℝ))) * t (n - 1) s' :=
            (Finset.sum_mul _ _ _).symm
        _ = idx⁻¹ * ((∑ u, (Λ (n - 1) s u : ℝ) * (Λ (n - 1) s' u : ℝ)) * t (n - 1) s') := by
            rw [← Finset.mul_sum, mul_assoc]
    rw [h1, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hidx_pos), one_mul]
  have hirr0 :
      letI := T.instNormed 0; letI := T.instInner 0; letI := T.instComplete 0
      ∀ y ∈ T.higherRelativeCommutant 0, ∃ c : ℂ, y = c • (1 : T.space 0 →L[ℂ] T.space 0) := by
    let _ := T.instNormed 0; let _ := T.instInner 0; let _ := T.instComplete 0
    intro y hy
    let x := T.baseIso.symm ⟨y, hy.1⟩
    have hx : (T.baseIso x).1 = y := congrArg Subtype.val (T.baseIso.apply_symm_apply ⟨y, hy.1⟩)
    have hxNc : x.1 ∈ N.commutant := VonNeumannAlgebra.mem_commutant_iff.mpr fun u hu => by
      have hu0 : (T.baseIso ⟨u, hNM hu⟩).1 ∈ T.baseImage 0 := (T.baseIso_mem_iff ⟨u, hNM hu⟩).mp hu
      have hcent : y ∈ StarSubalgebra.centralizer ℂ (T.baseImage 0) := hy.2
      rw [StarSubalgebra.mem_centralizer_iff] at hcent
      have hc := (hcent _ hu0).1
      have h1 : T.baseIso (⟨u, hNM hu⟩ * x) = T.baseIso (x * ⟨u, hNM hu⟩) := Subtype.ext (by
        rw [map_mul, map_mul]
        change (T.baseIso ⟨u, hNM hu⟩).1 * (T.baseIso x).1 =
          (T.baseIso x).1 * (T.baseIso ⟨u, hNM hu⟩).1
        rwa [hx])
      exact congrArg (fun t : M.toStarSubalgebra => t.1) (T.baseIso.injective h1)
    obtain ⟨c, hc⟩ := hirr x.1 x.2 hxNc
    exact ⟨c, by rw [← hx, show x = c • 1 from Subtype.ext hc, map_smul, map_one]; rfl⟩
  have hz1 : T.centerDim 1 = 1 := by
    let _ := T.instNormed 0; let _ := T.instInner 0; let _ := T.instComplete 0
    let C := Subalgebra.center ℂ (T.higherRelativeCommutant 0).toSubalgebra
    have h1ne : (1 : C) ≠ 0 := by
      have : Nontrivial (T.space 0) := ((tower_level_data hN.1 hM.1 hNM T).2 0).1.1
      obtain ⟨ξ, hξ⟩ := exists_ne (0 : T.space 0)
      exact fun h0 => hξ (by simpa using congrArg (fun w : C => w.1.1 ξ) h0)
    let _ : AddCommGroup C := C.toSubmodule.addCommGroup
    let _ : Module ℂ C := C.toSubmodule.module
    let b : Fin 1 → C := fun _ => 1
    have hli : LinearIndependent ℂ b := Fintype.linearIndependent_iff.mpr fun c hc i => by
      rw [Fin.sum_univ_one] at hc; rw [Subsingleton.elim i ⟨0, Nat.one_pos⟩]
      exact (smul_eq_zero.mp hc).resolve_right h1ne
    have hsp : ⊤ ≤ Submodule.span ℂ (Set.range b) := fun w _ => by
      obtain ⟨c, hc⟩ := hirr0 w.1.1 w.1.2
      rw [show w = c • b ⟨0, Nat.one_pos⟩ from Subtype.ext (Subtype.ext hc)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, Nat.one_pos⟩, rfl⟩)
    change Module.finrank ℂ C = 1
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]
  have ht1 : ∀ u : Fin (T.centerDim 1), t 1 u = 1 := fun u => by
    let _ := T.instNormed 0; let _ := T.instInner 0; let _ := T.instComplete 0
    have h0 := htΛ 0 ⟨0, by omega⟩
    have hsub : Subsingleton (Fin (T.centerDim 1)) :=
      Fin.subsingleton_iff_le_one.mpr (by omega)
    rw [Fintype.sum_subsingleton _ u] at h0
    rw [ht0 ⟨0, by omega⟩, hΛ0irr hirr0 ⟨0, by omega⟩ u, Nat.cast_one, one_mul] at h0
    exact h0.symm
  have hΛ0_eq1 : ∀ s u, Λ 0 s u = 1 := hΛ0irr hirr0
  have hcd0 : T.centerDim n = T.centerDim (n - 1 + 1) := congrArg T.centerDim hn0.symm
  let Λn : Matrix (Fin (T.centerDim (n - 1))) (Fin (T.centerDim n)) ℕ :=
    fun s u => Λ (n - 1) s (u.cast hcd0)
  have hpf' : ∀ s, idx * t (n - 1) s =
      ∑ s', (∑ u, (Λn s u : ℝ) * (Λn s' u : ℝ)) * t (n - 1) s' := fun s => by
    rw [hpf s]; refine Finset.sum_congr rfl fun s' _ => congrArg (· * t (n - 1) s') ?_
    exact (Fintype.sum_equiv (Fin.castOrderIso hcd0).toEquiv _ _ fun _ => rfl).symm
  refine ⟨h1le, T.centerDim (n - 1), T.centerDim n, Λn, t (n - 1),
    (hzbd (n - 1)).1, (hzbd (n - 1)).2, (hzbd n).1, (hzbd n).2, htpos (n - 1), hpf',
    fun u => hcol (n - 1) (u.cast hcd0.symm.symm), ?_, ?_, ?_⟩
  · rintro rfl; exact ⟨hz0, hz1, fun s u => hΛ0_eq1 s (u.cast rfl)⟩
  · rintro rfl
    have hne : T.centerDim 0 ≠ T.centerDim 2 := hzne 1 le_rfl (by omega)
    have h1 := (hzbd 2).1; exact ⟨hz1, by omega⟩
  · rintro rfl
    have hne1 : T.centerDim 0 ≠ T.centerDim 2 := hzne 1 le_rfl (by omega)
    have hne2 : T.centerDim 1 ≠ T.centerDim 3 := hzne 2 (by omega) (by omega)
    have hb2 := (hzbd 2).1; have hb3 := (hzbd 3).1
    obtain ⟨ν1, _, _, hν1Λ⟩ := hrefl 1
    refine ⟨by change 2 ≤ T.centerDim 2; omega, by omega,
      (ν1 ⟨0, by omega⟩).cast rfl, fun s => ?_⟩
    change 1 ≤ Λ 2 s (ν1 ⟨0, by omega⟩)
    rw [hν1Λ ⟨0, by omega⟩ s]
    obtain ⟨s0, hs0⟩ := hcol 1 s
    have : s0 = ⟨0, by omega⟩ := Fin.ext (by omega)
    rwa [← this]

private theorem symm_pos_eigval_unique {z : ℕ} (hz : 1 ≤ z) (S : Matrix (Fin z) (Fin z) ℝ)
    (hS : ∀ i j, S i j = S j i) {lam₁ lam₂ : ℝ} {t₁ t₂ : Fin z → ℝ}
    (ht₁ : ∀ i, 0 < t₁ i) (ht₂ : ∀ i, 0 < t₂ i)
    (he₁ : ∀ i, lam₁ * t₁ i = ∑ j, S i j * t₁ j)
    (he₂ : ∀ i, lam₂ * t₂ i = ∑ j, S i j * t₂ j) : lam₁ = lam₂ := by
  have hdp : 0 < ∑ i, t₁ i * t₂ i := Finset.sum_pos (fun i _ => mul_pos (ht₁ i) (ht₂ i))
    ⟨⟨0, hz⟩, Finset.mem_univ _⟩
  have h1 : lam₁ * ∑ i, t₁ i * t₂ i = ∑ i, ∑ j, S i j * t₁ j * t₂ i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, he₁ i, Finset.sum_mul]
  have h2 : lam₂ * ∑ i, t₁ i * t₂ i = ∑ i, ∑ j, S i j * t₁ j * t₂ i := by
    rw [Finset.mul_sum, show (∑ i, lam₂ * (t₁ i * t₂ i)) = ∑ j, t₁ j * (lam₂ * t₂ j) from
      Finset.sum_congr rfl fun j _ => by ring]
    simp_rw [he₂, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hS j i]; ring
  exact mul_right_cancel₀ (ne_of_gt hdp) (h1.trans h2.symm)

/-- For every depth `n >= 1` and every `R : R`, `I_n cap (-infty, R]` is finite. -/
theorem irreducibleDepthIndexSet_finite_Iic {n : ℕ} (hn : 1 ≤ n) (R : ℝ) :
    (IrreducibleDepthIndexSet n ∩ Set.Iic R).Finite := by
  by_cases hR : R < 1
  · refine Set.Finite.subset Set.finite_empty fun idx ⟨hI, hle⟩ => ?_
    have h1 := (depth_perron_frobenius hn hI).1
    have h2 : idx ≤ R := hle
    linarith
  · push Not at hR
    let B : ℕ := Nat.floor (R ^ n)
    let E : ℕ := Nat.floor (Real.sqrt R)
    let Code := Σ z₁ : Fin (B + 1), Σ z₂ : Fin (B + 1), Matrix (Fin z₁.1) (Fin z₂.1) (Fin (E + 1))
    have hcode : ∀ x : ↥(IrreducibleDepthIndexSet n ∩ Set.Iic R),
        ∃ c : Code, 1 ≤ c.1.1 ∧ ∃ t : Fin c.1.1 → ℝ, (∀ s, 0 < t s) ∧
          ∀ s, x.1 * t s = ∑ s', (∑ u, ((c.2.1 |> fun _ => (c.2.2 s u).1 : ℕ) : ℝ) *
            ((c.2.2 s' u).1 : ℝ)) * t s' := fun ⟨idx, hI, hle⟩ => by
      obtain ⟨h1, z₁, z₂, Λ, t, hz₁, hz₁b, _, hz₂b, htp, hpf, _, _, _, _⟩ :=
        depth_perron_frobenius hn hI
      have hB1 : z₁ ≤ B := hz₁b.trans (Nat.floor_mono
        (le_trans (pow_le_pow_right₀ h1 (Nat.sub_le n 1)) (pow_le_pow_left₀ (by linarith) hle n)))
      have hB2 : z₂ ≤ B := hz₂b.trans (Nat.floor_mono (pow_le_pow_left₀ (by linarith) hle n))
      have hE : ∀ s u, Λ s u ≤ E := fun s u => Nat.le_floor (by
        have hdiag : (∑ u', (Λ s u' : ℝ) * (Λ s u' : ℝ)) * t s ≤ idx * t s := by
          rw [hpf s]
          exact Finset.single_le_sum (f := fun s' => (∑ u', (Λ s u' : ℝ) * (Λ s' u' : ℝ)) * t s')
            (fun s' _ => mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
              (le_of_lt (htp s'))) (Finset.mem_univ s)
        have hsu : (Λ s u : ℝ) * (Λ s u : ℝ) ≤ ∑ u', (Λ s u' : ℝ) * (Λ s u' : ℝ) :=
          Finset.single_le_sum (f := fun u' => (Λ s u' : ℝ) * (Λ s u' : ℝ))
            (fun _ _ => by positivity) (Finset.mem_univ u)
        have hsq : (Λ s u : ℝ) ^ 2 ≤ R := by
          have h1' := le_of_mul_le_mul_right hdiag (htp s)
          have h2' : idx ≤ R := hle
          nlinarith
        exact Real.le_sqrt_of_sq_le hsq)
      exact ⟨⟨⟨z₁, Nat.lt_succ_of_le hB1⟩, ⟨z₂, Nat.lt_succ_of_le hB2⟩,
        fun s u => ⟨Λ s u, Nat.lt_succ_of_le (hE s u)⟩⟩, hz₁, t, htp, hpf⟩
    choose f hf1 hft using hcode
    have hinj : Function.Injective f := fun x₁ x₂ heq => Subtype.ext (by
      obtain ⟨t₁, ht₁, hp₁⟩ := hft x₁
      obtain ⟨t₂, ht₂, hp₂⟩ := hft x₂
      have haux : ∀ {c₁ c₂ : Code} (hc : c₁ = c₂) (t₂' : Fin c₂.1.1 → ℝ),
          (∀ s, x₂.1 * t₂' s = ∑ s', (∑ u, ((c₂.2.2 s u).1 : ℝ) * ((c₂.2.2 s' u).1 : ℝ)) * t₂' s') →
          ∀ s : Fin c₁.1.1, x₂.1 * t₂' (s.cast (congrArg (fun c => c.1.1) hc)) =
            ∑ s', (∑ u, ((c₁.2.2 s u).1 : ℝ) * ((c₁.2.2 s' u).1 : ℝ)) *
              t₂' (s'.cast (congrArg (fun c => c.1.1) hc)) := by
        rintro c _ rfl t₂' hp; exact hp
      exact symm_pos_eigval_unique (hf1 x₁)
        (fun s s' => ∑ u, (((f x₁).2.2 s u).1 : ℝ) * (((f x₁).2.2 s' u).1 : ℝ))
        (fun i j => Finset.sum_congr rfl fun u _ => mul_comm _ _)
        ht₁ (fun s => ht₂ (s.cast (congrArg (fun c => c.1.1) heq))) hp₁ (haux heq t₂ hp₂))
    have : Finite ↥(IrreducibleDepthIndexSet n ∩ Set.Iic R) := Finite.of_injective f hinj
    exact Set.toFinite _

/-- For every depth `n >= 1`, `I_n` has no accumulation point in `R`. -/
theorem irreducibleDepthIndexSet_no_accPt {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ¬ AccPt x (Filter.principal (IrreducibleDepthIndexSet n)) := by
  intro hacc
  have hfin : (IrreducibleDepthIndexSet n ∩ Set.Iic (x + 1)).Finite :=
    irreducibleDepthIndexSet_finite_Iic hn (x + 1)
  let S : Set ℝ := (IrreducibleDepthIndexSet n ∩ Set.Iic (x + 1)) \ {x}
  have hU : Set.Iio (x + 1) ∩ Sᶜ ∈ nhds x :=
    Filter.inter_mem (Iio_mem_nhds (by linarith))
      (hfin.sdiff.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  rw [accPt_iff_nhds] at hacc
  obtain ⟨y, ⟨⟨hylt, hynS⟩, hyI⟩, hyne⟩ := hacc _ hU
  exact hynS ⟨⟨hyI, le_of_lt (show y < x + 1 from hylt)⟩, hyne⟩

/-- **MathOverflow 308367, Question 1 (affirmative)**: the set `I_3` of Jones indices of
finite-index irreducible depth-3 type `II_1` subfactors has no accumulation point in `R`. -/
theorem mathoverflow_308367_question1 (x : ℝ) :
    ¬ AccPt x (Filter.principal (IrreducibleDepthIndexSet 3)) :=
  irreducibleDepthIndexSet_no_accPt (Nat.succ_le_succ (Nat.zero_le 2)) x

/-- For every `n : N` and every `R : R`, `I_{<= n} cap (-infty, R]` is finite. -/
theorem irreducibleAtMostDepthIndexSet_finite_Iic (n : ℕ) (R : ℝ) :
    (IrreducibleAtMostDepthIndexSet n ∩ Set.Iic R).Finite := by
  refine ((Set.finite_Icc 1 n).biUnion
    (fun k hk => irreducibleDepthIndexSet_finite_Iic hk.1 R)).subset ?_
  rintro idx ⟨⟨k, hk1, hkn, hI⟩, hle⟩
  exact Set.mem_biUnion ⟨hk1, hkn⟩ ⟨hI, hle⟩

/-- For every `n : N`, the cumulative index set `I_{<= n}` has no accumulation point in `R`. -/
theorem irreducibleAtMostDepthIndexSet_no_accPt (n : ℕ) (x : ℝ) :
    ¬ AccPt x (Filter.principal (IrreducibleAtMostDepthIndexSet n)) := by
  intro hacc
  let S : Set ℝ := (IrreducibleAtMostDepthIndexSet n ∩ Set.Iic (x + 1)) \ {x}
  have hScl : IsClosed S := ((irreducibleAtMostDepthIndexSet_finite_Iic n (x + 1)).sdiff).isClosed
  have hU : Set.Iio (x + 1) ∩ Sᶜ ∈ nhds x :=
    Filter.inter_mem (Iio_mem_nhds (by linarith)) (hScl.isOpen_compl.mem_nhds fun h => h.2 rfl)
  rw [accPt_iff_nhds] at hacc
  obtain ⟨y, ⟨⟨hylt, hynS⟩, hyI⟩, hyne⟩ := hacc _ hU
  exact hynS ⟨⟨hyI, le_of_lt (show y < x + 1 from hylt)⟩, hyne⟩

/-- For every depth `n >= 1`, `I_n` is a closed subset of `R`. -/
theorem irreducibleDepthIndexSet_isClosed {n : ℕ} (hn : 1 ≤ n) :
    IsClosed (IrreducibleDepthIndexSet n) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  rcases (mem_closure_iff_clusterPt.mp hx |> clusterPt_principal_iff.mp |> fun h =>
    Classical.em (x ∈ IrreducibleDepthIndexSet n)) with hmem | hnmem
  · exact hmem
  · exfalso; refine irreducibleDepthIndexSet_no_accPt hn x ?_
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
    obtain ⟨y, hyV, hyI⟩ := mem_closure_iff.mp hx V hVo hxV
    exact ⟨y, ⟨hVU hyV, hyI⟩, fun hyx => hnmem (hyx ▸ hyI)⟩

/-- Every element of `I_n` (`n >= 1`) is a real algebraic integer satisfying `1 <= idx`. -/
theorem irreducibleDepthIndexSet_isIntegral_and_one_le {n : ℕ} (hn : 1 ≤ n)
    {idx : ℝ} (hidx : idx ∈ IrreducibleDepthIndexSet n) :
    IsIntegral ℤ idx ∧ 1 ≤ idx := by
  obtain ⟨h1, z₁, z₂, Λ, t, hz₁, _, _, _, htp, hpf, _, _, _, _⟩ :=
    depth_perron_frobenius hn hidx
  refine ⟨?_, h1⟩
  let S : Matrix (Fin z₁) (Fin z₁) ℤ := fun s s' => ∑ u, (Λ s u : ℤ) * (Λ s' u : ℤ)
  refine ⟨S.charpoly, S.charpoly_monic, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly]
  let A : Matrix (Fin z₁) (Fin z₁) ℝ := Matrix.scalar (Fin z₁) idx - S.map (algebraMap ℤ ℝ)
  change A.det = 0
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨t, fun h0 => ne_of_gt (htp ⟨0, hz₁⟩)
    (congrFun h0 ⟨0, hz₁⟩), funext fun s => ?_⟩
  dsimp only [A]; rw [Matrix.sub_mulVec]
  have hsc : Matrix.mulVec (Matrix.scalar (Fin z₁) idx) t s = idx * t s := by
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have hSm : Matrix.mulVec (S.map (algebraMap ℤ ℝ)) t s =
      ∑ s', (∑ u, (Λ s u : ℝ) * (Λ s' u : ℝ)) * t s' := by
    change ∑ s', (S.map (algebraMap ℤ ℝ)) s s' * t s' = _
    exact Finset.sum_congr rfl fun s' _ => by
      change ((S s s' : ℤ) : ℝ) * t s' = _; dsimp only [S]; push_cast; rfl
  rw [Pi.sub_apply, Pi.zero_apply, hsc, hSm, hpf s, sub_self]

theorem subset_one_of_depth_one {idx : ℝ} (h : idx ∈ IrreducibleDepthIndexSet 1) :
    idx = 1 := by
  obtain ⟨_, z₁, z₂, Λ, t, _, _, _, _, htp, hpf, _, h1, _, _⟩ :=
    depth_perron_frobenius le_rfl h
  obtain ⟨rfl, rfl, hΛ⟩ := h1 rfl
  have hp := hpf 0
  simp only [Fin.sum_univ_one, hΛ 0 0, Nat.cast_one, one_mul] at hp
  exact mul_right_cancel₀ (ne_of_gt (htp 0)) (hp.trans (one_mul (t 0)).symm)

theorem subset_nat_ge_two_of_depth_two {idx : ℝ} (h : idx ∈ IrreducibleDepthIndexSet 2) :
    ∃ m : ℕ, 2 ≤ m ∧ idx = (m : ℝ) := by
  obtain ⟨_, z₁, z₂, Λ, t, _, _, _, _, htp, hpf, hcol, _, h2, _⟩ :=
    depth_perron_frobenius (by omega) h
  obtain ⟨rfl, hz₂⟩ := h2 rfl
  refine ⟨∑ u : Fin z₂, Λ 0 u * Λ 0 u, ?_, ?_⟩
  · have hge : ∑ _u : Fin z₂, 1 ≤ ∑ u : Fin z₂, Λ 0 u * Λ 0 u := Finset.sum_le_sum fun u _ => by
      obtain ⟨s, hs⟩ := hcol u; rw [Subsingleton.elim s 0] at hs; exact Nat.mul_le_mul hs hs
    simpa using le_trans hz₂ (by simpa using hge)
  · have hp := hpf 0; simp only [Fin.sum_univ_one] at hp
    have heq := mul_right_cancel₀ (ne_of_gt (htp 0)) hp
    rw [heq]; push_cast; rfl

theorem three_add_sqrt_five_div_two_le_of_depth_three {idx : ℝ}
    (h : idx ∈ IrreducibleDepthIndexSet 3) : (3 + Real.sqrt 5) / 2 ≤ idx := by
  obtain ⟨_, z₁, z₂, Λ, t, _, _, _, _, htp, hpf, hcol, _, _, h3⟩ :=
    depth_perron_frobenius (by omega) h
  obtain ⟨hz₁, hz₂, u₀, hu₀⟩ := h3 rfl
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : Fin z₂, u₁ ≠ u₀ :=
    ⟨if u₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
      split_ifs with h0 <;> intro he <;> have := congrArg Fin.val he <;>
        simp only at this <;> omega⟩
  obtain ⟨s₁, hs₁⟩ := hcol u₁
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Fin z₁, s₀ ≠ s₁ :=
    ⟨if s₁.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
      split_ifs with h0 <;> intro he <;> have := congrArg Fin.val he <;>
        simp only at this <;> omega⟩
  let S : Fin z₁ → Fin z₁ → ℝ := fun a b => ∑ u, (Λ a u : ℝ) * (Λ b u : ℝ)
  have hSnn : ∀ a b, 0 ≤ S a b := fun a b => Finset.sum_nonneg fun _ _ => by positivity
  have hS1 : ∀ a b, 1 ≤ S a b := fun a b => le_trans
    (by have h1 : (1 : ℝ) ≤ Λ a u₀ := by exact_mod_cast hu₀ a
        have h2 : (1 : ℝ) ≤ Λ b u₀ := by exact_mod_cast hu₀ b
        nlinarith)
    (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ u₀))
  have hS2 : 2 ≤ S s₁ s₁ := by
    have hpair : ({u₀, u₁} : Finset (Fin z₂)).sum (fun u => (Λ s₁ u : ℝ) * (Λ s₁ u : ℝ)) ≤
        S s₁ s₁ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => by positivity
    rw [Finset.sum_pair hu₁.symm] at hpair
    have h1 : (1 : ℝ) ≤ Λ s₁ u₀ := by exact_mod_cast hu₀ s₁
    have h2 : (1 : ℝ) ≤ Λ s₁ u₁ := by exact_mod_cast hs₁
    nlinarith
  have hpair_le : ∀ a, S a s₀ * t s₀ + S a s₁ * t s₁ ≤ idx * t a := fun a => by
    rw [hpf a]
    have hp : ∑ b ∈ ({s₀, s₁} : Finset (Fin z₁)), S a b * t b = S a s₀ * t s₀ + S a s₁ * t s₁ :=
      Finset.sum_pair hs₀
    rw [← hp]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun b _ _ => mul_nonneg (hSnn a b) (le_of_lt (htp b))
  have hi0 : t s₀ + t s₁ ≤ idx * t s₀ := by
    nlinarith [hpair_le s₀, hS1 s₀ s₀, hS1 s₀ s₁, htp s₀, htp s₁]
  have hi1 : t s₀ + 2 * t s₁ ≤ idx * t s₁ := by
    nlinarith [hpair_le s₁, hS1 s₁ s₀, hS2, htp s₀, htp s₁]
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hφpos : 0 < φ := by dsimp only [φ]; positivity
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ2 : φ ^ 2 = (3 + Real.sqrt 5) / 2 := by dsimp only [φ]; nlinarith
  have h1φ : 1 + φ = φ ^ 2 := by dsimp only [φ]; nlinarith
  have h12φ : 1 + 2 * φ = φ ^ 2 * φ := by dsimp only [φ]; nlinarith
  have hden : 0 < t s₀ + φ * t s₁ := by nlinarith [htp s₀, htp s₁]
  have hcomb : (3 + Real.sqrt 5) / 2 * (t s₀ + φ * t s₁) ≤ idx * (t s₀ + φ * t s₁) := by
    have hφi1 : φ * (t s₀ + 2 * t s₁) ≤ φ * (idx * t s₁) :=
      mul_le_mul_of_nonneg_left hi1 (le_of_lt hφpos)
    have hlhs : t s₀ + t s₁ + φ * (t s₀ + 2 * t s₁) =
        (3 + Real.sqrt 5) / 2 * (t s₀ + φ * t s₁) := by
      rw [← hφ2]
      calc t s₀ + t s₁ + φ * (t s₀ + 2 * t s₁)
          = (1 + φ) * t s₀ + (1 + 2 * φ) * t s₁ := by ring
        _ = φ ^ 2 * (t s₀ + φ * t s₁) := by rw [h1φ, h12φ]; ring
    linarith
  exact le_of_mul_le_mul_right hcomb hden

/-! ### Section 4: Spatial tensor-product towers and max-depth semigroup law -/

private theorem tower_centerDim_stabilize {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H} {idx : ℝ}
    (hN : IsFactor N) (hM : IsFactor M) (hNM : N ≤ M) (T : JonesTower N M idx) :
    (∀ k, 1 ≤ k → 1 ≤ T.centerDim (k - 1) ∧ T.centerDim (k - 1) ≤ T.centerDim (k + 1)) ∧
    (∀ m k, 1 ≤ m → m ≤ k → T.centerDim (m - 1) = T.centerDim (m + 1) →
      T.centerDim (k - 1) = T.centerDim (k + 1)) := by
  obtain ⟨_, _, hzbd, _, t, Λ, _, _, htpos, htΛ, hcol, hrefl⟩ := tower_bratteli_package hN hM hNM T
  have hmono : ∀ j, T.centerDim j ≤ T.centerDim (j + 2) := fun j => by
    obtain ⟨ν, hν, _, _⟩ := hrefl j; simpa using Fintype.card_le_of_injective ν hν
  have hstep : ∀ j, T.centerDim j = T.centerDim (j + 2) →
      T.centerDim (j + 1) = T.centerDim (j + 3) := fun j hj => by
    obtain ⟨ν₀, hν₀, hν₀t, hν₀Λ⟩ := hrefl j
    obtain ⟨ν₁, hν₁, hν₁t, hν₁Λ⟩ := hrefl (j + 1)
    have hsurj₀ : Function.Surjective ν₀ :=
      ((Fintype.bijective_iff_injective_and_card ν₀).mpr ⟨hν₀, by simp [hj]⟩).2
    refine le_antisymm (hmono (j + 1)) ?_
    by_contra hlt; push Not at hlt
    have hex : ∃ x : Fin (T.centerDim (j + 3)), x ∉ Finset.univ.image ν₁ := by
      by_contra hall; push Not at hall
      have hle := (show (Finset.univ : Finset (Fin (T.centerDim (j + 3)))).card ≤
          (Finset.univ.image ν₁).card from Finset.card_le_card fun x _ => hall x).trans
        Finset.card_image_le
      simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
    obtain ⟨x, hx⟩ := hex; obtain ⟨w, hw⟩ := hcol (j + 2) x; obtain ⟨s, rfl⟩ := hsurj₀ w
    have hsp := (Finset.sum_sdiff (f := fun y => (Λ (j + 2) (ν₀ s) y : ℝ) * t (j + 3) y)
      (Finset.subset_univ (Finset.univ.image ν₁))).symm
    have himg : ∑ y ∈ Finset.univ.image ν₁, (Λ (j + 2) (ν₀ s) y : ℝ) * t (j + 3) y =
        t (j + 2) (ν₀ s) := by
      rw [Finset.sum_image fun a _ b _ h => hν₁ h]
      calc ∑ u, (Λ (j + 2) (ν₀ s) (ν₁ u) : ℝ) * t (j + 3) (ν₁ u)
          = idx⁻¹ * ∑ u, (Λ j s u : ℝ) * t (j + 1) u := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
              change (Λ (j + 1 + 1) (ν₀ s) (ν₁ u) : ℝ) * t (j + 1 + 2) (ν₁ u) = _
              rw [hν₁Λ u (ν₀ s), hν₀Λ s u, hν₁t u]; ring
        _ = t (j + 2) (ν₀ s) := by rw [← htΛ j s, hν₀t s]
    have hpos := Finset.single_le_sum (f := fun y => (Λ (j + 2) (ν₀ s) y : ℝ) * t (j + 3) y)
      (fun y _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (htpos (j +
        3) y))) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
    have h1 : (1 : ℝ) ≤ Λ (j + 2) (ν₀ s) x := by exact_mod_cast hw
    nlinarith [htΛ (j + 2) (ν₀ s), htpos (j + 3) x]
  refine ⟨fun k hk => ⟨(hzbd (k - 1)).1, by
    simpa only [show k - 1 + 2 = k + 1 by omega] using hmono (k - 1)⟩, fun m k hm hmk h0 => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = m + d := ⟨k - m, by omega⟩
  induction d with
  | zero => exact h0
  | succ d ih =>
    simpa only [show m + d - 1 + 1 = m + (d + 1) - 1 by omega,
      show m + d - 1 + 3 = m + (d + 1) + 1 by omega] using hstep (m + d - 1)
      (by simpa only [show m + d - 1 + 2 = m + d + 1 by omega] using ih (by omega))

private abbrev HTens (ι₁ ι₂ : Type) : Type := lp (fun _ : ι₁ × ι₂ => ℂ) 2

theorem lp2_norm_sq {α : Type} (x : lp (fun _ : α => ℂ) 2) :
    ‖x‖ ^ 2 = ∑' a, ‖x a‖ ^ 2 := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
  rw [← Real.rpow_natCast _ 2, Nat.cast_two, ← Real.rpow_mul (tsum_nonneg fun _ => sq_nonneg _),
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]

private noncomputable def pureTens {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) (ξ₁ : H₁) (ξ₂ : H₂) :
    HTens ι₁ ι₂ :=
  ⟨fun p => b₁.repr ξ₁ p.1 * b₂.repr ξ₂ p.2, memℓp_gen (by
    have h1 : Summable fun i : ι₁ => ‖b₁.repr ξ₁ i‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (b₁.repr ξ₁).2.summable (by norm_num)
    have h2 : Summable fun j : ι₂ => ‖b₂.repr ξ₂ j‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (b₂.repr ξ₂).2.summable (by norm_num)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow] using
      h1.mul_of_nonneg h2 (fun _ => sq_nonneg _) (fun _ => sq_nonneg _))⟩

private theorem pureTens_inner {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) (ξ₁ η₁ : H₁) (ξ₂ η₂ : H₂) :
    inner ℂ (pureTens b₁ b₂ ξ₁ ξ₂) (pureTens b₁ b₂ η₁ η₂) = inner ℂ ξ₁ η₁ * inner ℂ ξ₂ η₂ := by
  have hfg : ∀ p : ι₁ × ι₂, inner ℂ (pureTens b₁ b₂ ξ₁ ξ₂ p) (pureTens b₁ b₂ η₁ η₂ p) =
      inner ℂ (b₁.repr ξ₁ p.1) (b₁.repr η₁ p.1) * inner ℂ (b₂.repr ξ₂ p.2) (b₂.repr η₂ p.2) :=
    fun p => by simp only [pureTens, RCLike.inner_apply, map_mul]; ring
  have hsp := lp.summable_inner (𝕜 := ℂ) (pureTens b₁ b₂ ξ₁ ξ₂) (pureTens b₁ b₂ η₁ η₂)
  rw [lp.inner_eq_tsum, Summable.tsum_prod' hsp
      (fun i => hsp.comp_injective fun _ _ h => (Prod.mk.inj h).2),
    ← b₁.repr.inner_map_map, ← b₂.repr.inner_map_map, lp.inner_eq_tsum, lp.inner_eq_tsum,
    ← tsum_mul_right]
  exact tsum_congr fun i => (tsum_congr fun j => hfg (i, j)).trans (tsum_mul_left (a :=
    inner ℂ (b₁.repr ξ₁ i) (b₁.repr η₁ i)))

private theorem pureTens_norm {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) (ξ₁ : H₁) (ξ₂ : H₂) :
    ‖pureTens b₁ b₂ ξ₁ ξ₂‖ = ‖ξ₁‖ * ‖ξ₂‖ := by
  have h : ‖pureTens b₁ b₂ ξ₁ ξ₂‖ ^ 2 = ‖ξ₁‖ ^ 2 * ‖ξ₂‖ ^ 2 := by
    have h0 := pureTens_inner b₁ b₂ ξ₁ ξ₁ ξ₂ ξ₂
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h0
    exact_mod_cast h0
  nlinarith [norm_nonneg (pureTens b₁ b₂ ξ₁ ξ₂), mul_nonneg (norm_nonneg ξ₁) (norm_nonneg ξ₂),
    show (‖ξ₁‖ * ‖ξ₂‖) ^ 2 = ‖ξ₁‖ ^ 2 * ‖ξ₂‖ ^ 2 by ring]

private theorem pureTens_lin {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) :
    (∀ p q ξ₂, pureTens b₁ b₂ (p + q) ξ₂ = pureTens b₁ b₂ p ξ₂ + pureTens b₁ b₂ q ξ₂) ∧
    (∀ (z : ℂ) p ξ₂, pureTens b₁ b₂ (z • p) ξ₂ = z • pureTens b₁ b₂ p ξ₂) ∧
    (∀ ξ₁ p q, pureTens b₁ b₂ ξ₁ (p + q) = pureTens b₁ b₂ ξ₁ p + pureTens b₁ b₂ ξ₁ q) ∧
    (∀ ξ₁ (z : ℂ) p, pureTens b₁ b₂ ξ₁ (z • p) = z • pureTens b₁ b₂ ξ₁ p) :=
  ⟨fun p q ξ₂ => lp.ext (funext fun x => by
      change b₁.repr (p + q) x.1 * _ = b₁.repr p x.1 * _ + b₁.repr q x.1 * _
      rw [map_add]; exact add_mul _ _ _),
   fun z p ξ₂ => lp.ext (funext fun x => by
      change b₁.repr (z • p) x.1 * _ = z * (b₁.repr p x.1 * _)
      rw [map_smul]; exact mul_assoc _ _ _),
   fun ξ₁ p q => lp.ext (funext fun x => by
      change _ * b₂.repr (p + q) x.2 = _ * b₂.repr p x.2 + _ * b₂.repr q x.2
      rw [map_add]; exact mul_add _ _ _),
   fun ξ₁ z p => lp.ext (funext fun x => by
      change _ * b₂.repr (z • p) x.2 = z * (_ * b₂.repr p x.2)
      rw [map_smul]; exact mul_left_comm _ _ _)⟩

private theorem pureTens_cont_left {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) (ξ₂ : H₂) :
    Continuous fun ξ₁ : H₁ => pureTens b₁ b₂ ξ₁ ξ₂ :=
  let L : H₁ →ₗ[ℂ] HTens ι₁ ι₂ :=
    { toFun := fun a => pureTens b₁ b₂ a ξ₂
      map_add' := fun p q => (pureTens_lin b₁ b₂).1 p q ξ₂
      map_smul' := fun z p => (pureTens_lin b₁ b₂).2.1 z p ξ₂ }
  (L.mkContinuous ‖ξ₂‖ fun p => le_of_eq ((pureTens_norm b₁ b₂ p ξ₂).trans (mul_comm _
    _))).continuous

private theorem pureTens_cont_right {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) (ξ₁ : H₁) :
    Continuous fun ξ₂ : H₂ => pureTens b₁ b₂ ξ₁ ξ₂ :=
  let L : H₂ →ₗ[ℂ] HTens ι₁ ι₂ :=
    { toFun := fun a => pureTens b₁ b₂ ξ₁ a
      map_add' := fun p q => (pureTens_lin b₁ b₂).2.2.1 ξ₁ p q
      map_smul' := fun z p => (pureTens_lin b₁ b₂).2.2.2 ξ₁ z p }
  (L.mkContinuous ‖ξ₁‖ fun p => le_of_eq (pureTens_norm b₁ b₂ ξ₁ p)).continuous

private theorem pureTens_span_dense {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) :
    Dense (Submodule.span ℂ {ζ : HTens ι₁ ι₂ | ∃ ξ₁ ξ₂, ζ = pureTens b₁ b₂ ξ₁ ξ₂} : Set (HTens ι₁
      ι₂)) := by
  classical
  let S := Submodule.span ℂ {ζ : HTens ι₁ ι₂ | ∃ ξ₁ ξ₂, ζ = pureTens b₁ b₂ ξ₁ ξ₂}
  have : CompleteSpace S.topologicalClosure :=
    (Submodule.isClosed_topologicalClosure S).completeSpace_coe
  have horth : S.topologicalClosureᗮ = ⊥ := (Submodule.eq_bot_iff _).mpr fun η hη =>
    lp.ext (funext fun ⟨i, j⟩ => by
      let e : HTens ι₁ ι₂ := lp.single (E := fun _ : ι₁ × ι₂ => ℂ) 2 (i, j) 1
      have hs : e = pureTens b₁ b₂ (b₁ i) (b₂ j) := lp.ext (funext fun ⟨i', j'⟩ => by
        change e (i', j') = b₁.repr (b₁ i) i' * b₂.repr (b₂ j) j'
        dsimp only [e]
        rw [b₁.repr_self, b₂.repr_self, lp.single_apply, lp.single_apply, lp.single_apply]
        by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp [hi, hj])
      have h0 := (Submodule.mem_orthogonal _ _).mp hη e
        (Submodule.le_topologicalClosure S (hs ▸ Submodule.subset_span ⟨b₁ i, b₂ j, rfl⟩))
      rw [lp.inner_eq_tsum, tsum_eq_single (i, j) fun q hq => by
        change inner ℂ (e q) (η q) = 0
        rw [lp.single_apply, Pi.single_eq_of_ne hq, inner_zero_left]] at h0
      simpa [e, lp.single_apply] using h0)
  intro ζ; change ζ ∈ S.topologicalClosure
  rw [← Submodule.orthogonal_orthogonal S.topologicalClosure]
  exact (Submodule.mem_orthogonal _ _).mpr fun u hu => by
    rw [horth] at hu; rw [(Submodule.mem_bot ℂ).mp hu, inner_zero_left]

private noncomputable def swapTens (ι₁ ι₂ : Type) : HTens ι₁ ι₂ ≃ₗᵢ[ℂ] HTens ι₂ ι₁ where
  toFun ζ := ⟨fun p => ζ p.swap, memℓp_gen ((ζ.2.summable (by norm_num)).comp_injective
    Prod.swap_injective)⟩
  invFun η := ⟨fun p => η p.swap, memℓp_gen ((η.2.summable (by norm_num)).comp_injective
    Prod.swap_injective)⟩
  left_inv _ := lp.ext rfl
  right_inv _ := lp.ext rfl
  map_add' _ _ := lp.ext rfl
  map_smul' _ _ := lp.ext rfl
  norm_map' ζ := by
    simp only [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    exact congrArg (· ^ (1 / (2 : ENNReal).toReal)) (Equiv.tsum_eq (Equiv.prodComm ι₂ ι₁) fun p : ι₁
      × ι₂ => ‖ζ p‖ ^ (2 : ENNReal).toReal)

private noncomputable def colVec {ι₁ ι₂ H₁ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (j : ι₂) (ζ : HTens ι₁ ι₂) : H₁ :=
  b₁.repr.symm ⟨fun i => ζ (i, j), memℓp_gen ((ζ.2.summable (by norm_num)).comp_injective fun _ _ h
    => (Prod.mk.inj h).1)⟩

private theorem colVec_lin {ι₁ ι₂ H₁ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (j : ι₂) :
    (∀ x y : HTens ι₁ ι₂, colVec b₁ j (x + y) = colVec b₁ j x + colVec b₁ j y) ∧
    (∀ (z : ℂ) (x : HTens ι₁ ι₂), colVec b₁ j (z • x) = z • colVec b₁ j x) :=
  ⟨fun x y => b₁.repr.injective (lp.ext (funext fun i => by
      simp only [colVec, LinearIsometryEquiv.apply_symm_apply, map_add, lp.coeFn_add,
        Pi.add_apply])),
   fun z x => b₁.repr.injective (lp.ext (funext fun i => by
      simp only [colVec, LinearIsometryEquiv.apply_symm_apply, map_smul, lp.coeFn_smul,
        Pi.smul_apply]))⟩

private theorem ampL_mem {ι₁ ι₂ H₁ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (T : H₁ →L[ℂ] H₁) (ζ : HTens ι₁ ι₂) :
    Memℓp (fun p : ι₁ × ι₂ => b₁.repr (T (colVec b₁ p.2 ζ)) p.1) 2 ∧
    ∑' p : ι₁ × ι₂, ‖b₁.repr (T (colVec b₁ p.2 ζ)) p.1‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖ζ‖ ^ 2 := by
  have hζs : Summable fun p : ι₁ × ι₂ => ‖ζ p‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using ζ.2.summable (by norm_num)
  have hζsw : Summable fun p : ι₂ × ι₁ => ‖ζ (p.2, p.1)‖ ^ 2 :=
    (Equiv.summable_iff (Equiv.prodComm ι₂ ι₁)).mpr hζs
  have hrow : ∀ j, Summable (fun i => ‖b₁.repr (T (colVec b₁ j ζ)) i‖ ^ 2) ∧
      ∑' i, ‖b₁.repr (T (colVec b₁ j ζ)) i‖ ^ 2 ≤ ‖T‖ ^ 2 * ∑' i, ‖ζ (i, j)‖ ^ 2 := fun j =>
    ⟨by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (b₁.repr (T (colVec b₁ j ζ))).2.summable (by norm_num),
     by rw [← lp2_norm_sq, LinearIsometryEquiv.norm_map,
          show ∑' i, ‖ζ (i, j)‖ ^ 2 = ‖colVec b₁ j ζ‖ ^ 2 by
            rw [colVec, LinearIsometryEquiv.norm_map, lp2_norm_sq], ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2⟩
  have hζfst : Summable fun j : ι₂ => ∑' i : ι₁, ‖ζ (i, j)‖ ^ 2 :=
    ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp hζsw).2
  have hjs : Summable fun j : ι₂ => ∑' i : ι₁, ‖b₁.repr (T (colVec b₁ j ζ)) i‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => sq_nonneg _)
      (fun j => (hrow j).2) (hζfst.mul_left _)
  have hps' : Summable fun p : ι₂ × ι₁ => ‖b₁.repr (T (colVec b₁ p.1 ζ)) p.2‖ ^ 2 :=
    (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨fun j => (hrow j).1, hjs⟩
  have hps2 : Summable fun p : ι₁ × ι₂ => ‖b₁.repr (T (colVec b₁ p.2 ζ)) p.1‖ ^ 2 :=
    (Equiv.summable_iff (Equiv.prodComm ι₂ ι₁)).mp hps'
  refine ⟨memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hps2), ?_⟩
  have he1 : ∑' p : ι₁ × ι₂, ‖b₁.repr (T (colVec b₁ p.2 ζ)) p.1‖ ^ 2 =
      ∑' j : ι₂, ∑' i : ι₁, ‖b₁.repr (T (colVec b₁ j ζ)) i‖ ^ 2 :=
    ((Equiv.tsum_eq (Equiv.prodComm ι₂ ι₁)
      (fun p : ι₁ × ι₂ => ‖b₁.repr (T (colVec b₁ p.2 ζ)) p.1‖ ^ 2)).symm).trans
      (Summable.tsum_prod' hps' fun j => (hrow j).1)
  have he2 : ‖ζ‖ ^ 2 = ∑' j : ι₂, ∑' i : ι₁, ‖ζ (i, j)‖ ^ 2 :=
    (lp2_norm_sq ζ).trans (((Equiv.tsum_eq (Equiv.prodComm ι₂ ι₁)
      (fun p : ι₁ × ι₂ => ‖ζ p‖ ^ 2)).symm).trans
      (Summable.tsum_prod' hζsw fun j => hζs.comp_injective fun _ _ h => (Prod.mk.inj h).1))
  rw [he1, he2, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun j => (hrow j).2) hjs (hζfst.mul_left _)

private noncomputable def ampLOp {ι₁ ι₂ H₁ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (T : H₁ →L[ℂ] H₁) : HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂ :=
  LinearMap.mkContinuous
    { toFun := fun ζ => ⟨fun p => b₁.repr (T (colVec b₁ p.2 ζ)) p.1, (ampL_mem b₁ T ζ).1⟩
      map_add' := fun x y => lp.ext (funext fun p => by
        change b₁.repr (T (colVec b₁ p.2 (x + y))) p.1 =
          b₁.repr (T (colVec b₁ p.2 x)) p.1 + b₁.repr (T (colVec b₁ p.2 y)) p.1
        rw [(colVec_lin b₁ p.2).1, map_add, map_add]; rfl)
      map_smul' := fun z x => lp.ext (funext fun p => by
        change b₁.repr (T (colVec b₁ p.2 (z • x))) p.1 = z * b₁.repr (T (colVec b₁ p.2 x)) p.1
        rw [(colVec_lin b₁ p.2).2, map_smul, map_smul]; rfl) }
    ‖T‖ (fun ζ => nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (norm_nonneg T) (norm_nonneg ζ))
      (by
          rw [← sq, ← sq]
          exact (lp2_norm_sq _).trans_le ((mul_pow ‖T‖ ‖ζ‖ 2).symm ▸ (ampL_mem b₁ T ζ).2)))

private noncomputable def ampL {ι₁ ι₂ H₁ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (b₁ : HilbertBasis ι₁ ℂ H₁) : (H₁ →L[ℂ] H₁) →⋆ₐ[ℂ] (HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂) where
  toFun := ampLOp b₁
  map_one' := ContinuousLinearMap.ext fun ζ => lp.ext (funext fun p => by
    change b₁.repr (colVec b₁ p.2 ζ) p.1 = ζ p
    rw [colVec, LinearIsometryEquiv.apply_symm_apply])
  map_mul' S T := ContinuousLinearMap.ext fun ζ => lp.ext (funext fun p => by
    have hc : colVec b₁ p.2 (ampLOp b₁ T ζ) = T (colVec b₁ p.2 ζ) :=
      b₁.repr.injective (lp.ext (funext fun i => by
        rw [colVec, LinearIsometryEquiv.apply_symm_apply]; rfl))
    change b₁.repr (S (T (colVec b₁ p.2 ζ))) p.1 =
      b₁.repr (S (colVec b₁ p.2 (ampLOp b₁ T ζ))) p.1
    rw [hc])
  map_zero' := ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => by
    change b₁.repr 0 _ = 0; rw [map_zero]; rfl)
  map_add' S T := ContinuousLinearMap.ext fun ζ => lp.ext (funext fun p => by
    change b₁.repr (S (colVec b₁ p.2 ζ) + T (colVec b₁ p.2 ζ)) p.1 = _
    rw [map_add]; rfl)
  commutes' z := ContinuousLinearMap.ext fun ζ => lp.ext (funext fun p => by
    change b₁.repr (z • colVec b₁ p.2 ζ) p.1 = z * ζ p
    rw [map_smul, colVec, LinearIsometryEquiv.apply_symm_apply]; rfl)
  map_star' T := ContinuousLinearMap.ext fun η => ext_inner_left ℂ fun ξ => by
    have hsw : ∀ a b : HTens ι₁ ι₂, inner ℂ a b = ∑' j : ι₂, ∑' i : ι₁, inner ℂ (a (i, j)) (b (i,
      j)) :=
      fun a b => by
        have hs := lp.summable_inner (𝕜 := ℂ) a b
        have hss : Summable fun p : ι₂ × ι₁ => inner ℂ (a (p.2, p.1)) (b (p.2, p.1)) :=
          (Equiv.summable_iff (Equiv.prodComm ι₂ ι₁)).mpr hs
        exact (by
            rw [lp.inner_eq_tsum] : inner ℂ a b = ∑' p, inner ℂ (a p) (b p)).trans (((Equiv.tsum_eq
              (Equiv.prodComm ι₂ ι₁)
          (fun p : ι₁ × ι₂ => inner ℂ (a p) (b p))).symm).trans
          (Summable.tsum_prod' hss fun j => hs.comp_injective fun _ _ h => (Prod.mk.inj h).1))
    rw [show star (ampLOp b₁ T) = ContinuousLinearMap.adjoint (ampLOp b₁ T) from rfl,
      ContinuousLinearMap.adjoint_inner_right,
      hsw ξ (ampLOp b₁ (star T) η), hsw (ampLOp b₁ T ξ) η]
    refine tsum_congr fun j => ?_
    have h1 : ∑' i, inner ℂ (ξ (i, j)) ((ampLOp b₁ (star T) η) (i, j)) =
        inner ℂ (colVec b₁ j ξ) ((star T) (colVec b₁ j η)) := by
      rw [← b₁.repr.inner_map_map, lp.inner_eq_tsum, colVec, LinearIsometryEquiv.apply_symm_apply]
      rfl
    have h2 : ∑' i, inner ℂ ((ampLOp b₁ T ξ) (i, j)) (η (i, j)) =
        inner ℂ (T (colVec b₁ j ξ)) (colVec b₁ j η) := by
      rw [← b₁.repr.inner_map_map, lp.inner_eq_tsum]
      refine tsum_congr fun i => ?_
      have hξi : (ampLOp b₁ T ξ) (i, j) = b₁.repr (T (colVec b₁ j ξ)) i := rfl
      have hηi : b₁.repr (colVec b₁ j η) i = η (i, j) := by
        rw [colVec, LinearIsometryEquiv.apply_symm_apply]
      rw [hξi, hηi]
    rw [h1, h2, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private noncomputable def ampR {ι₁ ι₂ H₂ : Type}
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₂ : HilbertBasis ι₂ ℂ H₂) : (H₂ →L[ℂ] H₂) →⋆ₐ[ℂ] (HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂) :=
  let U : HTens ι₁ ι₂ →L[ℂ] HTens ι₂ ι₁ := (swapTens ι₁ ι₂).toLinearIsometry.toContinuousLinearMap
  let V : HTens ι₂ ι₁ →L[ℂ] HTens ι₁ ι₂ := (swapTens ι₁
    ι₂).symm.toLinearIsometry.toContinuousLinearMap
  have hadj : ∀ ξ η, inner ℂ (U ξ) η = inner ℂ ξ (V η) := fun ξ η => by
    change inner ℂ (swapTens ι₁ ι₂ ξ) η = inner ℂ ξ ((swapTens ι₁ ι₂).symm η)
    rw [← (swapTens ι₁ ι₂).inner_map_map ξ ((swapTens ι₁ ι₂).symm η),
      LinearIsometryEquiv.apply_symm_apply]
  { toFun := fun S => V.comp ((ampL (ι₂ := ι₁) b₂ S).comp U)
    map_one' := ContinuousLinearMap.ext fun ζ => by
      change (swapTens ι₁ ι₂).symm (ampL b₂ 1 (swapTens ι₁ ι₂ ζ)) = ζ; simp [map_one]
    map_mul' := fun S T => ContinuousLinearMap.ext fun ζ => by
      change (swapTens ι₁ ι₂).symm (ampL b₂ (S * T) (swapTens ι₁ ι₂ ζ)) =
        (swapTens ι₁ ι₂).symm (ampL b₂ S (swapTens ι₁ ι₂ ((swapTens ι₁ ι₂).symm (ampL b₂ T (swapTens
          ι₁ ι₂ ζ)))))
      rw [LinearIsometryEquiv.apply_symm_apply, map_mul]; rfl
    map_zero' := ContinuousLinearMap.ext fun ζ => by
      change (swapTens ι₁ ι₂).symm (ampL b₂ 0 (swapTens ι₁ ι₂ ζ)) = 0; simp [map_zero]
    map_add' := fun S T => ContinuousLinearMap.ext fun ζ => by
      change (swapTens ι₁ ι₂).symm (ampL b₂ (S + T) (swapTens ι₁ ι₂ ζ)) = _; simp [map_add]; rfl
    commutes' := fun z => ContinuousLinearMap.ext fun ζ => by
      change (swapTens ι₁ ι₂).symm (ampL b₂ (algebraMap ℂ _ z) (swapTens ι₁ ι₂ ζ)) = z • ζ
      simp [Algebra.algebraMap_eq_smul_one]
    map_star' := fun S => ContinuousLinearMap.ext fun η => ext_inner_left ℂ fun ξ => by
      rw [show star (V.comp ((ampL b₂ S).comp U)) =
          ContinuousLinearMap.adjoint (V.comp ((ampL b₂ S).comp U)) from rfl,
        ContinuousLinearMap.adjoint_inner_right]
      change inner ℂ ξ (V ((ampL b₂ (star S)) (U η))) = inner ℂ (V ((ampL b₂ S) (U ξ))) η
      rw [← hadj, map_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, ← (swapTens ι₁ ι₂).symm.inner_map_map]
      exact congrArg (inner ℂ _) (LinearIsometryEquiv.symm_apply_apply _ _) }

private theorem ampL_pure {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) (T : H₁ →L[ℂ] H₁) (ξ₁ : H₁) (ξ₂ : H₂) :
    ampL b₁ T (pureTens b₁ b₂ ξ₁ ξ₂) = pureTens b₁ b₂ (T ξ₁) ξ₂ :=
  lp.ext (funext fun ⟨i, j⟩ => by
    have hc : colVec b₁ j (pureTens b₁ b₂ ξ₁ ξ₂) = b₂.repr ξ₂ j • ξ₁ := b₁.repr.injective
      (by rw [colVec, LinearIsometryEquiv.apply_symm_apply, map_smul]
          exact lp.ext (funext fun _ => mul_comm _ _))
    change b₁.repr (T (colVec b₁ j _)) i = b₁.repr (T ξ₁) i * b₂.repr ξ₂ j
    rw [hc, map_smul, map_smul]; exact mul_comm _ _)

private theorem ampR_pure {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) (S : H₂ →L[ℂ] H₂) (ξ₁ : H₁) (ξ₂ : H₂) :
    ampR b₂ S (pureTens b₁ b₂ ξ₁ ξ₂) = pureTens b₁ b₂ ξ₁ (S ξ₂) := by
  have hsw : ∀ a c, swapTens ι₁ ι₂ (pureTens b₁ b₂ a c) = pureTens b₂ b₁ c a :=
    fun _ _ => lp.ext (funext fun _ => mul_comm _ _)
  change (swapTens ι₁ ι₂).symm (ampL (ι₂ := ι₁) b₂ S (swapTens ι₁ ι₂ (pureTens b₁ b₂ ξ₁ ξ₂))) = _
  rw [hsw, ampL_pure, ← hsw, LinearIsometryEquiv.symm_apply_apply]

private theorem ampL_comm_ampR {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) (T : H₁ →L[ℂ] H₁) (S : H₂ →L[ℂ] H₂) :
    ampL (ι₂ := ι₂) b₁ T * ampR (ι₁ := ι₁) b₂ S = ampR b₂ S * ampL b₁ T :=
  eq_of_eq_on_dense (pureTens_span_dense b₁ b₂) fun _ h => Submodule.span_induction
    (fun _ ⟨a, c, he⟩ => he ▸ by
        change ampL b₁ T (ampR b₂ S _) = ampR b₂ S (ampL b₁ T _); simp [ampL_pure, ampR_pure])
    (by simp) (fun _ _ _ _ h1 h2 => by
        simp only [map_add, h1, h2]) (fun _ _ _ h1 => by simp only [map_smul, h1]) h

private theorem eq_zero_of_pureTens_inner {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (Z : HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂)
    (h0 : ∀ ξ₁ ξ₂ η₁ η₂, inner ℂ (pureTens b₁ b₂ ξ₁ η₁) (Z (pureTens b₁ b₂ ξ₂ η₂)) = 0) :
    Z = 0 :=
  eq_of_eq_on_dense (pureTens_span_dense b₁ b₂) fun _ h => Submodule.span_induction
    (fun _ ⟨ξ₂, η₂, he⟩ => he ▸ ext_inner_left ℂ fun ω => by
      rw [zero_apply, inner_zero_right]
      exact closure_minimal (t := {ω | inner ℂ ω (Z (pureTens b₁ b₂ ξ₂ η₂)) = 0})
        (fun _ hw => Submodule.span_induction (by rintro _ ⟨ξ₁, η₁, rfl⟩; exact h0 ξ₁ ξ₂ η₁ η₂)
          (inner_zero_left _)
          (fun _ _ _ _ a b => by change inner ℂ _ _ = 0; rw [inner_add_left, a, b, add_zero])
          (fun _ _ _ a => by change inner ℂ _ _ = 0; rw [inner_smul_left, a, mul_zero]) hw)
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
        (pureTens_span_dense b₁ b₂ ω))
    (by simp) (fun _ _ _ _ h1 h2 => by
        simp only [map_add, h1, h2]) (fun _ _ _ h1 => by simp only [map_smul, h1]) h

private noncomputable def vnaTens {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (M₁ : VonNeumannAlgebra H₁) (M₂ : VonNeumannAlgebra H₂) : VonNeumannAlgebra (HTens ι₁ ι₂) :=
  vonNeumannGenerate ((ampL (ι₂ := ι₂) b₁ '' (M₁ : Set _)) ∪ (ampR (ι₁ := ι₁) b₂ '' (M₂ : Set _)))

private noncomputable def algTens {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (M₁ : VonNeumannAlgebra H₁) (M₂ : VonNeumannAlgebra H₂) :
    StarSubalgebra ℂ (HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂) where
  carrier := (Submodule.span ℂ {t : HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂ |
    ∃ (x : M₁.toStarSubalgebra) (y : M₂.toStarSubalgebra),
      t = ampL b₁ x.1 * ampR b₂ y.1} : Set (HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂))
  one_mem' := by
    change (1 : HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂) ∈ Submodule.span ℂ _
    exact Submodule.subset_span ⟨1, 1, by simp⟩
  zero_mem' := Submodule.zero_mem _
  add_mem' ha hb := Submodule.add_mem _ ha hb
  algebraMap_mem' z := by
    change algebraMap ℂ (HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂) z ∈ Submodule.span ℂ _
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ z (Submodule.subset_span ⟨1, 1, by simp⟩)
  star_mem' {t} ht := by
    change star t ∈ Submodule.span ℂ _
    refine Submodule.span_induction (fun _ h => ?_) (by rw [star_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ hu hv => by rw [star_add]; exact Submodule.add_mem _ hu hv)
      (fun z _ _ hu => by rw [star_smul]; exact Submodule.smul_mem _ (star z) hu) ht
    rcases h with ⟨x, y, rfl⟩
    exact Submodule.subset_span ⟨star x, star y, by
      rw [star_mul, ← map_star, ← map_star, ampL_comm_ampR]; rfl⟩
  mul_mem' {u v} hu hv := by
    refine Submodule.span_induction (p := fun u _ => u * v ∈ Submodule.span ℂ _)
      (fun _ h1 => ?_) (by rw [zero_mul]; exact Submodule.zero_mem _)
      (fun _ _ _ _ hp hq => by rw [add_mul]; exact Submodule.add_mem _ hp hq)
      (fun z _ _ hp => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ z hp) hu
    rcases h1 with ⟨x₁, y₁, rfl⟩
    refine Submodule.span_induction (p := fun v _ => _ * v ∈ Submodule.span ℂ _)
      (fun _ h2 => ?_) (by rw [mul_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ hp hq => by rw [mul_add]; exact Submodule.add_mem _ hp hq)
      (fun z _ _ hp => by rw [mul_smul_comm]; exact Submodule.smul_mem _ z hp) hv
    rcases h2 with ⟨x₂, y₂, rfl⟩
    exact Submodule.subset_span ⟨x₁ * x₂, y₁ * y₂, by
      simp only [mul_assoc]; rw [← mul_assoc (ampR b₂ y₁.1), ← ampL_comm_ampR b₁ b₂ x₂.1,
        mul_assoc, ← map_mul, ← mul_assoc, ← map_mul]; rfl⟩

private theorem algTens_le_and_gen {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (M₁ : VonNeumannAlgebra H₁) (M₂ : VonNeumannAlgebra H₂) :
    (∀ t ∈ algTens b₁ b₂ M₁ M₂, t ∈ vnaTens b₁ b₂ M₁ M₂) ∧
    vnaTens b₁ b₂ M₁ M₂ ≤ vonNeumannGenerate (algTens b₁ b₂ M₁ M₂ : Set _) :=
  ⟨fun t ht => Submodule.span_induction (p := fun t _ => t ∈ vnaTens b₁ b₂ M₁ M₂)
    (fun _ h => by
      rcases h with ⟨x, y, rfl⟩
      exact (vnaTens b₁ b₂ M₁ M₂).mul_mem
        (subset_vonNeumannGenerate _ (Or.inl ⟨x.1, x.2, rfl⟩))
        (subset_vonNeumannGenerate _ (Or.inr ⟨y.1, y.2, rfl⟩)))
    (vnaTens b₁ b₂ M₁ M₂).zero_mem (fun _ _ _ _ => (vnaTens b₁ b₂ M₁ M₂).add_mem)
    (fun z _ _ h => (vnaTens b₁ b₂ M₁ M₂).smul_mem h z) ht,
   vonNeumannGenerate_le_iff.mpr fun _ h => h.elim
    (fun ⟨x, hx, he⟩ => he ▸ subset_vonNeumannGenerate _
      (show ampL b₁ x ∈ algTens b₁ b₂ M₁ M₂ from Submodule.subset_span ⟨⟨x, hx⟩, 1, by simp⟩))
    (fun ⟨y, hy, he⟩ => he ▸ subset_vonNeumannGenerate _
      (show ampR b₂ y ∈ algTens b₁ b₂ M₁ M₂ from Submodule.subset_span ⟨1, ⟨y, hy⟩, by simp⟩))⟩

private theorem op_of_sesq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (s : H → H → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hbd : ∀ x y, ‖s x y‖ ≤ C * ‖x‖ * ‖y‖)
    (hadd₁ : ∀ a c y, s (a + c) y = s a y + s c y)
    (hsmul₁ : ∀ (z : ℂ) a y, s (z • a) y = star z * s a y)
    (hadd₂ : ∀ x a c, s x (a + c) = s x a + s x c)
    (hsmul₂ : ∀ x (z : ℂ) a, s x (z • a) = z * s x a) :
    ∃ L : H →L[ℂ] H, ‖L‖ ≤ C ∧ ∀ x y, inner ℂ x (L y) = s x y := by
  have hvec : ∀ y, ∃ w : H, ∀ x, inner ℂ x w = s x y := fun y => by
    let φ : H →L[ℂ] ℂ := LinearMap.mkContinuous
      ⟨⟨fun x => star (s x y), fun a c => by rw [hadd₁, star_add]⟩,
        fun z a => by
            change star (s (z • a) y) = z * star (s a y)
            rw [hsmul₁, star_mul, star_star, mul_comm]⟩
      (C * ‖y‖) (fun x => by change ‖star (s x y)‖ ≤ _; rw [norm_star]; linarith [hbd x y])
    let w : H := (InnerProductSpace.toDual ℂ H).symm φ
    refine ⟨w, fun x => ?_⟩
    have h : inner ℂ w x = star (s x y) := InnerProductSpace.toDual_symm_apply
    have h' := congrArg star h
    rw [star_star] at h'; exact (inner_conj_symm x w).symm.trans h'
  choose w hw using hvec
  have hwb : ∀ y, ‖w y‖ ≤ C * ‖y‖ := fun y => by
    by_cases h0 : w y = 0
    · rw [h0, norm_zero]; positivity
    · have h1 : ‖w y‖ ^ 2 ≤ ‖w y‖ * (C * ‖y‖) := by
        rw [show ‖w y‖ ^ 2 = ‖inner ℂ (w y) (w y)‖ by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast; rw [abs_of_nonneg (sq_nonneg _)], hw]
        linarith [hbd (w y) y]
      exact le_of_mul_le_mul_left (by simpa [sq] using h1) (norm_pos_iff.mpr h0)
  let L : H →L[ℂ] H := LinearMap.mkContinuous
    ⟨⟨w, fun a c => ext_inner_left ℂ fun x => by rw [inner_add_right, hw, hw, hw, hadd₂]⟩,
      fun z a => ext_inner_left ℂ fun x => by
          change inner ℂ x (w (z • a)) = inner ℂ x (z • w a)
          rw [inner_smul_right, hw, hw, hsmul₂]⟩ C hwb
  exact ⟨L, L.opNorm_le_bound hC hwb, fun x y => hw y x⟩

private theorem exists_lSlice {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (Z : HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂) (η₁ η₂ : H₂) :
    ∃ L : H₁ →L[ℂ] H₁, ‖L‖ ≤ ‖Z‖ * ‖η₁‖ * ‖η₂‖ ∧
      ∀ ξ₁ ξ₂, inner ℂ ξ₁ (L ξ₂) = inner ℂ (pureTens b₁ b₂ ξ₁ η₁) (Z (pureTens b₁ b₂ ξ₂ η₂)) :=
  op_of_sesq (fun ξ₁ ξ₂ => inner ℂ (pureTens b₁ b₂ ξ₁ η₁) (Z (pureTens b₁ b₂ ξ₂ η₂)))
    (‖Z‖ * ‖η₁‖ * ‖η₂‖) (by positivity)
    (fun ξ₁ ξ₂ => le_trans (norm_inner_le_norm _ _) (by
      have hz := Z.le_opNorm (pureTens b₁ b₂ ξ₂ η₂); simp only [pureTens_norm] at hz ⊢
      nlinarith [mul_le_mul_of_nonneg_left hz (mul_nonneg (norm_nonneg ξ₁) (norm_nonneg η₁))]))
    (fun a c _ => by rw [show pureTens b₁ b₂ (a + c) η₁ = pureTens b₁ b₂ a η₁ + pureTens b₁ b₂ c η₁
      from (pureTens_lin b₁ b₂).1 a c _, inner_add_left])
    (fun z a _ => by rw [show pureTens b₁ b₂ (z • a) η₁ = z • pureTens b₁ b₂ a η₁
      from (pureTens_lin b₁ b₂).2.1 z a _, inner_smul_left]; rfl)
    (fun _ a c => by rw [show pureTens b₁ b₂ (a + c) η₂ = pureTens b₁ b₂ a η₂ + pureTens b₁ b₂ c η₂
      from (pureTens_lin b₁ b₂).1 a c _, map_add, inner_add_right])
    (fun _ z a => by rw [show pureTens b₁ b₂ (z • a) η₂ = z • pureTens b₁ b₂ a η₂
      from (pureTens_lin b₁ b₂).2.1 z a _, map_smul, inner_smul_right])

private theorem ampL_mem_commutant {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    {P₁ : VonNeumannAlgebra H₁} {P₂ : VonNeumannAlgebra H₂}
    {W₁ : H₁ →L[ℂ] H₁} (hW₁ : W₁ ∈ P₁.commutant) :
    ampL b₁ W₁ ∈ (vnaTens b₁ b₂ P₁ P₂).commutant := by
  rw [vnaTens, mem_commutant_vonNeumannGenerate_iff]
  rintro _ (⟨x, hx, rfl⟩ | ⟨y, _, rfl⟩)
  · exact ⟨by rw [← map_mul, ← map_mul, (VonNeumannAlgebra.mem_commutant_iff.mp hW₁) x hx],
      by rw [← map_star, ← map_mul, ← map_mul,
        (VonNeumannAlgebra.mem_commutant_iff.mp hW₁) _ (P₁.star_mem' hx)]⟩
  · exact ⟨(ampL_comm_ampR b₁ b₂ W₁ y).symm,
      by rw [← map_star]; exact (ampL_comm_ampR b₁ b₂ W₁ (star y)).symm⟩

private theorem ampR_mem_commutant {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    {P₁ : VonNeumannAlgebra H₁} {P₂ : VonNeumannAlgebra H₂}
    {W₂ : H₂ →L[ℂ] H₂} (hW₂ : W₂ ∈ P₂.commutant) :
    ampR b₂ W₂ ∈ (vnaTens b₁ b₂ P₁ P₂).commutant := by
  rw [vnaTens, mem_commutant_vonNeumannGenerate_iff]
  rintro _ (⟨x, _, rfl⟩ | ⟨y, hy, rfl⟩)
  · exact ⟨ampL_comm_ampR b₁ b₂ x W₂, by rw [← map_star]; exact ampL_comm_ampR b₁ b₂ (star x) W₂⟩
  · exact ⟨by rw [← map_mul, ← map_mul, (VonNeumannAlgebra.mem_commutant_iff.mp hW₂) y hy],
      by rw [← map_star, ← map_mul, ← map_mul,
        (VonNeumannAlgebra.mem_commutant_iff.mp hW₂) _ (P₂.star_mem' hy)]⟩

private theorem vnaTens_relComm_decomp {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (N₁ P₁ : VonNeumannAlgebra H₁) (N₂ P₂ : VonNeumannAlgebra H₂)
    [FiniteDimensional ℂ (vnaInter P₁ N₁.commutant).toStarSubalgebra]
    {k : ℕ} (e₁ : Module.Basis (Fin k) ℂ (vnaInter P₁ N₁.commutant).toStarSubalgebra)
    (Z : (vnaInter (vnaTens b₁ b₂ P₁ P₂) (vnaTens b₁ b₂ N₁ N₂).commutant).toStarSubalgebra) :
    ∃ S : Fin k → (vnaInter P₂ N₂.commutant).toStarSubalgebra,
      Z.1 = ∑ r, ampL b₁ (e₁ r).1 * ampR b₂ (S r).1 := by
  let A₁ : VonNeumannAlgebra H₁ := vnaInter P₁ N₁.commutant
  let A₂ : VonNeumannAlgebra H₂ := vnaInter P₂ N₂.commutant
  have hslM : ∀ η₁ η₂, (exists_lSlice b₁ b₂ Z.1 η₁ η₂).choose ∈ A₁ := fun η₁ η₂ => by
    have hL := (exists_lSlice b₁ b₂ Z.1 η₁ η₂).choose_spec.2
    have hcm : ∀ T : H₁ →L[ℂ] H₁, ampL b₁ T * Z.1 = Z.1 * ampL b₁ T →
        T * (exists_lSlice b₁ b₂ Z.1 η₁ η₂).choose =
        (exists_lSlice b₁ b₂ Z.1 η₁ η₂).choose * T := fun T hTZ =>
      ContinuousLinearMap.ext fun ξ₂ => ext_inner_left ℂ fun ξ₁ => by
        change inner ℂ ξ₁ (T ((exists_lSlice b₁ b₂ Z.1 η₁ η₂).choose ξ₂)) =
          inner ℂ ξ₁ ((exists_lSlice b₁ b₂ Z.1 η₁ η₂).choose (T ξ₂))
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hL, hL, ← ampL_pure, ← ampL_pure, show ampL (ι₂ := ι₂) b₁ (star T) = star (ampL b₁ T) from
            map_star _ _,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
        exact congrArg (inner ℂ _) (congrArg (· (pureTens b₁ b₂ ξ₂ η₂)) hTZ)
    refine ⟨?_, VonNeumannAlgebra.mem_commutant_iff.mpr fun u hu => hcm u
      ((VonNeumannAlgebra.mem_commutant_iff.mp Z.2.2) _
        (subset_vonNeumannGenerate _ (Or.inl ⟨u, hu, rfl⟩)))⟩
    have hm : (exists_lSlice b₁ b₂ Z.1 η₁ η₂).choose ∈ P₁.commutant.commutant :=
      VonNeumannAlgebra.mem_commutant_iff.mpr fun W hW =>
        hcm W ((VonNeumannAlgebra.mem_commutant_iff.mp (ampL_mem_commutant b₁ b₂ hW)) Z.1
          Z.2.1).symm
    rwa [P₁.commutant_commutant] at hm
  let sl : H₂ → H₂ → A₁.toStarSubalgebra := fun η₁ η₂ => ⟨_, hslM η₁ η₂⟩
  have hsl : ∀ η₁ η₂ ξ₁ ξ₂, inner ℂ ξ₁ ((sl η₁ η₂).1 ξ₂) =
      inner ℂ (pureTens b₁ b₂ ξ₁ η₁) (Z.1 (pureTens b₁ b₂ ξ₂ η₂)) :=
    fun η₁ η₂ => (exists_lSlice b₁ b₂ Z.1 η₁ η₂).choose_spec.2
  have hSr : ∀ r, ∃ Sr : A₂.toStarSubalgebra, ∀ η₁ η₂,
      inner ℂ η₁ (Sr.1 η₂) = e₁.repr (sl η₁ η₂) r := fun r => by
    let φr : A₁.toStarSubalgebra →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (e₁.coord r)
    obtain ⟨Sr, _, hS⟩ := op_of_sesq (fun η₁ η₂ => φr (sl η₁ η₂)) (‖φr‖ * ‖Z.1‖) (by positivity)
      (fun η₁ η₂ => le_trans (φr.le_opNorm _) (by
        have := mul_le_mul_of_nonneg_left (exists_lSlice b₁ b₂ Z.1 η₁ η₂).choose_spec.1
          (norm_nonneg φr); exact this.trans_eq (by ring)))
      (fun a c η₂ => by rw [← map_add]; exact congrArg φr (Subtype.ext (ContinuousLinearMap.ext
        fun ξ₂ => ext_inner_left ℂ fun ξ₁ => by
          change inner ℂ ξ₁ ((sl _ _).1 ξ₂) = inner ℂ ξ₁ ((sl a η₂).1 ξ₂ + (sl c η₂).1 ξ₂)
          rw [inner_add_right, hsl, hsl, hsl, show pureTens b₁ b₂ ξ₁ (a + c) =
            pureTens b₁ b₂ ξ₁ a + pureTens b₁ b₂ ξ₁ c from (pureTens_lin b₁ b₂).2.2.1 _ a c,
              inner_add_left])))
      (fun z a η₂ => by rw [← smul_eq_mul, ← map_smul]; exact congrArg φr (Subtype.ext
        (ContinuousLinearMap.ext fun ξ₂ => ext_inner_left ℂ fun ξ₁ => by
          change inner ℂ ξ₁ ((sl _ _).1 ξ₂) = inner ℂ ξ₁ (star z • (sl a η₂).1 ξ₂)
          rw [inner_smul_right, hsl, hsl, show pureTens b₁ b₂ ξ₁ (z • a) =
            z • pureTens b₁ b₂ ξ₁ a from (pureTens_lin b₁ b₂).2.2.2 _ z a,
            inner_smul_left]; rfl)))
      (fun η₁ a c => by rw [← map_add]; exact congrArg φr (Subtype.ext (ContinuousLinearMap.ext
        fun ξ₂ => ext_inner_left ℂ fun ξ₁ => by
          change inner ℂ ξ₁ ((sl _ _).1 ξ₂) = inner ℂ ξ₁ ((sl η₁ a).1 ξ₂ + (sl η₁ c).1 ξ₂)
          rw [inner_add_right, hsl, hsl, hsl, show pureTens b₁ b₂ ξ₂ (a + c) =
            pureTens b₁ b₂ ξ₂ a + pureTens b₁ b₂ ξ₂ c from (pureTens_lin b₁ b₂).2.2.1 _ a c,
              map_add, inner_add_right])))
      (fun η₁ z a => by rw [← smul_eq_mul, ← map_smul]; exact congrArg φr (Subtype.ext
        (ContinuousLinearMap.ext fun ξ₂ => ext_inner_left ℂ fun ξ₁ => by
          change inner ℂ ξ₁ ((sl _ _).1 ξ₂) = inner ℂ ξ₁ (z • (sl η₁ a).1 ξ₂)
          rw [inner_smul_right, hsl, hsl, show pureTens b₁ b₂ ξ₂ (z • a) =
            z • pureTens b₁ b₂ ξ₂ a from (pureTens_lin b₁ b₂).2.2.2 _ z a,
            map_smul, inner_smul_right])))
    have hcm : ∀ R : H₂ →L[ℂ] H₂, ampR b₂ R * Z.1 = Z.1 * ampR b₂ R → R * Sr = Sr * R :=
      fun R hRZ => ContinuousLinearMap.ext fun η₂ => ext_inner_left ℂ fun η₁ => by
        have hslR : sl (star R η₁) η₂ = sl η₁ (R η₂) := Subtype.ext (ContinuousLinearMap.ext
          fun ξ₂ => ext_inner_left ℂ fun ξ₁ => by
            rw [hsl, hsl, ← ampR_pure, ← ampR_pure, show ampR (ι₁ := ι₁) b₂ (star R) =
              star (ampR b₂ R) from map_star _ _,
              ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
            exact congrArg (inner ℂ _) (congrArg (· (pureTens b₁ b₂ ξ₂ η₂)) hRZ))
        change inner ℂ η₁ (R (Sr η₂)) = inner ℂ η₁ (Sr (R η₂))
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hS, hS, hslR]
    have hSrP : Sr ∈ P₂ := by
      have hm : Sr ∈ P₂.commutant.commutant := VonNeumannAlgebra.mem_commutant_iff.mpr fun W hW =>
        hcm W ((VonNeumannAlgebra.mem_commutant_iff.mp (ampR_mem_commutant b₁ b₂ hW)) Z.1
          Z.2.1).symm
      rwa [P₂.commutant_commutant] at hm
    exact ⟨⟨Sr, hSrP, VonNeumannAlgebra.mem_commutant_iff.mpr fun v hv => hcm v
      ((VonNeumannAlgebra.mem_commutant_iff.mp Z.2.2) _
        (subset_vonNeumannGenerate _ (Or.inr ⟨v, hv, rfl⟩)))⟩, hS⟩
  choose S hS using hSr
  refine ⟨S, sub_eq_zero.mp (eq_zero_of_pureTens_inner b₁ b₂ _ fun ξ₁ ξ₂ η₁ η₂ => ?_)⟩
  rw [sub_apply, inner_sub_right, ← hsl, show (sl η₁ η₂).1 = ∑ r, e₁.repr (sl η₁ η₂) r • (e₁ r).1
    by have h := congrArg (fun w : A₁.toStarSubalgebra => w.1) (e₁.sum_repr (sl η₁ η₂)).symm
       rw [AddSubmonoidClass.coe_finsetSum] at h; exact h]
  rw [sum_apply, sum_apply, inner_sum, inner_sum, sub_eq_zero]
  simp only [smul_apply, inner_smul_right]
  refine Finset.sum_congr rfl fun r _ => ?_
  change _ = inner ℂ _ (ampL b₁ _ (ampR b₂ _ _))
  rw [ampR_pure, ampL_pure, pureTens_inner, hS, mul_comm]

private theorem vnaTens_relComm_mul_mem {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (N₁ P₁ : VonNeumannAlgebra H₁) (N₂ P₂ : VonNeumannAlgebra H₂)
    (x : (vnaInter P₁ N₁.commutant).toStarSubalgebra)
    (y : (vnaInter P₂ N₂.commutant).toStarSubalgebra) :
    ampL (ι₂ := ι₂) b₁ x.1 * ampR (ι₁ := ι₁) b₂ y.1 ∈
      vnaInter (vnaTens b₁ b₂ P₁ P₂) (vnaTens b₁ b₂ N₁ N₂).commutant :=
  ⟨(vnaTens b₁ b₂ P₁ P₂).mul_mem (subset_vonNeumannGenerate _ (Or.inl ⟨x.1, x.2.1, rfl⟩))
    (subset_vonNeumannGenerate _ (Or.inr ⟨y.1, y.2.1, rfl⟩)),
   by change _ ∈ (vnaTens b₁ b₂ N₁ N₂).commutant
      rw [vnaTens, mem_commutant_vonNeumannGenerate_iff]
      have hc : ∀ u ∈ N₁, ampL b₁ u * (ampL b₁ x.1 * ampR b₂ y.1) =
          (ampL b₁ x.1 * ampR b₂ y.1) * ampL b₁ u := fun u hu => by
        rw [← mul_assoc, ← map_mul, (VonNeumannAlgebra.mem_commutant_iff.mp x.2.2) u hu,
          map_mul, mul_assoc, ampL_comm_ampR (ι₁ := ι₁) (ι₂ := ι₂) b₁ b₂ u, ← mul_assoc]
      have hd : ∀ v ∈ N₂, ampR b₂ v * (ampL b₁ x.1 * ampR b₂ y.1) =
          (ampL b₁ x.1 * ampR b₂ y.1) * ampR b₂ v := fun v hv => by
        rw [← mul_assoc, ← ampL_comm_ampR (ι₁ := ι₁) (ι₂ := ι₂) b₁ b₂ x.1, mul_assoc, ← map_mul,
          (VonNeumannAlgebra.mem_commutant_iff.mp y.2.2) v hv, map_mul, mul_assoc]
      rintro _ (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
      exacts [⟨hc u hu, by rw [← map_star]; exact hc _ (N₁.star_mem' hu)⟩,
        ⟨hd v hv, by rw [← map_star]; exact hd _ (N₂.star_mem' hv)⟩]⟩

private theorem amp_sum_li_left {ι₁ ι₂ H₁ H₂ ι : Type} [Fintype ι]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) (A₁ : VonNeumannAlgebra H₁)
    {u : ι → A₁.toStarSubalgebra} (hu : LinearIndependent ℂ u) (v : ι → H₂ →L[ℂ] H₂)
    (h0 : ∑ i, ampL b₁ (u i).1 * ampR b₂ (v i) = 0) (i : ι) : v i = 0 :=
  ContinuousLinearMap.ext fun η₂ => ext_inner_left ℂ fun η₁ => by
    rw [zero_apply, inner_zero_right]
    refine Fintype.linearIndependent_iff.mp hu (fun j => inner ℂ η₁ (v j η₂)) (Subtype.ext
      (ContinuousLinearMap.ext fun ξ₂ => ext_inner_left ℂ fun ξ₁ => by
        have h := congrArg (fun Q : HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂ =>
          inner ℂ (pureTens b₁ b₂ ξ₁ η₁) (Q (pureTens b₁ b₂ ξ₂ η₂))) h0
        rw [sum_apply, inner_sum, zero_apply, inner_zero_right] at h
        rw [AddSubmonoidClass.coe_finsetSum, sum_apply, inner_sum, ZeroMemClass.coe_zero,
          zero_apply, inner_zero_right]
        refine (Finset.sum_congr rfl fun j _ => ?_).trans h
        rw [SetLike.val_smul, smul_apply, inner_smul_right]
        change _ = inner ℂ _ (ampL b₁ _ (ampR b₂ _ _))
        rw [ampR_pure, ampL_pure, pureTens_inner, mul_comm])) i

private theorem amp_sum_li_right {ι₁ ι₂ H₁ H₂ ι : Type} [Fintype ι]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) (A₂ : VonNeumannAlgebra H₂)
    {v : ι → A₂.toStarSubalgebra} (hv : LinearIndependent ℂ v) (u : ι → H₁ →L[ℂ] H₁)
    (h0 : ∑ j, ampL b₁ (u j) * ampR b₂ (v j).1 = 0) (j : ι) : u j = 0 :=
  ContinuousLinearMap.ext fun ξ₂ => ext_inner_left ℂ fun ξ₁ => by
    rw [zero_apply, inner_zero_right]
    refine Fintype.linearIndependent_iff.mp hv (fun k => inner ℂ ξ₁ (u k ξ₂)) (Subtype.ext
      (ContinuousLinearMap.ext fun η₂ => ext_inner_left ℂ fun η₁ => by
        have h := congrArg (fun Q : HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂ =>
          inner ℂ (pureTens b₁ b₂ ξ₁ η₁) (Q (pureTens b₁ b₂ ξ₂ η₂))) h0
        rw [sum_apply, inner_sum, zero_apply, inner_zero_right] at h
        rw [AddSubmonoidClass.coe_finsetSum, sum_apply, inner_sum, ZeroMemClass.coe_zero,
          zero_apply, inner_zero_right]
        refine (Finset.sum_congr rfl fun k _ => ?_).trans h
        rw [SetLike.val_smul, smul_apply, inner_smul_right]
        change _ = inner ℂ _ (ampL b₁ _ (ampR b₂ _ _))
        rw [ampR_pure, ampL_pure, pureTens_inner])) j

private theorem amp_prod_li {ι₁ ι₂ H₁ H₂ κ₁ κ₂ : Type} [Fintype κ₁] [Fintype κ₂]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (A₁ : VonNeumannAlgebra H₁) (A₂ : VonNeumannAlgebra H₂)
    {u : κ₁ → A₁.toStarSubalgebra} (hu : LinearIndependent ℂ u)
    {v : κ₂ → A₂.toStarSubalgebra} (hv : LinearIndependent ℂ v)
    (α : κ₁ × κ₂ → ℂ)
    (h : ∑ p : κ₁ × κ₂, α p • (ampL (ι₂ := ι₂) b₁ (u p.1).1 * ampR (ι₁ := ι₁) b₂ (v p.2).1) = 0)
    (p : κ₁ × κ₂) : α p = 0 := by
  have h0 : ∑ i', ampL (ι₂ := ι₂) b₁ (u i').1 *
      ampR (ι₁ := ι₁) b₂ (∑ j', α (i', j') • (v j').1) = 0 := by
    rw [Fintype.sum_prod_type] at h
    exact (Finset.sum_congr rfl fun i' _ => by
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j' _ => by rw [map_smul, mul_smul_comm]).trans h
  have hi := amp_sum_li_left b₁ b₂ A₁ hu _ h0 p.1
  exact Fintype.linearIndependent_iff.mp hv (fun j' => α (p.1, j'))
    (Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
      exact (Finset.sum_congr rfl fun _ _ => SetLike.val_smul _ _ _).trans hi)) p.2

private theorem center_comm {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (Q : VonNeumannAlgebra K)
    (u : Subalgebra.center ℂ Q.toStarSubalgebra.toSubalgebra) (x : Q.toStarSubalgebra) :
    x.1 * u.1.1 = u.1.1 * x.1 :=
  congrArg Subtype.val ((Subalgebra.mem_center_iff.mp u.2) x)

private theorem center_basis_li {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (Q : VonNeumannAlgebra K) {n : ℕ}
    (c : Module.Basis (Fin n) ℂ (Subalgebra.center ℂ Q.toStarSubalgebra.toSubalgebra)) :
    LinearIndependent ℂ (fun i => (c i).1) :=
  let C := Subalgebra.center ℂ Q.toStarSubalgebra.toSubalgebra
  let _ : AddCommGroup C := C.toSubmodule.addCommGroup
  let _ : Module ℂ C := C.toSubmodule.module
  Fintype.linearIndependent_iff.mpr fun α hα i =>
    Fintype.linearIndependent_iff.mp c.linearIndependent α
      (Subtype.ext (by rwa [AddSubmonoidClass.coe_finsetSum])) i

private theorem center_basis_decomp {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (Q : VonNeumannAlgebra K) {n : ℕ}
    (c : Module.Basis (Fin n) ℂ (Subalgebra.center ℂ Q.toStarSubalgebra.toSubalgebra))
    (x : Q.toStarSubalgebra) (hx : x ∈ Subalgebra.center ℂ Q.toStarSubalgebra.toSubalgebra) :
    ∃ γ : Fin n → ℂ, x.1 = ∑ i, γ i • (c i).1.1 := by
  refine ⟨fun i => c.repr ⟨x, hx⟩ i, ?_⟩
  have h := congrArg (fun w : Subalgebra.center ℂ Q.toStarSubalgebra.toSubalgebra => w.1.1)
    (c.sum_repr ⟨x, hx⟩).symm
  rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum] at h
  exact h

private theorem center_finrank_eq_of_gen {K ι : Type} [Fintype ι]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Q : VonNeumannAlgebra K) [FiniteDimensional ℂ Q.toStarSubalgebra]
    (g₀ : ι → Q.toStarSubalgebra)
    (hg : ∀ p (z : Q.toStarSubalgebra), z.1 * (g₀ p).1 = (g₀ p).1 * z.1)
    (hli : ∀ α : ι → ℂ, ∑ p, α p • (g₀ p).1 = 0 → ∀ p, α p = 0)
    (hsp : ∀ x : Q.toStarSubalgebra, x ∈ Subalgebra.center ℂ Q.toStarSubalgebra.toSubalgebra →
      ∃ β : ι → ℂ, x.1 = ∑ p, β p • (g₀ p).1) :
    Module.finrank ℂ (Subalgebra.center ℂ Q.toStarSubalgebra.toSubalgebra) = Fintype.card ι := by
  let C := Subalgebra.center ℂ Q.toStarSubalgebra.toSubalgebra
  let _ : AddCommGroup C := C.toSubmodule.addCommGroup
  let _ : Module ℂ C := C.toSubmodule.module
  let g : ι → C := fun p => ⟨g₀ p, Subalgebra.mem_center_iff.mpr fun z => Subtype.ext (hg p z)⟩
  have h1 : LinearIndependent ℂ g := Fintype.linearIndependent_iff.mpr fun α hα p => hli α (by
    have h := congrArg (fun w : C => w.1.1) hα
    rwa [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum] at h) p
  have h2 : ⊤ ≤ Submodule.span ℂ (Set.range g) := fun ⟨x, hx⟩ _ => by
    obtain ⟨β, hβ⟩ := hsp x hx
    have he : (⟨x, hx⟩ : C) = ∑ p, β p • g p := Subtype.ext (Subtype.ext (by
      change x.1 = ((∑ p, β p • g p : C) : Q.toStarSubalgebra).1
      rwa [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]))
    exact he ▸ Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  exact Module.finrank_eq_card_basis (Module.Basis.mk h1 h2)

private theorem vnaTens_center_coeff_right {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (A₁ : VonNeumannAlgebra H₁) (A₂ : VonNeumannAlgebra H₂)
    (A : VonNeumannAlgebra (HTens ι₁ ι₂))
    (hmemA : ∀ (x : A₁.toStarSubalgebra) (y : A₂.toStarSubalgebra),
      ampL b₁ x.1 * ampR b₂ y.1 ∈ A)
    {k : ℕ} (e₁ : Module.Basis (Fin k) ℂ A₁.toStarSubalgebra)
    (Z : A.toStarSubalgebra)
    (hZC : Z ∈ Subalgebra.center ℂ A.toStarSubalgebra.toSubalgebra)
    (S : Fin k → A₂.toStarSubalgebra)
    (hSZ : Z.1 = ∑ r, ampL b₁ (e₁ r).1 * ampR b₂ (S r).1) :
    ∀ r, S r ∈ Subalgebra.center ℂ A₂.toStarSubalgebra.toSubalgebra := fun r =>
  Subalgebra.mem_center_iff.mpr fun y => by
    have htermL : ∀ (a : H₁ →L[ℂ] H₁) (u v : H₂ →L[ℂ] H₂),
        ampL (ι₂ := ι₂) b₁ a * ampR (ι₁ := ι₁) b₂ (v * u - u * v) =
          ampR b₂ v * (ampL b₁ a * ampR b₂ u) - ampL b₁ a * ampR b₂ u * ampR b₂ v :=
      fun a u v => by
        rw [map_sub, mul_sub, map_mul, map_mul, ← mul_assoc, ampL_comm_ampR b₁ b₂ a v,
          mul_assoc, mul_assoc]
    have hc := congrArg Subtype.val ((Subalgebra.mem_center_iff.mp hZC)
      ⟨ampL b₁ 1 * ampR b₂ y.1, hmemA 1 y⟩)
    change ampL b₁ 1 * ampR b₂ y.1 * Z.1 = Z.1 * (ampL b₁ 1 * ampR b₂ y.1) at hc
    rw [map_one, one_mul, hSZ, Finset.mul_sum, Finset.sum_mul] at hc
    refine sub_eq_zero.mp (Subtype.ext (amp_sum_li_left b₁ b₂ A₁ e₁.linearIndependent
      (fun r' => y.1 * (S r').1 - (S r').1 * y.1) ?_ r))
    have heq : ∑ r', ampL (ι₂ := ι₂) b₁ (e₁ r').1 *
        ampR (ι₁ := ι₁) b₂ (y.1 * (S r').1 - (S r').1 * y.1) =
        ∑ r', ampR b₂ y.1 * (ampL b₁ (e₁ r').1 * ampR b₂ (S r').1) -
          ∑ r', ampL b₁ (e₁ r').1 * ampR b₂ (S r').1 * ampR b₂ y.1 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r' _ => htermL (e₁ r').1 (S r').1 y.1
    rw [heq]; exact sub_eq_zero.mpr hc

private theorem vnaTens_center_coeff_left {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (A₁ : VonNeumannAlgebra H₁) (A₂ : VonNeumannAlgebra H₂)
    (A : VonNeumannAlgebra (HTens ι₁ ι₂))
    (hmemA : ∀ (x : A₁.toStarSubalgebra) (y : A₂.toStarSubalgebra),
      ampL b₁ x.1 * ampR b₂ y.1 ∈ A)
    {n₂ : ℕ} (c₂ : Fin n₂ → A₂.toStarSubalgebra) (hc₂li : LinearIndependent ℂ c₂)
    (Z : A.toStarSubalgebra)
    (hZC : Z ∈ Subalgebra.center ℂ A.toStarSubalgebra.toSubalgebra)
    (U : Fin n₂ → A₁.toStarSubalgebra)
    (hZU : Z.1 = ∑ j, ampL b₁ (U j).1 * ampR b₂ (c₂ j).1) :
    ∀ j, U j ∈ Subalgebra.center ℂ A₁.toStarSubalgebra.toSubalgebra := fun j =>
  Subalgebra.mem_center_iff.mpr fun x => by
    have htermR : ∀ (a u : H₁ →L[ℂ] H₁) (v : H₂ →L[ℂ] H₂),
        ampL (ι₂ := ι₂) b₁ (a * u - u * a) * ampR (ι₁ := ι₁) b₂ v =
          ampL b₁ a * (ampL b₁ u * ampR b₂ v) - ampL b₁ u * ampR b₂ v * ampL b₁ a :=
      fun a u v => by
        rw [map_sub, sub_mul, map_mul, map_mul, mul_assoc, mul_assoc,
          ampL_comm_ampR b₁ b₂ a v, ← mul_assoc (ampL b₁ u)]
    have hc := congrArg Subtype.val ((Subalgebra.mem_center_iff.mp hZC)
      ⟨ampL b₁ x.1 * ampR b₂ 1, hmemA x 1⟩)
    change ampL b₁ x.1 * ampR b₂ 1 * Z.1 = Z.1 * (ampL b₁ x.1 * ampR b₂ 1) at hc
    rw [map_one, mul_one, hZU, Finset.mul_sum, Finset.sum_mul] at hc
    refine sub_eq_zero.mp (Subtype.ext (amp_sum_li_right b₁ b₂ A₂ hc₂li
      (fun j' => x.1 * (U j').1 - (U j').1 * x.1) ?_ j))
    have heq : ∑ j', ampL (ι₂ := ι₂) b₁ (x.1 * (U j').1 - (U j').1 * x.1) *
        ampR (ι₁ := ι₁) b₂ (c₂ j').1 =
        ∑ j', ampL b₁ x.1 * (ampL b₁ (U j').1 * ampR b₂ (c₂ j').1) -
          ∑ j', ampL b₁ (U j').1 * ampR b₂ (c₂ j').1 * ampL b₁ x.1 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j' _ => htermR x.1 (U j').1 (c₂ j').1
    rw [heq]; exact sub_eq_zero.mpr hc

private theorem vnaTens_center_mem_span {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (A₁ : VonNeumannAlgebra H₁) (A₂ : VonNeumannAlgebra H₂)
    (A : VonNeumannAlgebra (HTens ι₁ ι₂))
    (hmemA : ∀ (x : A₁.toStarSubalgebra) (y : A₂.toStarSubalgebra),
      ampL b₁ x.1 * ampR b₂ y.1 ∈ A)
    {k n₁ n₂ : ℕ}
    (e₁ : Module.Basis (Fin k) ℂ A₁.toStarSubalgebra)
    (c₁ : Module.Basis (Fin n₁) ℂ (Subalgebra.center ℂ A₁.toStarSubalgebra.toSubalgebra))
    (c₂ : Module.Basis (Fin n₂) ℂ (Subalgebra.center ℂ A₂.toStarSubalgebra.toSubalgebra))
    (hdecomp : ∀ Z : A.toStarSubalgebra, ∃ S : Fin k → A₂.toStarSubalgebra,
      Z.1 = ∑ r, ampL b₁ (e₁ r).1 * ampR b₂ (S r).1)
    (Z : A.toStarSubalgebra)
    (hZC : Z ∈ Subalgebra.center ℂ A.toStarSubalgebra.toSubalgebra) :
    ∃ β : Fin n₁ × Fin n₂ → ℂ,
      Z.1 = ∑ p, β p • (ampL b₁ (c₁ p.1).1.1 * ampR b₂ (c₂ p.2).1.1) := by
  obtain ⟨S, hSZ⟩ := hdecomp Z
  have hSC := vnaTens_center_coeff_right b₁ b₂ A₁ A₂ A hmemA e₁ Z hZC S hSZ
  choose γ hγ using fun r => center_basis_decomp A₂ c₂ (S r) (hSC r)
  let U : Fin n₂ → A₁.toStarSubalgebra := fun j => ∑ r, γ r j • e₁ r
  have hZU : Z.1 = ∑ j, ampL b₁ (U j).1 * ampR b₂ (c₂ j).1.1 := by
    rw [hSZ]
    refine ((Finset.sum_congr rfl fun r _ => by
        rw [hγ r, map_sum, Finset.mul_sum]).trans
      Finset.sum_comm).trans (Finset.sum_congr rfl fun j _ => ?_)
    refine (Finset.sum_congr rfl fun r _ => by
      rw [map_smul, mul_smul_comm, ← smul_mul_assoc, ← map_smul]).trans ?_
    rw [← Finset.sum_mul, ← map_sum]; congr 2
    dsimp only [U]; rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun _ _ => SetLike.val_smul _ _ _
  have hUC := vnaTens_center_coeff_left b₁ b₂ A₁ A₂ A hmemA (fun j => (c₂ j).1)
    (center_basis_li A₂ c₂) Z hZC U hZU
  choose δ hδ using fun j => center_basis_decomp A₁ c₁ (U j) (hUC j)
  refine ⟨fun p => δ p.2 p.1, ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_comm, hZU]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hδ j, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_mul_assoc]

private theorem vnaTens_centerDim_of_decomp {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (A₁ : VonNeumannAlgebra H₁) (A₂ : VonNeumannAlgebra H₂)
    (A : VonNeumannAlgebra (HTens ι₁ ι₂))
    [FiniteDimensional ℂ A₁.toStarSubalgebra] [FiniteDimensional ℂ A₂.toStarSubalgebra]
    [FiniteDimensional ℂ A.toStarSubalgebra]
    (hmemA : ∀ (x : A₁.toStarSubalgebra) (y : A₂.toStarSubalgebra),
      ampL b₁ x.1 * ampR b₂ y.1 ∈ A)
    {k : ℕ} (e₁ : Module.Basis (Fin k) ℂ A₁.toStarSubalgebra)
    (hdecomp : ∀ Z : A.toStarSubalgebra, ∃ S : Fin k → A₂.toStarSubalgebra,
      Z.1 = ∑ r, ampL b₁ (e₁ r).1 * ampR b₂ (S r).1) :
    Module.finrank ℂ (Subalgebra.center ℂ A.toStarSubalgebra.toSubalgebra) =
      Module.finrank ℂ (Subalgebra.center ℂ A₁.toStarSubalgebra.toSubalgebra) *
        Module.finrank ℂ (Subalgebra.center ℂ A₂.toStarSubalgebra.toSubalgebra) := by
  let C₁ := Subalgebra.center ℂ A₁.toStarSubalgebra.toSubalgebra
  let C₂ := Subalgebra.center ℂ A₂.toStarSubalgebra.toSubalgebra
  let _ : AddCommGroup C₁ := C₁.toSubmodule.addCommGroup
  let _ : Module ℂ C₁ := C₁.toSubmodule.module
  let _ : AddCommGroup C₂ := C₂.toSubmodule.addCommGroup
  let _ : Module ℂ C₂ := C₂.toSubmodule.module
  let c₁ := Module.finBasis ℂ C₁
  let c₂ := Module.finBasis ℂ C₂
  have hmul : ∀ (x₁ x₂ : H₁ →L[ℂ] H₁) (y₁ y₂ : H₂ →L[ℂ] H₂),
      ampL (ι₂ := ι₂) b₁ x₁ * ampR (ι₁ := ι₁) b₂ y₁ * (ampL b₁ x₂ * ampR b₂ y₂) =
      ampL b₁ (x₁ * x₂) * ampR b₂ (y₁ * y₂) := fun x₁ x₂ y₁ y₂ => by
    rw [mul_assoc, ← mul_assoc (ampR b₂ y₁), ← ampL_comm_ampR b₁ b₂ x₂,
      mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  let n₁ := Module.finrank ℂ (Subalgebra.center ℂ A₁.toStarSubalgebra.toSubalgebra)
  let n₂ := Module.finrank ℂ (Subalgebra.center ℂ A₂.toStarSubalgebra.toSubalgebra)
  let c₁' : Module.Basis (Fin n₁) ℂ (Subalgebra.center ℂ A₁.toStarSubalgebra.toSubalgebra) := c₁
  let c₂' : Module.Basis (Fin n₂) ℂ (Subalgebra.center ℂ A₂.toStarSubalgebra.toSubalgebra) := c₂
  have h1 := center_basis_li A₁ c₁'
  have h2 := center_basis_li A₂ c₂'
  refine (center_finrank_eq_of_gen (ι := Fin n₁ × Fin n₂) A
    (fun p => ⟨ampL b₁ (c₁' p.1).1.1 * ampR b₂ (c₂' p.2).1.1, hmemA (c₁' p.1).1 (c₂' p.2).1⟩)
    (fun p Z => by
      obtain ⟨S, hSZ⟩ := hdecomp Z
      rw [hSZ, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by
        rw [hmul, center_comm A₁ (c₁' p.1) (e₁ r), center_comm A₂ (c₂' p.2) (S r), ← hmul])
    (fun α hα p => amp_prod_li b₁ b₂ A₁ A₂ h1 h2 α hα p)
    (vnaTens_center_mem_span b₁ b₂ A₁ A₂ A hmemA e₁ c₁' c₂' hdecomp)).trans ?_
  simp only [Fintype.card_prod, Fintype.card_fin]; rfl

private theorem vnaTens_relComm_finDim {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (N₁ P₁ : VonNeumannAlgebra H₁) (N₂ P₂ : VonNeumannAlgebra H₂)
    [FiniteDimensional ℂ (vnaInter P₁ N₁.commutant).toStarSubalgebra]
    [FiniteDimensional ℂ (vnaInter P₂ N₂.commutant).toStarSubalgebra] :
    Module.finrank ℂ (Subalgebra.center ℂ
        (vnaInter (vnaTens b₁ b₂ P₁ P₂) (vnaTens b₁ b₂ N₁
          N₂).commutant).toStarSubalgebra.toSubalgebra) =
      Module.finrank ℂ (Subalgebra.center ℂ (vnaInter P₁
        N₁.commutant).toStarSubalgebra.toSubalgebra) *
        Module.finrank ℂ (Subalgebra.center ℂ (vnaInter P₂
          N₂.commutant).toStarSubalgebra.toSubalgebra) ∧
    ((∀ x ∈ vnaInter P₁ N₁.commutant, ∃ c : ℂ, x = c • 1) →
     (∀ y ∈ vnaInter P₂ N₂.commutant, ∃ c : ℂ, y = c • 1) →
     ∀ Z ∈ vnaInter (vnaTens b₁ b₂ P₁ P₂) (vnaTens b₁ b₂ N₁ N₂).commutant,
       ∃ c : ℂ, Z = c • 1) := by
  let A₁ := vnaInter P₁ N₁.commutant
  let A₂ := vnaInter P₂ N₂.commutant
  let A := vnaInter (vnaTens b₁ b₂ P₁ P₂) (vnaTens b₁ b₂ N₁ N₂).commutant
  have hmemA := vnaTens_relComm_mul_mem b₁ b₂ N₁ P₁ N₂ P₂
  let e₁ := Module.finBasis ℂ A₁.toStarSubalgebra
  let e₂ := Module.finBasis ℂ A₂.toStarSubalgebra
  have hdecomp := vnaTens_relComm_decomp b₁ b₂ N₁ P₁ N₂ P₂ e₁
  have hfd : FiniteDimensional ℂ A.toStarSubalgebra := by
    classical
    let g : Fin (Module.finrank ℂ A₁.toStarSubalgebra) ×
        Fin (Module.finrank ℂ A₂.toStarSubalgebra) → A.toStarSubalgebra :=
      fun p => ⟨ampL b₁ (e₁ p.1).1 * ampR b₂ (e₂ p.2).1, hmemA (e₁ p.1) (e₂ p.2)⟩
    refine Module.Finite.of_fg_top ⟨Finset.univ.image g, le_antisymm le_top fun Z _ => ?_⟩
    obtain ⟨S, hSZ⟩ := hdecomp Z
    have heq : Z = ∑ p, e₂.repr (S p.1) p.2 • g p := Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum, Fintype.sum_prod_type, hSZ]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hSr : (S r).1 = ∑ s, e₂.repr (S r) s • (e₂ s).1 := by
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using
          congrArg Subtype.val (e₂.sum_repr (S r)).symm
      rw [hSr, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [SetLike.val_smul, map_smul, mul_smul_comm])
    rw [heq]; exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem g (Finset.mem_univ p))))
  have : FiniteDimensional ℂ A.toStarSubalgebra := hfd
  refine ⟨?_, fun hs1 hs2 Z hZ => ?_⟩
  · exact vnaTens_centerDim_of_decomp b₁ b₂ A₁ A₂ A hmemA e₁ hdecomp
  · obtain ⟨S, hSZ⟩ := hdecomp ⟨Z, hZ⟩
    have h1 : ∀ r, ∃ z : ℂ, ampL (ι₂ := ι₂) b₁ (e₁ r).1 * ampR (ι₁ := ι₁) b₂ (S r).1 = z • 1 :=
      fun r => by
        obtain ⟨z₁, hz₁⟩ := hs1 (e₁ r).1 (e₁ r).2
        obtain ⟨z₂, hz₂⟩ := hs2 (S r).1 (S r).2
        exact ⟨z₁ * z₂, by rw [hz₁, hz₂, map_smul, map_smul, map_one, map_one,
          smul_mul_smul_comm, one_mul]⟩
    choose z hz using h1
    exact ⟨∑ r, z r, hSZ.trans ((Finset.sum_congr rfl fun r _ => hz r).trans Finset.sum_smul.symm)⟩

private theorem vnaTens_isFactor {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    (h₁ : IsFactor M₁) (h₂ : IsFactor M₂) : IsFactor (vnaTens b₁ b₂ M₁ M₂) := by
  have hfd : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {A : VonNeumannAlgebra H}, (∀ x ∈ A, ∃ z : ℂ, x = z • 1) →
      FiniteDimensional ℂ A.toStarSubalgebra := fun {H} _ _ _ {A} hsc =>
    Module.Finite.of_fg_top ⟨{1}, le_antisymm le_top fun x _ => by
      obtain ⟨z, hz⟩ := hsc x.1 x.2
      rw [show x = z • (1 : A.toStarSubalgebra) from Subtype.ext hz]
      exact Submodule.smul_mem _ z (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_singleton_self _)))⟩
  have := hfd (A := vnaInter M₁ M₁.commutant) fun x hx => h₁.2 x hx.1 hx.2
  have := hfd (A := vnaInter M₂ M₂.commutant) fun y hy => h₂.2 y hy.1 hy.2
  have := h₁.1; have := h₂.1
  obtain ⟨u₁, hu₁⟩ := exists_ne (0 : H₁); obtain ⟨u₂, hu₂⟩ := exists_ne (0 : H₂)
  exact ⟨⟨⟨pureTens b₁ b₂ u₁ u₂, 0, fun h => by
    have := congrArg norm h; rw [pureTens_norm, norm_zero, mul_eq_zero] at this
    exact this.elim (hu₁ ∘ norm_eq_zero.mp) (hu₂ ∘ norm_eq_zero.mp)⟩⟩,
    fun Z hZ hZc => (vnaTens_relComm_finDim b₁ b₂ M₁ M₁ M₂ M₂).2
      (fun x hx => h₁.2 x hx.1 hx.2) (fun y hy => h₂.2 y hy.1 hy.2) Z ⟨hZ, hZc⟩⟩

private theorem cartesian_decomp {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} {x : H →L[ℂ] H} (hx : x ∈ M) :
    ∃ (xr xi : H →L[ℂ] H), xr ∈ M ∧ xi ∈ M ∧ IsSelfAdjoint xr ∧ IsSelfAdjoint xi ∧
      x = xr + Complex.I • xi :=
  ⟨(1 / 2 : ℂ) • (x + star x), (-(Complex.I / 2) : ℂ) • (x - star x),
    M.toStarSubalgebra.smul_mem (M.add_mem hx (M.star_mem' hx)) _,
    M.toStarSubalgebra.smul_mem (M.sub_mem hx (M.star_mem' hx)) _,
    by rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm,
        show star (1 / 2 : ℂ) = 1 / 2 by
          rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]; simp],
    by rw [IsSelfAdjoint, star_smul, star_sub, star_star,
        show star (-(Complex.I / 2)) = Complex.I / 2 by
          rw [star_neg, star_div₀, Complex.star_def, Complex.conj_I, map_ofNat]; ring,
        ← neg_sub, smul_neg, neg_smul],
    by rw [smul_smul, show Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) by
        linear_combination -(1 / 2 : ℂ) * Complex.I_sq]; module⟩

private theorem exists_sqrt_cyclic_vec {K V : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (Q : VonNeumannAlgebra K) (ιV : V →L[ℂ] K) (B : V →L[ℂ] V) (hBpos : B.IsPositive)
    (e₁ : V) (res : Q.toStarSubalgebra → V →L[ℂ] V)
    (hres : ∀ x v, ιV (res x v) = x.1 (ιV v))
    (hι : ∀ u v, inner ℂ (ιV u) (ιV v) = inner ℂ u v)
    (hBc : ∀ x, Commute B (res x)) :
    ∃ η : K, ∀ x : Q.toStarSubalgebra, inner ℂ e₁ (B (res x e₁)) = inner ℂ η (x.1 η) := by
  have hBsa : IsSelfAdjoint B := hBpos.isSelfAdjoint
  let C : V →L[ℂ] V := cfc Real.sqrt B
  have hCsa : IsSelfAdjoint C := (cfc_isPositive_of_nonneg hBsa Real.continuous_sqrt
    fun r _ => Real.sqrt_nonneg r).isSelfAdjoint
  have hC2 : C * C = B := by
    rw [← cfc_mul_eq B hBsa Real.continuous_sqrt Real.continuous_sqrt,
      show cfc (fun r => Real.sqrt r * Real.sqrt r) B = cfc (fun r : ℝ => r) B from
        cfc_congr (a := B) fun r hr => Real.mul_self_sqrt (spectrum_real_nonneg_of_isPositive hBpos
          r hr),
      cfc_id' (ha := hBsa) ℝ B]
  refine ⟨ιV (C e₁), fun x => ?_⟩
  rw [← hres x (C e₁), hι, show res x (C e₁) = C (res x e₁) from
      congrArg (· e₁) ((hBc x).cfc_real Real.sqrt).eq.symm,
    ← hC2, show (C * C) (res x e₁) = C (C (res x e₁)) from rfl,
    ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    hCsa.star_eq]

private theorem trace_add_smul {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {Q : VonNeumannAlgebra K} (τ : NormalFaithfulTracialState Q) :
    (∀ a b, τ.toFun (a + b) = τ.toFun a + τ.toFun b) ∧
    (∀ (z : ℂ) a, τ.toFun (z • a) = z * τ.toFun a) :=
  ⟨fun a b => τ.toFun.map_add' a b, fun z a => τ.toFun.map_smul' z a⟩

theorem trace_sum {K ι : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {Q : VonNeumannAlgebra K} (τ : NormalFaithfulTracialState Q)
    (s : Finset ι) (f : ι → Q.toStarSubalgebra) :
    τ.toFun (∑ i ∈ s, f i) = ∑ i ∈ s, τ.toFun (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact map_zero τ.toFun
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, (trace_add_smul τ).1, ih]

private theorem trace_bilin {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {Q : VonNeumannAlgebra K} (τ : NormalFaithfulTracialState Q)
    (l r : Q.toStarSubalgebra) :
    (∀ a b, τ.toFun (l * (a + b) * r) = τ.toFun (l * a * r) + τ.toFun (l * b * r)) ∧
    (∀ (z : ℂ) (a : Q.toStarSubalgebra),
      τ.toFun (l * ⟨z • a.1, Q.toStarSubalgebra.smul_mem a.2 z⟩ * r) =
        z * τ.toFun (l * a * r)) :=
  ⟨fun a b => by rw [mul_add, add_mul, (trace_add_smul τ).1],
   fun z a => by
       change τ.toFun (l * (z • a) * r) = _
       rw [mul_smul_comm, smul_mul_assoc, (trace_add_smul τ).2]⟩

private theorem exists_vec_of_dom {K : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Q : VonNeumannAlgebra K) (τ : NormalFaithfulTracialState Q)
    (q : K →L[ℂ] K) (hqQ : q ∈ Q) (hqsa : IsSelfAdjoint q) (ξ : K)
    (hξ : ∀ a (ha : a ∈ Q), a.IsPositive →
      (τ.toFun ⟨q * a * q, Q.mul_mem (Q.mul_mem hqQ ha) hqQ⟩).re ≤ (inner ℂ ξ (a ξ)).re) :
    ∃ η : K, ∀ x : Q.toStarSubalgebra,
      τ.toFun ⟨q * x.1 * q, Q.mul_mem (Q.mul_mem hqQ x.2) hqQ⟩ = inner ℂ η (x.1 η) := by
  let qS : Q.toStarSubalgebra := ⟨q, hqQ⟩
  have hqSsa : star qS = qS := Subtype.ext hqsa.star_eq
  let V₀ : Submodule ℂ K :=
    { carrier := {u | ∃ x : Q.toStarSubalgebra, u = x.1 ξ}
      add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, by simp⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by rintro z _ ⟨x, rfl⟩; exact ⟨z • x, by simp⟩ }
  let V := V₀.topologicalClosure
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure V₀).completeSpace_coe
  let emb : Q.toStarSubalgebra → V := fun x =>
    ⟨x.1 ξ, Submodule.le_topologicalClosure V₀ (show x.1 ξ ∈ V₀ from ⟨x, rfl⟩)⟩
  let D : Submodule ℂ V :=
    { carrier := Set.range emb
      add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, rfl⟩
      zero_mem' := ⟨0, Subtype.ext (by simp [emb])⟩
      smul_mem' := by rintro z _ ⟨x, rfl⟩; exact ⟨z • x, rfl⟩ }
  have hdD : Dense (D : Set V) := fun v => Metric.mem_closure_iff.mpr fun ε hε =>
    let ⟨_, ⟨x, rfl⟩, h⟩ := Metric.mem_closure_iff.mp v.2 ε hε; ⟨emb x, ⟨x, rfl⟩, h⟩
  have hcs : ∀ x y : Q.toStarSubalgebra,
      ‖τ.toFun (qS * star x * y * qS)‖ ≤ ‖emb x‖ * ‖emb y‖ := fun x y => by
    have hc := trace_cauchy_schwarz τ (x * qS) (y * qS)
    rw [show star (x * qS) * (y * qS) = qS * star x * y * qS by
      rw [star_mul, hqSsa]; simp [mul_assoc]] at hc
    have hle : ∀ w : Q.toStarSubalgebra,
        (τ.toFun (star (w * qS) * (w * qS))).re ≤ ‖emb w‖ ^ 2 := fun w => by
      have hw' : star (w * qS) * (w * qS) = ⟨q * (star w.1 * w.1) * q,
          Q.mul_mem (Q.mul_mem hqQ (Q.mul_mem (Q.star_mem' w.2) w.2)) hqQ⟩ :=
        Subtype.ext (by rw [star_mul, hqSsa]; simp only [MulMemClass.coe_mul, mul_assoc]; rfl)
      have h1 : (τ.toFun (star (w * qS) * (w * qS))).re ≤ (inner ℂ ξ ((star w.1 * w.1) ξ)).re := by
        rw [hw']; exact hξ (star w.1 * w.1) (Q.mul_mem (Q.star_mem' w.2) w.2)
          (isPositive_star_mul_self w.1)
      exact h1.trans_eq (by
        change (inner ℂ ξ ((star w.1) (w.1 ξ))).re = ‖w.1 ξ‖ ^ 2
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          inner_self_re_eq_norm_sq])
    refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
    rw [← sq, ← sq, mul_pow]; exact hc.trans (mul_le_mul (hle x) (hle y)
      (τ.map_star_mul_self_nonneg _).1 (sq_nonneg _))
  have hlin : ∀ u : V, ∃ φ : V →L[ℂ] ℂ, ‖φ‖ ≤ ‖u‖ ∧
      (∀ y, u = emb y → ∀ x, φ (emb x) = τ.toFun (qS * star y * x * qS)) := fun u => by
    by_cases hu : u ∈ D
    · obtain ⟨y, rfl⟩ := hu
      have hwd : ∀ a c, emb a = emb c → τ.toFun (qS * star y * a * qS) =
          τ.toFun (qS * star y * c * qS) := fun a c h => sub_eq_zero.mp (norm_eq_zero.mp
        (le_antisymm (by rw [← trace_sub τ, show qS * star y * a * qS - qS * star y * c * qS =
            qS * star y * (a - c) * qS by simp only [mul_sub, sub_mul]]
                         exact (hcs y (a - c)).trans (by
                           have : emb (a - c) = 0 := sub_eq_zero.mpr h
                           rw [this, norm_zero, mul_zero])) (norm_nonneg _)))
      have hbd0 : ∀ v : D, ‖τ.toFun (qS * star y * v.2.choose * qS)‖ ≤ ‖emb y‖ * ‖v‖ := fun v => by
        have hv : ‖emb v.2.choose‖ = ‖v‖ := congrArg (fun u : V => ‖u‖) v.2.choose_spec
        simpa only [hv] using hcs y v.2.choose
      let φ₀ : D →L[ℂ] ℂ := LinearMap.mkContinuous
        ⟨⟨fun v => τ.toFun (qS * star y * v.2.choose * qS), fun a c =>
          (hwd (a + c).2.choose (a.2.choose + c.2.choose) (Subtype.ext (by
            have h1 : (a + c).2.choose.1 ξ = a.1.1 + c.1.1 :=
              congrArg Subtype.val (a + c).2.choose_spec
            have h2 : a.2.choose.1 ξ = a.1.1 := congrArg Subtype.val a.2.choose_spec
            have h3 : c.2.choose.1 ξ = c.1.1 := congrArg Subtype.val c.2.choose_spec
            change (a + c).2.choose.1 ξ = (a.2.choose.1 + c.2.choose.1) ξ
            rw [add_apply, h1, h2, h3]))).trans
            (by rw [mul_add, add_mul, (trace_add_smul τ).1])⟩,
          fun z a => (hwd (z • a).2.choose
            ⟨z • a.2.choose.1, Q.toStarSubalgebra.smul_mem a.2.choose.2 z⟩ (Subtype.ext (by
              have h1 : (z • a).2.choose.1 ξ = z • a.1.1 :=
                congrArg Subtype.val (z • a).2.choose_spec
              have h2 : a.2.choose.1 ξ = a.1.1 := congrArg Subtype.val a.2.choose_spec
              change (z • a).2.choose.1 ξ = (z • a.2.choose.1) ξ
              rw [smul_apply, h1, h2]))).trans
            ((trace_bilin τ (qS * star y) qS).2 z a.2.choose)⟩
        ‖emb y‖ hbd0
      obtain ⟨φ, hφ, hφn⟩ := extend_from_dense_submodule D hdD φ₀ (norm_nonneg _) hbd0
      refine ⟨φ, hφn, fun y' hy' x => ?_⟩
      have hx := (hφ ⟨emb x, x, rfl⟩).trans (hwd _ x (⟨emb x, x, rfl⟩ : D).2.choose_spec)
      refine hx.trans (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))))
      rw [← map_sub, show qS * star y * x * qS - qS * star y' * x * qS =
        qS * star (y - y') * x * qS by simp [star_sub, mul_sub, sub_mul]]
      exact (hcs (y - y') x).trans (by
        have : emb (y - y') = 0 := sub_eq_zero.mpr hy'; rw [this, norm_zero, zero_mul])
    · exact ⟨0, ContinuousLinearMap.opNorm_le_bound 0 (norm_nonneg u.1)
        fun w => by change ‖(0 : ℂ)‖ ≤ ‖u.1‖ * ‖w‖; rw [norm_zero]; positivity,
        fun y hy => absurd (hy ▸ ⟨y, rfl⟩) hu⟩
  have hB0 : ∃ B₀ : D →L[ℂ] V, (∀ v : D, ‖B₀ v‖ ≤ 1 * ‖v.1‖) ∧
      ∀ x y, inner ℂ (emb x) (B₀ ⟨emb y, y, rfl⟩) = τ.toFun (qS * star x * y * qS) := by
    have hv : ∀ v : D, ∃ w : V, ‖w‖ ≤ ‖v.1‖ ∧
        ∀ x, inner ℂ (emb x) w = τ.toFun (qS * star x * v.2.choose * qS) := fun v => by
      obtain ⟨φ, hφn, hφ⟩ := hlin v.1
      obtain ⟨w, hw⟩ := riesz_rep φ
      refine ⟨w, by
        by_cases h0 : w = 0
        · simp [h0]
        · refine le_of_mul_le_mul_left (a := ‖w‖) ?_ (norm_pos_iff.mpr h0)
          have hw2 : ‖w‖ * ‖w‖ = ‖φ w‖ := by
            rw [← sq, ← norm_star (φ w), ← hw w, inner_self_eq_norm_sq_to_K]
            change ‖w‖ ^ 2 = ‖((‖w‖ : ℂ) ^ 2)‖
            rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w)]
          rw [hw2]
          exact (φ.le_opNorm w).trans (by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left hφn (norm_nonneg w)),
        fun x => by
          have h1 : inner ℂ (emb x) w = star (τ.toFun (qS * star v.2.choose * x * qS)) := by
            rw [hw (emb x), hφ v.2.choose v.2.choose_spec.symm x]
          exact h1.trans ((trace_map_star τ _).symm.trans
            (congrArg τ.toFun (show star (qS * star v.2.choose * x * qS) = qS * star x *
              v.2.choose * qS by
              rw [star_mul, star_mul, star_mul, star_star, hqSsa, mul_assoc, mul_assoc])))⟩
    choose w hwn hw using hv
    have heq : ∀ u₁ u₂ : V, (∀ x, inner ℂ (emb x) u₁ = inner ℂ (emb x) u₂) → u₁ = u₂ :=
      fun u₁ u₂ h => ext_inner_left ℂ fun v => closure_minimal
        (by rintro _ ⟨x, rfl⟩; exact h x)
        (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
        (hdD v)
    have hwy : ∀ (v : D) y, v.1 = emb y → ∀ x, inner ℂ (emb x) (w v) =
        τ.toFun (qS * star x * y * qS) := fun v y hy x => (hw v x).trans
      (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by
        rw [← map_sub, show qS * star x * v.2.choose * qS - qS * star x * y * qS =
          qS * star x * (v.2.choose - y) * qS by simp only [mul_sub, sub_mul]]
        exact (hcs x (v.2.choose - y)).trans (by
          have : emb (v.2.choose - y) = 0 := sub_eq_zero.mpr (v.2.choose_spec.trans hy)
          rw [this, norm_zero, mul_zero])) (norm_nonneg _))))
    have hadd : ∀ a c : D, w (a + c) = w a + w c := fun a c => heq _ _ fun x => by
      have hac : (a + c : D).1 = emb (a.2.choose + c.2.choose) := Subtype.ext (by
        have h2 : a.2.choose.1 ξ = a.1.1 := congrArg Subtype.val a.2.choose_spec
        have h3 : c.2.choose.1 ξ = c.1.1 := congrArg Subtype.val c.2.choose_spec
        change a.1.1 + c.1.1 = (a.2.choose.1 + c.2.choose.1) ξ; rw [add_apply, h2, h3])
      exact (hwy (a + c) (a.2.choose + c.2.choose) hac x).trans
        (((trace_bilin τ (qS * star x) qS).1 a.2.choose c.2.choose).trans
          ((congrArg₂ (· + ·) (hw a x).symm (hw c x).symm).trans
            (inner_add_right (𝕜 := ℂ) (emb x) (w a) (w c)).symm))
    have hsm : ∀ (z : ℂ) (a : D), w (z • a) = z • w a := fun z a => heq _ _ fun x => by
      let za : Q.toStarSubalgebra := ⟨z • a.2.choose.1, Q.toStarSubalgebra.smul_mem a.2.choose.2 z⟩
      have hza : (z • a : D).1 = emb za := Subtype.ext (by
        have h2 : a.2.choose.1 ξ = a.1.1 := congrArg Subtype.val a.2.choose_spec
        change z • a.1.1 = (z • a.2.choose.1) ξ; rw [smul_apply, h2])
      exact (hwy (z • a) za hza x).trans
        (((trace_bilin τ (qS * star x) qS).2 z a.2.choose).trans
          ((congrArg (z * ·) (hw a x).symm).trans (inner_smul_right (𝕜 := ℂ) (emb x) (w a) z).symm))
    have hbd1 : ∀ v : D, ‖w v‖ ≤ 1 * ‖v‖ := fun v => by rw [one_mul]; exact hwn v
    exact ⟨LinearMap.mkContinuous ⟨⟨w, hadd⟩, hsm⟩ 1 hbd1,
      hbd1, fun x y => hwy ⟨emb y, y, rfl⟩ y rfl x⟩
  obtain ⟨B₀, hB₀n, hB₀⟩ := hB0
  obtain ⟨B, hB, _⟩ := extend_from_dense_submodule D hdD B₀ zero_le_one hB₀n
  have hBin : ∀ x y, inner ℂ (emb x) (B (emb y)) = τ.toFun (qS * star x * y * qS) :=
    fun x y => by rw [hB ⟨emb y, y, rfl⟩, hB₀]
  have hBsa : IsSelfAdjoint B := ContinuousLinearMap.ext fun v₂ => ext_inner_left ℂ fun v₁ =>
    closure_minimal (fun _ hx => by
      rcases hx with ⟨x, rfl⟩
      refine closure_minimal (fun _ hy => ?_)
        (isClosed_eq (continuous_const.inner (star B).continuous)
          (continuous_const.inner B.continuous)) (hdD v₂)
      rcases hy with ⟨y, rfl⟩
      change inner ℂ (emb x) ((star B) (emb y)) = inner ℂ (emb x) (B (emb y))
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        ← inner_conj_symm (B _), hBin, hBin]
      have htm := trace_map_star τ (qS * star y * x * qS)
      have hst : star (qS * star y * x * qS) = qS * star x * y * qS := by
        simp only [star_mul, star_star, hqSsa, mul_assoc]
      rw [hst] at htm; exact htm.symm)
      (isClosed_eq (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)) (hdD v₁)
  have hBpos : B.IsPositive := isPositive_iff_selfAdjoint_and_re.mpr ⟨hBsa, fun v =>
    closure_minimal (by rintro _ ⟨x, rfl⟩; change 0 ≤ (inner ℂ (emb x) (B (emb x))).re
                        rw [hBin, show qS * star x * x * qS =
      star (x * qS) * (x * qS) by rw [star_mul, hqSsa]; simp [mul_assoc]]
                        exact (τ.map_star_mul_self_nonneg _).1)
      (isClosed_le continuous_const (Complex.continuous_re.comp
        (continuous_id.inner B.continuous))) (hdD v)⟩
  let res : Q.toStarSubalgebra → V →L[ℂ] V := fun x => LinearMap.mkContinuous
    ⟨⟨fun v => ⟨x.1 v.1, closure_minimal (fun _ h => by
        rcases h with ⟨y, rfl⟩; exact (emb (x * y)).2)
      ((Submodule.isClosed_topologicalClosure V₀).preimage x.1.continuous) v.2⟩,
      fun a c => Subtype.ext (map_add x.1 a.1 c.1)⟩, fun z a => Subtype.ext (map_smul x.1 z a.1)⟩
    ‖x.1‖ (fun v => x.1.le_opNorm v.1)
  have hBc : ∀ x, Commute B (res x) := fun x => ContinuousLinearMap.ext fun v₂ =>
    ext_inner_left ℂ fun v₁ => closure_minimal (fun _ hw => by
      rcases hw with ⟨w, rfl⟩
      refine closure_minimal (fun _ hy => ?_)
        (isClosed_eq (continuous_const.inner (B * res x).continuous)
          (continuous_const.inner (res x * B).continuous)) (hdD v₂)
      rcases hy with ⟨y, rfl⟩
      change inner ℂ (emb w) (B (emb (x * y))) = inner ℂ (w.1 ξ) (x.1 (B (emb y)).1)
      rw [← ContinuousLinearMap.adjoint_inner_left x.1, ← ContinuousLinearMap.star_eq_adjoint,
        show inner ℂ ((star x.1) (w.1 ξ)) (B (emb y)).1 = inner ℂ (emb (star x * w)) (B (emb y))
          from rfl, hBin, hBin]; simp only [star_mul, star_star, mul_assoc])
      (isClosed_eq (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)) (hdD v₁)
  obtain ⟨η, hη⟩ := exists_sqrt_cyclic_vec Q V.subtypeL B hBpos (emb 1) res
    (fun _ _ => rfl) (fun _ _ => rfl) hBc
  refine ⟨η, fun x => (Eq.trans ?_ (hBin 1 x).symm).trans (hη x)⟩
  congr 1; exact Subtype.ext (by simp only [MulMemClass.coe_mul, star_one, mul_one]; rfl)

private theorem trace_dom_partition {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (Q : VonNeumannAlgebra K) (τ : NormalFaithfulTracialState Q) :
    ∃ S : Set (K →L[ℂ] K),
      (∀ q ∈ S, ∃ hq : q ∈ Q, q ≠ 0 ∧ IsSelfAdjoint q ∧ q * q = q ∧
        ∃ ξ : K, ∀ a (ha : a ∈ Q), a.IsPositive →
          (τ.toFun ⟨q * a * q, Q.mul_mem (Q.mul_mem hq ha) hq⟩).re ≤ (inner ℂ ξ (a ξ)).re) ∧
      (∀ ξ : K, Filter.Tendsto (fun F : Finset S => (∑ q ∈ F, (q : K →L[ℂ] K)) ξ)
        Filter.atTop (nhds ξ)) := by
  let Dom (S : Set (K →L[ℂ] K)) : Prop :=
    (∀ q ∈ S, ∃ hq : q ∈ Q, q ≠ 0 ∧ IsSelfAdjoint q ∧ q * q = q ∧
      ∃ ξ : K, ∀ (a : K →L[ℂ] K) (ha : a ∈ Q), a.IsPositive →
        (τ.toFun ⟨q * a * q, Q.mul_mem (Q.mul_mem hq ha) hq⟩).re ≤ (inner ℂ ξ (a ξ)).re) ∧
    (∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ → q₁ * q₂ = 0)
  obtain ⟨S, hSd, hSm⟩ := zorn_subset {S | Dom S} fun C hC hch =>
    ⟨⋃₀ C, ⟨fun q ⟨T, hT, hq⟩ => (hC hT).1 q hq, fun q₁ ⟨T₁, h1, hq₁⟩ q₂ ⟨T₂, h2, hq₂⟩ h =>
      (hch.total h1 h2).elim (fun hle => (hC h2).2 q₁ (hle hq₁) q₂ hq₂ h)
        (fun hle => (hC h1).2 q₁ hq₁ q₂ (hle hq₂) h)⟩, fun _ => Set.subset_sUnion_of_mem⟩
  obtain ⟨P, hPQ, hPsa, hPid, hPge, hPlim⟩ := orthogonal_proj_sum_tendsto Q S
    (fun q hq => ⟨(hSd.1 q hq).choose, (hSd.1 q hq).choose_spec.2.1,
      (hSd.1 q hq).choose_spec.2.2.1⟩) hSd.2
  have hP1 : P = 1 := by
    by_contra hne
    obtain ⟨q, hqQ, hq0, hqsa, hqid, hpq, hqp, hdom⟩ := trace_exists_dom_subproj Q τ (1 - P)
      (Q.sub_mem Q.one_mem hPQ) (sub_ne_zero.mpr (Ne.symm hne)) ((IsSelfAdjoint.one _).sub hPsa)
      (by rw [sub_mul, one_mul, mul_sub, mul_one, hPid]; abel)
    have hSq : ∀ r ∈ S, r * q = 0 ∧ q * r = 0 := fun r hr =>
      ⟨by rw [← hpq, ← mul_assoc, mul_sub, mul_one, (hPge r hr).2, sub_self, zero_mul],
       by rw [← hqp, mul_assoc, sub_mul, one_mul, (hPge r hr).1, sub_self, mul_zero]⟩
    have hmem : q ∈ S := hSm ⟨fun t ht => ht.elim (· ▸ ⟨hqQ, hq0, hqsa, hqid, hdom⟩) (hSd.1 t),
      fun t₁ h1 t₂ h2 h => h1.elim (fun e1 => h2.elim (fun e2 => absurd (e1.trans e2.symm) h)
        fun h2 => e1 ▸ (hSq t₂ h2).2) fun h1 => h2.elim (fun e2 => e2 ▸ (hSq t₁ h1).1)
        fun h2 => hSd.2 t₁ h1 t₂ h2 h⟩ (Set.subset_insert q S) (Set.mem_insert q S)
    exact hq0 (by rw [← hqid, (hSq q hmem).1])
  exact ⟨S, hSd.1, fun ξ => by simpa only [hP1, one_apply_eq_self] using hPlim ξ⟩

private theorem trace_vec_hasSum_of_pos {K α : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Q : VonNeumannAlgebra K) (τ : NormalFaithfulTracialState Q)
    (p : α → K →L[ℂ] K) (hpQ : ∀ i, p i ∈ Q) (hpsa : ∀ i, IsSelfAdjoint (p i))
    (hpid : ∀ i, p i * p i = p i)
    (hPlim : ∀ ξ : K, Filter.Tendsto (fun F : Finset α => (∑ i ∈ F, p i) ξ) Filter.atTop (nhds ξ))
    (η : α → K)
    (hη : ∀ i (x : Q.toStarSubalgebra),
      τ.toFun ⟨p i * x.1 * p i, Q.mul_mem (Q.mul_mem (hpQ i) x.2) (hpQ i)⟩ =
        inner ℂ (η i) (x.1 (η i)))
    (x : Q.toStarSubalgebra) (hx : x.1.IsPositive) :
    HasSum (fun i => inner ℂ (η i) (x.1 (η i))) (τ.toFun x) := by
  let fS : Finset α → Q.toStarSubalgebra := fun F => ∑ i ∈ F, ⟨p i, hpQ i⟩
  have hfv : ∀ F, (fS F).1 = ∑ i ∈ F, p i := fun F => by
    dsimp only [fS]; rw [AddSubmonoidClass.coe_finsetSum]
  obtain ⟨s, hsQ, hssa, hssq⟩ := isPositive_exists_sqrt_mem Q x.2 hx
  let sS : Q.toStarSubalgebra := ⟨s, hsQ⟩
  have htn := τ.normal (fun F => sS * fS F * sS) x
    (fun F => by
      change star (s * (fS F).1 * s) = _
      rw [star_mul, star_mul, hssa.star_eq, show star (fS F).1 = (fS F).1 by
        rw [hfv, star_sum]
        exact Finset.sum_congr rfl fun i _ => (hpsa i).star_eq, ← mul_assoc]; rfl)
    (fun F G hFG => by
      classical
      rw [show (sS * fS G * sS).1 - (sS * fS F * sS).1 = star s * (∑ i ∈ G \ F, p i) * s by
        change s * (fS G).1 * s - s * (fS F).1 * s = _
        rw [hssa.star_eq, hfv, hfv, ← Finset.sum_sdiff hFG, mul_add, add_mul, add_sub_cancel_right]]
      exact isPositive_conj (Finset.sum_induction _ ContinuousLinearMap.IsPositive
        (fun _ _ a b => a.add b) ContinuousLinearMap.isPositive_zero
        fun i _ => (isPositive_proj_compl (hpsa i) (hpid i)).1) s)
    (fun u => by
      have h1 : Filter.Tendsto (fun F : Finset α => s ((∑ i ∈ F, p i) (s u)))
          Filter.atTop (nhds (s (s u))) := (s.continuous.tendsto _).comp (hPlim (s u))
      rw [show s (s u) = x.1 u by rw [hssq]; rfl] at h1
      exact h1.congr fun F => by change s ((∑ i ∈ F, p i) _) = s ((fS F).1 _); rw [hfv]; rfl)
  change Filter.Tendsto _ Filter.atTop _
  refine htn.congr fun F => ?_
  dsimp only [fS]; rw [Finset.mul_sum, Finset.sum_mul, trace_sum τ F]
  refine Finset.sum_congr rfl fun i _ => ?_
  let qS : Q.toStarSubalgebra := ⟨p i, hpQ i⟩
  rw [← hη i x]; change τ.toFun (sS * qS * sS) = τ.toFun (qS * x * qS)
  have h1 := τ.map_mul_comm (sS * qS) sS
  rw [← mul_assoc, show sS * sS = x from Subtype.ext hssq.symm] at h1
  have h2 := τ.map_mul_comm (qS * x) qS
  rw [← mul_assoc, show qS * qS = qS from Subtype.ext (hpid i)] at h2
  exact h1.trans ((τ.map_mul_comm x qS).trans h2.symm)

private theorem summable_norm_sq_of_hasSum_one {K α : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (η : α → K) {c : ℂ}
    (h : HasSum (fun i => inner ℂ (η i) ((1 : K →L[ℂ] K) (η i))) c) :
    Summable fun i => ‖η i‖ ^ 2 :=
  (Complex.reCLM.summable h.summable).congr fun i => inner_self_re_eq_norm_sq (η i)

private theorem selfAdjoint_pos_shift {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {T : K →L[ℂ] K} (hT : IsSelfAdjoint T) :
    ((‖T‖ : ℂ) • (1 : K →L[ℂ] K)).IsPositive ∧
    ((‖T‖ : ℂ) • (1 : K →L[ℂ] K) + T).IsPositive := by
  have h1 : ((‖T‖ : ℂ) • (1 : K →L[ℂ] K)).IsPositive := by
    rw [← real_smul_eq]; exact isPositive_real_smul_one (norm_nonneg T)
  refine ⟨h1, isPositive_iff_selfAdjoint_and_re.mpr ⟨h1.isSelfAdjoint.add hT, fun u => ?_⟩⟩
  rw [add_apply, smul_apply, one_apply_eq_self, inner_add_right, inner_smul_right, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      inner_self_re_eq_norm_sq]
  have hb : ‖inner ℂ u (T u)‖ ≤ ‖T‖ * ‖u‖ ^ 2 := (norm_inner_le_norm u (T u)).trans
    (by have := mul_le_mul_of_nonneg_left (T.le_opNorm u) (norm_nonneg u); nlinarith)
  linarith [(abs_le.mp ((Complex.abs_re_le_norm (inner ℂ u (T u))).trans hb)).1]

private theorem trace_vec_sum {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (Q : VonNeumannAlgebra K) (τ : NormalFaithfulTracialState Q) :
    ∃ (α : Type) (η : α → K), Summable (fun i => ‖η i‖ ^ 2) ∧
      ∀ x : Q.toStarSubalgebra, Summable (fun i => inner ℂ (η i) (x.1 (η i))) ∧
        τ.toFun x = ∑' i, inner ℂ (η i) (x.1 (η i)) := by
  obtain ⟨S, hSd1, hPlim⟩ := trace_dom_partition Q τ
  have hη : ∀ q : S, ∃ η : K, ∀ x : Q.toStarSubalgebra,
      τ.toFun ⟨q.1 * x.1 * q.1, Q.mul_mem (Q.mul_mem (hSd1 q.1 q.2).choose x.2)
        (hSd1 q.1 q.2).choose⟩ = inner ℂ η (x.1 η) := fun q =>
    exists_vec_of_dom Q τ q.1 (hSd1 q.1 q.2).choose (hSd1 q.1 q.2).choose_spec.2.1
      (hSd1 q.1 q.2).choose_spec.2.2.2.choose (hSd1 q.1 q.2).choose_spec.2.2.2.choose_spec
  choose η hη using hη
  have hpos := trace_vec_hasSum_of_pos Q τ (fun q : S => q.1)
    (fun q => (hSd1 q.1 q.2).choose) (fun q => (hSd1 q.1 q.2).choose_spec.2.1)
    (fun q => (hSd1 q.1 q.2).choose_spec.2.2.1) hPlim η hη
  have hns : Summable fun q : S => ‖η q‖ ^ 2 :=
    summable_norm_sq_of_hasSum_one η (hpos 1 (by
      have h := isPositive_real_smul_one (H := K) zero_le_one; rwa [one_smul] at h))
  have hsum : ∀ T : K →L[ℂ] K, Summable fun q : S => inner ℂ (η q) (T (η q)) := fun T =>
    Summable.of_norm_bounded (hns.mul_left ‖T‖) fun q => (norm_inner_le_norm (η q) (T (η q))).trans
      (by
          rw [sq, ← mul_assoc, mul_comm ‖T‖, mul_assoc]
          exact mul_le_mul_of_nonneg_left (T.le_opNorm (η q)) (norm_nonneg (η q)))
  have hsa : ∀ y : Q.toStarSubalgebra, IsSelfAdjoint y.1 →
      τ.toFun y = ∑' q, inner ℂ (η q) (y.1 (η q)) := fun y hy => by
    let y₁ : Q.toStarSubalgebra := ⟨(‖y.1‖ : ℂ) • 1, Q.toStarSubalgebra.smul_mem Q.one_mem _⟩
    obtain ⟨hy₁, hy₂⟩ := selfAdjoint_pos_shift hy
    rw [show y = (y₁ + y) - y₁ from Subtype.ext (add_sub_cancel_left y₁.1 y.1).symm,
      trace_sub τ, ← (hpos (y₁ + y) hy₂).tsum_eq, ← (hpos y₁ hy₁).tsum_eq,
      ← (hsum (y₁ + y).1).tsum_sub (hsum y₁.1)]
    exact tsum_congr fun q => by rw [← inner_sub_right]; rfl
  refine ⟨S, η, hns, fun x => ⟨hsum x.1, ?_⟩⟩
  obtain ⟨xr, xi, hxrQ, hxiQ, hxr, hxi, hxd⟩ := cartesian_decomp x.2
  have hsmI : τ.toFun ⟨Complex.I • xi, Q.toStarSubalgebra.smul_mem hxiQ Complex.I⟩ =
      Complex.I * τ.toFun ⟨xi, hxiQ⟩ := (trace_add_smul τ).2 Complex.I ⟨xi, hxiQ⟩
  rw [show x = ⟨xr, hxrQ⟩ + ⟨Complex.I • xi, Q.toStarSubalgebra.smul_mem hxiQ Complex.I⟩ from
      Subtype.ext hxd, (trace_add_smul τ).1, hsmI, hsa ⟨xr, hxrQ⟩ hxr, hsa ⟨xi, hxiQ⟩ hxi,
    ← tsum_mul_left,
    ← (hsum xr).tsum_add ((hsum xi).mul_left Complex.I)]
  exact tsum_congr fun q => by
    change _ = inner ℂ (η q) (xr (η q) + Complex.I • xi (η q))
    rw [inner_add_right, inner_smul_right]

private theorem vec_sum_kaplansky_eq {K α : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {ζ : α → K} (hζ : Summable fun p => ‖ζ p‖ ^ 2)
    (A₀ : StarSubalgebra ℂ (K →L[ℂ] K)) (L₁ R₁ L₂ R₂ : K →L[ℂ] K)
    (hsum : ∀ T : K →L[ℂ] K, Summable fun p => inner ℂ (ζ p) (T (ζ p)))
    (hA₀ : ∀ a ∈ A₀, ∑' p, inner ℂ (ζ p) ((L₁ * a * R₁ - L₂ * a * R₂) (ζ p)) = 0)
    {M : VonNeumannAlgebra K} (hMA : M ≤ vonNeumannGenerate (A₀ : Set _))
    {Y : K →L[ℂ] K} (hY : Y ∈ M) :
    ∑' p, inner ℂ (ζ p) ((L₁ * Y * R₁ - L₂ * Y * R₂) (ζ p)) = 0 := by
  have hsa : ∀ X ∈ M, IsSelfAdjoint X →
      ∑' p, inner ℂ (ζ p) ((L₁ * X * R₁ - L₂ * X * R₂) (ζ p)) = 0 := fun X hX hXsa =>
    norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => by
      rw [zero_add]
      let B : ℝ := ‖X‖ + 1
      let C : ℝ := ‖L₁‖ + ‖L₂‖ + 1
      let Mbd : ℝ := 3 * B * C * (‖R₁‖ + ‖R₂‖ + 1) + 1
      classical
      obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp
        (Metric.tendsto_nhds.mp hζ.hasSum (ε / (2 * Mbd)) (by positivity))
      have htail : ∑' p : ↥((F : Set α)ᶜ), ‖ζ p.1‖ ^ 2 ≤ ε / (2 * Mbd) := by
        have hsc := hζ.sum_add_tsum_compl (s := F)
        have hd := hF F le_rfl; rw [Real.dist_eq, abs_lt] at hd; linarith
      let eF : Fin F.card ≃ F := F.equivFin.symm
      let K₂ : ℝ := (F.card : ℝ) * B * C * (∑ j, ‖ζ (eF j).1‖ + 1) + 1
      obtain ⟨c, hcA, hcn, hcv⟩ := kaplansky_approx_selfAdjoint A₀
        (real_smul_mem _ B⁻¹ (hMA hX))
        (by rw [real_smul_eq, IsSelfAdjoint, star_smul, hXsa.star_eq]; simp)
        (by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            exact inv_mul_le_one_of_le₀ (by dsimp [B]; linarith) (by positivity))
        (Fin.append (fun j => R₁ (ζ (eF j).1)) (fun j => R₂ (ζ (eF j).1)))
        (δ := ε / (2 * K₂)) (by positivity)
      let D := L₁ * (X - B • c) * R₁ - L₂ * (X - B • c) * R₂
      have heq : ∑' p, inner ℂ (ζ p) ((L₁ * X * R₁ - L₂ * X * R₂) (ζ p)) =
          ∑' p, inner ℂ (ζ p) (D (ζ p)) := by
        have ha : B • c ∈ A₀ := by rw [real_smul_eq]; exact A₀.smul_mem hcA _
        have hsub : ∀ p, inner ℂ (ζ p) (D (ζ p)) =
            inner ℂ (ζ p) ((L₁ * X * R₁ - L₂ * X * R₂) (ζ p)) -
            inner ℂ (ζ p) ((L₁ * (B • c) * R₁ - L₂ * (B • c) * R₂) (ζ p)) := fun p => by
          dsimp only [D]; simp only [mul_sub, sub_mul, sub_apply, inner_sub_right]; abel
        simp_rw [hsub]; rw [(hsum _).tsum_sub (hsum _), hA₀ _ ha, sub_zero]
      have hBpos : 0 < B := by dsimp [B]; positivity
      have hXc : ‖X - B • c‖ ≤ 3 * B := (norm_sub_le _ _).trans (by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hBpos)]
        have : ‖X‖ ≤ B := by dsimp [B]; linarith
        nlinarith [hcn])
      have hDn : ‖D‖ ≤ Mbd - 1 := (norm_sub_le _ _).trans (by
        have h1 := (ContinuousLinearMap.opNorm_comp_le _ R₁).trans
          (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.opNorm_comp_le L₁ _).trans
            (mul_le_mul_of_nonneg_left hXc (norm_nonneg _))) (norm_nonneg _))
        have h2 := (ContinuousLinearMap.opNorm_comp_le _ R₂).trans
          (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.opNorm_comp_le L₂ _).trans
            (mul_le_mul_of_nonneg_left hXc (norm_nonneg _))) (norm_nonneg _))
        have hq : ‖L₁‖ * ‖R₁‖ + ‖L₂‖ * ‖R₂‖ ≤ C * (‖R₁‖ + ‖R₂‖ + 1) := by
          dsimp only [C]; nlinarith [norm_nonneg L₁, norm_nonneg L₂, norm_nonneg R₁, norm_nonneg R₂]
        have hq3 := mul_le_mul_of_nonneg_left hq (show 0 ≤ 3 * B by linarith [hBpos])
        have h1' : ‖L₁ * (X - B • c) * R₁‖ ≤ 3 * B * (‖L₁‖ * ‖R₁‖) := h1.trans_eq (by ring)
        have h2' : ‖L₂ * (X - B • c) * R₂‖ ≤ 3 * B * (‖L₂‖ * ‖R₂‖) := h2.trans_eq (by ring)
        dsimp only [Mbd]; linarith)
      rw [heq, ← (hsum D).sum_add_tsum_compl (s := F)]
      have hs1 : ‖∑ p ∈ F, inner ℂ (ζ p) (D (ζ p))‖ ≤ ε / 2 := by
        rw [← Finset.sum_coe_sort F, ← eF.sum_comp]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
          (g := fun _ => B * C * (∑ k, ‖ζ (eF k).1‖ + 1) * (ε / (2 * K₂)))
          fun j (_ : j ∈ Finset.univ) => ?_).trans ?_)
        · have hsp : X - B • c = B • (B⁻¹ • X - c) := by
            rw [smul_sub, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
          have hv1 : ‖(X - B • c) (R₁ (ζ (eF j).1))‖ ≤ B * (ε / (2 * K₂)) := by
            rw [hsp, smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left
              (by have h0 := (hcv (Fin.castAdd F.card j)).le; rwa [Fin.append_left] at h0) hBpos.le
          have hv2 : ‖(X - B • c) (R₂ (ζ (eF j).1))‖ ≤ B * (ε / (2 * K₂)) := by
            rw [hsp, smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left
              (by have h0 := (hcv (Fin.natAdd F.card j)).le; rwa [Fin.append_right] at h0) hBpos.le
          have hCp : 0 < C := by dsimp only [C]; positivity
          have hKp : 0 < K₂ := by
            have : 0 ≤ (F.card : ℝ) * B * C * (∑ k, ‖ζ (eF k).1‖ + 1) :=
              mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hBpos.le) hCp.le)
                (add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_le_one)
            dsimp only [K₂]; linarith
          have hBe : 0 < B * (ε / (2 * K₂)) := mul_pos hBpos (div_pos hε (by linarith))
          have hDj : ‖D (ζ (eF j).1)‖ ≤ C * (B * (ε / (2 * K₂))) :=
            (norm_sub_le ((L₁ * (X - B • c) * R₁) (ζ (eF j).1))
              ((L₂ * (X - B • c) * R₂) (ζ (eF j).1))).trans (by
            have a1 := (L₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv1 (norm_nonneg L₁))
            have a2 := (L₂.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv2 (norm_nonneg L₂))
            have hc1 : ‖L₁‖ + ‖L₂‖ ≤ C := by dsimp only [C]; linarith
            have hc2 := mul_le_mul_of_nonneg_right hc1 hBe.le
            have a1' : ‖(L₁ * (X - B • c) * R₁) (ζ (eF j).1)‖ ≤ ‖L₁‖ * (B * (ε / (2 * K₂))) := a1
            have a2' : ‖(L₂ * (X - B • c) * R₂) (ζ (eF j).1)‖ ≤ ‖L₂‖ * (B * (ε / (2 * K₂))) := a2
            rw [add_mul] at hc2; linarith)
          have hzj : ‖ζ (eF j).1‖ ≤ ∑ k, ‖ζ (eF k).1‖ + 1 :=
            (Finset.single_le_sum (f := fun k => ‖ζ (eF k).1‖)
              (fun k _ => norm_nonneg _) (Finset.mem_univ j)).trans (by linarith)
          exact (norm_inner_le_norm _ _).trans
            ((mul_le_mul hzj hDj (norm_nonneg _) (add_nonneg
              (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_le_one)).trans_eq (by ring))
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hCp : 0 < C := by dsimp only [C]; positivity
          have hKp : 0 < K₂ := by
            have : 0 ≤ (F.card : ℝ) * B * C * (∑ k, ‖ζ (eF k).1‖ + 1) :=
              mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hBpos.le) hCp.le)
                (add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_le_one)
            dsimp only [K₂]; linarith
          have hK : K₂ * (ε / (2 * K₂)) = ε / 2 := by
            have h2K : (2 * K₂) ≠ 0 := by linarith
            field_simp [h2K]
          have : (F.card : ℝ) * (B * C * (∑ k, ‖ζ (eF k).1‖ + 1)) ≤ K₂ := by dsimp [K₂]; linarith
          nlinarith [show 0 < ε / (2 * K₂) from div_pos hε (by linarith)]
      have hs2 : ‖∑' p : ↥((F : Set α)ᶜ), inner ℂ (ζ p.1) (D (ζ p.1))‖ ≤ ε / 2 := by
        have hpt : ∀ p : ↥((F : Set α)ᶜ),
            ‖inner ℂ (ζ p.1) (D (ζ p.1))‖ ≤ (Mbd - 1) * ‖ζ p.1‖ ^ 2 := fun p =>
          (norm_inner_le_norm (ζ p.1) (D (ζ p.1))).trans (by
            have := mul_le_mul_of_nonneg_left ((D.le_opNorm (ζ p.1)).trans
              (mul_le_mul_of_nonneg_right hDn (norm_nonneg (ζ p.1)))) (norm_nonneg (ζ p.1))
            nlinarith)
        have hle := (norm_tsum_le_tsum_norm ((hsum D).subtype (F : Set α)ᶜ).norm).trans
          (Summable.tsum_le_tsum hpt ((hsum D).subtype (F : Set α)ᶜ).norm
            ((hζ.subtype (F : Set α)ᶜ).mul_left (Mbd - 1)))
        rw [tsum_mul_left] at hle
        have hM1 : 0 ≤ Mbd - 1 := by
          have hCp : 0 < C := by dsimp only [C]; positivity
          have : 0 ≤ 3 * B * C * (‖R₁‖ + ‖R₂‖ + 1) :=
            mul_nonneg (mul_nonneg (by linarith [hBpos]) hCp.le) (by positivity)
          dsimp only [Mbd]; linarith
        have hMp : 0 < Mbd := by linarith
        have hM : Mbd * (ε / (2 * Mbd)) = ε / 2 := by
          have h2M : (2 * Mbd) ≠ 0 := by linarith
          field_simp [h2M]
        have htl := mul_le_mul_of_nonneg_left htail hM1
        have hle' : ‖∑' p : ↥((F : Set α)ᶜ), inner ℂ (ζ p.1) (D (ζ p.1))‖ ≤
            (Mbd - 1) * ∑' p : ↥((F : Set α)ᶜ), ‖ζ p.1‖ ^ 2 := hle
        linarith [show 0 < ε / (2 * Mbd) from div_pos hε (by linarith)]
      linarith [norm_add_le (∑ p ∈ F, inner ℂ (ζ p) (D (ζ p)))
        (∑' p : ↥((F : Set α)ᶜ), inner ℂ (ζ p.1) (D (ζ p.1)))]) (norm_nonneg _))
  obtain ⟨Yr, Yi, hrM, hiM, hr, hi, hYd⟩ := cartesian_decomp hY
  have hsp : ∀ p, inner ℂ (ζ p) ((L₁ * Y * R₁ - L₂ * Y * R₂) (ζ p)) =
      inner ℂ (ζ p) ((L₁ * Yr * R₁ - L₂ * Yr * R₂) (ζ p)) +
      Complex.I * inner ℂ (ζ p) ((L₁ * Yi * R₁ - L₂ * Yi * R₂) (ζ p)) := fun p => by
    rw [hYd]; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, add_apply, sub_apply,
      smul_apply, inner_add_right, inner_sub_right, inner_smul_right]; ring
  refine (tsum_congr hsp).trans ?_
  rw [(hsum _).tsum_add ((hsum _).mul_left Complex.I), tsum_mul_left, hsa Yr hrM hr,
    hsa Yi hiM hi, mul_zero, add_zero]

private theorem commutant_span_dense_of_trace {H α : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : VonNeumannAlgebra H) (σ : NormalFaithfulTracialState Q) (η : α → H)
    (hση : ∀ x : Q.toStarSubalgebra, σ.toFun x = ∑' i, inner ℂ (η i) (x.1 (η i))) :
    Dense (Submodule.span ℂ {u : H | ∃ W ∈ Q.commutant, ∃ i, u = W (η i)} : Set H) := by
  let V := (Submodule.span ℂ {u : H | ∃ W ∈ Q.commutant, ∃ i, u = W (η i)}).topologicalClosure
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let p : H →L[ℂ] H := V.starProjection
  have hpsa : IsSelfAdjoint p := isSelfAdjoint_starProjection V
  have hpQ : p ∈ Q := by
    rw [← Q.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]; intro W hW
    have hinv : ∀ R ∈ Q.commutant, p * R * p = R * p := fun R hR => ContinuousLinearMap.ext
      fun u => Submodule.starProjection_eq_self_iff.mpr (closure_minimal (t := R ⁻¹' (V : Set H))
        (fun _ h => Submodule.span_induction (by
            rintro _ ⟨T, hT, i, rfl⟩
            exact Submodule.le_topologicalClosure _
              (Submodule.subset_span ⟨R * T, Q.commutant.mul_mem hR hT, i, rfl⟩))
          (by change R 0 ∈ V; rw [map_zero]; exact V.zero_mem)
          (fun _ _ _ _ a b => by change R (_ + _) ∈ V; rw [map_add]; exact V.add_mem a b)
          (fun z _ _ a => by change R (z • _) ∈ V; rw [map_smul]; exact V.smul_mem z a) h)
        ((Submodule.isClosed_topologicalClosure _).preimage R.continuous)
        (Submodule.starProjection_apply_mem V u))
    have hb := congrArg star (hinv (star W) (Q.commutant.star_mem' hW))
    rw [star_mul, star_mul, star_mul, star_star, hpsa.star_eq, ← mul_assoc] at hb
    exact (hinv W hW).symm.trans hb
  let r : Q.toStarSubalgebra := 1 - ⟨p, hpQ⟩
  have hr0 : r = 0 := σ.eq_zero_of_map_star_mul_self r (by
    rw [hση]; convert tsum_zero with i
    have hpη : p (η i) = η i := Submodule.starProjection_eq_self_iff.mpr
      (Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨1, Q.commutant.one_mem, i, by simp⟩))
    change inner ℂ (η i) ((star (1 - p)) ((1 - p) (η i))) = 0
    simp [sub_apply, hpη])
  have hp1 : p = 1 := (sub_eq_zero.mp (congrArg Subtype.val hr0)).symm
  intro u; change u ∈ V; rw [← Submodule.starProjection_eq_self_iff]; change p u = u; simp [hp1]

private theorem span_comm_eq_zero {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (fn : (K →L[ℂ] K) →ₗ[ℂ] ℂ) (S : Set (K →L[ℂ] K))
    (hS : ∀ u ∈ S, ∀ v ∈ S, fn (u * v - v * u) = 0)
    {a d : K →L[ℂ] K} (ha : a ∈ Submodule.span ℂ S) (hd : d ∈ Submodule.span ℂ S) :
    fn (a * d - d * a) = 0 := by
  refine Submodule.span_induction (fun u hu => ?_) (by simp)
    (fun u v _ _ hu hv => by
      rw [show (u + v) * d - d * (u + v) = (u * d - d * u) + (v * d - d * v) by noncomm_ring,
        map_add, hu, hv, add_zero])
    (fun z u _ hu => by
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, map_smul, hu, smul_zero]) ha
  refine Submodule.span_induction (fun v hv => hS u hu v hv) (by simp)
    (fun v w _ _ hv hw => by
      rw [show u * (v + w) - (v + w) * u = (u * v - v * u) + (u * w - w * u) by noncomm_ring,
        map_add, hv, hw, add_zero])
    (fun z v _ hv => by
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul, hv, smul_zero]) hd

private theorem pureTens_zero_of_commutant_dense {ι₁ ι₂ H₁ H₂ α₁ α₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (M₁ : VonNeumannAlgebra H₁) (M₂ : VonNeumannAlgebra H₂)
    (η₁ : α₁ → H₁) (η₂ : α₂ → H₂)
    (hd₁ : Dense (Submodule.span ℂ {u : H₁ | ∃ W ∈ M₁.commutant, ∃ i, u = W (η₁ i)} : Set H₁))
    (hd₂ : Dense (Submodule.span ℂ {u : H₂ | ∃ W ∈ M₂.commutant, ∃ j, u = W (η₂ j)} : Set H₂))
    (Z : HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂) (hZM : Z ∈ vnaTens b₁ b₂ M₁ M₂)
    (hZζ : ∀ p : α₁ × α₂, Z (pureTens b₁ b₂ (η₁ p.1) (η₂ p.2)) = 0)
    (u₁ : H₁) (u₂ : H₂) : Z (pureTens b₁ b₂ u₁ u₂) = 0 := by
  have hstep : ∀ W₁ ∈ M₁.commutant, ∀ i₁, Z (pureTens b₁ b₂ (W₁ (η₁ i₁)) u₂) = 0 :=
    fun W₁ hW₁ i₁ => by
      have hc1 := (VonNeumannAlgebra.mem_commutant_iff.mp (ampL_mem_commutant b₁ b₂ hW₁)) Z hZM
      let f₂ : H₂ →ₗ[ℂ] HTens ι₁ ι₂ :=
        { toFun := fun v => Z (pureTens b₁ b₂ (W₁ (η₁ i₁)) v)
          map_add' := fun a c => by rw [(pureTens_lin b₁ b₂).2.2.1, map_add]
          map_smul' := fun z a => by rw [(pureTens_lin b₁ b₂).2.2.2, map_smul]; rfl }
      refine closure_minimal (t := {v₂ : H₂ | f₂ v₂ = 0})
        (fun _ h2 => Submodule.span_induction (fun _ hw => ?_) (map_zero f₂)
          (fun _ _ _ _ a b => by change f₂ _ = 0; rw [map_add, a, b, add_zero])
          (fun _ _ _ a => by change f₂ _ = 0; rw [map_smul, a, smul_zero]) h2)
        (isClosed_eq (Z.continuous.comp (pureTens_cont_right b₁ b₂ _)) continuous_const) (hd₂ u₂)
      rcases hw with ⟨W₂, hW₂, i₂, rfl⟩
      have hc2 := (VonNeumannAlgebra.mem_commutant_iff.mp (ampR_mem_commutant b₁ b₂ hW₂)) Z hZM
      change Z (pureTens b₁ b₂ (W₁ (η₁ i₁)) (W₂ (η₂ i₂))) = 0
      rw [← ampR_pure, ← ampL_pure]
      change ((Z * ampR (ι₁ := ι₁) b₂ W₂ * ampL (ι₂ := ι₂) b₁ W₁) :
        HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂) (pureTens b₁ b₂ (η₁ i₁) (η₂ i₂)) = 0
      rw [hc2, mul_assoc, hc1, ← mul_assoc, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, hZζ (i₁, i₂), map_zero]
  let f₁ : H₁ →ₗ[ℂ] HTens ι₁ ι₂ :=
    { toFun := fun v => Z (pureTens b₁ b₂ v u₂)
      map_add' := fun a c => by rw [(pureTens_lin b₁ b₂).1, map_add]
      map_smul' := fun z a => by rw [(pureTens_lin b₁ b₂).2.1, map_smul]; rfl }
  exact closure_minimal (t := {v₁ : H₁ | f₁ v₁ = 0})
    (fun _ h1 => Submodule.span_induction (by rintro _ ⟨W₁, hW₁, i₁, rfl⟩; exact hstep W₁ hW₁ i₁)
      (map_zero f₁) (fun _ _ _ _ a b => by change f₁ _ = 0; rw [map_add, a, b, add_zero])
      (fun _ _ _ a => by change f₁ _ = 0; rw [map_smul, a, smul_zero]) h1)
    (isClosed_eq (Z.continuous.comp (pureTens_cont_left b₁ b₂ u₂)) continuous_const) (hd₁ u₁)

private theorem eq_zero_of_pureTens_apply {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (T : HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂)
    (hT : ∀ u₁ u₂, T (pureTens b₁ b₂ u₁ u₂) = 0) : T = 0 :=
  ContinuousLinearMap.ext fun ω => closure_minimal (t := {ω | T ω = 0})
    (fun _ h => Submodule.span_induction (fun _ ⟨u₁, u₂, he⟩ => he ▸ hT u₁ u₂) (map_zero T)
      (fun _ _ _ _ a b => by change T _ = 0; rw [map_add, a, b, add_zero])
      (fun _ _ _ a => by change T _ = 0; rw [map_smul, a, smul_zero]) h)
    (isClosed_eq T.continuous continuous_const) (pureTens_span_dense b₁ b₂ ω)

private theorem vnaTens_eq_zero_of_vec_sum {ι₁ ι₂ H₁ H₂ α₁ α₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (M₁ : VonNeumannAlgebra H₁) (M₂ : VonNeumannAlgebra H₂)
    (τ₁ : NormalFaithfulTracialState M₁) (τ₂ : NormalFaithfulTracialState M₂)
    (η₁ : α₁ → H₁) (hη₁s : Summable fun i => ‖η₁ i‖ ^ 2)
    (hη₁ : ∀ x : M₁.toStarSubalgebra, τ₁.toFun x = ∑' i, inner ℂ (η₁ i) (x.1 (η₁ i)))
    (η₂ : α₂ → H₂) (hη₂s : Summable fun j => ‖η₂ j‖ ^ 2)
    (hη₂ : ∀ y : M₂.toStarSubalgebra, τ₂.toFun y = ∑' j, inner ℂ (η₂ j) (y.1 (η₂ j)))
    (Z : (vnaTens b₁ b₂ M₁ M₂).toStarSubalgebra)
    (h0 : ∑' p : α₁ × α₂, inner ℂ (pureTens b₁ b₂ (η₁ p.1) (η₂ p.2))
      ((star Z * Z).1 (pureTens b₁ b₂ (η₁ p.1) (η₂ p.2))) = 0) : Z = 0 := Subtype.ext (by
  let ζ : α₁ × α₂ → HTens ι₁ ι₂ := fun p => pureTens b₁ b₂ (η₁ p.1) (η₂ p.2)
  have hζs : Summable fun p => ‖ζ p‖ ^ 2 := by
    have : (fun p : α₁ × α₂ => ‖ζ p‖ ^ 2) = fun p => ‖η₁ p.1‖ ^ 2 * ‖η₂ p.2‖ ^ 2 :=
      funext fun p => by dsimp only [ζ]; rw [pureTens_norm, mul_pow]
    rw [this]; exact Summable.mul_of_nonneg (f := fun i => ‖η₁ i‖ ^ 2) (g := fun j => ‖η₂ j‖ ^ 2)
      hη₁s hη₂s (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  have hs : Summable fun p => ‖Z.1 (ζ p)‖ ^ 2 := Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun p => by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (Z.1.le_opNorm _) 2)
    (hζs.mul_left _)
  have hre : ∑' p, ‖Z.1 (ζ p)‖ ^ 2 = 0 := by
    have he : ((∑' p, ‖Z.1 (ζ p)‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_tsum]; refine (tsum_congr fun p => ?_).trans h0
      change _ = inner ℂ (ζ p) ((star Z.1) (Z.1 (ζ p)))
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]; norm_cast
    exact_mod_cast he
  have hZζ : ∀ p, Z.1 (ζ p) = 0 := fun p => norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (hre ▸ hs.le_tsum p fun _ _ => sq_nonneg _) (sq_nonneg _)))
  have hd₁ := commutant_span_dense_of_trace M₁ τ₁ η₁ hη₁
  have hd₂ := commutant_span_dense_of_trace M₂ τ₂ η₂ hη₂
  exact eq_zero_of_pureTens_apply b₁ b₂ Z.1
    (pureTens_zero_of_commutant_dense b₁ b₂ M₁ M₂ η₁ η₂ hd₁ hd₂ Z.1 Z.2 hZζ))

private theorem isPositive_norm_inner_le {K : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A B : K →L[ℂ] K} (hA : A.IsPositive) (hBA : (B - A).IsPositive) (v : K) :
    ‖inner ℂ v (A v)‖ ≤ (inner ℂ v (B v)).re := by
  have hre := isPositive_re_inner_nonneg hA v
  have him : (inner ℂ v (A v)).im = 0 := by
    have hc : star (inner ℂ v (A v)) = inner ℂ v (A v) := by
      refine (inner_conj_symm (𝕜 := ℂ) (A v) v).trans ?_
      nth_rw 1 [← hA.isSelfAdjoint.star_eq]
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    have := congrArg Complex.im hc; rw [Complex.star_def, Complex.conj_im] at this; linarith
  rw [show inner ℂ v (A v) = (((inner ℂ v (A v)).re : ℝ) : ℂ) from Complex.ext rfl him,
    Complex.norm_real, Real.norm_of_nonneg hre]
  have hge := isPositive_re_inner_nonneg hBA v
  rw [sub_apply, inner_sub_right, Complex.sub_re] at hge; linarith

private theorem isPositive_sub_of_sot_tendsto {K ι : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (f : ι → K →L[ℂ] K) (X : K →L[ℂ] K)
    (hsa : ∀ i, IsSelfAdjoint (f i)) (hm : ∀ i j, i ≤ j → (f j - f i).IsPositive)
    (hl : ∀ v, Filter.Tendsto (fun i => f i v) Filter.atTop (nhds (X v))) (i : ι) :
    (X - f i).IsPositive := by
  have hXsa : IsSelfAdjoint X := ContinuousLinearMap.ext fun v₂ => ext_inner_left ℂ fun v₁ =>
    tendsto_nhds_unique
      (by rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
          exact ((hl v₁).inner tendsto_const_nhds).congr fun j => by
            rw [← ContinuousLinearMap.adjoint_inner_right,
              ← ContinuousLinearMap.star_eq_adjoint, (hsa j).star_eq])
      (tendsto_const_nhds.inner (hl v₂))
  exact isPositive_iff_selfAdjoint_and_re.mpr ⟨hXsa.sub (hsa i), fun v =>
    ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_const_nhds.inner ((hl v).sub tendsto_const_nhds)))
      ((Filter.eventually_ge_atTop i).mono fun j hij => isPositive_re_inner_nonneg (hm i j hij) v)⟩

private theorem tsum_compl_norm_lt {α : Type} {f : α → ℂ} {g : α → ℝ}
    (hf : Summable f) (hg : Summable g) (F : Finset α) {c : ℝ}
    (hpt : ∀ p : ↥((F : Set α)ᶜ), ‖f p.1‖ ≤ g p.1)
    (ht : ∑' p : ↥((F : Set α)ᶜ), g p.1 < c) :
    ‖∑' p : ↥((F : Set α)ᶜ), f p.1‖ < c :=
  ((norm_tsum_le_tsum_norm (hf.subtype (F : Set α)ᶜ).norm).trans
    (Summable.tsum_le_tsum hpt (hf.subtype (F : Set α)ᶜ).norm (hg.subtype (F : Set α)ᶜ))).trans_lt
      ht

private theorem vec_sum_normal {K α ι : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [Preorder ι] [IsDirectedOrder ι] (hne : Nonempty ι)
    (ζ : α → K) (hsum : ∀ T : K →L[ℂ] K, Summable fun p => inner ℂ (ζ p) (T (ζ p)))
    (f : ι → K →L[ℂ] K) (X : K →L[ℂ] K)
    (hsa : ∀ i, IsSelfAdjoint (f i)) (hm : ∀ i j, i ≤ j → (f j - f i).IsPositive)
    (hl : ∀ v, Filter.Tendsto (fun i => f i v) Filter.atTop (nhds (X v))) :
    Filter.Tendsto (fun i => ∑' p, inner ℂ (ζ p) (f i (ζ p)))
      Filter.atTop (nhds (∑' p, inner ℂ (ζ p) (X (ζ p)))) := by
  have : Nonempty ι := hne
  obtain ⟨i₀⟩ := hne
  have hle := isPositive_sub_of_sot_tendsto f X hsa hm hl
  refine Metric.tendsto_nhds.mpr fun ε hε => Filter.eventually_atTop.mpr ?_
  let g₀ : α → ℝ := fun p => (inner ℂ (ζ p) ((X - f i₀) (ζ p))).re
  have hg₀ : Summable g₀ := Complex.reCLM.summable (hsum (X - f i₀))
  classical
  obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp hg₀.hasSum (ε / 2) (half_pos hε))
  have htail : ∑' p : ↥((F : Set α)ᶜ), g₀ p.1 < ε / 2 := by
    have hsc := hg₀.sum_add_tsum_compl (s := F)
    have hd := hF F le_rfl; rw [Real.dist_eq, abs_lt] at hd; linarith
  have hF0 : Filter.Tendsto (fun i => ∑ p ∈ F, inner ℂ (ζ p) ((X - f i) (ζ p)))
      Filter.atTop (nhds 0) := by
    rw [show (0 : ℂ) = ∑ _p ∈ F, (0 : ℂ) by rw [Finset.sum_const_zero]]
    refine tendsto_finsetSum F fun p _ => ?_
    rw [← inner_zero_right (ζ p)]
    refine tendsto_const_nhds.inner ?_
    rw [← sub_self (X (ζ p))]
    exact tendsto_const_nhds.sub (hl (ζ p))
  obtain ⟨i₁, hi₁⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hF0 (ε / 2) (half_pos hε))
  obtain ⟨i₂, hi₀₂, hi₁₂⟩ := exists_ge_ge i₀ i₁
  refine ⟨i₂, fun i hi => ?_⟩
  have h0i : i₀ ≤ i := le_trans hi₀₂ hi
  rw [dist_eq_norm, ← (hsum (f i)).tsum_sub (hsum X),
    show (fun p => inner ℂ (ζ p) (f i (ζ p)) - inner ℂ (ζ p) (X (ζ p))) =
      fun p => -inner ℂ (ζ p) ((X - f i) (ζ p)) from funext fun p => by
      rw [sub_apply, inner_sub_right, neg_sub],
    tsum_neg, norm_neg, ← (hsum (X - f i)).sum_add_tsum_compl (s := F)]
  have hs1 : ‖∑ p ∈ F, inner ℂ (ζ p) ((X - f i) (ζ p))‖ < ε / 2 := by
    have h0 := hi₁ i (le_trans hi₁₂ hi); rwa [dist_zero_right] at h0
  have hpt : ∀ p : ↥((F : Set α)ᶜ), ‖inner ℂ (ζ p.1) ((X - f i) (ζ p.1))‖ ≤ g₀ p.1 := fun p =>
    isPositive_norm_inner_le (hle i)
      ((show (X - f i₀) - (X - f i) = f i - f i₀ by abel) ▸ hm i₀ i h0i) (ζ p.1)
  have hs2 : ‖∑' p : ↥((F : Set α)ᶜ), inner ℂ (ζ p.1) ((X - f i) (ζ p.1))‖ < ε / 2 :=
    tsum_compl_norm_lt (hsum (X - f i)) hg₀ F hpt htail
  have htri := norm_add_le (∑ p ∈ F, inner ℂ (ζ p) ((X - f i) (ζ p)))
    (∑' p : ↥((F : Set α)ᶜ), inner ℂ (ζ p.1) ((X - f i) (ζ p.1)))
  linarith

private theorem span_right_eq_zero {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (fn : (K →L[ℂ] K) →ₗ[ℂ] ℂ) (S : Set (K →L[ℂ] K)) (R₁ R₂ : K →L[ℂ] K)
    (hS : ∀ u ∈ S, fn (u * R₁ - u * R₂) = 0)
    {a : K →L[ℂ] K} (ha : a ∈ Submodule.span ℂ S) :
    fn (1 * a * R₁ - 1 * a * R₂) = 0 := by
  simp only [one_mul]
  refine Submodule.span_induction hS (by simp)
    (fun u v _ _ hu hv => by
      rw [show (u + v) * R₁ - (u + v) * R₂ = (u * R₁ - u * R₂) + (v * R₁ - v * R₂) by
        simp only [add_mul]; abel, map_add, hu, hv, add_zero])
    (fun z u _ hu => by
      rw [smul_mul_assoc, smul_mul_assoc, ← smul_sub, map_smul, hu, smul_zero]) ha

private theorem vnaTens_trace_markov {ι₁ ι₂ H₁ H₂ α : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (M₁ : VonNeumannAlgebra H₁) (M₂ : VonNeumannAlgebra H₂)
    (τ₁ : NormalFaithfulTracialState M₁) (τ₂ : NormalFaithfulTracialState M₂)
    (ζ : α → HTens ι₁ ι₂) (hζs : Summable fun p => ‖ζ p‖ ^ 2)
    (hsum : ∀ T : HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂, Summable fun p => inner ℂ (ζ p) (T (ζ p)))
    (hprod : ∀ (x : M₁.toStarSubalgebra) (y : M₂.toStarSubalgebra),
      ∑' p, inner ℂ (ζ p) (((ampL (ι₂ := ι₂) b₁ x.1 * ampR (ι₁ := ι₁) b₂ y.1) :
        HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂) (ζ p)) = τ₁.toFun x * τ₂.toFun y)
    (P₀₁ : VonNeumannAlgebra H₁) (P₀₂ : VonNeumannAlgebra H₂)
    (h1 : P₀₁ ≤ M₁) (h2 : P₀₂ ≤ M₂)
    (e₁ : H₁ →L[ℂ] H₁) (he₁ : e₁ ∈ M₁) (e₂ : H₂ →L[ℂ] H₂) (he₂ : e₂ ∈ M₂) (c : ℂ)
    (hmark : ∀ (x : P₀₁.toStarSubalgebra) (y : P₀₂.toStarSubalgebra),
      τ₁.toFun ⟨x.1 * e₁, M₁.mul_mem (h1 x.2) he₁⟩ *
        τ₂.toFun ⟨y.1 * e₂, M₂.mul_mem (h2 y.2) he₂⟩ =
      c * (τ₁.toFun ⟨x.1, h1 x.2⟩ * τ₂.toFun ⟨y.1, h2 y.2⟩))
    (Z : (vnaTens b₁ b₂ P₀₁ P₀₂).toStarSubalgebra) :
    ∑' p, inner ℂ (ζ p) (((Z.1 * (ampL (ι₂ := ι₂) b₁ e₁ * ampR (ι₁ := ι₁) b₂ e₂)) :
      HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂) (ζ p)) =
      c * ∑' p, inner ℂ (ζ p) (Z.1 (ζ p)) := by
  let fn : (HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂) →ₗ[ℂ] ℂ :=
    ⟨⟨fun T => ∑' p, inner ℂ (ζ p) (T (ζ p)), fun X Y => by
      simp_rw [add_apply, inner_add_right]; exact (hsum X).tsum_add (hsum Y)⟩,
      fun z X => by simp_rw [smul_apply, inner_smul_right]; exact tsum_mul_left⟩
  have hfn : ∀ T, fn T = ∑' p, inner ℂ (ζ p) (T (ζ p)) := fun _ => rfl
  let E : HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂ := ampL b₁ e₁ * ampR b₂ e₂
  let C1 : HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂ := c • 1
  have hmk0 : ∀ a ∈ algTens b₁ b₂ P₀₁ P₀₂,
      ∑' p, inner ℂ (ζ p) (((1 * a * E - 1 * a * C1) : HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂) (ζ p)) = 0 :=
    fun a ha => span_right_eq_zero fn _ E C1 (fun _ hxy => by
      rcases hxy with ⟨x, y, rfl⟩
      have hm : ampL (ι₂ := ι₂) b₁ x.1 * ampR (ι₁ := ι₁) b₂ y.1 * E =
          ampL b₁ (x.1 * e₁) * ampR b₂ (y.1 * e₂) := by
        dsimp only [E]; rw [mul_assoc, ← mul_assoc (ampR b₂ y.1), ← ampL_comm_ampR b₁ b₂ e₁,
          mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      have h1e := hprod ⟨x.1 * e₁, M₁.mul_mem (h1 x.2) he₁⟩ ⟨y.1 * e₂, M₂.mul_mem (h2 y.2) he₂⟩
      have h0e := hprod ⟨x.1, h1 x.2⟩ ⟨y.1, h2 y.2⟩
      have hme := hmark x y
      rw [map_sub fn, show ampL b₁ x.1 * ampR b₂ y.1 * C1 =
          c • (ampL b₁ x.1 * ampR b₂ y.1) by dsimp only [C1]; rw [mul_smul_comm, mul_one],
        map_smul fn, smul_eq_mul, hm, hfn, hfn, h1e, h0e, hme, sub_self]) ha
  have hres := vec_sum_kaplansky_eq hζs (algTens b₁ b₂ P₀₁ P₀₂) 1 E 1 C1 hsum hmk0
    (algTens_le_and_gen b₁ b₂ P₀₁ P₀₂).2 Z.2
  refine sub_eq_zero.mp ?_
  rw [← hfn (Z.1 * E), ← hfn Z.1,
    show c * fn Z.1 = fn (Z.1 * C1) by
      dsimp only [C1]; rw [mul_smul_comm, mul_one, map_smul fn, smul_eq_mul],
    ← map_sub fn, hfn]
  simpa only [one_mul] using hres

private theorem exists_vnaTensTrace {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    (τ₁ : NormalFaithfulTracialState M₁) (τ₂ : NormalFaithfulTracialState M₂) :
    ∃ τ : NormalFaithfulTracialState (vnaTens b₁ b₂ M₁ M₂),
      (∀ (x : M₁.toStarSubalgebra) (y : M₂.toStarSubalgebra),
        τ.toFun ⟨ampL b₁ x.1 * ampR b₂ y.1, (vnaTens b₁ b₂ M₁ M₂).mul_mem
          (subset_vonNeumannGenerate _ (Or.inl ⟨x.1, x.2, rfl⟩))
          (subset_vonNeumannGenerate _ (Or.inr ⟨y.1, y.2, rfl⟩))⟩ = τ₁.toFun x * τ₂.toFun y) ∧
      (∀ (P₀₁ : VonNeumannAlgebra H₁) (P₀₂ : VonNeumannAlgebra H₂) (h1 : P₀₁ ≤ M₁) (h2 : P₀₂ ≤ M₂)
        (e₁ : H₁ →L[ℂ] H₁) (he₁ : e₁ ∈ M₁) (e₂ : H₂ →L[ℂ] H₂) (he₂ : e₂ ∈ M₂) (c : ℂ),
        (∀ (x : P₀₁.toStarSubalgebra) (y : P₀₂.toStarSubalgebra),
          τ₁.toFun ⟨x.1 * e₁, M₁.mul_mem (h1 x.2) he₁⟩ *
          τ₂.toFun ⟨y.1 * e₂, M₂.mul_mem (h2 y.2) he₂⟩ =
          c * (τ₁.toFun ⟨x.1, h1 x.2⟩ * τ₂.toFun ⟨y.1, h2 y.2⟩)) →
        ∀ (Z : (vnaTens b₁ b₂ P₀₁ P₀₂).toStarSubalgebra)
          (hZ : Z.1 ∈ vnaTens b₁ b₂ M₁ M₂)
          (hZe : Z.1 * (ampL b₁ e₁ * ampR b₂ e₂) ∈ vnaTens b₁ b₂ M₁ M₂),
          τ.toFun ⟨Z.1 * (ampL b₁ e₁ * ampR b₂ e₂), hZe⟩ = c * τ.toFun ⟨Z.1, hZ⟩) := by
  obtain ⟨α₁, η₁, hη₁s, hη₁⟩ := trace_vec_sum M₁ τ₁
  obtain ⟨α₂, η₂, hη₂s, hη₂⟩ := trace_vec_sum M₂ τ₂
  let ζ : α₁ × α₂ → HTens ι₁ ι₂ := fun p => pureTens b₁ b₂ (η₁ p.1) (η₂ p.2)
  have hζs : Summable fun p : α₁ × α₂ => ‖ζ p‖ ^ 2 := by
    simp_rw [show ∀ p, ‖ζ p‖ ^ 2 = ‖η₁ p.1‖ ^ 2 * ‖η₂ p.2‖ ^ 2 from
      fun p => by dsimp [ζ]; rw [pureTens_norm, mul_pow]]
    exact hη₁s.mul_of_nonneg hη₂s (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  have hsum : ∀ T : HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂, Summable fun p => inner ℂ (ζ p) (T (ζ p)) :=
    fun T => Summable.of_norm_bounded (hζs.mul_left ‖T‖) fun p => (norm_inner_le_norm _ _).trans
      (by have := mul_le_mul_of_nonneg_left (T.le_opNorm (ζ p)) (norm_nonneg (ζ p)); nlinarith)
  have hprod : ∀ (x : M₁.toStarSubalgebra) (y : M₂.toStarSubalgebra),
      ∑' p, inner ℂ (ζ p) ((ampL (ι₂ := ι₂) b₁ x.1 * ampR (ι₁ := ι₁) b₂ y.1) (ζ p)) = τ₁.toFun x *
        τ₂.toFun y :=
    fun x y => by
      simp_rw [show ∀ p, inner ℂ (ζ p) ((ampL (ι₂ := ι₂) b₁ x.1 * ampR (ι₁ := ι₁) b₂ y.1) (ζ p)) =
        inner ℂ (η₁ p.1) (x.1 (η₁ p.1)) * inner ℂ (η₂ p.2) (y.1 (η₂ p.2)) from fun p => by
          change inner ℂ _ (ampL b₁ _ (ampR b₂ _ _)) = _; rw [ampR_pure, ampL_pure, pureTens_inner]]
      rw [(hη₁ x).2, (hη₂ y).2, ← tsum_mul_tsum_of_summable_norm (hη₁ x).1.norm (hη₂ y).1.norm]
  let P := vnaTens b₁ b₂ M₁ M₂
  let fn : (HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂) →ₗ[ℂ] ℂ :=
    ⟨⟨fun T => ∑' p, inner ℂ (ζ p) (T (ζ p)), fun X Y => by
      simp_rw [add_apply, inner_add_right]; exact (hsum X).tsum_add (hsum Y)⟩,
      fun z X => by simp_rw [smul_apply, inner_smul_right]; exact tsum_mul_left⟩
  refine ⟨{
    toFun := ⟨⟨fun Z => fn Z.1, fun X Y => map_add fn X.1 Y.1⟩, fun z X => map_smul fn z X.1⟩
    map_one := by simpa [fn, τ₁.map_one, τ₂.map_one] using hprod 1 1
    map_star_mul_self_nonneg := fun Z => by
      have hs : Summable fun p => ‖Z.1 (ζ p)‖ ^ 2 := Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun p => by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (Z.1.le_opNorm _) 2)
        (hζs.mul_left _)
      have he : fn (star Z * Z).1 = ((∑' p, ‖Z.1 (ζ p)‖ ^ 2 : ℝ) : ℂ) := by
        dsimp [fn]; rw [Complex.ofReal_tsum]; refine tsum_congr fun p => ?_
        change inner ℂ (ζ p) ((star Z.1) (Z.1 (ζ p))) = _
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          inner_self_eq_norm_sq_to_K]; norm_cast
      change 0 ≤ (fn (star Z * Z).1).re ∧ (fn (star Z * Z).1).im = 0
      rw [he]; exact ⟨tsum_nonneg fun _ => sq_nonneg _, Complex.ofReal_im _⟩
    eq_zero_of_map_star_mul_self := fun Z h0 => vnaTens_eq_zero_of_vec_sum b₁ b₂ M₁ M₂ τ₁ τ₂
      η₁ hη₁s (fun x => (hη₁ x).2) η₂ hη₂s (fun y => (hη₂ y).2) Z h0
    map_mul_comm := fun X Y => by
      have hA := algTens_le_and_gen b₁ b₂ M₁ M₂
      have halg : ∀ a ∈ algTens b₁ b₂ M₁ M₂, ∀ d ∈ algTens b₁ b₂ M₁ M₂,
          fn (a * d - d * a) = 0 := fun a ha d hd =>
        span_comm_eq_zero fn _ (fun _ h1 _ h2 => by
          rcases h1 with ⟨x₁, y₁, rfl⟩; rcases h2 with ⟨x₂, y₂, rfl⟩
          have hm : ∀ (p₁ p₂ : M₁.toStarSubalgebra) (q₁ q₂ : M₂.toStarSubalgebra),
              ampL (ι₂ := ι₂) b₁ p₁.1 * ampR (ι₁ := ι₁) b₂ q₁.1 *
                (ampL b₁ p₂.1 * ampR b₂ q₂.1) =
              ampL b₁ (p₁ * p₂).1 * ampR b₂ (q₁ * q₂).1 := fun p₁ p₂ q₁ q₂ => by
            rw [mul_assoc, ← mul_assoc (ampR b₂ q₁.1), ← ampL_comm_ampR b₁ b₂ p₂.1,
              mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]; rfl
          have h1c := τ₁.map_mul_comm x₁ x₂
          have h2c := τ₂.map_mul_comm y₁ y₂
          have hfn : ∀ T, fn T = ∑' p, inner ℂ (ζ p) (T (ζ p)) := fun _ => rfl
          rw [map_sub fn, hm, hm, hfn, hfn, hprod, hprod, h1c, h2c, sub_self]) ha hd
      have h1 : ∀ a ∈ algTens b₁ b₂ M₁ M₂, fn (a * Y.1 - Y.1 * a) = 0 := fun a ha => by
        have h0 := vec_sum_kaplansky_eq hζs (algTens b₁ b₂ M₁ M₂) a 1 1 a hsum
          (fun d hd => by
            have hd0 : ∑' p, inner ℂ (ζ p) ((a * d - d * a) (ζ p)) = 0 := halg a ha d hd
            simpa only [mul_one, one_mul] using hd0)
          hA.2 Y.2
        change ∑' p, _ = 0; simpa only [mul_one, one_mul] using h0
      refine sub_eq_zero.mp ?_
      change fn (X.1 * Y.1) - fn (Y.1 * X.1) = 0; rw [← map_sub fn]
      have h0 := vec_sum_kaplansky_eq hζs (algTens b₁ b₂ M₁ M₂) 1 Y.1 Y.1 1 hsum
        (fun a ha => by
          have ha0 : ∑' p, inner ℂ (ζ p) ((a * Y.1 - Y.1 * a) (ζ p)) = 0 := h1 a ha
          simpa only [mul_one, one_mul] using ha0) hA.2 X.2
      change ∑' p, _ = 0; simpa only [mul_one, one_mul] using h0
    normal := fun {_} _ _ hne f X hsa hm hl =>
      vec_sum_normal hne ζ hsum (fun i => (f i).1) X.1 hsa hm hl }, hprod,
    fun P₀₁ P₀₂ h1 h2 e₁ he₁ e₂ he₂ c hmark Z _ _ =>
      vnaTens_trace_markov b₁ b₂ M₁ M₂ τ₁ τ₂ ζ hζs hsum hprod
        P₀₁ P₀₂ h1 h2 e₁ he₁ e₂ he₂ c hmark Z⟩

theorem vonNeumannGenerate_mono {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S T : Set (H →L[ℂ] H)} (h : S ⊆ T) :
    vonNeumannGenerate S ≤ vonNeumannGenerate T := fun x hx => by
  rw [← (vonNeumannGenerate T).commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  rw [← (vonNeumannGenerate S).commutant_commutant, VonNeumannAlgebra.mem_commutant_iff] at hx
  exact fun y hy => hx y (mem_commutant_vonNeumannGenerate_iff.mpr fun s hs =>
    mem_commutant_vonNeumannGenerate_iff.mp hy s (h hs))

theorem clm_mul_apply {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A B : E →L[ℂ] E) (x : E) : (A * B) x = A (B x) := rfl

private theorem extend_lin_isometry {α E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (f : (α →₀ ℂ) →ₗ[ℂ] E) (g : (α →₀ ℂ) →ₗ[ℂ] F) (hdf : Dense (f.range : Set E))
    (hgf : ∀ s, ‖g s‖ = ‖f s‖) : ∃ U : E →L[ℂ] F, ∀ s, U (f s) = g s := by
  have heq : ∀ s t, f s = f t → g s = g t := fun s t h =>
    sub_eq_zero.mp (norm_eq_zero.mp (by rw [← map_sub, hgf, map_sub, h, sub_self, norm_zero]))
  have hbd : ∀ u : f.range, ‖g u.2.choose‖ ≤ 1 * ‖(u : E)‖ := fun u => by
    rw [one_mul, hgf]; exact (congrArg norm u.2.choose_spec).le
  let U₀ : f.range →L[ℂ] F := LinearMap.mkContinuous
    ⟨⟨fun u => g u.2.choose, fun u v => (heq _ (u.2.choose + v.2.choose)
      ((u + v).2.choose_spec.trans (by
        change (u : E) + v = _; rw [map_add, u.2.choose_spec, v.2.choose_spec]))).trans
      (map_add g _ _)⟩,
      fun z u => (heq _ (z • u.2.choose) ((z • u).2.choose_spec.trans (by
        change z • (u : E) = _; rw [map_smul, u.2.choose_spec]))).trans (map_smul g z _)⟩ 1 hbd
  obtain ⟨U, hU, _⟩ := extend_from_dense_submodule f.range hdf U₀ zero_le_one hbd
  exact ⟨U, fun s => (hU ⟨f s, s, rfl⟩).trans (heq _ s (⟨f s, s, rfl⟩ : f.range).2.choose_spec)⟩

private theorem gns_inner_eq_trace {G K : Type}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {R : VonNeumannAlgebra K} (τ : NormalFaithfulTracialState R)
    (π : R.toStarSubalgebra →⋆ₐ[ℂ] G →L[ℂ] G) (ω : G)
    (htr : ∀ z, inner ℂ ω (π z ω) = τ.toFun z) (u v : R.toStarSubalgebra) :
    inner ℂ (π u ω) (π v ω) = τ.toFun (star u * v) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star, ← clm_mul_apply, ← map_mul, htr]

private theorem amp_star_mul_amp {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (x₁ y₁ : H₁ →L[ℂ] H₁) (x₂ y₂ : H₂ →L[ℂ] H₂) :
    star (ampL (ι₂ := ι₂) b₁ x₁ * ampR (ι₁ := ι₁) b₂ x₂) * (ampL b₁ y₁ * ampR b₂ y₂) =
      ampL b₁ (star x₁ * y₁) * ampR b₂ (star x₂ * y₂) := by
  rw [star_mul, ← map_star, ← map_star, mul_assoc,
    ← mul_assoc (ampL b₁ (star x₁)), ← map_mul, ← mul_assoc,
    ← ampL_comm_ampR b₁ b₂ (star x₁ * y₁) (star x₂), mul_assoc, ← map_mul]

private theorem finsupp_lc_single_one {α G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (v : α → G) (i : α) : Finsupp.linearCombination ℂ v (Finsupp.single i 1) = v i := by
  classical rw [Finsupp.linearCombination_single, one_smul]

private theorem dense_gns_finsupp_range {α G K : Type}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (R : VonNeumannAlgebra K) (τ : NormalFaithfulTracialState R)
    (π : R.toStarSubalgebra →⋆ₐ[ℂ] G →L[ℂ] G) (ω : G)
    (hd : Dense {ξ : G | ∃ x, ξ = π x ω})
    (htr : ∀ z, inner ℂ ω (π z ω) = τ.toFun z)
    (A : StarSubalgebra ℂ (K →L[ℂ] K)) (hA₁ : ∀ t ∈ A, t ∈ R)
    (hA₂ : R ≤ vonNeumannGenerate (A : Set (K →L[ℂ] K)))
    (S : Set (K →L[ℂ] K)) (hSA : ∀ t ∈ A, t ∈ Submodule.span ℂ S)
    (hAS : ∀ t ∈ S, t ∈ A)
    (f : (α →₀ ℂ) →ₗ[ℂ] G)
    (hS : ∀ t ∈ S, ∀ ht : t ∈ R, π ⟨t, ht⟩ ω ∈ f.range) :
    Dense (f.range : Set G) := fun u => Metric.mem_closure_iff.mpr fun ε hε => by
  obtain ⟨_, ⟨Z, rfl⟩, huZ⟩ := Metric.mem_closure_iff.mp (hd u) (ε / 2) (half_pos hε)
  obtain ⟨t, htA, ht⟩ := trace_starSubalgebra_L2_approx R τ A hA₁ hA₂ Z
    (show 0 < (ε / 2) ^ 2 by positivity)
  have hmem : ∀ a ∈ Submodule.span ℂ S, ∀ ha : a ∈ R, π ⟨a, ha⟩ ω ∈ f.range := fun a ha =>
    Submodule.span_induction (fun s hs hR => hS s hs hR)
      (fun _ => by
        rw [show (⟨0, _⟩ : R.toStarSubalgebra) = 0 from rfl, map_zero, zero_apply]
        exact f.range.zero_mem)
      (fun p q hp hq ihp ihq _ => by
        have hpR : p ∈ R := hA₁ p ((Submodule.span_le (p := A.toSubalgebra.toSubmodule)).mpr hAS hp)
        have hqR : q ∈ R := hA₁ q ((Submodule.span_le (p := A.toSubalgebra.toSubmodule)).mpr hAS hq)
        rw [show (⟨p + q, _⟩ : R.toStarSubalgebra) = ⟨p, hpR⟩ + ⟨q, hqR⟩ from rfl,
          map_add, add_apply]
        exact f.range.add_mem (ihp hpR) (ihq hqR))
      (fun z p hp ihp _ => by
        have hpR : p ∈ R := hA₁ p ((Submodule.span_le (p := A.toSubalgebra.toSubmodule)).mpr hAS hp)
        rw [show (⟨z • p, _⟩ : R.toStarSubalgebra) = z • ⟨p, hpR⟩ from rfl,
          map_smul, smul_apply]
        exact f.range.smul_mem z (ihp hpR)) ha
  refine ⟨π ⟨t, hA₁ t htA⟩ ω, hmem t (hSA t htA) (hA₁ t htA), ?_⟩
  have hlt : dist (π Z ω) (π ⟨t, hA₁ t htA⟩ ω) < ε / 2 := by
    let D : R.toStarSubalgebra := Z - ⟨t, hA₁ t htA⟩
    rw [dist_eq_norm, ← sub_apply, ← map_sub]
    have hsq : ‖π D ω‖ ^ 2 = (τ.toFun (star D * D)).re := by
      rw [← inner_self_re_eq_norm_sq, gns_inner_eq_trace τ π ω htr]
    nlinarith [norm_nonneg (π D ω), half_pos hε]
  exact (dist_triangle_left _ _ (π Z ω)).trans_lt (by rw [dist_comm _ u]; linarith)

private theorem pullback_star_mul {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {Q : VonNeumannAlgebra K}
    (τ : NormalFaithfulTracialState M) (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra)
    (a b : M.toStarSubalgebra) :
    (starAlgEquivPullbackTrace Φ.symm τ).toFun (star (Φ a) * Φ b) = τ.toFun (star a * b) := by
  change τ.toFun (Φ.symm (star (Φ a) * Φ b)) = _
  rw [← map_star, ← map_mul, Φ.symm_apply_apply]

private theorem starAlgEquiv_of_dense_isom {α G₁ G₂ : Type}
    [NormedAddCommGroup G₁] [InnerProductSpace ℂ G₁] [CompleteSpace G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℂ G₂] [CompleteSpace G₂]
    (f₁ : (α →₀ ℂ) →ₗ[ℂ] G₁) (f₂ : (α →₀ ℂ) →ₗ[ℂ] G₂)
    (hd₁ : Dense (f₁.range : Set G₁)) (hd₂ : Dense (f₂.range : Set G₂))
    (hin : ∀ s t, inner ℂ (f₁ s) (f₁ t) = inner ℂ (f₂ s) (f₂ t)) :
    ∃ (conj : (G₁ →L[ℂ] G₁) ≃⋆ₐ[ℂ] (G₂ →L[ℂ] G₂)),
      (∀ (T : G₁ →L[ℂ] G₁) (S : G₂ →L[ℂ] G₂),
        (∀ s, ∃ s', T (f₁ s) = f₁ s' ∧ S (f₂ s) = f₂ s') → conj T = S) ∧
      (∀ (ω₁ : G₁) (ω₂ : G₂), (∃ s₀, f₁ s₀ = ω₁ ∧ f₂ s₀ = ω₂) →
        ∀ T : G₁ →L[ℂ] G₁, inner ℂ ω₂ (conj T ω₂) = inner ℂ ω₁ (T ω₁)) := by
  have hnm : ∀ s, ‖f₁ s‖ = ‖f₂ s‖ := fun s => by
    have h := congrArg Complex.re (hin s s); simp only [inner_self_re_eq_norm_sq] at h
    nlinarith [norm_nonneg (f₁ s), norm_nonneg (f₂ s)]
  obtain ⟨U, hU⟩ := extend_lin_isometry f₁ f₂ hd₁ fun s => (hnm s).symm
  obtain ⟨V, hV⟩ := extend_lin_isometry f₂ f₁ hd₂ hnm
  have hVU : ∀ u, V (U u) = u := fun u => congrArg (· u)
    (eq_of_eq_on_dense (T₁ := V.comp U) (T₂ := ContinuousLinearMap.id ℂ G₁) hd₁
      (by rintro _ ⟨s, rfl⟩; change V (U (f₁ s)) = f₁ s; rw [hU, hV]))
  have hUV : ∀ v, U (V v) = v := fun v => congrArg (· v)
    (eq_of_eq_on_dense (T₁ := U.comp V) (T₂ := ContinuousLinearMap.id ℂ G₂) hd₂
      (by rintro _ ⟨s, rfl⟩; change U (V (f₂ s)) = f₂ s; rw [hV, hU]))
  have hadj : ∀ u v, inner ℂ (U u) v = inner ℂ u (V v) := fun u v => closure_minimal
    (fun _ hs => by
      rcases hs with ⟨s, rfl⟩
      refine closure_minimal (fun _ ht => ?_)
        (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner V.continuous))
        (hd₂ v)
      rcases ht with ⟨t, rfl⟩
      change inner ℂ (U (f₁ s)) (f₂ t) = inner ℂ (f₁ s) (V (f₂ t)); rw [hU, hV, hin])
    (isClosed_eq (U.continuous.inner continuous_const) (continuous_id.inner continuous_const))
    (hd₁ u)
  let conj : (G₁ →L[ℂ] G₁) ≃⋆ₐ[ℂ] (G₂ →L[ℂ] G₂) :=
    { toFun := fun T => U.comp (T.comp V), invFun := fun S => V.comp (S.comp U),
      left_inv := fun T => ContinuousLinearMap.ext fun u => by
        change V (U (T (V (U u)))) = _; rw [hVU, hVU],
      right_inv := fun S => ContinuousLinearMap.ext fun v => by
        change U (V (S (U (V v)))) = _; rw [hUV, hUV],
      map_mul' := fun S T => ContinuousLinearMap.ext fun v => by
        change U (S (T (V v))) = U (S (V (U (T (V v))))); rw [hVU],
      map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp,
      map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp,
      map_star' := fun T => ContinuousLinearMap.ext fun v₂ => ext_inner_left ℂ fun v₁ => by
        rw [show star (U.comp (T.comp V)) = ContinuousLinearMap.adjoint (U.comp (T.comp V)) from
          rfl,
          ContinuousLinearMap.adjoint_inner_right]
        change inner ℂ v₁ (U ((star T) (V v₂))) = inner ℂ (U (T (V v₁))) v₂
        rw [← hUV v₁, hadj (V v₁), hVU, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right, hadj, hVU] }
  exact ⟨conj,
    fun T S h => eq_of_eq_on_dense hd₂ (by
      rintro _ ⟨s, rfl⟩; obtain ⟨s', h1, h2⟩ := h s
      change U (T (V (f₂ s))) = S (f₂ s); rw [hV, h1, hU, h2]),
    fun ω₁ ω₂ ⟨s₀, h1, h2⟩ T => by
      have hVω : V ω₂ = ω₁ := by rw [← h2, hV, h1]
      change inner ℂ ω₂ (U (T (V ω₂))) = _; rw [hVω, ← hUV ω₂, hadj, hVU, hVω]⟩

private theorem gns_mem_range_of_commute_span {G K : Type}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {P : VonNeumannAlgebra K} (τ : NormalFaithfulTracialState P)
    (π : P.toStarSubalgebra →⋆ₐ[ℂ] (G →L[ℂ] G)) (ω : G)
    (hd : Dense {u : G | ∃ x, u = π x ω}) (htr : ∀ x, inner ℂ ω (π x ω) = τ.toFun x)
    (Rr : P.toStarSubalgebra → (G →L[ℂ] G)) (hRr : ∀ y x, Rr y (π x ω) = π (x * y) ω)
    (hRrs : ∀ y, star (Rr y) = Rr (star y)) (A : StarSubalgebra ℂ (K →L[ℂ] K))
    (hA : (∀ a ∈ A, a ∈ P) ∧ P ≤ vonNeumannGenerate (A : Set (K →L[ℂ] K)))
    (S : Set (K →L[ℂ] K)) (hAS : A.toSubmodule = Submodule.span ℂ S) (T : G →L[ℂ] G)
    (hS : ∀ s ∈ S, ∀ hs : s ∈ P, T * Rr ⟨s, hs⟩ = Rr ⟨s, hs⟩ * T) :
    T ∈ Set.range π := by
  have hmP : ∀ u ∈ Submodule.span ℂ S, u ∈ P := fun u hu =>
    hA.1 u (by change u ∈ A.toSubmodule; rwa [hAS])
  have hcA : ∀ a (ha : a ∈ A), T * Rr ⟨a, hA.1 a ha⟩ = Rr ⟨a, hA.1 a ha⟩ * T := fun a ha =>
    Submodule.span_induction (p := fun u hu => T * Rr ⟨u, hmP u hu⟩ = Rr ⟨u, hmP u hu⟩ * T)
      (fun s hs => hS s hs (hmP s (Submodule.subset_span hs)))
      (by rw [show Rr ⟨0, hmP 0 (Submodule.zero_mem _)⟩ = 0 from
            eq_of_eq_on_dense hd (by rintro _ ⟨w, rfl⟩; change Rr 0 _ = _; simp [hRr])]; simp)
      (fun u v hu hv ihu ihv => by
        rw [show Rr ⟨u + v, hmP _ (Submodule.add_mem _ hu hv)⟩ =
            Rr ⟨u, hmP u hu⟩ + Rr ⟨v, hmP v hv⟩ from
          eq_of_eq_on_dense hd (by
            rintro _ ⟨w, rfl⟩
            change Rr (⟨u, hmP u hu⟩ + ⟨v, hmP v hv⟩) (π w ω) =
              Rr ⟨u, hmP u hu⟩ (π w ω) + Rr ⟨v, hmP v hv⟩ (π w ω)
            rw [hRr, hRr, hRr, mul_add, map_add, add_apply]), mul_add, add_mul, ihu, ihv])
      (fun z u hu ih => by
        have hsm : ∀ w : P.toStarSubalgebra,
            w * ⟨z • u, P.toStarSubalgebra.smul_mem (hmP u hu) z⟩ =
            ⟨z • (w * ⟨u, hmP u hu⟩).1, P.toStarSubalgebra.smul_mem (w * ⟨u, hmP u hu⟩).2 z⟩ :=
          fun w => Subtype.ext (mul_smul_comm z w.1 u)
        rw [show Rr ⟨z • u, hmP _ (Submodule.smul_mem _ z hu)⟩ = z • Rr ⟨u, hmP u hu⟩ from
          eq_of_eq_on_dense hd (by
            rintro _ ⟨w, rfl⟩; change Rr _ (π w ω) = z • (Rr _ (π w ω))
            rw [hRr, hRr, hsm, show π ⟨z • (w * ⟨u, hmP u hu⟩).1, _⟩ =
              z • π (w * ⟨u, hmP u hu⟩) from map_smul π z _, smul_apply]),
          mul_smul_comm, smul_mul_assoc, ih]) (by change a ∈ A.toSubmodule at ha; rwa [hAS] at ha)
  rw [gns_image_eq_vonNeumannGenerate P τ π ω hd htr]
  refine mem_vonNeumannGenerate_of_commute_right τ π ω hd htr Rr (fun x y => hRr y x) hRrs fun Y =>
    ContinuousLinearMap.ext fun v₂ => ext_inner_left ℂ fun v₁ => closure_minimal
      (fun _ hw₁ => by
        rcases hw₁ with ⟨w₁, rfl⟩
        refine closure_minimal (fun _ hw₂ => ?_)
          (isClosed_eq (continuous_const.inner (T * Rr Y).continuous)
            (continuous_const.inner (Rr Y * T).continuous)) (hd v₂)
        rcases hw₂ with ⟨w₂, rfl⟩
        refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
          (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)))
        rw [zero_add]
        let C : ℝ := ‖π w₁ ω‖ * ‖T‖ * ‖π w₂‖ + ‖π w₁‖ * ‖T (π w₂ ω)‖ + 1
        obtain ⟨a, haA, ha⟩ := trace_starSubalgebra_L2_approx P τ A hA.1 hA.2 Y
          (show 0 < (ε / C) ^ 2 by positivity)
        let D : P.toStarSubalgebra := Y - ⟨a, hA.1 a haA⟩
        have hRsub : ∀ u, Rr Y u - Rr ⟨a, hA.1 a haA⟩ u = Rr D u := fun u => congrArg (· u)
          (eq_of_eq_on_dense (T₁ := Rr Y - Rr ⟨a, hA.1 a haA⟩) (T₂ := Rr D) hd (by
            rintro _ ⟨w, rfl⟩
            change Rr Y (π w ω) - Rr ⟨a, hA.1 a haA⟩ (π w ω) = Rr D (π w ω)
            rw [hRr, hRr, hRr, ← sub_apply, ← map_sub, ← mul_sub]))
        have hL2 : ∀ E : P.toStarSubalgebra,
            (τ.toFun (star E * E)).re ≤ (ε / C) ^ 2 → ∀ w, ‖Rr E (π w ω)‖ ≤ ‖π w‖ * (ε / C) :=
          fun E hE w => by
            rw [hRr, map_mul]; refine ((π w).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            have hsq : ‖π E ω‖ ^ 2 = (τ.toFun (star E * E)).re := by
              rw [← inner_self_re_eq_norm_sq, gns_inner_eq_trace τ π ω htr]
            exact le_of_sq_le_sq (hsq.trans_le hE) (by positivity)
        have hD1 := hL2 D ha.le w₂
        have hD2 := hL2 (star D) (by rw [star_star, τ.map_mul_comm]; exact ha.le) w₁
        have hca := congrArg (fun S => inner ℂ (π w₁ ω) (S (π w₂ ω))) (hcA a haA)
        have hsp : inner ℂ (π w₁ ω) ((T * Rr Y) (π w₂ ω)) -
            inner ℂ (π w₁ ω) ((Rr Y * T) (π w₂ ω)) =
            inner ℂ (π w₁ ω) (T (Rr D (π w₂ ω))) -
            inner ℂ (Rr (star D) (π w₁ ω)) (T (π w₂ ω)) := by
          have e1 : inner ℂ (π w₁ ω) (T (Rr D (π w₂ ω))) =
              inner ℂ (π w₁ ω) ((T * Rr Y) (π w₂ ω)) -
              inner ℂ (π w₁ ω) ((T * Rr ⟨a, hA.1 a haA⟩) (π w₂ ω)) := by
            rw [← hRsub, map_sub, inner_sub_right]; rfl
          have e2 : inner ℂ (Rr (star D) (π w₁ ω)) (T (π w₂ ω)) =
              inner ℂ (π w₁ ω) ((Rr Y * T) (π w₂ ω)) -
              inner ℂ (π w₁ ω) ((Rr ⟨a, hA.1 a haA⟩ * T) (π w₂ ω)) := by
            rw [← hRrs, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_left, ← hRsub, inner_sub_right]; rfl
          rw [e1, e2, hca]; ring
        change ‖inner ℂ (π w₁ ω) ((T * Rr Y) (π w₂ ω)) -
          inner ℂ (π w₁ ω) ((Rr Y * T) (π w₂ ω))‖ ≤ ε
        rw [hsp]; refine (norm_sub_le _ _).trans ?_
        have b1 : ‖inner ℂ (π w₁ ω) (T (Rr D (π w₂ ω)))‖ ≤ ‖π w₁ ω‖ * ‖T‖ * ‖π w₂‖ * (ε / C) :=
          (norm_inner_le_norm _ _).trans (by
            have := mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left hD1 (norm_nonneg T))) (norm_nonneg (π w₁ ω)); linarith)
        have b2 : ‖inner ℂ (Rr (star D) (π w₁ ω)) (T (π w₂ ω))‖ ≤
            ‖π w₁‖ * ‖T (π w₂ ω)‖ * (ε / C) :=
          (norm_inner_le_norm _ _).trans (by
            have := mul_le_mul_of_nonneg_right hD2 (norm_nonneg (T (π w₂ ω))); linarith)
        have hC : C * (ε / C) = ε := mul_div_cancel₀ ε (by positivity)
        have : (‖π w₁ ω‖ * ‖T‖ * ‖π w₂‖ + ‖π w₁‖ * ‖T (π w₂ ω)‖) * (ε / C) ≤ C * (ε / C) :=
          mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
        linarith)
      (isClosed_eq (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)) (hd v₁)

theorem vna_mem_sub_of_trace_iso {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {R N : VonNeumannAlgebra E} {S N' : VonNeumannAlgebra F}
    (hNR : N ≤ R) (hNS : N' ≤ S)
    (μR : NormalFaithfulTracialState R) (μS : NormalFaithfulTracialState S)
    (Ψ : R.toStarSubalgebra ≃⋆ₐ[ℂ] S.toStarSubalgebra)
    (hΨtr : ∀ Z, μS.toFun (Ψ Z) = μR.toFun Z)
    (A : StarSubalgebra ℂ (E →L[ℂ] E))
    (hAN : (∀ a ∈ A, a ∈ N) ∧ N ≤ vonNeumannGenerate (A : Set (E →L[ℂ] E)))
    (G : Set (E →L[ℂ] E)) (hAG : A.toSubmodule = Submodule.span ℂ G)
    (hG : ∀ g ∈ G, ∀ hg : g ∈ R, (Ψ ⟨g, hg⟩).1 ∈ N')
    (Z : R.toStarSubalgebra) (hZ : Z.1 ∈ N) : (Ψ Z).1 ∈ N' := by
  have had := (trace_add_smul μS).1
  obtain ⟨E₀, _, hEtr, _, _, _, _⟩ := exists_conditional_expectation hNS μS
  let W := Ψ Z; let W₀ : S.toStarSubalgebra := ⟨(E₀ W).1, hNS (E₀ W).2⟩; let D := W - W₀
  have hre0 : (μS.toFun (star D * D)).re = 0 := le_antisymm
    (le_of_forall_pos_le_add fun ε hε => by
      rw [zero_add]
      obtain ⟨a, haA, ha⟩ := trace_starSubalgebra_L2_approx N (restrictTrace hNR μR)
        A hAN.1 hAN.2 ⟨Z.1, hZ⟩ hε
      let aS : R.toStarSubalgebra := ⟨a, hNR (hAN.1 a haA)⟩
      have hmR : ∀ u ∈ Submodule.span ℂ G, u ∈ R := fun u hu =>
        hNR (hAN.1 u (by change u ∈ A.toSubmodule; rwa [hAG]))
      have hΨa : (Ψ aS).1 ∈ N' := Submodule.span_induction
        (p := fun u hu => (Ψ ⟨u, hmR u hu⟩).1 ∈ N')
        (fun g hg => hG g hg (hmR g (Submodule.subset_span hg)))
        (by rw [show (⟨0, _⟩ : R.toStarSubalgebra) = 0 from rfl, map_zero]; exact N'.zero_mem)
        (fun p q hp hq ihp ihq => by
          rw [show (⟨p + q, _⟩ : R.toStarSubalgebra) = ⟨p, hmR p hp⟩ + ⟨q, hmR q hq⟩ from rfl,
            map_add]
          exact N'.add_mem ihp ihq)
        (fun z p hp ih => by
          rw [show (⟨z • p, _⟩ : R.toStarSubalgebra) =
            ⟨z • p, R.toStarSubalgebra.smul_mem (hmR p hp) z⟩ from rfl,
            show Ψ ⟨z • p, R.toStarSubalgebra.smul_mem (hmR p hp) z⟩ = z • Ψ ⟨p, hmR p hp⟩ from
              map_smul Ψ z ⟨p, hmR p hp⟩]
          exact N'.toStarSubalgebra.smul_mem ih z)
        (by change a ∈ A.toSubmodule at haA; rwa [hAG] at haA)
      let B := W₀ - Ψ aS
      have hBN : (star B).1 ∈ N' := N'.star_mem' (N'.sub_mem (E₀ W).2 hΨa)
      have hBD : μS.toFun (star B * D) = 0 := by
        rw [show star B * D = star B * W - star B * W₀ by simp [D, mul_sub],
          trace_sub μS, sub_eq_zero]
        exact (hEtr W ⟨(star B).1, hBN⟩).symm
      have hDB : μS.toFun (star D * B) = 0 := by
        have := trace_map_star μS (star B * D)
        rw [star_mul, star_star] at this; rw [this, hBD, star_zero]
      have hexp : μS.toFun (star (W - Ψ aS) * (W - Ψ aS)) =
          μS.toFun (star D * D) + μS.toFun (star B * B) := by
        rw [show W - Ψ aS = D + B by simp [D, B], star_add, add_mul, mul_add, mul_add,
          had, had, had, hBD, hDB, add_zero, zero_add]
      have heq : μS.toFun (star (W - Ψ aS) * (W - Ψ aS)) =
          μR.toFun (star (Z - aS) * (Z - aS)) := by
        rw [show star (W - Ψ aS) * (W - Ψ aS) = Ψ (star (Z - aS) * (Z - aS)) by
          simp [W, map_sub, map_star, map_mul], hΨtr]
      have hre := congrArg Complex.re (heq.symm.trans hexp)
      rw [Complex.add_re] at hre
      linarith [(μS.map_star_mul_self_nonneg B).1,
        show (μR.toFun (star (Z - aS) * (Z - aS))).re < ε from ha])
    (μS.map_star_mul_self_nonneg D).1
  have hD0 : D = 0 := μS.eq_zero_of_map_star_mul_self D
    (Complex.ext hre0 (μS.map_star_mul_self_nonneg D).2)
  change W.1 ∈ N'; rw [show W = W₀ from sub_eq_zero.mp hD0]; exact (E₀ W).2

private theorem amp_mul_amp {α β E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (d₁ : HilbertBasis α ℂ E) (d₂ : HilbertBasis β ℂ F) (x₁ x₂ : E →L[ℂ] E) (y₁ y₂ : F →L[ℂ] F) :
    ampL d₁ x₁ * ampR d₂ y₁ * (ampL d₁ x₂ * ampR d₂ y₂) =
      ampL d₁ (x₁ * x₂) * ampR d₂ (y₁ * y₂) := by
  rw [mul_assoc, ← mul_assoc (ampR d₂ y₁), ← ampL_comm_ampR d₁ d₂ x₂,
    mul_assoc, ← map_mul, ← mul_assoc, ← map_mul]

private theorem starAlgEquiv_of_gns_conj {G₁ G₂ E F : Type}
    [NormedAddCommGroup G₁] [InnerProductSpace ℂ G₁] [CompleteSpace G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℂ G₂] [CompleteSpace G₂]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {R : VonNeumannAlgebra E} {S : VonNeumannAlgebra F}
    (π₁ : R.toStarSubalgebra →⋆ₐ[ℂ] (G₁ →L[ℂ] G₁)) (h₁ : Function.Injective π₁)
    (π₂ : S.toStarSubalgebra →⋆ₐ[ℂ] (G₂ →L[ℂ] G₂)) (h₂ : Function.Injective π₂)
    (conj : (G₁ →L[ℂ] G₁) ≃⋆ₐ[ℂ] (G₂ →L[ℂ] G₂))
    (hf : ∀ Z, conj (π₁ Z) ∈ Set.range π₂) (hb : ∀ W, conj.symm (π₂ W) ∈ Set.range π₁) :
    ∃ Φ : R.toStarSubalgebra ≃⋆ₐ[ℂ] S.toStarSubalgebra, ∀ Z, π₂ (Φ Z) = conj (π₁ Z) := by
  have hch : ∀ Z, π₂ (hf Z).choose = conj (π₁ Z) := fun Z => (hf Z).choose_spec
  let φ : R.toStarSubalgebra →⋆ₐ[ℂ] S.toStarSubalgebra :=
    { toFun := fun Z => (hf Z).choose, map_one' := h₂ (by rw [hch]; simp),
      map_mul' := fun a c => h₂ (by rw [hch]; simp [map_mul, hch]),
      map_zero' := h₂ (by rw [hch]; simp),
      map_add' := fun a c => h₂ (by rw [hch]; simp [map_add, hch]),
      commutes' := fun z => h₂ (by rw [hch]; simp [Algebra.algebraMap_eq_smul_one]),
      map_star' := fun a => h₂ (by rw [hch]; simp [map_star, hch]) }
  exact ⟨StarAlgEquiv.ofBijective φ
    ⟨fun a c h => h₁ (conj.injective (show conj (π₁ a) = conj (π₁ c) by
        rw [← hch a, ← hch c]; exact congrArg π₂ h)),
      fun W => ⟨(hb W).choose, h₂ (by
        change π₂ (hf _).choose = _; rw [hch, (hb W).choose_spec, conj.apply_symm_apply])⟩⟩, hch⟩

private theorem finsupp_lc_inner {α G₁ G₂ : Type}
    [NormedAddCommGroup G₁] [InnerProductSpace ℂ G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℂ G₂]
    (v₁ : α → G₁) (v₂ : α → G₂) (h : ∀ q p, inner ℂ (v₁ q) (v₁ p) = inner ℂ (v₂ q) (v₂ p))
    (s t : α →₀ ℂ) :
    inner ℂ (Finsupp.linearCombination ℂ v₁ s) (Finsupp.linearCombination ℂ v₁ t) =
      inner ℂ (Finsupp.linearCombination ℂ v₂ s) (Finsupp.linearCombination ℂ v₂ t) := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right]
  exact Finset.sum_congr rfl fun p _ => congrArg (t p * ·)
    (Finset.sum_congr rfl fun q _ => congrArg (starRingEnd ℂ (s q) * ·) (h q p))

private theorem finsupp_lc_map {α G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (v : α → G) (T : G →L[ℂ] G) (m : α → α) (hm : ∀ q, T (v q) = v (m q)) (s : α →₀ ℂ) :
    T (Finsupp.linearCombination ℂ v s) = Finsupp.linearCombination ℂ v (s.mapDomain m) := by
  rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun q _ => (map_smul T (s q) (v q)).trans (congrArg (s q • ·) (hm q))

private theorem vnaTens_mono {α β E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (d₁ : HilbertBasis α ℂ E) (d₂ : HilbertBasis β ℂ F)
    {N₁ R₁ : VonNeumannAlgebra E} {N₂ R₂ : VonNeumannAlgebra F} (h1 : N₁ ≤ R₁) (h2 : N₂ ≤ R₂) :
    vnaTens d₁ d₂ N₁ N₂ ≤ vnaTens d₁ d₂ R₁ R₂ :=
  vonNeumannGenerate_mono (by
    rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    exacts [Or.inl ⟨x, h1 hx, rfl⟩, Or.inr ⟨y, h2 hy, rfl⟩])

private theorem vnaTensIso_mem_iff {ι₁ ι₂ κ₁ κ₂ H₁ H₂ K₁ K₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (c₁ : HilbertBasis κ₁ ℂ K₁) (c₂ : HilbertBasis κ₂ ℂ K₂)
    {M₁ N₁ : VonNeumannAlgebra H₁} {M₂ N₂ : VonNeumannAlgebra H₂}
    {Q₁ N₁' : VonNeumannAlgebra K₁} {Q₂ N₂' : VonNeumannAlgebra K₂}
    (τM : NormalFaithfulTracialState (vnaTens b₁ b₂ M₁ M₂))
    (τQ : NormalFaithfulTracialState (vnaTens c₁ c₂ Q₁ Q₂))
    (Φ₁ : M₁.toStarSubalgebra ≃⋆ₐ[ℂ] Q₁.toStarSubalgebra)
    (Φ₂ : M₂.toStarSubalgebra ≃⋆ₐ[ℂ] Q₂.toStarSubalgebra)
    (Φ : (vnaTens b₁ b₂ M₁ M₂).toStarSubalgebra ≃⋆ₐ[ℂ] (vnaTens c₁ c₂ Q₁ Q₂).toStarSubalgebra)
    (hΦp : ∀ (x : M₁.toStarSubalgebra) (y : M₂.toStarSubalgebra) hxy,
      (Φ ⟨ampL b₁ x.1 * ampR b₂ y.1, hxy⟩).1 = ampL c₁ (Φ₁ x).1 * ampR c₂ (Φ₂ y).1)
    (hΦtr : ∀ Z, τQ.toFun (Φ Z) = τM.toFun Z)
    (h1 : N₁ ≤ M₁) (h2 : N₂ ≤ M₂) (h1' : N₁' ≤ Q₁) (h2' : N₂' ≤ Q₂)
    (hm1 : ∀ x : M₁.toStarSubalgebra, x.1 ∈ N₁ ↔ (Φ₁ x).1 ∈ N₁')
    (hm2 : ∀ y : M₂.toStarSubalgebra, y.1 ∈ N₂ ↔ (Φ₂ y).1 ∈ N₂')
    (Z : (vnaTens b₁ b₂ M₁ M₂).toStarSubalgebra) :
    Z.1 ∈ vnaTens b₁ b₂ N₁ N₂ ↔ (Φ Z).1 ∈ vnaTens c₁ c₂ N₁' N₂' :=
  ⟨vna_mem_sub_of_trace_iso (vnaTens_mono b₁ b₂ h1 h2) (vnaTens_mono c₁ c₂ h1' h2') τM τQ Φ hΦtr
    (algTens b₁ b₂ N₁ N₂) (algTens_le_and_gen b₁ b₂ N₁ N₂) _ rfl (fun _ ⟨x, y, he⟩ hxy => by
      subst he; rw [hΦp ⟨x.1, h1 x.2⟩ ⟨y.1, h2 y.2⟩ hxy]
      exact (vnaTens c₁ c₂ N₁' N₂').mul_mem
        (subset_vonNeumannGenerate _ (Or.inl ⟨_, (hm1 _).mp x.2, rfl⟩))
        (subset_vonNeumannGenerate _ (Or.inr ⟨_, (hm2 _).mp y.2, rfl⟩))) Z,
  fun h => by
    have := vna_mem_sub_of_trace_iso (vnaTens_mono c₁ c₂ h1' h2') (vnaTens_mono b₁ b₂ h1 h2)
      τQ τM Φ.symm (fun W => by
          have := hΦtr (Φ.symm W); rw [Φ.apply_symm_apply] at this; exact this.symm)
      (algTens c₁ c₂ N₁' N₂') (algTens_le_and_gen c₁ c₂ N₁' N₂') _ rfl (fun _ ⟨u, v, he⟩ huv => by
        subst he; let x := Φ₁.symm ⟨u.1, h1' u.2⟩; let y := Φ₂.symm ⟨v.1, h2' v.2⟩
        have hx : (Φ₁ x).1 = u.1 := congrArg Subtype.val (Φ₁.apply_symm_apply ⟨u.1, h1' u.2⟩)
        have hy : (Φ₂ y).1 = v.1 := congrArg Subtype.val (Φ₂.apply_symm_apply ⟨v.1, h2' v.2⟩)
        have hxym : ampL b₁ x.1 * ampR b₂ y.1 ∈ vnaTens b₁ b₂ M₁ M₂ :=
          (vnaTens b₁ b₂ M₁ M₂).mul_mem (subset_vonNeumannGenerate _ (Or.inl ⟨x.1, x.2, rfl⟩))
            (subset_vonNeumannGenerate _ (Or.inr ⟨y.1, y.2, rfl⟩))
        have hp : Φ ⟨ampL b₁ x.1 * ampR b₂ y.1, hxym⟩ = ⟨ampL c₁ u.1 * ampR c₂ v.1, huv⟩ :=
          Subtype.ext ((hΦp x y hxym).trans (by rw [hx, hy]))
        rw [← hp, Φ.symm_apply_apply]
        exact (vnaTens b₁ b₂ N₁ N₂).mul_mem
          (subset_vonNeumannGenerate _ (Or.inl ⟨x.1, (hm1 x).mpr (by rw [hx]; exact u.2), rfl⟩))
          (subset_vonNeumannGenerate _ (Or.inr ⟨y.1, (hm2 y).mpr (by rw [hy]; exact v.2), rfl⟩)))
      (Φ Z) h
    rwa [Φ.symm_apply_apply] at this⟩

private theorem gns_mul_apply {E G : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {R : VonNeumannAlgebra E} (π : R.toStarSubalgebra →⋆ₐ[ℂ] (G →L[ℂ] G))
    (a b : R.toStarSubalgebra) (ω : G) : π a (π b ω) = π (a * b) ω := by
  rw [← clm_mul_apply, ← map_mul]

private theorem conj_comm_of_eq {G₁ G₂ : Type}
    [NormedAddCommGroup G₁] [InnerProductSpace ℂ G₁] [CompleteSpace G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℂ G₂] [CompleteSpace G₂]
    (c : (G₁ →L[ℂ] G₁) ≃⋆ₐ[ℂ] (G₂ →L[ℂ] G₂)) {A B : G₁ →L[ℂ] G₁} {C : G₂ →L[ℂ] G₂}
    (hC : c B = C) (hAB : A * B = B * A) : c A * C = C * c A := by
  rw [← hC, ← map_mul, ← map_mul, hAB]

private theorem gns_one_apply {E G : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {R : VonNeumannAlgebra E} (π : R.toStarSubalgebra →⋆ₐ[ℂ] (G →L[ℂ] G)) (ω : G) :
    π 1 ω = ω := by
  rw [map_one, one_apply_eq_self]

theorem exists_gns_iso {idx E F : Type} [Mul idx] [One idx]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {R : VonNeumannAlgebra E} {S : VonNeumannAlgebra F}
    (τ₁ : NormalFaithfulTracialState R) (τ₂ : NormalFaithfulTracialState S)
    (A₁ : StarSubalgebra ℂ (E →L[ℂ] E))
    (hA₁ : (∀ a ∈ A₁, a ∈ R) ∧ R ≤ vonNeumannGenerate (A₁ : Set (E →L[ℂ] E)))
    (A₂ : StarSubalgebra ℂ (F →L[ℂ] F))
    (hA₂ : (∀ a ∈ A₂, a ∈ S) ∧ S ≤ vonNeumannGenerate (A₂ : Set (F →L[ℂ] F)))
    (v₁ : idx → E →L[ℂ] E) (v₂ : idx → F →L[ℂ] F)
    (hv₁ : ∀ p, v₁ p ∈ A₁) (hv₂ : ∀ p, v₂ p ∈ A₂)
    (hsp₁ : A₁.toSubmodule = Submodule.span ℂ (Set.range v₁))
    (hsp₂ : A₂.toSubmodule = Submodule.span ℂ (Set.range v₂))
    (h1₁ : v₁ 1 = 1) (h1₂ : v₂ 1 = 1)
    (hm₁ : ∀ p q, v₁ p * v₁ q = v₁ (p * q)) (hm₂ : ∀ p q, v₂ p * v₂ q = v₂ (p * q))
    (htr : ∀ q p, τ₁.toFun ⟨star (v₁ q) * v₁ p,
        R.mul_mem (R.star_mem' (hA₁.1 _ (hv₁ q))) (hA₁.1 _ (hv₁ p))⟩ =
      τ₂.toFun ⟨star (v₂ q) * v₂ p,
        S.mul_mem (S.star_mem' (hA₂.1 _ (hv₂ q))) (hA₂.1 _ (hv₂ p))⟩) :
    ∃ Φ : R.toStarSubalgebra ≃⋆ₐ[ℂ] S.toStarSubalgebra,
      (∀ p, (Φ ⟨v₁ p, hA₁.1 _ (hv₁ p)⟩).1 = v₂ p) ∧ ∀ Z, τ₂.toFun (Φ Z) = τ₁.toFun Z := by
  obtain ⟨G₁, n₁, i₁, c₁, π₁, ω₁, hi₁, hd₁, ht₁⟩ := exists_gns_representation R τ₁
  obtain ⟨G₂, n₂, i₂, c₂, π₂, ω₂, hi₂, hd₂, ht₂⟩ := exists_gns_representation S τ₂
  let _ := n₁; let _ := i₁; let _ := c₁; let _ := n₂; let _ := i₂; let _ := c₂
  let e₁ : idx → R.toStarSubalgebra := fun p => ⟨v₁ p, hA₁.1 _ (hv₁ p)⟩
  let e₂ : idx → S.toStarSubalgebra := fun p => ⟨v₂ p, hA₂.1 _ (hv₂ p)⟩
  let f₁ : (idx →₀ ℂ) →ₗ[ℂ] G₁ := Finsupp.linearCombination ℂ fun p => π₁ (e₁ p) ω₁
  let f₂ : (idx →₀ ℂ) →ₗ[ℂ] G₂ := Finsupp.linearCombination ℂ fun p => π₂ (e₂ p) ω₂
  have hdf₁ : Dense (f₁.range : Set G₁) :=
    dense_gns_finsupp_range R τ₁ π₁ ω₁ hd₁ ht₁ A₁ hA₁.1 hA₁.2 (Set.range v₁)
      (fun _ h => hsp₁.le h) (by rintro _ ⟨p, rfl⟩; exact hv₁ p)
      f₁ (by rintro _ ⟨p, rfl⟩ _; exact ⟨Finsupp.single p 1, finsupp_lc_single_one _ p⟩)
  have hdf₂ : Dense (f₂.range : Set G₂) :=
    dense_gns_finsupp_range S τ₂ π₂ ω₂ hd₂ ht₂ A₂ hA₂.1 hA₂.2 (Set.range v₂)
      (fun _ h => hsp₂.le h) (by rintro _ ⟨p, rfl⟩; exact hv₂ p)
      f₂ (by rintro _ ⟨p, rfl⟩ _; exact ⟨Finsupp.single p 1, finsupp_lc_single_one _ p⟩)
  obtain ⟨conj, hconj, hctr⟩ := starAlgEquiv_of_dense_isom f₁ f₂ hdf₁ hdf₂
    (finsupp_lc_inner _ _ fun q p => by
      rw [gns_inner_eq_trace τ₁ π₁ ω₁ ht₁, gns_inner_eq_trace τ₂ π₂ ω₂ ht₂]; exact htr q p)
  have hcL : ∀ p, conj (π₁ (e₁ p)) = π₂ (e₂ p) := fun p =>
    hconj _ _ fun s => ⟨s.mapDomain (p * ·),
      finsupp_lc_map _ _ _ (fun q => (gns_mul_apply π₁ _ _ ω₁).trans
        (congrArg (π₁ · ω₁) (Subtype.ext (hm₁ p q)))) s,
      finsupp_lc_map _ _ _ (fun q => (gns_mul_apply π₂ _ _ ω₂).trans
        (congrArg (π₂ · ω₂) (Subtype.ext (hm₂ p q)))) s⟩
  obtain ⟨R₁, hR₁, _, hR₁s, hR₁c⟩ := exists_right_mul_hom τ₁ π₁ ω₁ hd₁ ht₁
  obtain ⟨R₂, hR₂, _, hR₂s, hR₂c⟩ := exists_right_mul_hom τ₂ π₂ ω₂ hd₂ ht₂
  have hcR : ∀ p, conj (R₁ (e₁ p)) = R₂ (e₂ p) := fun p =>
    hconj _ _ fun s => ⟨s.mapDomain (· * p),
      finsupp_lc_map _ _ _ (fun q => (hR₁ _ _).trans
        (congrArg (π₁ · ω₁) (Subtype.ext (hm₁ q p)))) s,
      finsupp_lc_map _ _ _ (fun q => (hR₂ _ _).trans
        (congrArg (π₂ · ω₂) (Subtype.ext (hm₂ q p)))) s⟩
  obtain ⟨Φ, hch⟩ := starAlgEquiv_of_gns_conj π₁ hi₁ π₂ hi₂ conj
    (fun Z => gns_mem_range_of_commute_span τ₂ π₂ ω₂ hd₂ ht₂ R₂ (fun y x => hR₂ x y) hR₂s A₂ hA₂
      _ hsp₂ (conj (π₁ Z)) (by
        rintro _ ⟨p, rfl⟩ _
        exact conj_comm_of_eq conj (hcR p)
          ((VonNeumannAlgebra.mem_commutant_iff.mp (hR₁c (e₁ p))) (π₁ Z)
            (subset_vonNeumannGenerate _ ⟨Z, rfl⟩))))
    (fun W => gns_mem_range_of_commute_span τ₁ π₁ ω₁ hd₁ ht₁ R₁ (fun y x => hR₁ x y) hR₁s A₁ hA₁
      _ hsp₁ (conj.symm (π₂ W)) (by
        rintro _ ⟨p, rfl⟩ _
        exact conj_comm_of_eq conj.symm
          ((congrArg conj.symm (hcR p).symm).trans (conj.symm_apply_apply _))
          ((VonNeumannAlgebra.mem_commutant_iff.mp (hR₂c (e₂ p))) (π₂ W)
            (subset_vonNeumannGenerate _ ⟨W, rfl⟩))))
  exact ⟨Φ, fun p => congrArg Subtype.val (hi₂ ((hch _).trans (hcL p))), fun Z => by
    rw [← ht₂, hch, hctr ω₁ ω₂ ⟨Finsupp.single 1 1,
      (finsupp_lc_single_one _ 1).trans ((congrArg (π₁ · ω₁) (Subtype.ext h1₁)).trans
        (gns_one_apply π₁ ω₁)),
      (finsupp_lc_single_one _ 1).trans ((congrArg (π₂ · ω₂) (Subtype.ext h1₂)).trans
        (gns_one_apply π₂ ω₂))⟩, ht₁]⟩

private theorem exists_vnaTensIso {ι₁ ι₂ κ₁ κ₂ H₁ H₂ K₁ K₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (c₁ : HilbertBasis κ₁ ℂ K₁) (c₂ : HilbertBasis κ₂ ℂ K₂)
    {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    {Q₁ : VonNeumannAlgebra K₁} {Q₂ : VonNeumannAlgebra K₂}
    (τ₁ : NormalFaithfulTracialState M₁) (τ₂ : NormalFaithfulTracialState M₂)
    (Φ₁ : M₁.toStarSubalgebra ≃⋆ₐ[ℂ] Q₁.toStarSubalgebra)
    (Φ₂ : M₂.toStarSubalgebra ≃⋆ₐ[ℂ] Q₂.toStarSubalgebra) :
    ∃ Φ : (vnaTens b₁ b₂ M₁ M₂).toStarSubalgebra ≃⋆ₐ[ℂ] (vnaTens c₁ c₂ Q₁ Q₂).toStarSubalgebra,
      (∀ (x : M₁.toStarSubalgebra) (y : M₂.toStarSubalgebra),
        (Φ ⟨ampL b₁ x.1 * ampR b₂ y.1, (vnaTens b₁ b₂ M₁ M₂).mul_mem
          (subset_vonNeumannGenerate _ (Or.inl ⟨x.1, x.2, rfl⟩))
          (subset_vonNeumannGenerate _ (Or.inr ⟨y.1, y.2, rfl⟩))⟩).1 =
          ampL c₁ (Φ₁ x).1 * ampR c₂ (Φ₂ y).1) ∧
      (∀ (N₁ : VonNeumannAlgebra H₁) (N₂ : VonNeumannAlgebra H₂) (N₁' : VonNeumannAlgebra K₁)
        (N₂' : VonNeumannAlgebra K₂), N₁ ≤ M₁ → N₂ ≤ M₂ → N₁' ≤ Q₁ → N₂' ≤ Q₂ →
        (∀ x : M₁.toStarSubalgebra, x.1 ∈ N₁ ↔ (Φ₁ x).1 ∈ N₁') →
        (∀ y : M₂.toStarSubalgebra, y.1 ∈ N₂ ↔ (Φ₂ y).1 ∈ N₂') →
        ∀ Z : (vnaTens b₁ b₂ M₁ M₂).toStarSubalgebra,
          Z.1 ∈ vnaTens b₁ b₂ N₁ N₂ ↔ (Φ Z).1 ∈ vnaTens c₁ c₂ N₁' N₂') := by
  let σ₁ := starAlgEquivPullbackTrace Φ₁.symm τ₁
  let σ₂ := starAlgEquivPullbackTrace Φ₂.symm τ₂
  obtain ⟨τM, hτMp, _⟩ := exists_vnaTensTrace b₁ b₂ τ₁ τ₂
  obtain ⟨τQ, hτQp, _⟩ := exists_vnaTensTrace c₁ c₂ σ₁ σ₂
  obtain ⟨Φ, hΦp, hΦtr⟩ := exists_gns_iso (idx := M₁.toStarSubalgebra × M₂.toStarSubalgebra)
    τM τQ (algTens b₁ b₂ M₁ M₂) (algTens_le_and_gen b₁ b₂ M₁ M₂)
    (algTens c₁ c₂ Q₁ Q₂) (algTens_le_and_gen c₁ c₂ Q₁ Q₂)
    (fun p => ampL b₁ p.1.1 * ampR b₂ p.2.1) (fun p => ampL c₁ (Φ₁ p.1).1 * ampR c₂ (Φ₂ p.2).1)
    (fun p => Submodule.subset_span ⟨p.1, p.2, rfl⟩)
    (fun p => Submodule.subset_span ⟨Φ₁ p.1, Φ₂ p.2, rfl⟩)
    (congrArg (Submodule.span ℂ) (Set.ext fun t =>
      ⟨fun ⟨x, y, h⟩ => ⟨(x, y), h.symm⟩, fun ⟨p, h⟩ => ⟨p.1, p.2, h.symm⟩⟩))
    (congrArg (Submodule.span ℂ) (Set.ext fun t =>
      ⟨fun ⟨u, v, h⟩ => ⟨(Φ₁.symm u, Φ₂.symm v), by
        dsimp; rw [Φ₁.apply_symm_apply, Φ₂.apply_symm_apply]; exact h.symm⟩,
       fun ⟨p, h⟩ => ⟨Φ₁ p.1, Φ₂ p.2, h.symm⟩⟩))
    (by change ampL b₁ 1 * ampR b₂ 1 = 1; rw [map_one, map_one, one_mul])
    (by change ampL c₁ (Φ₁ 1).1 * ampR c₂ (Φ₂ 1).1 = 1
        rw [map_one Φ₁, map_one Φ₂]; change ampL c₁ 1 * ampR c₂ 1 = 1
        rw [map_one, map_one, one_mul])
    (fun p q => amp_mul_amp b₁ b₂ p.1.1 q.1.1 p.2.1 q.2.1)
    (fun p q => (amp_mul_amp c₁ c₂ _ _ _ _).trans (congrArg₂ (· * ·)
      (congrArg (ampL c₁) (congrArg Subtype.val (map_mul Φ₁ p.1 q.1).symm))
      (congrArg (ampR c₂) (congrArg Subtype.val (map_mul Φ₂ p.2 q.2).symm))))
    (fun q p => by
      have h1 := hτMp (star q.1 * p.1) (star q.2 * p.2)
      have h2 := hτQp (star (Φ₁ q.1) * Φ₁ p.1) (star (Φ₂ q.2) * Φ₂ p.2)
      exact ((congrArg τM.toFun (Subtype.ext (amp_star_mul_amp b₁ b₂ q.1.1 p.1.1 q.2.1
        p.2.1))).trans
        h1).trans (((congrArg₂ (· * ·) (pullback_star_mul τ₁ Φ₁ q.1 p.1)
          (pullback_star_mul τ₂ Φ₂ q.2 p.2)).symm.trans h2.symm).trans
            (congrArg τQ.toFun (Subtype.ext
              (amp_star_mul_amp c₁ c₂ (Φ₁ q.1).1 (Φ₁ p.1).1 (Φ₂ q.2).1 (Φ₂ p.2).1)).symm)))
  exact ⟨Φ, fun x y => hΦp (x, y), fun N₁ N₂ N₁' N₂' =>
    vnaTensIso_mem_iff b₁ b₂ c₁ c₂ τM τQ Φ₁ Φ₂ Φ (fun x y _ => hΦp (x, y)) hΦtr⟩

private theorem vec_state_eq_trace_of_starSubalgebra {K : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Q : VonNeumannAlgebra K) (τ : NormalFaithfulTracialState Q) (Ω : K)
    (A₀ : StarSubalgebra ℂ (K →L[ℂ] K)) (hA₁ : ∀ t ∈ A₀, t ∈ Q)
    (hA₂ : Q ≤ vonNeumannGenerate (A₀ : Set (K →L[ℂ] K)))
    (hA₀eq : ∀ a (ha : a ∈ A₀), inner ℂ Ω (a Ω) = τ.toFun ⟨a, hA₁ a ha⟩)
    (W : Q.toStarSubalgebra) : inner ℂ Ω (W.1 Ω) = τ.toFun W := by
  obtain ⟨α, ζ, hζs, hζ⟩ := trace_vec_sum Q τ
  let fn : Q.toStarSubalgebra → ℂ := fun X => inner ℂ Ω (X.1 Ω) - τ.toFun X
  have hsa : ∀ X : Q.toStarSubalgebra, IsSelfAdjoint X.1 → fn X = 0 := fun X hXsa =>
    norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => by
      rw [zero_add]; classical
      let B : ℝ := ‖X.1‖ + 1
      have hBp : 0 < B := by dsimp only [B]; positivity
      let M : ℝ := 3 * B + 1
      have hMp : 0 < M := by dsimp only [M]; positivity
      obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp
        (Metric.tendsto_nhds.mp hζs.hasSum (ε / (3 * M)) (div_pos hε (by linarith)))
      have htail : ∑' p : ↥((F : Set α)ᶜ), ‖ζ p.1‖ ^ 2 ≤ ε / (3 * M) := by
        have := hζs.sum_add_tsum_compl (s := F)
        have hd' := hF F le_rfl; rw [Real.dist_eq, abs_lt] at hd'; linarith
      let eF : Fin F.card ≃ F := F.equivFin.symm
      let K₂ : ℝ := B * (‖Ω‖ + (F.card : ℝ) * (∑ j, ‖ζ (eF j).1‖ + 1) + 1) + 1
      have hKp : 0 < K₂ := by
        have : 0 ≤ B * (‖Ω‖ + (F.card : ℝ) * (∑ j, ‖ζ (eF j).1‖ + 1) + 1) :=
          mul_nonneg hBp.le (by positivity)
        dsimp only [K₂]; linarith
      obtain ⟨c, hcA, hcn, hcv⟩ := kaplansky_approx_selfAdjoint A₀
        (real_smul_mem _ B⁻¹ (hA₂ X.2))
        (by rw [real_smul_eq, IsSelfAdjoint, star_smul, hXsa.star_eq]; simp)
        (by
          have hbn := Real.norm_of_nonneg (inv_nonneg.mpr hBp.le)
          rw [real_smul_eq, norm_smul, Complex.norm_real, hbn]
          exact inv_mul_le_one_of_le₀ (by dsimp only [B]; linarith) hBp.le)
        (Fin.cons Ω fun j => ζ (eF j).1) (δ := ε / (3 * K₂)) (div_pos hε (by linarith))
      have hcM : (B : ℂ) • c ∈ A₀ := A₀.smul_mem hcA _
      let D : Q.toStarSubalgebra := X - ⟨(B : ℂ) • c, hA₁ _ hcM⟩
      have hfe : fn X = inner ℂ Ω (D.1 Ω) - ∑' i, inner ℂ (ζ i) (D.1 (ζ i)) := by
        rw [← (hζ D).2]; dsimp only [fn, D]
        rw [trace_sub τ, ← hA₀eq _ hcM]
        rw [show D.1 Ω = X.1 Ω - ((B : ℂ) • c) Ω from rfl, inner_sub_right]; ring
      have hsp : D.1 = (B : ℂ) • (B⁻¹ • X.1 - c) := by
        change X.1 - (B : ℂ) • c = _
        rw [real_smul_eq, smul_sub, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hBp.ne', Complex.ofReal_one, one_smul]
      have hDn : ‖D.1‖ ≤ M - 1 := (norm_sub_le X.1 ((B : ℂ) • c)).trans (by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hBp.le]
        have : ‖X.1‖ ≤ B := by dsimp only [B]; linarith
        dsimp only [M]; nlinarith)
      have hK3 : K₂ * (ε / (3 * K₂)) = ε / 3 := by
        have h3K : (3 * K₂) ≠ 0 := by linarith
        field_simp [h3K]
      have heK : 0 < ε / (3 * K₂) := div_pos hε (by linarith)
      have h1 : ‖inner ℂ Ω (D.1 Ω)‖ ≤ ε / 3 := (norm_inner_le_norm Ω (D.1 Ω)).trans (by
        have hv : ‖D.1 Ω‖ ≤ B * (ε / (3 * K₂)) := by
          rw [hsp, smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hBp.le]
          exact mul_le_mul_of_nonneg_left (by simpa only [Fin.cons_zero] using (hcv 0).le) hBp.le
        have hm := mul_le_mul_of_nonneg_left hv (norm_nonneg Ω)
        have hbk : B * ‖Ω‖ ≤ K₂ := by
          have : 0 ≤ B * ((F.card : ℝ) * (∑ j, ‖ζ (eF j).1‖ + 1) + 1) :=
            mul_nonneg hBp.le (by positivity)
          dsimp only [K₂]; linarith
        nlinarith [mul_le_mul_of_nonneg_right hbk heK.le])
      have h2 : ‖∑ i ∈ F, inner ℂ (ζ i) (D.1 (ζ i))‖ ≤ ε / 3 := by
        rw [← Finset.sum_coe_sort F, ← eF.sum_comp]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
          (g := fun _ => B * (∑ k, ‖ζ (eF k).1‖ + 1) * (ε / (3 * K₂)))
          fun j _ => (norm_inner_le_norm _ _).trans ?_).trans ?_)
        · have hv : ‖D.1 (ζ (eF j).1)‖ ≤ B * (ε / (3 * K₂)) := by
            rw [hsp, smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hBp.le]
            exact mul_le_mul_of_nonneg_left
              (by simpa only [Fin.cons_succ] using (hcv j.succ).le) hBp.le
          have hz : ‖ζ (eF j).1‖ ≤ ∑ k, ‖ζ (eF k).1‖ + 1 :=
            (Finset.single_le_sum (f := fun k => ‖ζ (eF k).1‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans (by linarith)
          exact (mul_le_mul hz hv (norm_nonneg _) (by positivity)).trans_eq (by ring)
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hbk : (F.card : ℝ) * (B * (∑ k, ‖ζ (eF k).1‖ + 1)) ≤ K₂ := by
            have : 0 ≤ B * (‖Ω‖ + 1) := mul_nonneg hBp.le (by positivity)
            dsimp only [K₂]; linarith
          nlinarith [mul_le_mul_of_nonneg_right hbk heK.le]
      have h3 : ‖∑' p : ↥((F : Set α)ᶜ), inner ℂ (ζ p.1) (D.1 (ζ p.1))‖ ≤ ε / 3 := by
        have hpt : ∀ p : ↥((F : Set α)ᶜ), ‖inner ℂ (ζ p.1) (D.1 (ζ p.1))‖ ≤ (M - 1) * ‖ζ p.1‖ ^ 2 :=
          fun p => (norm_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_left ((D.1.le_opNorm _).trans
              (mul_le_mul_of_nonneg_right hDn (norm_nonneg _))) (norm_nonneg (ζ p.1))).trans_eq
              (by ring))
        have hle := (norm_tsum_le_tsum_norm (((hζ D).1).subtype (F : Set α)ᶜ).norm).trans
          (Summable.tsum_le_tsum hpt (((hζ D).1).subtype (F : Set α)ᶜ).norm
            ((hζs.subtype (F : Set α)ᶜ).mul_left (M - 1)))
        rw [tsum_mul_left] at hle
        have hM3 : M * (ε / (3 * M)) = ε / 3 := by
          have h3M : (3 * M) ≠ 0 := by linarith
          field_simp [h3M]
        have htl := mul_le_mul_of_nonneg_left htail (show 0 ≤ M - 1 by dsimp only [M]; linarith)
        have hle' : ‖∑' p : ↥((F : Set α)ᶜ), inner ℂ (ζ p.1) (D.1 (ζ p.1))‖ ≤
            (M - 1) * ∑' p : ↥((F : Set α)ᶜ), ‖ζ p.1‖ ^ 2 := hle
        linarith [show 0 < ε / (3 * M) from div_pos hε (by linarith)]
      rw [hfe, ← ((hζ D).1).sum_add_tsum_compl (s := F)]
      have ht1 := norm_sub_le (inner ℂ Ω (D.1 Ω))
        (∑ i ∈ F, inner ℂ (ζ i) (D.1 (ζ i)) + ∑' p : ↥((F : Set α)ᶜ), inner ℂ (ζ p.1) (D.1 (ζ p.1)))
      have ht2 := norm_add_le (∑ i ∈ F, inner ℂ (ζ i) (D.1 (ζ i)))
        (∑' p : ↥((F : Set α)ᶜ), inner ℂ (ζ p.1) (D.1 (ζ p.1)))
      linarith) (norm_nonneg _))
  obtain ⟨Wr, Wi, hrQ, hiQ, hr, hi, hWd⟩ := cartesian_decomp W.2
  refine sub_eq_zero.mp ?_
  have hsp : fn W = fn ⟨Wr, hrQ⟩ + Complex.I * fn ⟨Wi, hiQ⟩ := by
    have hsm : τ.toFun ⟨Complex.I • Wi, Q.toStarSubalgebra.smul_mem hiQ Complex.I⟩ =
        Complex.I * τ.toFun ⟨Wi, hiQ⟩ := (trace_add_smul τ).2 Complex.I ⟨Wi, hiQ⟩
    have hW : W = ⟨Wr, hrQ⟩ + ⟨Complex.I • Wi, Q.toStarSubalgebra.smul_mem hiQ Complex.I⟩ :=
      Subtype.ext hWd
    dsimp only [fn]; rw [hW, (trace_add_smul τ).1, hsm]
    change inner ℂ Ω (Wr Ω + Complex.I • Wi Ω) - _ = _
    rw [inner_add_right, inner_smul_right]; ring
  change fn W = 0; rw [hsp, hsa ⟨Wr, hrQ⟩ hr, hsa ⟨Wi, hiQ⟩ hi, mul_zero, add_zero]

private theorem pureTens_pair_dense {κ₁ κ₂ K₁ K₂ : Type}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (c₁ : HilbertBasis κ₁ ℂ K₁) (c₂ : HilbertBasis κ₂ ℂ K₂) (S₁ : Set K₁) (S₂ : Set K₂)
    (h1 : Dense S₁) (h2 : Dense S₂) (T : Submodule ℂ (HTens κ₁ κ₂))
    (hT : ∀ x ∈ S₁, ∀ y ∈ S₂, pureTens c₁ c₂ x y ∈ T) : Dense (T : Set (HTens κ₁ κ₂)) :=
  fun w => Metric.mem_closure_iff.mpr fun ε hε => by
    have hL := pureTens_lin c₁ c₂
    obtain ⟨v, hv, hwv⟩ := Metric.mem_closure_iff.mp (pureTens_span_dense c₁ c₂ w)
      (ε / 2) (half_pos hε)
    obtain ⟨t, ht, hvt⟩ := Submodule.span_induction
      (p := fun z _ => ∀ δ > 0, ∃ t ∈ T, dist z t < δ)
      (fun _ h δ hδ => by
        rcases h with ⟨a, b, rfl⟩
        obtain ⟨x, hx, hax⟩ := Metric.mem_closure_iff.mp (h1 a)
          (δ / (2 * (‖b‖ + 1))) (by positivity)
        obtain ⟨y, hy, hby⟩ := Metric.mem_closure_iff.mp (h2 b)
          (δ / (2 * (‖x‖ + 1))) (by positivity)
        refine ⟨pureTens c₁ c₂ x y, hT x hx y hy, ?_⟩
        have hsp : pureTens c₁ c₂ a b - pureTens c₁ c₂ x y =
            pureTens c₁ c₂ (a - x) b + pureTens c₁ c₂ x (b - y) := by
          have e1 := hL.1 (a - x) x b; rw [sub_add_cancel] at e1
          have e2 := hL.2.2.1 x (b - y) y; rw [sub_add_cancel] at e2
          rw [e1, e2]; abel
        rw [dist_eq_norm, hsp]; refine (norm_add_le _ _).trans_lt ?_
        rw [pureTens_norm, pureTens_norm, ← dist_eq_norm a x, ← dist_eq_norm b y]
        have k1 : ‖b‖ * (δ / (2 * (‖b‖ + 1))) < δ / 2 := by
          rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg b]
        have k2 : ‖x‖ * (δ / (2 * (‖x‖ + 1))) < δ / 2 := by
          rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg x]
        nlinarith [mul_le_mul_of_nonneg_right hax.le (norm_nonneg b),
          mul_le_mul_of_nonneg_left hby.le (norm_nonneg x)])
      (fun δ hδ => ⟨0, T.zero_mem, by simpa⟩)
      (fun p q _ _ ihp ihq δ hδ => by
        obtain ⟨tp, htp, dp⟩ := ihp (δ / 2) (half_pos hδ)
        obtain ⟨tq, htq, dq⟩ := ihq (δ / 2) (half_pos hδ)
        refine ⟨tp + tq, T.add_mem htp htq, ?_⟩
        rw [dist_eq_norm, show p + q - (tp + tq) = (p - tp) + (q - tq) by abel]
        rw [dist_eq_norm] at dp dq; linarith [norm_add_le (p - tp) (q - tq)])
      (fun z p _ ih δ hδ => by
        obtain ⟨tp, htp, dp⟩ := ih (δ / (‖z‖ + 1)) (by positivity)
        refine ⟨z • tp, T.smul_mem z htp, ?_⟩
        rw [dist_eq_norm, ← smul_sub, norm_smul]; rw [dist_eq_norm] at dp
        have : ‖z‖ * (δ / (‖z‖ + 1)) < δ := by
          rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; linarith
        nlinarith [mul_le_mul_of_nonneg_left dp.le (norm_nonneg z)]) hv (ε / 2) (half_pos hε)
    exact ⟨t, ht, (dist_triangle w v t).trans_lt (by linarith)⟩

theorem mem_comm_of_gen {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {Q : VonNeumannAlgebra K} {S : Set (K →L[ℂ] K)}
    (hQ : Q = vonNeumannGenerate S) (s : K →L[ℂ] K)
    (h : ∀ y ∈ S, s * y = y * s ∧ s * star y = star y * s) : s ∈ Q.commutant := by
  have hle : Q ≤ (vonNeumannGenerate {s}).commutant := hQ ▸ vonNeumannGenerate_le_iff.mpr
    fun y hy => mem_commutant_vonNeumannGenerate_iff.mpr fun _ he => he ▸
      ⟨(h y hy).1, by simpa only [star_mul, star_star] using congrArg star (h y hy).2.symm⟩
  exact VonNeumannAlgebra.mem_commutant_iff.mpr fun w hw =>
    ((VonNeumannAlgebra.mem_commutant_iff.mp (hle hw)) s (subset_vonNeumannGenerate _ rfl)).symm

private theorem central_support_dense {K : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Q₀ Q₁ : VonNeumannAlgebra K} (hq : Q₀ ≤ Q₁) (hfac : IsFactor Q₁)
    (e : K →L[ℂ] K) (he : e ∈ Q₁) (he0 : e ≠ 0) (hesa : IsSelfAdjoint e) (heid : e * e = e)
    (hqg : Q₁ = vonNeumannGenerate ((Q₀ : Set (K →L[ℂ] K)) ∪ {e})) :
    Dense (Submodule.span ℂ {u : K | ∃ x ∈ Q₀, ∃ v, u = x (e v)} : Set K) := by
  let V := (Submodule.span ℂ {u : K | ∃ x ∈ Q₀, ∃ v, u = x (e v)}).topologicalClosure
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let p : K →L[ℂ] K := V.starProjection
  have hpsa : IsSelfAdjoint p := isSelfAdjoint_starProjection V
  have hinv : ∀ R : K →L[ℂ] K, (∀ u ∈ V, R u ∈ V) → (∀ u ∈ V, (star R) u ∈ V) → p * R = R * p :=
    fun R h1 h2 => by
      have f : ∀ S : K →L[ℂ] K, (∀ u ∈ V, S u ∈ V) → p * S * p = S * p := fun S hS =>
        ContinuousLinearMap.ext fun u => Submodule.starProjection_eq_self_iff.mpr
          (hS _ (Submodule.starProjection_apply_mem V u))
      have b := congrArg star (f (star R) h2)
      simp only [star_mul, star_star, hpsa.star_eq] at b
      exact (b.symm.trans (mul_assoc p R p).symm).trans (f R h1)
  have hcl : ∀ R : K →L[ℂ] K, (∀ x ∈ Q₀, ∀ v, R (x (e v)) ∈ V) → ∀ u ∈ V, R u ∈ V :=
    fun R hR u hu => closure_minimal ((Submodule.span_le (p := V.comap R.toLinearMap)).mpr
      fun _ h => by rcases h with ⟨x, hx, v, rfl⟩; exact hR x hx v)
      ((Submodule.isClosed_topologicalClosure _).preimage R.continuous) hu
  have hpQ₁ : p ∈ Q₁ := by
    rw [← Q₁.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]; intro W hW
    have hst : ∀ U ∈ Q₁.commutant, ∀ x ∈ Q₀, ∀ v, U (x (e v)) ∈ V := fun U hU x hx v => by
      rw [show U (x (e v)) = x (e (U v)) by
        change (U * x) (e v) = _; rw [← (VonNeumannAlgebra.mem_commutant_iff.mp hU) x (hq hx),
          clm_mul_apply, show U (e v) = (U * e) v from rfl,
          ← (VonNeumannAlgebra.mem_commutant_iff.mp hU) e he]; rfl]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, hx, U v, rfl⟩)
    exact (hinv W (hcl W (hst W hW)) (hcl (star W) (hst (star W) (Q₁.commutant.star_mem' hW)))).symm
  have hpe : p * e = e := ContinuousLinearMap.ext fun v =>
    Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨1, Q₀.one_mem, v, (one_apply_eq_self _).symm⟩))
  have hcm : ∀ y ∈ (Q₀ : Set (K →L[ℂ] K)) ∪ {e}, p * y = y * p := by
    rintro y (hy | rfl)
    · exact hinv y (hcl y fun x hx v => Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨y * x, Q₀.mul_mem hy hx, v, rfl⟩))
        (hcl (star y) fun x hx v => Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨star y * x, Q₀.mul_mem (Q₀.star_mem' hy) hx, v, rfl⟩))
    · have := congrArg star hpe; rw [star_mul, hpsa.star_eq, hesa.star_eq] at this
      exact hpe.trans this.symm
  have hpQ₁' : p ∈ Q₁.commutant := mem_comm_of_gen hqg p fun y hy =>
    ⟨hcm y hy, hcm (star y) (hy.elim (fun h => Or.inl (Q₀.star_mem' h))
      fun h => Or.inr (h ▸ hesa.star_eq))⟩
  obtain ⟨z, hz⟩ := hfac.2 p hpQ₁ hpQ₁'
  have hze : z • e = e := (by
      rw [smul_mul_assoc, one_mul] : z • e = (z • (1 : K →L[ℂ] K)) * e).trans
    (hz ▸ hpe)
  have hz1 : z = 1 := smul_left_injective ℂ he0 (hze.trans (one_smul ℂ e).symm)
  exact fun u => by
    have hp1 : p = 1 := by rw [hz, hz1, one_smul]
    have hpu : p u ∈ V := Submodule.starProjection_apply_mem V u
    rwa [hp1, one_apply_eq_self] at hpu

private theorem vnaTens_basic_gen {κ₁ κ₂ K₁ K₂ : Type}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (c₁ : HilbertBasis κ₁ ℂ K₁) (c₂ : HilbertBasis κ₂ ℂ K₂)
    {P₀₁ P₁₁ : VonNeumannAlgebra K₁} {P₀₂ P₁₂ : VonNeumannAlgebra K₂}
    (hle₁ : P₀₁ ≤ P₁₁) (hle₂ : P₀₂ ≤ P₁₂) (hf₁ : IsFactor P₁₁) (hf₂ : IsFactor P₁₂)
    (e₁ : K₁ →L[ℂ] K₁) (he₁M : e₁ ∈ P₁₁) (he₁0 : e₁ ≠ 0) (he₁sa : IsSelfAdjoint e₁)
    (he₁id : e₁ * e₁ = e₁) (hgen₁ : P₁₁ = vonNeumannGenerate ((P₀₁ : Set (K₁ →L[ℂ] K₁)) ∪ {e₁}))
    (e₂ : K₂ →L[ℂ] K₂) (he₂M : e₂ ∈ P₁₂) (he₂0 : e₂ ≠ 0) (he₂sa : IsSelfAdjoint e₂)
    (he₂id : e₂ * e₂ = e₂) (hgen₂ : P₁₂ = vonNeumannGenerate ((P₀₂ : Set (K₂ →L[ℂ] K₂)) ∪ {e₂})) :
    vnaTens c₁ c₂ P₁₁ P₁₂ = vonNeumannGenerate
      ((vnaTens c₁ c₂ P₀₁ P₀₂ : Set (HTens κ₁ κ₂ →L[ℂ] HTens κ₁ κ₂)) ∪
        {ampL c₁ e₁ * ampR c₂ e₂}) := by
  have hL := pureTens_lin c₁ c₂
  have hzL : ∀ η, pureTens c₁ c₂ 0 η = 0 := fun η => by
    simpa using hL.2.1 0 0 η
  have hzR : ∀ ξ, pureTens c₁ c₂ ξ 0 = 0 := fun ξ => by
    simpa using hL.2.2.2 ξ 0 0
  let eP := ampL c₁ e₁ * ampR c₂ e₂
  let G := vonNeumannGenerate ((vnaTens c₁ c₂ P₀₁ P₀₂ : Set _) ∪ {eP})
  have horth_sub : ∀ v : HTens κ₁ κ₂, Submodule ℂ (HTens κ₁ κ₂) := fun v =>
    { carrier := {w | inner ℂ w v = 0}
      add_mem' := fun ha hc => by change inner ℂ _ v = 0; rw [inner_add_left, ha, hc, add_zero]
      zero_mem' := inner_zero_left v
      smul_mem' := fun z _ ha => by change inner ℂ _ v = 0; rw [inner_smul_left, ha, mul_zero] }
  have he₁G : ampL c₁ e₁ ∈ G := by
    change _ ∈ G; rw [← G.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]; intro T hT
    have hTe : ∀ S ∈ G.commutant, ∀ (ξ : K₁) y, y ∈ P₀₂ → ∀ η,
        ampL c₁ e₁ (S (pureTens c₁ c₂ (e₁ ξ) (y (e₂ η)))) =
        S (pureTens c₁ c₂ (e₁ ξ) (y (e₂ η))) := fun S hS ξ y hy η => by
      have hSR := ((VonNeumannAlgebra.mem_commutant_iff.mp hS) _ (subset_vonNeumannGenerate _
        (Or.inl (subset_vonNeumannGenerate _ (Or.inr ⟨y, hy, rfl⟩))))).symm
      have hSe := ((VonNeumannAlgebra.mem_commutant_iff.mp hS) eP
        (subset_vonNeumannGenerate _ (Or.inr rfl))).symm
      have heq : pureTens c₁ c₂ (e₁ ξ) (y (e₂ η)) = ampR c₂ y (eP (pureTens c₁ c₂ ξ η)) := by
        change _ = ampR c₂ y (ampL c₁ e₁ (ampR c₂ e₂ _)); rw [ampR_pure, ampL_pure, ampR_pure]
      have hfix : ampL c₁ e₁ * (ampR c₂ y * eP) = ampR c₂ y * eP := by
        dsimp [eP]; rw [← mul_assoc, ampL_comm_ampR, mul_assoc, ← mul_assoc (ampL c₁ e₁),
          ← map_mul, he₁id]
      rw [heq, ← clm_mul_apply S, hSR, clm_mul_apply, ← clm_mul_apply S, hSe, clm_mul_apply,
        ← clm_mul_apply (ampR c₂ y), ← clm_mul_apply (ampL c₁ e₁), hfix]
    have he10 : ∀ ξ, e₁ ((1 - e₁) ξ) = 0 := fun ξ => by
      change (e₁ * (1 - e₁)) ξ = 0; rw [mul_sub, mul_one, he₁id, sub_self, zero_apply]
    have hd₂ := central_support_dense hle₂ hf₂ e₂ he₂M he₂0 he₂sa he₂id hgen₂
    let D₀ : HTens κ₁ κ₂ →L[ℂ] HTens κ₁ κ₂ := ampL c₁ e₁ * T - T * ampL c₁ e₁
    let K₀ := LinearMap.ker D₀.toLinearMap
    refine (eq_of_eq_on_dense (T₁ := ampL c₁ e₁ * T) (T₂ := T * ampL c₁ e₁)
      (pureTens_pair_dense c₁ c₂ Set.univ _ dense_univ hd₂ K₀ fun ξ _ b hb => ?_)
      fun u (hu : u ∈ K₀) => sub_eq_zero.mp hu).symm
    refine Submodule.span_induction (p := fun b _ => D₀ (pureTens c₁ c₂ ξ b) = 0)
      (fun _ h => ?_) (by rw [hzR, map_zero])
      (fun a c _ _ ia ic => by rw [hL.2.2.1, map_add, ia, ic, add_zero])
      (fun z a _ ia => by rw [hL.2.2.2, map_smul, ia, smul_zero]) hb
    rcases h with ⟨y, hy, η, rfl⟩
    change ampL c₁ e₁ (T (pureTens c₁ c₂ ξ (y (e₂ η)))) -
      T (ampL c₁ e₁ (pureTens c₁ c₂ ξ (y (e₂ η)))) = 0
    refine sub_eq_zero.mpr ?_
    have h1 : ampL c₁ e₁ (T (pureTens c₁ c₂ (e₁ ξ) (y (e₂ η)))) =
        T (ampL c₁ e₁ (pureTens c₁ c₂ (e₁ ξ) (y (e₂ η)))) := by
      rw [ampL_pure, show e₁ (e₁ ξ) = e₁ ξ from congrArg (· ξ) he₁id, hTe T hT ξ y hy η]
    have h2 : ampL c₁ e₁ (T (pureTens c₁ c₂ ((1 - e₁) ξ) (y (e₂ η)))) = 0 :=
      ext_inner_left ℂ fun w => by
        let v₀ := ampL c₁ e₁ (T (pureTens c₁ c₂ ((1 - e₁) ξ) (y (e₂ η))))
        let W₂ := Submodule.span ℂ {w | ∃ a,
          ∃ b ∈ ({u | ∃ x ∈ P₀₂, ∃ v, u = x (e₂ v)} : Set K₂), w = pureTens c₁ c₂ a b}
        have hW : (W₂ : Set _) ⊆ {z | inner ℂ z v₀ = 0} := fun z hz =>
          Submodule.span_induction (p := fun z _ => inner ℂ z v₀ = 0)
            (fun _ h => by
              rcases h with ⟨ξ', _, ⟨y', hy', η', rfl⟩, rfl⟩
              change inner ℂ _ (ampL c₁ e₁ (T _)) = 0
              rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
                ← map_star, he₁sa.star_eq, ampL_pure,
                ← ContinuousLinearMap.adjoint_inner_left T, ← ContinuousLinearMap.star_eq_adjoint,
                ← hTe (star T) (G.commutant.star_mem' hT) ξ' y' hy' η',
                ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
                ← map_star, he₁sa.star_eq, ampL_pure, he10, hzL, inner_zero_right])
            (inner_zero_left v₀)
            (fun _ _ _ _ ia ic => by rw [inner_add_left, ia, ic, add_zero])
            (fun _ _ _ ia => by rw [inner_smul_left, ia, mul_zero]) hz
        rw [inner_zero_right]
        exact closure_minimal hW
          (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
          (pureTens_pair_dense c₁ c₂ Set.univ _ dense_univ hd₂ W₂
            (fun a _ b hb => Submodule.span_induction
              (fun b' hb' => Submodule.subset_span ⟨a, b', hb', rfl⟩)
              (by rw [hzR]; exact Submodule.zero_mem _)
              (fun p q _ _ ip iq => by rw [hL.2.2.1]; exact Submodule.add_mem _ ip iq)
              (fun z p _ ip => by rw [hL.2.2.2]; exact Submodule.smul_mem _ z ip) hb) w)
    have h2' : T (ampL c₁ e₁ (pureTens c₁ c₂ ((1 - e₁) ξ) (y (e₂ η)))) = 0 := by
      rw [ampL_pure, he10, hzL, map_zero]
    rw [show pureTens c₁ c₂ ξ (y (e₂ η)) = pureTens c₁ c₂ (e₁ ξ) (y (e₂ η)) +
      pureTens c₁ c₂ ((1 - e₁) ξ) (y (e₂ η)) by
        rw [← hL.1, sub_apply, one_apply_eq_self, add_sub_cancel],
      map_add, map_add, map_add, map_add, h1, h2, h2']
  have he₂G : ampR c₂ e₂ ∈ G := by
    change _ ∈ G; rw [← G.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]; intro T hT
    have hTe : ∀ S ∈ G.commutant, ∀ x, x ∈ P₀₁ → ∀ (ξ : K₁) (η : K₂),
        ampR c₂ e₂ (S (pureTens c₁ c₂ (x (e₁ ξ)) (e₂ η))) =
        S (pureTens c₁ c₂ (x (e₁ ξ)) (e₂ η)) := fun S hS x hx ξ η => by
      have hSL := ((VonNeumannAlgebra.mem_commutant_iff.mp hS) _ (subset_vonNeumannGenerate _
        (Or.inl (subset_vonNeumannGenerate _ (Or.inl ⟨x, hx, rfl⟩))))).symm
      have hSe := ((VonNeumannAlgebra.mem_commutant_iff.mp hS) eP
        (subset_vonNeumannGenerate _ (Or.inr rfl))).symm
      have heq : pureTens c₁ c₂ (x (e₁ ξ)) (e₂ η) = ampL c₁ x (eP (pureTens c₁ c₂ ξ η)) := by
        change _ = ampL c₁ x (ampL c₁ e₁ (ampR c₂ e₂ _)); rw [ampR_pure, ampL_pure, ampL_pure]
      have hfix : ampR c₂ e₂ * (ampL c₁ x * eP) = ampL c₁ x * eP := by
        dsimp [eP]; rw [← mul_assoc, ← ampL_comm_ampR c₁ c₂ x, mul_assoc, ← mul_assoc (ampR c₂ e₂),
          ← ampL_comm_ampR c₁ c₂ e₁, mul_assoc, ← map_mul, he₂id]
      rw [heq, ← clm_mul_apply S, hSL, clm_mul_apply, ← clm_mul_apply S, hSe, clm_mul_apply,
        ← clm_mul_apply (ampL c₁ x), ← clm_mul_apply (ampR c₂ e₂), hfix]
    have he20 : ∀ η, e₂ ((1 - e₂) η) = 0 := fun η => by
      change (e₂ * (1 - e₂)) η = 0; rw [mul_sub, mul_one, he₂id, sub_self, zero_apply]
    have hd₁ := central_support_dense hle₁ hf₁ e₁ he₁M he₁0 he₁sa he₁id hgen₁
    let D₀ : HTens κ₁ κ₂ →L[ℂ] HTens κ₁ κ₂ := ampR c₂ e₂ * T - T * ampR c₂ e₂
    let K₀ := LinearMap.ker D₀.toLinearMap
    refine (eq_of_eq_on_dense (T₁ := ampR c₂ e₂ * T) (T₂ := T * ampR c₂ e₂)
      (pureTens_pair_dense c₁ c₂ _ Set.univ hd₁ dense_univ K₀ fun a ha η _ => ?_)
      fun u (hu : u ∈ K₀) => sub_eq_zero.mp hu).symm
    refine Submodule.span_induction (p := fun a _ => D₀ (pureTens c₁ c₂ a η) = 0)
      (fun _ h => ?_) (by rw [hzL, map_zero])
      (fun p q _ _ ip iq => by rw [hL.1, map_add, ip, iq, add_zero])
      (fun z p _ ip => by rw [hL.2.1, map_smul, ip, smul_zero]) ha
    rcases h with ⟨x, hx, ξ, rfl⟩
    change ampR c₂ e₂ (T (pureTens c₁ c₂ (x (e₁ ξ)) η)) -
      T (ampR c₂ e₂ (pureTens c₁ c₂ (x (e₁ ξ)) η)) = 0
    refine sub_eq_zero.mpr ?_
    have h1 : ampR c₂ e₂ (T (pureTens c₁ c₂ (x (e₁ ξ)) (e₂ η))) =
        T (ampR c₂ e₂ (pureTens c₁ c₂ (x (e₁ ξ)) (e₂ η))) := by
      rw [ampR_pure, show e₂ (e₂ η) = e₂ η from congrArg (· η) he₂id, hTe T hT x hx ξ η]
    have h2 : ampR c₂ e₂ (T (pureTens c₁ c₂ (x (e₁ ξ)) ((1 - e₂) η))) = 0 :=
      ext_inner_left ℂ fun w => by
        let v₀ := ampR c₂ e₂ (T (pureTens c₁ c₂ (x (e₁ ξ)) ((1 - e₂) η)))
        let W₁ := Submodule.span ℂ {w |
          ∃ a ∈ ({u | ∃ x ∈ P₀₁, ∃ v, u = x (e₁ v)} : Set K₁), ∃ b, w = pureTens c₁ c₂ a b}
        have hW : (W₁ : Set _) ⊆ {z | inner ℂ z v₀ = 0} := fun z hz =>
          Submodule.span_induction (p := fun z _ => inner ℂ z v₀ = 0)
            (fun _ h => by
              rcases h with ⟨_, ⟨x', hx', ξ', rfl⟩, η', rfl⟩
              change inner ℂ _ (ampR c₂ e₂ (T _)) = 0
              rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
                ← map_star, he₂sa.star_eq, ampR_pure,
                ← ContinuousLinearMap.adjoint_inner_left T, ← ContinuousLinearMap.star_eq_adjoint,
                ← hTe (star T) (G.commutant.star_mem' hT) x' hx' ξ' η',
                ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
                ← map_star, he₂sa.star_eq, ampR_pure, he20, hzR, inner_zero_right])
            (inner_zero_left v₀)
            (fun _ _ _ _ ia ic => by rw [inner_add_left, ia, ic, add_zero])
            (fun _ _ _ ia => by rw [inner_smul_left, ia, mul_zero]) hz
        rw [inner_zero_right]
        exact closure_minimal hW
          (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
          (pureTens_pair_dense c₁ c₂ _ Set.univ hd₁ dense_univ W₁
            (fun a ha b _ => Submodule.span_induction
              (fun a' ha' => Submodule.subset_span ⟨a', ha', b, rfl⟩)
              (by rw [hzL]; exact Submodule.zero_mem _)
              (fun p q _ _ ip iq => by rw [hL.1]; exact Submodule.add_mem _ ip iq)
              (fun z p _ ip => by rw [hL.2.1]; exact Submodule.smul_mem _ z ip) ha) w)
    have h2' : T (ampR c₂ e₂ (pureTens c₁ c₂ (x (e₁ ξ)) ((1 - e₂) η))) = 0 := by
      rw [ampR_pure, he20, hzR, map_zero]
    rw [show pureTens c₁ c₂ (x (e₁ ξ)) η = pureTens c₁ c₂ (x (e₁ ξ)) (e₂ η) +
      pureTens c₁ c₂ (x (e₁ ξ)) ((1 - e₂) η) by
        rw [← hL.2.2.1, sub_apply, one_apply_eq_self, add_sub_cancel],
      map_add, map_add, map_add, map_add, h1, h2, h2']
  refine le_antisymm (vonNeumannGenerate_le_iff.mpr fun _ h => ?_)
    (vonNeumannGenerate_le_iff.mpr fun _ h => h.elim (fun h0 => vnaTens_mono c₁ c₂ hle₁ hle₂ h0)
      fun he => he ▸ (vnaTens c₁ c₂ P₁₁ P₁₂).mul_mem
        (subset_vonNeumannGenerate _ (Or.inl ⟨e₁, he₁M, rfl⟩))
        (subset_vonNeumannGenerate _ (Or.inr ⟨e₂, he₂M, rfl⟩)))
  change _ ∈ G; rw [← G.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]; intro T hT
  rcases h with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · refine sub_eq_zero.mp (eq_zero_of_pureTens_inner c₁ c₂ _ fun ξ₁ ξ₂ η₁ η₂ => ?_)
    obtain ⟨S, _, hS⟩ := exists_lSlice c₁ c₂ T η₁ η₂
    have hcmL : ∀ z ∈ (P₀₁ : Set (K₁ →L[ℂ] K₁)) ∪ {e₁}, S * z = z * S := fun z hz => by
      have hzG : ampL c₁ z ∈ G := hz.elim
        (fun h0 => subset_vonNeumannGenerate _ (Or.inl
          (subset_vonNeumannGenerate _ (Or.inl ⟨z, h0, rfl⟩)))) (fun he => he ▸ he₁G)
      refine ContinuousLinearMap.ext fun u₂ => ext_inner_left ℂ fun u₁ => Eq.symm ?_
      change inner ℂ u₁ (z (S u₂)) = inner ℂ u₁ (S (z u₂))
      rw [← ContinuousLinearMap.adjoint_inner_left z, ← ContinuousLinearMap.star_eq_adjoint,
        hS, hS, ← ampL_pure c₁ c₂ (star z), ← ampL_pure c₁ c₂ z, map_star,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      exact congrArg (fun R => inner ℂ (pureTens c₁ c₂ u₁ η₁) (R (pureTens c₁ c₂ u₂ η₂)))
        ((VonNeumannAlgebra.mem_commutant_iff.mp hT) _ hzG)
    have hSc : S ∈ P₁₁.commutant := mem_comm_of_gen hgen₁ S fun z hz =>
      ⟨hcmL z hz, hcmL (star z) (hz.elim (fun h => Or.inl (P₀₁.star_mem' h))
        fun h => Or.inr (h ▸ he₁sa.star_eq))⟩
    rw [sub_apply, inner_sub_right, sub_eq_zero]; refine Eq.symm ?_
    change inner ℂ _ (ampL c₁ x (T _)) = inner ℂ _ (T (ampL c₁ x _))
    rw [← ContinuousLinearMap.adjoint_inner_left (ampL c₁ x),
      ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ampL_pure, ampL_pure, ← hS, ← hS,
      ContinuousLinearMap.star_eq_adjoint x, ContinuousLinearMap.adjoint_inner_left]
    exact congrArg (fun R => inner ℂ ξ₁ (R ξ₂))
      ((VonNeumannAlgebra.mem_commutant_iff.mp hSc) x hx)
  · refine sub_eq_zero.mp (eq_zero_of_pureTens_inner c₁ c₂ _ fun ξ₁ ξ₂ η₁ η₂ => ?_)
    obtain ⟨S, _, hS⟩ := op_of_sesq
      (fun u₁ u₂ => inner ℂ (pureTens c₁ c₂ ξ₁ u₁) (T (pureTens c₁ c₂ ξ₂ u₂)))
      (‖T‖ * ‖ξ₁‖ * ‖ξ₂‖) (by positivity)
      (fun u₁ u₂ => (norm_inner_le_norm _ _).trans (by
        have hz := T.le_opNorm (pureTens c₁ c₂ ξ₂ u₂)
        simp only [pureTens_norm] at hz ⊢
        have hm := mul_le_mul_of_nonneg_left hz (mul_nonneg (norm_nonneg ξ₁) (norm_nonneg u₁))
        linarith))
      (fun a c _ => by rw [hL.2.2.1, inner_add_left])
      (fun z a _ => by rw [hL.2.2.2, inner_smul_left]; rfl)
      (fun _ a c => by rw [hL.2.2.1, map_add, inner_add_right])
      (fun _ z a => by rw [hL.2.2.2, map_smul, inner_smul_right])
    have hcmR : ∀ z ∈ (P₀₂ : Set (K₂ →L[ℂ] K₂)) ∪ {e₂}, S * z = z * S := fun z hz => by
      have hzG : ampR c₂ z ∈ G := hz.elim
        (fun h0 => subset_vonNeumannGenerate _ (Or.inl
          (subset_vonNeumannGenerate _ (Or.inr ⟨z, h0, rfl⟩)))) (fun he => he ▸ he₂G)
      refine ContinuousLinearMap.ext fun u₂ => ext_inner_left ℂ fun u₁ => Eq.symm ?_
      change inner ℂ u₁ (z (S u₂)) = inner ℂ u₁ (S (z u₂))
      rw [← ContinuousLinearMap.adjoint_inner_left z, ← ContinuousLinearMap.star_eq_adjoint,
        hS, hS, ← ampR_pure c₁ c₂ (star z), ← ampR_pure c₁ c₂ z, map_star,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      exact congrArg (fun R => inner ℂ (pureTens c₁ c₂ ξ₁ u₁) (R (pureTens c₁ c₂ ξ₂ u₂)))
        ((VonNeumannAlgebra.mem_commutant_iff.mp hT) _ hzG)
    have hSc : S ∈ P₁₂.commutant := mem_comm_of_gen hgen₂ S fun z hz =>
      ⟨hcmR z hz, hcmR (star z) (hz.elim (fun h => Or.inl (P₀₂.star_mem' h))
        fun h => Or.inr (h ▸ he₂sa.star_eq))⟩
    rw [sub_apply, inner_sub_right, sub_eq_zero]; refine Eq.symm ?_
    change inner ℂ _ (ampR c₂ y (T _)) = inner ℂ _ (T (ampR c₂ y _))
    rw [← ContinuousLinearMap.adjoint_inner_left (ampR c₂ y),
      ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ampR_pure, ampR_pure, ← hS, ← hS,
      ContinuousLinearMap.star_eq_adjoint y, ContinuousLinearMap.adjoint_inner_left]
    exact congrArg (fun R => inner ℂ η₁ (R η₂))
      ((VonNeumannAlgebra.mem_commutant_iff.mp hSc) y hy)

private theorem vnaTens_isII1Factor {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    (h₁ : IsII1Factor M₁) (h₂ : IsII1Factor M₂) : IsII1Factor (vnaTens b₁ b₂ M₁ M₂) :=
  ⟨vnaTens_isFactor b₁ b₂ h₁.1 h₂.1, fun hfd => h₁.2.1 (by
    have hL := pureTens_lin b₁ b₂
    obtain ⟨v, hv⟩ : ∃ v : H₂, v ≠ 0 := by
      by_contra h; push Not at h
      exact h₂.2.1 (Module.Finite.of_fg_top ⟨∅, le_antisymm le_top fun x _ => by
        rw [show x = 0 from Subtype.ext (ContinuousLinearMap.ext fun u => by
          rw [h u, map_zero]; rfl)]; exact Submodule.zero_mem _⟩)
    let f : M₁.toStarSubalgebra →ₗ[ℂ] (vnaTens b₁ b₂ M₁ M₂).toStarSubalgebra :=
      { toFun := fun x => ⟨ampL b₁ x.1, subset_vonNeumannGenerate _ (Or.inl ⟨x.1, x.2, rfl⟩)⟩
        map_add' := fun a c => Subtype.ext (map_add _ a.1 c.1)
        map_smul' := fun z a => Subtype.ext (map_smul _ z a.1) }
    exact FiniteDimensional.of_injective f fun a c h =>
      Subtype.ext (ContinuousLinearMap.ext fun u => by
        have hp : ‖pureTens b₁ b₂ (a.1 u - c.1 u) v‖ = 0 := by
          have e := hL.1 (a.1 u - c.1 u) (c.1 u) v; rw [sub_add_cancel] at e
          rw [show pureTens b₁ b₂ (a.1 u - c.1 u) v =
              (f a).1 (pureTens b₁ b₂ u v) - (f c).1 (pureTens b₁ b₂ u v) by
                dsimp [f]; rw [ampL_pure, ampL_pure, e, add_sub_cancel_right], h, sub_self,
            norm_zero]
        rw [pureTens_norm] at hp
        exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right
          (norm_ne_zero_iff.mpr hv))))),
   ⟨(exists_vnaTensTrace b₁ b₂ h₁.2.2.some h₂.2.2.some).choose⟩⟩

theorem trace_map_zero {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {Q : VonNeumannAlgebra K} (τ : NormalFaithfulTracialState Q) :
    τ.toFun 0 = 0 := by
  simpa only [sub_self] using trace_sub τ 0 0

private theorem vnaTens_jonesProj {ι₁ ι₂ κ₁ κ₂ H₁ H₂ K₁ K₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (c₁ : HilbertBasis κ₁ ℂ K₁) (c₂ : HilbertBasis κ₂ ℂ K₂)
    {P₁ M₀₁ : VonNeumannAlgebra H₁} {P₂ M₀₂ : VonNeumannAlgebra H₂}
    {P₀₁ : VonNeumannAlgebra K₁} {P₀₂ : VonNeumannAlgebra K₂}
    (hPM₁ : P₁ ≤ M₀₁) (hPM₂ : P₂ ≤ M₀₂)
    (Φ₁ : M₀₁.toStarSubalgebra ≃⋆ₐ[ℂ] P₀₁.toStarSubalgebra)
    (Φ₂ : M₀₂.toStarSubalgebra ≃⋆ₐ[ℂ] P₀₂.toStarSubalgebra)
    (Φ : (vnaTens b₁ b₂ M₀₁ M₀₂).toStarSubalgebra ≃⋆ₐ[ℂ] (vnaTens c₁ c₂ P₀₁ P₀₂).toStarSubalgebra)
    (Ω₁ : K₁) (Ω₂ : K₂) (τ₀' : NormalFaithfulTracialState (vnaTens c₁ c₂ P₀₁ P₀₂))
    (hΩtr : ∀ W, inner ℂ (pureTens c₁ c₂ Ω₁ Ω₂) (W.1 (pureTens c₁ c₂ Ω₁ Ω₂)) = τ₀'.toFun W)
    (hΦΩ : ∀ (x : M₀₁.toStarSubalgebra) (y : M₀₂.toStarSubalgebra) hxy,
      (Φ ⟨ampL b₁ x.1 * ampR b₂ y.1, hxy⟩).1 (pureTens c₁ c₂ Ω₁ Ω₂) =
        pureTens c₁ c₂ ((Φ₁ x).1 Ω₁) ((Φ₂ y).1 Ω₂)) :
    jonesProjection (vnaTens b₁ b₂ P₁ P₂) (vnaTens b₁ b₂ M₀₁ M₀₂) (vnaTens c₁ c₂ P₀₁ P₀₂) Φ
      (pureTens c₁ c₂ Ω₁ Ω₂) =
      ampL c₁ (jonesProjection P₁ M₀₁ P₀₁ Φ₁ Ω₁) *
        ampR c₂ (jonesProjection P₂ M₀₂ P₀₂ Φ₂ Ω₂) := by
  let Ω := pureTens c₁ c₂ Ω₁ Ω₂; have hL := pureTens_lin c₁ c₂
  let J₁ := jonesSubspace P₁ M₀₁ P₀₁ Φ₁ Ω₁; let J₂ := jonesSubspace P₂ M₀₂ P₀₂ Φ₂ Ω₂
  have : CompleteSpace J₁ := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : CompleteSpace J₂ := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let e₁ : K₁ →L[ℂ] K₁ := jonesProjection P₁ M₀₁ P₀₁ Φ₁ Ω₁
  let e₂ : K₂ →L[ℂ] K₂ := jonesProjection P₂ M₀₂ P₀₂ Φ₂ Ω₂
  let eP := ampL c₁ e₁ * ampR c₂ e₂
  have hePsa : IsSelfAdjoint eP := by
    have s1 : star e₁ = e₁ := (isSelfAdjoint_starProjection J₁).star_eq
    have s2 : star e₂ = e₂ := (isSelfAdjoint_starProjection J₂).star_eq
    rw [IsSelfAdjoint, star_mul, ← map_star, ← map_star, s1, s2, ← ampL_comm_ampR]
  let J := jonesSubspace (vnaTens b₁ b₂ P₁ P₂) (vnaTens b₁ b₂ M₀₁ M₀₂)
    (vnaTens c₁ c₂ P₀₁ P₀₂) Φ Ω
  have : CompleteSpace J := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hpureJ : ∀ u₁ ∈ J₁, ∀ u₂ ∈ J₂, pureTens c₁ c₂ u₁ u₂ ∈ J := fun u₁ hu₁ u₂ hu₂ =>
    closure_minimal ((Submodule.span_le (p := J.comap
        ({ toFun := fun x => pureTens c₁ c₂ x u₂, map_add' := fun a c => hL.1 a c u₂,
           map_smul' := fun z a => hL.2.1 z a u₂ } : K₁ →ₗ[ℂ] HTens κ₁ κ₂))).mpr fun _ h => by
      rcases h with ⟨x, hxP, rfl⟩
      exact closure_minimal ((Submodule.span_le (p := J.comap
          ({ toFun := fun y => pureTens c₁ c₂ ((Φ₁ x).1 Ω₁) y,
             map_add' := fun a c => hL.2.2.1 _ a c,
             map_smul' := fun z a => hL.2.2.2 _ z a } : K₂ →ₗ[ℂ] HTens κ₁ κ₂))).mpr fun _ h2 => by
        rcases h2 with ⟨y, hyP, rfl⟩
        have hxy := (vnaTens b₁ b₂ M₀₁ M₀₂).mul_mem
          (subset_vonNeumannGenerate _ (Or.inl ⟨x.1, x.2, rfl⟩))
          (subset_vonNeumannGenerate _ (Or.inr ⟨y.1, y.2, rfl⟩))
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span
          ⟨⟨_, hxy⟩, (vnaTens b₁ b₂ P₁ P₂).mul_mem
            (subset_vonNeumannGenerate _ (Or.inl ⟨x.1, hxP, rfl⟩))
            (subset_vonNeumannGenerate _ (Or.inr ⟨y.1, hyP, rfl⟩)), (hΦΩ x y hxy).symm⟩))
        ((Submodule.isClosed_topologicalClosure _).preimage (pureTens_cont_right c₁ c₂ _)) hu₂)
      ((Submodule.isClosed_topologicalClosure _).preimage (pureTens_cont_left c₁ c₂ _)) hu₁
  have hleP := vnaTens_mono b₁ b₂ hPM₁ hPM₂
  refine (eq_starProjection_of_proj J eP hePsa
    (fun w => closure_minimal ((Submodule.span_le (p := J.comap eP.toLinearMap)).mpr fun _ h => by
        rcases h with ⟨u₁, u₂, rfl⟩
        change ampL c₁ e₁ (ampR c₂ e₂ _) ∈ J; rw [ampR_pure, ampL_pure]
        exact hpureJ _ (Submodule.starProjection_apply_mem J₁ u₁) _
          (Submodule.starProjection_apply_mem J₂ u₂))
      ((Submodule.isClosed_topologicalClosure _).preimage eP.continuous)
      (pureTens_span_dense c₁ c₂ w))
    (fun w hw => sub_eq_zero.mp (closure_minimal
      ((Submodule.span_le (p := LinearMap.ker (eP - 1).toLinearMap)).mpr fun _ h => by
        rcases h with ⟨Z, hZP, rfl⟩
        let τM := starAlgEquivPullbackTrace Φ τ₀'
        have hAP := algTens_le_and_gen b₁ b₂ P₁ P₂
        refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε =>
          ?_) (norm_nonneg _))
        rw [zero_add]; let C : ℝ := ‖eP - 1‖ + 1
        obtain ⟨a, haA, ha⟩ := trace_starSubalgebra_L2_approx _ (restrictTrace hleP τM)
          (algTens b₁ b₂ P₁ P₂) hAP.1 hAP.2 ⟨Z.1, hZP⟩ (show 0 < (ε / C) ^ 2 by positivity)
        have hfix : (eP - 1) ((Φ ⟨a, hleP (hAP.1 a haA)⟩).1 Ω) = 0 :=
          Submodule.span_induction
            (p := fun u hu => (eP - 1) ((Φ ⟨u, hleP (hAP.1 u hu)⟩).1 Ω) = 0)
            (fun _ hxy => by
              rcases hxy with ⟨x, y, rfl⟩
              have hxyM := (vnaTens b₁ b₂ M₀₁ M₀₂).mul_mem
                (subset_vonNeumannGenerate _ (Or.inl ⟨x.1, hPM₁ x.2, rfl⟩))
                (subset_vonNeumannGenerate _ (Or.inr ⟨y.1, hPM₂ y.2, rfl⟩))
              rw [sub_apply, one_apply_eq_self, sub_eq_zero,
                hΦΩ ⟨x.1, hPM₁ x.2⟩ ⟨y.1, hPM₂ y.2⟩ hxyM]
              have h1J : (Φ₁ ⟨x.1, hPM₁ x.2⟩).1 Ω₁ ∈ J₁ := Submodule.le_topologicalClosure _
                (Submodule.subset_span ⟨⟨x.1, hPM₁ x.2⟩, x.2, rfl⟩)
              have h2J : (Φ₂ ⟨y.1, hPM₂ y.2⟩).1 Ω₂ ∈ J₂ := Submodule.le_topologicalClosure _
                (Submodule.subset_span ⟨⟨y.1, hPM₂ y.2⟩, y.2, rfl⟩)
              change ampL c₁ e₁ (ampR c₂ e₂ _) = _; rw [ampR_pure, ampL_pure,
                show e₁ _ = _ from Submodule.starProjection_eq_self_iff.mpr h1J,
                show e₂ _ = _ from Submodule.starProjection_eq_self_iff.mpr h2J])
            (by rw [show (⟨0, _⟩ : (vnaTens b₁ b₂ M₀₁ M₀₂).toStarSubalgebra) = 0 from rfl,
                  map_zero]; exact map_zero _)
            (fun p q hp hq ihp ihq => by
              rw [show (⟨p + q, _⟩ : (vnaTens b₁ b₂ M₀₁ M₀₂).toStarSubalgebra) =
                ⟨p, hleP (hAP.1 p hp)⟩ + ⟨q, hleP (hAP.1 q hq)⟩ from rfl,
                map_add Φ, Subalgebra.coe_add, add_apply, map_add, ihp, ihq, add_zero])
            (fun z p hp ih => by
              have hpM := hleP (hAP.1 p hp)
              rw [show (Φ ⟨z • p, (vnaTens b₁ b₂ M₀₁ M₀₂).toStarSubalgebra.smul_mem hpM z⟩).1 =
                z • (Φ ⟨p, hpM⟩).1 from congrArg Subtype.val (map_smul Φ z ⟨p, hpM⟩),
                smul_apply, map_smul, ih, smul_zero]) haA
        let D : (vnaTens b₁ b₂ M₀₁ M₀₂).toStarSubalgebra := Z - ⟨a, hleP (hAP.1 a haA)⟩
        have heqD : (eP - 1) ((Φ D).1 Ω) = (eP - 1) ((Φ Z).1 Ω) := by
          have hd : (Φ D).1 Ω = (Φ Z).1 Ω - (Φ ⟨a, hleP (hAP.1 a haA)⟩).1 Ω :=
            congrArg (fun u : (vnaTens c₁ c₂ P₀₁ P₀₂).toStarSubalgebra => u.1 Ω) (map_sub Φ Z _)
          rw [hd, map_sub, hfix, sub_zero]
        change ‖(eP - 1) ((Φ Z).1 Ω)‖ ≤ ε; rw [← heqD]
        have hsq : ‖(Φ D).1 Ω‖ ^ 2 = (τM.toFun (star D * D)).re := by
          rw [← inner_self_re_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
            ← ContinuousLinearMap.star_eq_adjoint]
          change (inner ℂ Ω ((star (Φ D) * Φ D).1 Ω)).re = _
          rw [hΩtr]; exact congrArg (fun u => (τ₀'.toFun u).re)
            ((map_mul Φ (star D) D).trans (congrArg (· * Φ D) (map_star Φ D))).symm
        have hDn : ‖(Φ D).1 Ω‖ ≤ ε / C := le_of_sq_le_sq
          (hsq.trans_le (show (τM.toFun (star D * D)).re ≤ (ε / C) ^ 2 from ha.le)) (by positivity)
        have hC : C * (ε / C) = ε := mul_div_cancel₀ ε (by positivity)
        have : ‖eP - 1‖ * (ε / C) ≤ C * (ε / C) :=
          mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
        linarith [((eP - 1).le_opNorm _).trans (mul_le_mul_of_nonneg_left hDn (norm_nonneg _))])
      (isClosed_eq (eP - 1).continuous continuous_zero) hw))).symm

private theorem vnaTens_basicConstruction {ι₁ ι₂ κ₁ κ₂ H₁ H₂ K₁ K₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (c₁ : HilbertBasis κ₁ ℂ K₁) (c₂ : HilbertBasis κ₂ ℂ K₂)
    {P₁ M₀₁ : VonNeumannAlgebra H₁} {P₂ M₀₂ : VonNeumannAlgebra H₂}
    {P₀₁ P₁₁ : VonNeumannAlgebra K₁} {P₀₂ P₁₂ : VonNeumannAlgebra K₂}
    {Φ₁ : M₀₁.toStarSubalgebra ≃⋆ₐ[ℂ] P₀₁.toStarSubalgebra}
    {Φ₂ : M₀₂.toStarSubalgebra ≃⋆ₐ[ℂ] P₀₂.toStarSubalgebra}
    {Ω₁ : K₁} {Ω₂ : K₂} {idx₁ idx₂ : ℝ}
    (hbc₁ : IsStandardBasicConstruction P₁ M₀₁ P₀₁ P₁₁ Φ₁ Ω₁ idx₁)
    (hbc₂ : IsStandardBasicConstruction P₂ M₀₂ P₀₂ P₁₂ Φ₂ Ω₂ idx₂) :
    ∃ Φ : (vnaTens b₁ b₂ M₀₁ M₀₂).toStarSubalgebra ≃⋆ₐ[ℂ]
        (vnaTens c₁ c₂ P₀₁ P₀₂).toStarSubalgebra,
      IsStandardBasicConstruction (vnaTens b₁ b₂ P₁ P₂) (vnaTens b₁ b₂ M₀₁ M₀₂)
        (vnaTens c₁ c₂ P₀₁ P₀₂) (vnaTens c₁ c₂ P₁₁ P₁₂) Φ (pureTens c₁ c₂ Ω₁ Ω₂)
        (idx₁ * idx₂) ∧
      (∀ (N₁ : VonNeumannAlgebra H₁) (N₂ : VonNeumannAlgebra H₂)
        (N₁' : VonNeumannAlgebra K₁) (N₂' : VonNeumannAlgebra K₂),
        N₁ ≤ M₀₁ → N₂ ≤ M₀₂ → N₁' ≤ P₀₁ → N₂' ≤ P₀₂ →
        (∀ x : M₀₁.toStarSubalgebra, x.1 ∈ N₁ ↔ (Φ₁ x).1 ∈ N₁') →
        (∀ y : M₀₂.toStarSubalgebra, y.1 ∈ N₂ ↔ (Φ₂ y).1 ∈ N₂') →
        ∀ Z : (vnaTens b₁ b₂ M₀₁ M₀₂).toStarSubalgebra,
          Z.1 ∈ vnaTens b₁ b₂ N₁ N₂ ↔ (Φ Z).1 ∈ vnaTens c₁ c₂ N₁' N₂') := by
  obtain ⟨hi₁, hPM₁, hd₁, ⟨τ₀₁, htr₁⟩, hgen₁, hII₁, ⟨τ₁₁, hτ₁₁₀, hmk₁⟩⟩ := hbc₁
  obtain ⟨hi₂, hPM₂, hd₂, ⟨τ₀₂, htr₂⟩, hgen₂, hII₂, ⟨τ₁₂, hτ₁₂₀, hmk₂⟩⟩ := hbc₂
  have hle₁ : P₀₁ ≤ P₁₁ := hgen₁ ▸ fun x hx => subset_vonNeumannGenerate _ (Or.inl hx)
  have hle₂ : P₀₂ ≤ P₁₂ := hgen₂ ▸ fun y hy => subset_vonNeumannGenerate _ (Or.inl hy)
  obtain ⟨Φ, hΦp, hΦsub⟩ := exists_vnaTensIso b₁ b₂ c₁ c₂ τ₀₁ τ₀₂ Φ₁ Φ₂
  obtain ⟨τ₁, hτ₁p, hτ₁mk⟩ := exists_vnaTensTrace c₁ c₂ τ₁₁ τ₁₂
  have hle : vnaTens c₁ c₂ P₀₁ P₀₂ ≤ vnaTens c₁ c₂ P₁₁ P₁₂ := vonNeumannGenerate_mono (by
    rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    exacts [Or.inl ⟨x, hle₁ hx, rfl⟩, Or.inr ⟨y, hle₂ hy, rfl⟩])
  let Ω := pureTens c₁ c₂ Ω₁ Ω₂
  have hL := pureTens_lin c₁ c₂
  let SΩ : Submodule ℂ (HTens κ₁ κ₂) :=
    { carrier := {u | ∃ Z, u = (Φ Z).1 Ω}
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨c, rfl⟩; exact ⟨a + c, by rw [map_add]; rfl⟩
      zero_mem' := ⟨0, by rw [map_zero]; rfl⟩
      smul_mem' := by
        rintro z _ ⟨a, rfl⟩
        exact ⟨⟨z • a.1, (vnaTens b₁ b₂ M₀₁ M₀₂).toStarSubalgebra.smul_mem a.2 z⟩,
          congrArg (fun u => u.1 Ω) (map_smul Φ z a).symm⟩ }
  have hΦΩ : ∀ (x : M₀₁.toStarSubalgebra) (y : M₀₂.toStarSubalgebra),
      (Φ ⟨ampL b₁ x.1 * ampR b₂ y.1, (vnaTens b₁ b₂ M₀₁ M₀₂).mul_mem
        (subset_vonNeumannGenerate _ (Or.inl ⟨x.1, x.2, rfl⟩))
        (subset_vonNeumannGenerate _ (Or.inr ⟨y.1, y.2, rfl⟩))⟩).1 Ω =
      pureTens c₁ c₂ ((Φ₁ x).1 Ω₁) ((Φ₂ y).1 Ω₂) := fun x y => by
    rw [hΦp]; change ampL c₁ _ (ampR c₂ _ _) = _; rw [ampR_pure, ampL_pure]
  have hd : Dense {u | ∃ Z, u = (Φ Z).1 Ω} := pureTens_pair_dense c₁ c₂ _ _ hd₁ hd₂ SΩ
    fun _ ⟨x, hx⟩ _ ⟨y, hy⟩ => ⟨_, hx ▸ hy ▸ (hΦΩ x y).symm⟩
  let τ₀' := restrictTrace hle τ₁
  have hA₀ := algTens_le_and_gen c₁ c₂ P₀₁ P₀₂
  have hΩtr : ∀ W : (vnaTens c₁ c₂ P₀₁ P₀₂).toStarSubalgebra,
      inner ℂ Ω (W.1 Ω) = τ₀'.toFun W :=
    vec_state_eq_trace_of_starSubalgebra _ τ₀' Ω (algTens c₁ c₂ P₀₁ P₀₂) hA₀.1 hA₀.2
      fun a ha => Submodule.span_induction
        (p := fun a ha => inner ℂ Ω (a Ω) = τ₀'.toFun ⟨a, hA₀.1 a ha⟩)
        (fun _ hxy => by
          rcases hxy with ⟨u, v, rfl⟩
          let x := Φ₁.symm u; let y := Φ₂.symm v
          have hx : (Φ₁ x).1 = u.1 := congrArg Subtype.val (Φ₁.apply_symm_apply u)
          have hy : (Φ₂ y).1 = v.1 := congrArg Subtype.val (Φ₂.apply_symm_apply v)
          have hin : inner ℂ Ω (((ampL c₁ u.1 * ampR c₂ v.1) :
              HTens κ₁ κ₂ →L[ℂ] HTens κ₁ κ₂) Ω) = τ₀₁.toFun x * τ₀₂.toFun y := by
            rw [← hx, ← hy]; change inner ℂ Ω (ampL c₁ (Φ₁ x).1 (ampR c₂ (Φ₂ y).1 Ω)) = _
            rw [ampR_pure, ampL_pure, pureTens_inner, htr₁ x, htr₂ y]
          have t1 := hτ₁₁₀ x (hle₁ (Φ₁ x).2); have t2 := hτ₁₂₀ y (hle₂ (Φ₂ y).2)
          rw [htr₁ x] at t1; rw [htr₂ y] at t2
          exact hin.trans ((congrArg₂ (· * ·) t1.symm t2.symm).trans
            ((hτ₁p ⟨(Φ₁ x).1, hle₁ (Φ₁ x).2⟩ ⟨(Φ₂ y).1, hle₂ (Φ₂ y).2⟩).symm.trans
              (congrArg τ₁.toFun (Subtype.ext (congrArg₂ (· * ·)
                (congrArg (ampL c₁) hx) (congrArg (ampR c₂) hy)))))))
        (by rw [zero_apply, inner_zero_right]; exact (trace_map_zero τ₀').symm)
        (fun p q hp hq ihp ihq => by
          rw [add_apply, inner_add_right, ihp, ihq, ← (trace_add_smul τ₀').1]; rfl)
        (fun z p hp ih => by
          rw [smul_apply, inner_smul_right, ih]
          exact ((trace_add_smul τ₀').2 z ⟨p, hA₀.1 p hp⟩).symm) ha
  let J₁ := jonesSubspace P₁ M₀₁ P₀₁ Φ₁ Ω₁; let J₂ := jonesSubspace P₂ M₀₂ P₀₂ Φ₂ Ω₂
  have : CompleteSpace J₁ := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : CompleteSpace J₂ := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let e₁ : K₁ →L[ℂ] K₁ := jonesProjection P₁ M₀₁ P₀₁ Φ₁ Ω₁
  let e₂ : K₂ →L[ℂ] K₂ := jonesProjection P₂ M₀₂ P₀₂ Φ₂ Ω₂
  have he₁sa : IsSelfAdjoint e₁ := isSelfAdjoint_starProjection J₁
  have he₂sa : IsSelfAdjoint e₂ := isSelfAdjoint_starProjection J₂
  have he₁id : e₁ * e₁ = e₁ := J₁.isIdempotentElem_starProjection
  have he₂id : e₂ * e₂ = e₂ := J₂.isIdempotentElem_starProjection
  have he₁M : e₁ ∈ P₁₁ := hgen₁ ▸ subset_vonNeumannGenerate _ (Or.inr rfl)
  have he₂M : e₂ ∈ P₁₂ := hgen₂ ▸ subset_vonNeumannGenerate _ (Or.inr rfl)
  let eP := ampL c₁ e₁ * ampR c₂ e₂
  have heJ : jonesProjection (vnaTens b₁ b₂ P₁ P₂) (vnaTens b₁ b₂ M₀₁ M₀₂)
      (vnaTens c₁ c₂ P₀₁ P₀₂) Φ Ω = eP :=
    vnaTens_jonesProj b₁ b₂ c₁ c₂ hPM₁ hPM₂ Φ₁ Φ₂ Φ Ω₁ Ω₂ τ₀' hΩtr fun x y _ => hΦΩ x y
  have he₁0 : e₁ ≠ 0 := fun h => (inv_ne_zero hi₁.ne') (by
    have h1e : (Φ₁ 1).1 * e₁ ∈ P₁₁ := by rw [map_one Φ₁]; exact (one_mul e₁).symm ▸ he₁M
    have hm := hmk₁ 1 h1e
    rw [(htr₁ 1).trans τ₀₁.map_one, mul_one, show (⟨(Φ₁ 1).1 * e₁, h1e⟩ : P₁₁.toStarSubalgebra) = 0
      from Subtype.ext ((congrArg ((Φ₁ 1).1 * ·) h).trans (mul_zero _)), trace_map_zero] at hm
    exact_mod_cast hm.symm)
  have he₂0 : e₂ ≠ 0 := fun h => (inv_ne_zero hi₂.ne') (by
    have h2e : (Φ₂ 1).1 * e₂ ∈ P₁₂ := by rw [map_one Φ₂]; exact (one_mul e₂).symm ▸ he₂M
    have hm := hmk₂ 1 h2e
    rw [(htr₂ 1).trans τ₀₂.map_one, mul_one, show (⟨(Φ₂ 1).1 * e₂, h2e⟩ : P₁₂.toStarSubalgebra) = 0
      from Subtype.ext ((congrArg ((Φ₂ 1).1 * ·) h).trans (mul_zero _)), trace_map_zero] at hm
    exact_mod_cast hm.symm)
  have hgen := vnaTens_basic_gen c₁ c₂ hle₁ hle₂ hII₁.1 hII₂.1 e₁ he₁M he₁0 he₁sa he₁id hgen₁
    e₂ he₂M he₂0 he₂sa he₂id hgen₂
  refine ⟨Φ, ⟨mul_pos hi₁ hi₂, vnaTens_mono b₁ b₂ hPM₁ hPM₂, hd,
    ⟨starAlgEquivPullbackTrace Φ τ₀', fun Z => hΩtr (Φ Z)⟩, heJ ▸ hgen,
    vnaTens_isII1Factor c₁ c₂ hII₁ hII₂,
    ⟨τ₁, fun Z _ => (hΩtr (Φ Z)).symm, fun Z hZe => ?_⟩⟩, hΦsub⟩
  have hZe' : (Φ Z).1 * eP ∈ vnaTens c₁ c₂ P₁₁ P₁₂ := heJ ▸ hZe
  refine ((congrArg τ₁.toFun (Subtype.ext (congrArg ((Φ Z).1 * ·) heJ))).trans
    (hτ₁mk P₀₁ P₀₂ hle₁ hle₂ e₁ he₁M e₂ he₂M ((idx₁ * idx₂)⁻¹ : ℝ)
      (fun u v => by
        let x := Φ₁.symm u; let y := Φ₂.symm v
        have hx : (Φ₁ x).1 = u.1 := congrArg Subtype.val (Φ₁.apply_symm_apply u)
        have hy : (Φ₂ y).1 = v.1 := congrArg Subtype.val (Φ₂.apply_symm_apply v)
        have hx1 : (Φ₁ x).1 * e₁ ∈ P₁₁ := P₁₁.mul_mem (hx.symm ▸ hle₁ u.2) he₁M
        have hy2 : (Φ₂ y).1 * e₂ ∈ P₁₂ := P₁₂.mul_mem (hy.symm ▸ hle₂ v.2) he₂M
        have m1 := hmk₁ x hx1; have m2 := hmk₂ y hy2
        have t1 := hτ₁₁₀ x (hx.symm ▸ hle₁ u.2); have t2 := hτ₁₂₀ y (hy.symm ▸ hle₂ v.2)
        rw [show (⟨u.1 * e₁, _⟩ : P₁₁.toStarSubalgebra) = ⟨(Φ₁ x).1 * e₁, hx1⟩ from
              Subtype.ext (congrArg (· * e₁) hx.symm),
            show (⟨v.1 * e₂, _⟩ : P₁₂.toStarSubalgebra) = ⟨(Φ₂ y).1 * e₂, hy2⟩ from
              Subtype.ext (congrArg (· * e₂) hy.symm), m1, m2, ← t1, ← t2,
            show (⟨(Φ₁ x).1, _⟩ : P₁₁.toStarSubalgebra) = ⟨u.1, hle₁ u.2⟩ from Subtype.ext hx,
            show (⟨(Φ₂ y).1, _⟩ : P₁₂.toStarSubalgebra) = ⟨v.1, hle₂ v.2⟩ from Subtype.ext hy,
            mul_inv, Complex.ofReal_mul, mul_mul_mul_comm])
      (Φ Z) (hle (Φ Z).2) hZe')).trans (congrArg (_ * ·) (hΩtr (Φ Z)).symm)

private theorem finDim_of_scalars {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {A : VonNeumannAlgebra K}
    (hsc : ∀ x ∈ A, ∃ z : ℂ, x = z • (1 : K →L[ℂ] K)) :
    FiniteDimensional ℂ A.toStarSubalgebra :=
  FiniteDimensional.of_surjective
    ({ toFun := fun z => ⟨z • 1, A.toStarSubalgebra.smul_mem A.one_mem z⟩
       map_add' := fun a c => Subtype.ext (add_smul a c 1)
       map_smul' := fun z a => Subtype.ext (mul_smul z a 1) } : ℂ →ₗ[ℂ] A.toStarSubalgebra)
    fun x => let ⟨z, hz⟩ := hsc x.1 x.2; ⟨z, Subtype.ext hz.symm⟩

private theorem relComm_eq_centralizer {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (A B : VonNeumannAlgebra K) (S : Set (K →L[ℂ] K)) (hBS : (B : Set _) = S) :
    (vnaInter A B.commutant).toStarSubalgebra =
      A.toStarSubalgebra ⊓ StarSubalgebra.centralizer ℂ S := by
  ext x; refine and_congr_right fun _ => ?_
  change x ∈ B.commutant ↔ x ∈ StarSubalgebra.centralizer ℂ S
  rw [VonNeumannAlgebra.mem_commutant_iff, ← hBS, StarSubalgebra.mem_centralizer_iff]
  exact ⟨fun h g hg => ⟨h g hg, h (star g) (B.star_mem' hg)⟩, fun h g hg => (h g hg).1⟩

private theorem baseImage_step_eq {ι₁ ι₂ κ₁ κ₂ H₁ H₂ K₁ K₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (d₁ : HilbertBasis ι₁ ℂ H₁) (d₂ : HilbertBasis ι₂ ℂ H₂)
    (e₁ : HilbertBasis κ₁ ℂ K₁) (e₂ : HilbertBasis κ₂ ℂ K₂)
    {A₁ B₁ : VonNeumannAlgebra H₁} {A₂ B₂ : VonNeumannAlgebra H₂}
    {S₁ B₁' : VonNeumannAlgebra K₁} {S₂ B₂' : VonNeumannAlgebra K₂}
    (Ψ₁ : A₁.toStarSubalgebra ≃⋆ₐ[ℂ] S₁.toStarSubalgebra)
    (Ψ₂ : A₂.toStarSubalgebra ≃⋆ₐ[ℂ] S₂.toStarSubalgebra)
    (Ψ : (vnaTens d₁ d₂ A₁ A₂).toStarSubalgebra ≃⋆ₐ[ℂ] (vnaTens e₁ e₂ S₁ S₂).toStarSubalgebra)
    (h1' : (B₁' : Set _) = {u | ∃ x : A₁.toStarSubalgebra, x.1 ∈ B₁ ∧ u = (Ψ₁ x).1})
    (h2' : (B₂' : Set _) = {v | ∃ y : A₂.toStarSubalgebra, y.1 ∈ B₂ ∧ v = (Ψ₂ y).1})
    (hBA₁ : B₁ ≤ A₁) (hBA₂ : B₂ ≤ A₂)
    (hsub : ∀ (N₁ : VonNeumannAlgebra H₁) (N₂ : VonNeumannAlgebra H₂)
      (N₁' : VonNeumannAlgebra K₁) (N₂' : VonNeumannAlgebra K₂),
      N₁ ≤ A₁ → N₂ ≤ A₂ → N₁' ≤ S₁ → N₂' ≤ S₂ →
      (∀ x : A₁.toStarSubalgebra, x.1 ∈ N₁ ↔ (Ψ₁ x).1 ∈ N₁') →
      (∀ y : A₂.toStarSubalgebra, y.1 ∈ N₂ ↔ (Ψ₂ y).1 ∈ N₂') →
      ∀ Z : (vnaTens d₁ d₂ A₁ A₂).toStarSubalgebra,
        Z.1 ∈ vnaTens d₁ d₂ N₁ N₂ ↔ (Ψ Z).1 ∈ vnaTens e₁ e₂ N₁' N₂') :
    (vnaTens e₁ e₂ B₁' B₂' : Set _) =
      {w | ∃ Z : (vnaTens d₁ d₂ A₁ A₂).toStarSubalgebra,
        Z.1 ∈ vnaTens d₁ d₂ B₁ B₂ ∧ w = (Ψ Z).1} := by
  have hB₁'S : B₁' ≤ S₁ := fun u hu => by
    have hm : u ∈ (B₁' : Set _) := hu; rw [h1'] at hm; rcases hm with ⟨x, _, rfl⟩; exact (Ψ₁ x).2
  have hB₂'S : B₂' ≤ S₂ := fun v hv => by
    have hm : v ∈ (B₂' : Set _) := hv; rw [h2'] at hm; rcases hm with ⟨y, _, rfl⟩; exact (Ψ₂ y).2
  have hiff := hsub B₁ B₂ B₁' B₂' hBA₁ hBA₂ hB₁'S hB₂'S
    (fun x => ⟨fun hx => SetLike.mem_coe.mp (h1'.symm ▸ ⟨x, hx, rfl⟩), fun hx => by
      have hm : (Ψ₁ x).1 ∈ (B₁' : Set _) := hx; rw [h1'] at hm; rcases hm with ⟨x', hx', he⟩
      exact (show x = x' from Ψ₁.injective (Subtype.ext he)) ▸ hx'⟩)
    (fun y => ⟨fun hy => SetLike.mem_coe.mp (h2'.symm ▸ ⟨y, hy, rfl⟩), fun hy => by
      have hm : (Ψ₂ y).1 ∈ (B₂' : Set _) := hy; rw [h2'] at hm; rcases hm with ⟨y', hy', he⟩
      exact (show y = y' from Ψ₂.injective (Subtype.ext he)) ▸ hy'⟩)
  ext w; refine ⟨fun hw => ?_, fun ⟨Z, hZ, hw⟩ => hw ▸ (hiff Z).mp hZ⟩
  have hwS := vnaTens_mono e₁ e₂ hB₁'S hB₂'S hw
  let Z := Ψ.symm ⟨w, hwS⟩
  have hZw : (Ψ Z).1 = w := congrArg Subtype.val (Ψ.apply_symm_apply ⟨w, hwS⟩)
  exact ⟨Z, (hiff Z).mpr (hZw.symm ▸ hw), hZw.symm⟩

private noncomputable def starSubalgCenterDim {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (R : StarSubalgebra ℂ (H →L[ℂ] H)) : ℕ :=
  Module.finrank ℂ (Subalgebra.center ℂ R.toSubalgebra)

private theorem vnaTens_relComm_finrank_eq {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (d₁ : HilbertBasis ι₁ ℂ H₁) (d₂ : HilbertBasis ι₂ ℂ H₂)
    (A₁ B₁ : VonNeumannAlgebra H₁) (A₂ B₂ : VonNeumannAlgebra H₂)
    (S₁ : Set (H₁ →L[ℂ] H₁)) (S₂ : Set (H₂ →L[ℂ] H₂)) (S : Set (HTens ι₁ ι₂ →L[ℂ] HTens ι₁ ι₂))
    (h1 : (vnaInter A₁ B₁.commutant).toStarSubalgebra =
      A₁.toStarSubalgebra ⊓ StarSubalgebra.centralizer ℂ S₁)
    (h2 : (vnaInter A₂ B₂.commutant).toStarSubalgebra =
      A₂.toStarSubalgebra ⊓ StarSubalgebra.centralizer ℂ S₂)
    (hT : (vnaTens d₁ d₂ B₁ B₂ : Set _) = S)
    (hf₁ : FiniteDimensional ℂ ↥(A₁.toStarSubalgebra ⊓ StarSubalgebra.centralizer ℂ S₁))
    (hf₂ : FiniteDimensional ℂ ↥(A₂.toStarSubalgebra ⊓ StarSubalgebra.centralizer ℂ S₂)) :
    starSubalgCenterDim
      ((vnaTens d₁ d₂ A₁ A₂).toStarSubalgebra ⊓ StarSubalgebra.centralizer ℂ S) =
    starSubalgCenterDim
      (A₁.toStarSubalgebra ⊓ StarSubalgebra.centralizer ℂ S₁) *
    starSubalgCenterDim
      (A₂.toStarSubalgebra ⊓ StarSubalgebra.centralizer ℂ S₂) := by
  have : FiniteDimensional ℂ (vnaInter A₁ B₁.commutant).toStarSubalgebra := h1.symm ▸ hf₁
  have : FiniteDimensional ℂ (vnaInter A₂ B₂.commutant).toStarSubalgebra := h2.symm ▸ hf₂
  rw [← relComm_eq_centralizer _ _ _ hT, ← h1, ← h2]
  exact (vnaTens_relComm_finDim d₁ d₂ B₁ A₁ B₂ A₂).1

private theorem vnaTensTower_centerDim {H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {N₁ M₁ : VonNeumannAlgebra H₁} {N₂ M₂ : VonNeumannAlgebra H₂} {a b : ℝ}
    {ι₁ ι₂ : Type} (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (hirr₁ : IsIrreducibleSubfactor N₁ M₁) (hirr₂ : IsIrreducibleSubfactor N₂ M₂)
    (T₁ : JonesTower N₁ M₁ a) (T₂ : JonesTower N₂ M₂ b)
    (κ₁ κ₂ : ℕ → Type)
    (d₁ : ∀ k, letI := T₁.instNormed k; letI := T₁.instInner k; HilbertBasis (κ₁ k) ℂ (T₁.space k))
    (d₂ : ∀ k, letI := T₂.instNormed k; letI := T₂.instInner k; HilbertBasis (κ₂ k) ℂ (T₂.space k))
    (T : JonesTower (vnaTens b₁ b₂ N₁ N₂) (vnaTens b₁ b₂ M₁ M₂) (a * b))
    (hsp : ∀ k, T.space k = HTens (κ₁ k) (κ₂ k))
    (hbase : ∀ k,
      letI := T₁.instNormed k; letI := T₁.instInner k; letI := T₁.instComplete k
      letI := T₂.instNormed k; letI := T₂.instInner k; letI := T₂.instComplete k
      ∀ (B₁ : VonNeumannAlgebra (T₁.space k)) (B₂ : VonNeumannAlgebra (T₂.space k)),
        (B₁ : Set _) = T₁.baseImage k → (B₂ : Set _) = T₂.baseImage k →
        starSubalgCenterDim
          ((vnaTens (d₁ k) (d₂ k) (T₁.alg k) (T₂.alg k)).toStarSubalgebra ⊓
            StarSubalgebra.centralizer ℂ
              (vnaTens (d₁ k) (d₂ k) B₁ B₂ :
                Set (HTens (κ₁ k) (κ₂ k) →L[ℂ] HTens (κ₁ k) (κ₂ k)))) =
          T.centerDim (k + 1))
    (hirr : IsIrreducibleSubfactor (vnaTens b₁ b₂ N₁ N₂) (vnaTens b₁ b₂ M₁ M₂)) :
    ∀ k, T.centerDim k = T₁.centerDim k * T₂.centerDim k := by
  let _ := hsp
  have htl₁ := (tower_level_data hirr₁.1.1 hirr₁.2.1.1 hirr₁.2.2.1 T₁).2
  have htl₂ := (tower_level_data hirr₂.1.1 hirr₂.2.1.1 hirr₂.2.2.1 T₂).2
  rintro (_ | k)
  · rw [(tower_bratteli_package hirr.1.1 hirr.2.1.1 hirr.2.2.1 T).2.1,
      (tower_bratteli_package hirr₁.1.1 hirr₁.2.1.1 hirr₁.2.2.1 T₁).2.1,
      (tower_bratteli_package hirr₂.1.1 hirr₂.2.1.1 hirr₂.2.2.1 T₂).2.1, mul_one]
  · let _ := T₁.instNormed k; let _ := T₁.instInner k; let _ := T₁.instComplete k
    let _ := T₂.instNormed k; let _ := T₂.instInner k; let _ := T₂.instComplete k
    obtain ⟨B₁, _, _, _, hB₁s, _, hrel₁, _⟩ := (htl₁ k).2.2.2
    obtain ⟨B₂, _, _, _, hB₂s, _, hrel₂, _⟩ := (htl₂ k).2.2.2
    rw [← hbase k B₁ B₂ hB₁s hB₂s]
    exact vnaTens_relComm_finrank_eq (d₁ k) (d₂ k) (T₁.alg k) B₁ (T₂.alg k) B₂ _ _ _
      hrel₁ hrel₂ rfl
      ((tower_bratteli_package hirr₁.1.1 hirr₁.2.1.1 hirr₁.2.2.1 T₁).2.2.2.1 k)
      ((tower_bratteli_package hirr₂.1.1 hirr₂.2.1.1 hirr₂.2.2.1 T₂).2.2.2.1 k)

private theorem vnaTens_isIrreducible {ι₁ ι₂ H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    {N₁ M₁ : VonNeumannAlgebra H₁} {N₂ M₂ : VonNeumannAlgebra H₂}
    (h₁ : IsIrreducibleSubfactor N₁ M₁) (h₂ : IsIrreducibleSubfactor N₂ M₂) :
    IsIrreducibleSubfactor (vnaTens b₁ b₂ N₁ N₂) (vnaTens b₁ b₂ M₁ M₂) :=
  ⟨vnaTens_isII1Factor b₁ b₂ h₁.1 h₂.1, vnaTens_isII1Factor b₁ b₂ h₁.2.1 h₂.2.1,
    vnaTens_mono b₁ b₂ h₁.2.2.1 h₂.2.2.1, by
      have : FiniteDimensional ℂ (vnaInter M₁ N₁.commutant).toStarSubalgebra :=
        finDim_of_scalars fun x hx => h₁.2.2.2 x hx.1 hx.2
      have : FiniteDimensional ℂ (vnaInter M₂ N₂.commutant).toStarSubalgebra :=
        finDim_of_scalars fun y hy => h₂.2.2.2 y hy.1 hy.2
      exact fun Z hZM hZN => (vnaTens_relComm_finDim b₁ b₂ N₁ M₁ N₂ M₂).2
        (fun x hx => h₁.2.2.2 x hx.1 hx.2) (fun y hy => h₂.2.2.2 y hy.1 hy.2) Z ⟨hZM, hZN⟩⟩

private theorem exists_vnaTensTower_base {ι₁ ι₂ κ₁ κ₂ H₁ H₂ K₁ K₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (c₁ : HilbertBasis κ₁ ℂ K₁) (c₂ : HilbertBasis κ₂ ℂ K₂)
    {N₁ M₁ : VonNeumannAlgebra H₁} {N₂ M₂ : VonNeumannAlgebra H₂}
    {S₁ A₁ : VonNeumannAlgebra K₁} {S₂ A₂ : VonNeumannAlgebra K₂}
    (h1 : N₁ ≤ M₁) (h2 : N₂ ≤ M₂) (hs1 : S₁ ≤ A₁) (hs2 : S₂ ≤ A₂)
    (τ₁ : NormalFaithfulTracialState M₁) (τ₂ : NormalFaithfulTracialState M₂)
    (Φ₁ : M₁.toStarSubalgebra ≃⋆ₐ[ℂ] A₁.toStarSubalgebra)
    (Φ₂ : M₂.toStarSubalgebra ≃⋆ₐ[ℂ] A₂.toStarSubalgebra)
    (hi1 : ∀ x, x.1 ∈ N₁ ↔ (Φ₁ x).1 ∈ S₁) (hi2 : ∀ y, y.1 ∈ N₂ ↔ (Φ₂ y).1 ∈ S₂) :
    ∃ Φ₀ : (vnaTens b₁ b₂ M₁ M₂).toStarSubalgebra ≃⋆ₐ[ℂ] (vnaTens c₁ c₂ A₁ A₂).toStarSubalgebra,
      ∀ Z, Z.1 ∈ vnaTens b₁ b₂ N₁ N₂ ↔ (Φ₀ Z).1 ∈ vnaTens c₁ c₂ S₁ S₂ :=
  let ⟨Φ₀, _, hiff⟩ := exists_vnaTensIso b₁ b₂ c₁ c₂ τ₁ τ₂ Φ₁ Φ₂
  ⟨Φ₀, hiff N₁ N₂ S₁ S₂ h1 h2 hs1 hs2 hi1 hi2⟩

private theorem exists_vnaTensTower_step {H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {N₁ M₁ : VonNeumannAlgebra H₁} {N₂ M₂ : VonNeumannAlgebra H₂} {a b : ℝ}
    (T₁ : JonesTower N₁ M₁ a) (T₂ : JonesTower N₂ M₂ b)
    (κ₁ κ₂ : ℕ → Type)
    (d₁ : ∀ k, letI := T₁.instNormed k; letI := T₁.instInner k; HilbertBasis (κ₁ k) ℂ (T₁.space k))
    (d₂ : ∀ k, letI := T₂.instNormed k; letI := T₂.instInner k; HilbertBasis (κ₂ k) ℂ (T₂.space k))
    (k : ℕ) :
    letI := T₁.instNormed k; letI := T₁.instInner k; letI := T₁.instComplete k
    letI := T₂.instNormed k; letI := T₂.instInner k; letI := T₂.instComplete k
    letI := T₁.instNormed (k + 1); letI := T₁.instInner (k + 1); letI := T₁.instComplete (k + 1)
    letI := T₂.instNormed (k + 1); letI := T₂.instInner (k + 1); letI := T₂.instComplete (k + 1)
    ∃ Φ : (vnaTens (d₁ k) (d₂ k) (T₁.alg k) (T₂.alg k)).toStarSubalgebra ≃⋆ₐ[ℂ]
        (vnaTens (d₁ (k + 1)) (d₂ (k + 1)) (T₁.subAlg (k + 1)) (T₂.subAlg (k +
          1))).toStarSubalgebra,
      IsStandardBasicConstruction
        (vnaTens (d₁ k) (d₂ k) (T₁.subAlg k) (T₂.subAlg k))
        (vnaTens (d₁ k) (d₂ k) (T₁.alg k) (T₂.alg k))
        (vnaTens (d₁ (k + 1)) (d₂ (k + 1)) (T₁.subAlg (k + 1)) (T₂.subAlg (k + 1)))
        (vnaTens (d₁ (k + 1)) (d₂ (k + 1)) (T₁.alg (k + 1)) (T₂.alg (k + 1)))
        Φ (pureTens (d₁ (k + 1)) (d₂ (k + 1)) (T₁.cyclicVec k) (T₂.cyclicVec k)) (a * b) ∧
      ∀ (B₁ : VonNeumannAlgebra (T₁.space k)) (B₂ : VonNeumannAlgebra (T₂.space k))
        (B₁' : VonNeumannAlgebra (T₁.space (k + 1))) (B₂' : VonNeumannAlgebra (T₂.space (k + 1)))
        (U : Set (HTens (κ₁ k) (κ₂ k) →L[ℂ] HTens (κ₁ k) (κ₂ k))),
        B₁ ≤ T₁.alg k → B₂ ≤ T₂.alg k →
        (B₁ : Set _) = T₁.baseImage k → (B₂ : Set _) = T₂.baseImage k →
        (B₁' : Set _) = T₁.baseImage (k + 1) → (B₂' : Set _) = T₂.baseImage (k + 1) →
        (vnaTens (d₁ k) (d₂ k) B₁ B₂ : Set _) = U →
        (vnaTens (d₁ (k + 1)) (d₂ (k + 1)) B₁' B₂' : Set _) =
          {w | ∃ Z, Z.1 ∈ U ∧ w = (Φ Z).1} := by
  let _ := T₁.instNormed k; let _ := T₁.instInner k; let _ := T₁.instComplete k
  let _ := T₂.instNormed k; let _ := T₂.instInner k; let _ := T₂.instComplete k
  let _ := T₁.instNormed (k + 1); let _ := T₁.instInner (k + 1); let _ := T₁.instComplete (k + 1)
  let _ := T₂.instNormed (k + 1); let _ := T₂.instInner (k + 1); let _ := T₂.instComplete (k + 1)
  obtain ⟨Φ, hbc, hsub⟩ := vnaTens_basicConstruction (d₁ k) (d₂ k) (d₁ (k + 1)) (d₂ (k + 1))
    (T₁.step_basic k) (T₂.step_basic k)
  exact ⟨Φ, hbc, fun B₁ B₂ B₁' B₂' U h1 h2 hs1 hs2 h1' h2' hU => hU ▸
    baseImage_step_eq (d₁ k) (d₂ k) (d₁ (k + 1)) (d₂ (k + 1)) (T₁.stepIso k) (T₂.stepIso k) Φ
      (h1'.trans (Set.ext fun u => exists_congr fun x => and_congr_left' (Set.ext_iff.mp hs1.symm
        x.1)))
      (h2'.trans (Set.ext fun v => exists_congr fun y => and_congr_left' (Set.ext_iff.mp hs2.symm
        y.1)))
      h1 h2 hsub⟩

private theorem exists_vnaTensTower {H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {N₁ M₁ : VonNeumannAlgebra H₁} {N₂ M₂ : VonNeumannAlgebra H₂} {a b : ℝ}
    (hirr₁ : IsIrreducibleSubfactor N₁ M₁) (hirr₂ : IsIrreducibleSubfactor N₂ M₂)
    (T₁ : JonesTower N₁ M₁ a) (T₂ : JonesTower N₂ M₂ b) :
    ∃ (H : Type) (nH : NormedAddCommGroup H) (iH : InnerProductSpace ℂ H)
      (cH : CompleteSpace H),
      letI := nH; letI := iH; letI := cH
      ∃ (N M : VonNeumannAlgebra H) (_ : IsIrreducibleSubfactor N M)
        (T : JonesTower N M (a * b)), ∀ k, T.centerDim k = T₁.centerDim k * T₂.centerDim k := by
  obtain ⟨ι₁, b₁, _⟩ := exists_hilbertBasis ℂ H₁; obtain ⟨ι₂, b₂, _⟩ := exists_hilbertBasis ℂ H₂
  have hk₁ : ∀ k, ∃ κ : Type, Nonempty
      (let _ := T₁.instNormed k; let _ := T₁.instInner k; HilbertBasis κ ℂ (T₁.space k)) := fun k =>
        by
    let _ := T₁.instNormed k; let _ := T₁.instInner k; let _ := T₁.instComplete k
    obtain ⟨κ, c, _⟩ := exists_hilbertBasis ℂ (T₁.space k); exact ⟨κ, ⟨c⟩⟩
  have hk₂ : ∀ k, ∃ κ : Type, Nonempty
      (let _ := T₂.instNormed k; let _ := T₂.instInner k; HilbertBasis κ ℂ (T₂.space k)) := fun k =>
        by
    let _ := T₂.instNormed k; let _ := T₂.instInner k; let _ := T₂.instComplete k
    obtain ⟨κ, c, _⟩ := exists_hilbertBasis ℂ (T₂.space k); exact ⟨κ, ⟨c⟩⟩
  choose κ₁ hc₁ using hk₁; choose κ₂ hc₂ using hk₂
  let d₁ := fun k => (hc₁ k).some; let d₂ := fun k => (hc₂ k).some
  have hirr := vnaTens_isIrreducible b₁ b₂ hirr₁ hirr₂
  have htl₁ := (tower_level_data hirr₁.1.1 hirr₁.2.1.1 hirr₁.2.2.1 T₁).2
  have htl₂ := (tower_level_data hirr₂.1.1 hirr₂.2.1.1 hirr₂.2.2.1 T₂).2
  have hbaseIso := by
    let _ := T₁.instNormed 0; let _ := T₁.instInner 0; let _ := T₁.instComplete 0
    let _ := T₂.instNormed 0; let _ := T₂.instInner 0; let _ := T₂.instComplete 0
    exact exists_vnaTensTower_base b₁ b₂ (d₁ 0) (d₂ 0) hirr₁.2.2.1 hirr₂.2.2.1
      (htl₁ 0).2.2.1 (htl₂ 0).2.2.1 hirr₁.2.1.2.2.some hirr₂.2.1.2.2.some
      T₁.baseIso T₂.baseIso T₁.baseIso_mem_iff T₂.baseIso_mem_iff
  choose Φ₀ hΦ₀ using hbaseIso
  choose Ψ hΨb hΨs using exists_vnaTensTower_step T₁ T₂ κ₁ κ₂ d₁ d₂
  let T : JonesTower (vnaTens b₁ b₂ N₁ N₂) (vnaTens b₁ b₂ M₁ M₂) (a * b) :=
    { space := fun k => HTens (κ₁ k) (κ₂ k)
      instNormed := fun _ => inferInstance, instInner := fun _ => inferInstance
      instComplete := fun _ => inferInstance
      alg := fun k => by
        let _ := T₁.instNormed k; let _ := T₁.instInner k; let _ := T₁.instComplete k
        let _ := T₂.instNormed k; let _ := T₂.instInner k; let _ := T₂.instComplete k
        exact vnaTens (d₁ k) (d₂ k) (T₁.alg k) (T₂.alg k)
      subAlg := fun k => by
        let _ := T₁.instNormed k; let _ := T₁.instInner k; let _ := T₁.instComplete k
        let _ := T₂.instNormed k; let _ := T₂.instInner k; let _ := T₂.instComplete k
        exact vnaTens (d₁ k) (d₂ k) (T₁.subAlg k) (T₂.subAlg k)
      baseIso := Φ₀, baseIso_mem_iff := hΦ₀
      stepIso := Ψ
      cyclicVec := fun k => by
        let _ := T₁.instNormed (k + 1); let _ := T₁.instInner (k + 1)
        let _ := T₁.instComplete (k + 1)
        let _ := T₂.instNormed (k + 1); let _ := T₂.instInner (k + 1)
        let _ := T₂.instComplete (k + 1)
        exact pureTens (d₁ (k + 1)) (d₂ (k + 1)) (T₁.cyclicVec k) (T₂.cyclicVec k)
      step_basic := hΨb }
  have hbase : ∀ k,
      letI := T₁.instNormed k; letI := T₁.instInner k; letI := T₁.instComplete k
      letI := T₂.instNormed k; letI := T₂.instInner k; letI := T₂.instComplete k
      ∀ (B₁ : VonNeumannAlgebra (T₁.space k)) (B₂ : VonNeumannAlgebra (T₂.space k)),
        (B₁ : Set _) = T₁.baseImage k → (B₂ : Set _) = T₂.baseImage k →
        (vnaTens (d₁ k) (d₂ k) B₁ B₂ : Set _) = T.baseImage k := by
    intro k; induction k with
    | zero =>
      let _ := T₁.instNormed 0; let _ := T₁.instInner 0; let _ := T₁.instComplete 0
      let _ := T₂.instNormed 0; let _ := T₂.instInner 0; let _ := T₂.instComplete 0
      intro B₁ B₂ h1 h2
      rw [SetLike.coe_injective h1, SetLike.coe_injective h2]; rfl
    | succ k ih =>
      let _ := T₁.instNormed k; let _ := T₁.instInner k; let _ := T₁.instComplete k
      let _ := T₂.instNormed k; let _ := T₂.instInner k; let _ := T₂.instComplete k
      let _ := T₁.instNormed (k + 1); let _ := T₁.instInner (k + 1)
      let _ := T₁.instComplete (k + 1)
      let _ := T₂.instNormed (k + 1); let _ := T₂.instInner (k + 1)
      let _ := T₂.instComplete (k + 1)
      intro B₁' B₂' h1' h2'
      obtain ⟨B₁, _, hB₁A, _, hB₁s, _⟩ := (htl₁ k).2.2.2
      obtain ⟨B₂, _, hB₂A, _, hB₂s, _⟩ := (htl₂ k).2.2.2
      exact hΨs k B₁ B₂ B₁' B₂' (T.baseImage k) hB₁A hB₂A hB₁s hB₂s h1' h2' (ih B₁ B₂ hB₁s hB₂s)
  exact ⟨HTens ι₁ ι₂, inferInstance, inferInstance, inferInstance, _, _, hirr, T,
    vnaTensTower_centerDim b₁ b₂ hirr₁ hirr₂ T₁ T₂ κ₁ κ₂ d₁ d₂ T (fun _ => rfl)
      (fun k B₁ B₂ h1 h2 => by
        let _ := T₁.instNormed k; let _ := T₁.instInner k; let _ := T₁.instComplete k
        let _ := T₂.instNormed k; let _ := T₂.instInner k; let _ := T₂.instComplete k
        exact congrArg (fun S => starSubalgCenterDim
          ((vnaTens (d₁ k) (d₂ k) (T₁.alg k) (T₂.alg k)).toStarSubalgebra ⊓
            StarSubalgebra.centralizer ℂ S)) (hbase k B₁ B₂ h1 h2)) hirr⟩

/-- Max-depth multiplicative semigroup theorem: the product of an irreducible depth-`m` Jones
index and an irreducible depth-`n` Jones index is an irreducible depth-`max m n` Jones index. -/
theorem irreducibleDepthIndexSet_mul_subset_max (m n : ℕ) {a b : ℝ}
    (ha : a ∈ IrreducibleDepthIndexSet m) (hb : b ∈ IrreducibleDepthIndexSet n) :
    a * b ∈ IrreducibleDepthIndexSet (max m n) := by
  obtain ⟨H₁, n₁, i₁, c₁h, N₁, M₁, hirr₁, hJI₁, hm, -, -, -, a', T₁, hzeq₁, hzne₁⟩ := ha
  obtain ⟨H₂, n₂, i₂, c₂h, N₂, M₂, hirr₂, hJI₂, hn, -, -, -, b', T₂, hzeq₂, hzne₂⟩ := hb
  let _ := n₁; let _ := i₁; let _ := c₁h; let _ := n₂; let _ := i₂; let _ := c₂h
  have ha' : a' = a := hasJonesIndex_unique
    (hasJonesIndex_of_jonesTower hirr₁.1 hirr₁.2.1 hirr₁.2.2.1 T₁) hJI₁
  have hb' : b' = b := hasJonesIndex_unique
    (hasJonesIndex_of_jonesTower hirr₂.1 hirr₂.2.1 hirr₂.2.2.1 T₂) hJI₂
  subst a'; subst b'
  obtain ⟨H, nH, iH, cH, N, M, hirr, T, hcd⟩ := exists_vnaTensTower hirr₁ hirr₂ T₁ T₂
  let _ := nH; let _ := iH; let _ := cH
  have hst₁ := tower_centerDim_stabilize hirr₁.1.1 hirr₁.2.1.1 hirr₁.2.2.1 T₁
  have hst₂ := tower_centerDim_stabilize hirr₂.1.1 hirr₂.2.1.1 hirr₂.2.2.1 T₂
  have heq_iff : ∀ k, 1 ≤ k → (T.centerDim (k - 1) = T.centerDim (k + 1) ↔ max m n ≤ k) :=
    fun k hk => by
      rw [hcd (k - 1), hcd (k + 1), max_le_iff]
      obtain ⟨p1, le1⟩ := hst₁.1 k hk; obtain ⟨p2, le2⟩ := hst₂.1 k hk
      refine ⟨fun he => ?_, fun ⟨hmk, hnk⟩ => by
        rw [hst₁.2 m k hm hmk hzeq₁, hst₂.2 n k hn hnk hzeq₂]⟩
      have he1 : T₁.centerDim (k - 1) = T₁.centerDim (k + 1) := by
        by_contra hne; have := lt_of_le_of_ne le1 hne; nlinarith
      have he2 : T₂.centerDim (k - 1) = T₂.centerDim (k + 1) := by
        by_contra hne; have := lt_of_le_of_ne le2 hne; nlinarith
      exact ⟨by by_contra hlt; exact hzne₁ k hk (lt_of_not_ge hlt) he1,
        by by_contra hlt; exact hzne₂ k hk (lt_of_not_ge hlt) he2⟩
  have hmx : 1 ≤ max m n := le_max_of_le_left hm
  exact ⟨H, nH, iH, cH, N, M, hirr, hasJonesIndex_of_jonesTower hirr.1 hirr.2.1 hirr.2.2.1 T,
    hmx, hirr.1, hirr.2.1, hirr.2.2.1, a * b, T, (heq_iff _ hmx).mpr le_rfl,
    fun k hk hlt he => not_le_of_gt hlt ((heq_iff k hk).mp he)⟩

end Mathoverflow308367
