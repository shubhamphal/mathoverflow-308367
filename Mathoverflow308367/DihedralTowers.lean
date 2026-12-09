/-
Copyright (c) 2026 Shubham Milind Phal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shubham Milind Phal
-/
module

public import Mathoverflow308367.TowerRigidity

/-!
# Exact low-depth index sets and Bisch-Haagerup dihedral subfactor towers

Supporting module for `Mathoverflow308367` (MathOverflow question 308367, posed by Sebastien
Palcoux on 15 August 2018 and edited on 20 August 2018). Constructs infinite-conjugacy-class
group von Neumann factors with outer finite-group actions, cyclic crossed-product towers, and
index-4 Bisch-Haagerup dihedral composite subfactor towers of every depth `n >= 2`, establishing
`I_1 = {1}`, `I_2 = {d in N : d >= 2}`, `I_{<= 2} = {d in N : d >= 1}`, `indexGapInf 2 = 1`,
`cumulativeIndexGapInf 2 = 1`, `4 * m in I_n` for all `n >= 2` and `m >= 1`, and infinitude of
`I_n` for all `n >= 2`.
-/

@[expose] public section

namespace Mathoverflow308367

set_option maxSynthPendingDepth 3

/-! ### Section 5: Low-depth spectra and Bisch-Haagerup dihedral subfactors -/

private def FinPerm (α : Type) : Type := {σ : Equiv.Perm α // {x : α | σ x ≠ x}.Finite}

private noncomputable instance finPermGroup (α : Type) : Group (FinPerm α) where
  one := ⟨1, by simp⟩
  mul σ τ := ⟨σ.1 * τ.1, (σ.2.union τ.2).subset fun x hx => by
    by_contra h; rw [Set.mem_union, not_or] at h
    have h1 : σ.1 x = x := not_not.mp h.1; have h2 : τ.1 x = x := not_not.mp h.2
    exact hx (by change σ.1 (τ.1 x) = x; rw [h2, h1])⟩
  inv σ := ⟨σ.1⁻¹, σ.2.subset fun x hx => by
    by_contra h
    have hx' : σ.1 x = x := not_not.mp h
    exact hx (by change σ.1.symm x = x; conv_lhs => rw [← hx']; rw [σ.1.symm_apply_apply])⟩
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  one_mul _ := Subtype.ext (one_mul _)
  mul_one _ := Subtype.ext (mul_one _)
  inv_mul_cancel σ := Subtype.ext (inv_mul_cancel σ.1)

private noncomputable def lpShift {β : Type} (e : Equiv.Perm β) :
    lp (fun _ : β => ℂ) 2 →L[ℂ] lp (fun _ : β => ℂ) 2 :=
  have hmem : ∀ f : lp (fun _ : β => ℂ) 2, Memℓp (fun b => f (e.symm b)) 2 := fun f =>
    memℓp_gen ((e.symm.summable_iff (f := fun b => ‖f b‖ ^ (2 : ℝ))).mpr
      ((lp.memℓp f).summable (by norm_num)))
  have hnm : ∀ f : lp (fun _ : β => ℂ) 2,
      ‖(⟨fun b => f (e.symm b), hmem f⟩ : lp (fun _ : β => ℂ) 2)‖ ≤ 1 * ‖f‖ := fun f => by
    let g : lp (fun _ : β => ℂ) 2 := ⟨fun b => f (e.symm b), hmem f⟩
    rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg f)
    rw [← inner_self_re_eq_norm_sq g, ← inner_self_re_eq_norm_sq f,
      show inner ℂ g g = ∑' b, inner ℂ (g b) (g b) from lp.inner_eq_tsum g g,
      show inner ℂ f f = ∑' b, inner ℂ (f b) (f b) from lp.inner_eq_tsum f f]
    exact (congrArg Complex.re (e.symm.tsum_eq fun b => inner ℂ (f b) (f b))).le
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun b => f (e.symm b), hmem f⟩
      map_add' := fun _ _ => lp.ext rfl, map_smul' := fun _ _ => lp.ext rfl } 1 hnm

private theorem lpShift_apply {β : Type} (e : Equiv.Perm β) (f : lp (fun _ : β => ℂ) 2) (b : β) :
    lpShift e f b = f (e.symm b) := rfl

private theorem lpShift_one {β : Type} :
    lpShift (1 : Equiv.Perm β) = (1 : lp (fun _ : β => ℂ) 2 →L[ℂ] _) := by ext; rfl

private theorem lpShift_mul {β : Type} (e₁ e₂ : Equiv.Perm β) :
    lpShift (e₁ * e₂) = lpShift e₁ * lpShift e₂ := by ext; rfl

private theorem lpShift_star {β : Type} (e : Equiv.Perm β) : star (lpShift e) = lpShift e⁻¹ :=
  ContinuousLinearMap.ext fun g => ext_inner_left ℂ fun f => by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      lp.inner_eq_tsum, lp.inner_eq_tsum, ← e.tsum_eq fun b => inner ℂ (lpShift e f b) (g b)]
    exact tsum_congr fun b => by
      simp only [lpShift_apply, Equiv.symm_apply_apply]; rfl

private theorem lpShift_single {β : Type} [DecidableEq β] (e : Equiv.Perm β) (b : β) (z : ℂ) :
    lpShift e (lp.single 2 b z) = lp.single 2 (e b) z := by
  ext c; simp only [lpShift_apply, lp.single_apply, Pi.single_apply, Equiv.symm_apply_eq]

private noncomputable def lpS1 {β : Type} (b : β) : lp (fun _ : β => ℂ) 2 := by
  classical exact lp.single 2 b 1

private theorem lpS1_eq {β : Type} [DecidableEq β] (b : β) : lpS1 b = lp.single 2 b 1 := by
  ext c; simp [lpS1, lp.single_apply, Pi.single_apply]

private theorem lp_single_dense {β : Type} :
    Dense ((Submodule.span ℂ {f : lp (fun _ : β => ℂ) 2 | ∃ b, f = lpS1 b} :
      Submodule ℂ (lp (fun _ : β => ℂ) 2)) : Set (lp (fun _ : β => ℂ) 2)) := fun f => by
  classical
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have hs : Summable fun b => ‖f b‖ ^ 2 := by
    simpa using (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hs.hasSum (ε ^ 2)
    (sq_pos_of_pos hε))
  let g : lp (fun _ : β => ℂ) 2 := ∑ b ∈ F, f b • lpS1 b
  refine ⟨g, Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩),
    ?_⟩
  have hsq : ‖f - g‖ ^ 2 = ∑' b, ‖(f - g) b‖ ^ 2 := by
    rw [← inner_self_re_eq_norm_sq (f - g),
      show inner ℂ (f - g) (f - g) = _ from lp.inner_eq_tsum (f - g) (f - g),
      Complex.re_tsum (lp.summable_inner (𝕜 := ℂ) (f - g) (f - g))]
    exact tsum_congr fun b => inner_self_re_eq_norm_sq ((f - g) b)
  have hfg : ∀ b, ‖(f - g) b‖ ^ 2 = if b ∈ F then 0 else ‖f b‖ ^ 2 := fun b => by
    have hgb : g b = if b ∈ F then f b else 0 := by
      simp only [g, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lpS1_eq, lp.single_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
      by_cases hb : b ∈ F
      · rw [ite_eq_left hb,
          Finset.sum_eq_single b (fun c _ hc => ite_eq_right hc.symm) (fun h => (h hb).elim),
          ite_eq_left rfl]
      · rw [ite_eq_right hb]
        exact Finset.sum_eq_zero fun c hc => ite_eq_right fun e => hb (by rwa [e])
    change ‖f b - g b‖ ^ 2 = _; rw [hgb]; split_ifs <;> simp
  have hd := hF F le_rfl; rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
    (hs.sum_le_tsum F fun _ _ => sq_nonneg _)), neg_sub] at hd
  have hsp := hs.sum_add_tsum_compl (s := F)
  have hsfg : Summable fun b => ‖(f - g) b‖ ^ 2 := by
    simpa using (lp.memℓp (f - g)).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  have hts : ∑' b, ‖(f - g) b‖ ^ 2 = ∑' p : ↥((F : Set β)ᶜ), ‖f p.1‖ ^ 2 := by
    rw [← hsfg.sum_add_tsum_compl (s := F),
      Finset.sum_eq_zero fun b hb => by rw [hfg, ite_eq_left hb], zero_add]
    exact tsum_congr fun p => by
      have hp : p.1 ∉ F := p.2
      change ‖(f - g) p.1‖ ^ 2 = ‖f p.1‖ ^ 2; rw [hfg p.1, ite_eq_right hp]
  rw [dist_eq_norm]; nlinarith [norm_nonneg (f - g)]

private abbrev Gam (G : Type) : Type := FinPerm (ℕ × G)

private abbrev HG (G : Type) : Type := lp (fun _ : Gam G => ℂ) 2

private noncomputable def d1G (G : Type) : HG G := lpS1 1

private noncomputable def lReg {G : Type} (σ : Gam G) : HG G →L[ℂ] HG G :=
  lpShift (Equiv.mulLeft σ)

private noncomputable def rReg {G : Type} (σ : Gam G) : HG G →L[ℂ] HG G :=
  lpShift (Equiv.mulRight σ⁻¹)

private noncomputable def gConj {G : Type} [Group G] (g : G) : Equiv.Perm (ℕ × G) where
  toFun p := (p.1, g * p.2)
  invFun p := (p.1, g⁻¹ * p.2)
  left_inv p := by simp
  right_inv p := by simp

private noncomputable def gAct {G : Type} [Group G] (g : G) (σ : Gam G) : Gam G :=
  ⟨gConj g * σ.1 * (gConj g)⁻¹, (σ.2.image (gConj g)).subset fun p hp =>
    ⟨(gConj g)⁻¹ p, fun h => hp (by change gConj g (σ.1 ((gConj g)⁻¹ p)) = p; rw [h]; simp),
      by simp⟩⟩

private noncomputable def gActPerm {G : Type} [Group G] (g : G) : Equiv.Perm (Gam G) where
  toFun := gAct g
  invFun := gAct g⁻¹
  left_inv σ := Subtype.ext (by
    have hgi : gConj g⁻¹ = (gConj g)⁻¹ := Equiv.ext fun _ => rfl
    simp [gAct, hgi, mul_assoc])
  right_inv σ := Subtype.ext (by
    have hgi : gConj g⁻¹ = (gConj g)⁻¹ := Equiv.ext fun _ => rfl
    simp [gAct, hgi, mul_assoc])

private noncomputable def uAct {G : Type} [Group G] (g : G) : HG G →L[ℂ] HG G :=
  lpShift (gActPerm g)

private noncomputable def autG {G : Type} [Group G] (g : G) (x : HG G →L[ℂ] HG G) :
    HG G →L[ℂ] HG G := uAct g * x * star (uAct g)

private theorem uAct_props {G : Type} [Group G] :
    uAct (1 : G) = 1 ∧ (∀ g₁ g₂ : G, uAct (g₁ * g₂) = uAct g₁ * uAct g₂) ∧
    (∀ g : G, uAct g * star (uAct g) = 1 ∧ star (uAct g) * uAct g = 1) ∧
    (∀ g : G, star (uAct g) = uAct g⁻¹) ∧
    (∀ (g : G) (σ : Gam G), autG g (lReg σ) = lReg (gAct g σ)) ∧
    (∀ (g : G) (σ : Gam G), uAct g * rReg σ = rReg (gAct g σ) * uAct g) ∧
    (∀ g : G, uAct g (d1G G) = d1G G) := by
  have hc1 : gConj (1 : G) = 1 := Equiv.ext fun p => by simp [gConj]
  have hcm : ∀ g₁ g₂ : G, gConj (g₁ * g₂) = gConj g₁ * gConj g₂ := fun g₁ g₂ =>
    Equiv.ext fun p => by simp [gConj, mul_assoc]
  have h1 : gActPerm (1 : G) = 1 := Equiv.ext fun σ => Subtype.ext (by simp [gActPerm, gAct, hc1])
  have hm : ∀ g₁ g₂ : G, gActPerm (g₁ * g₂) = gActPerm g₁ * gActPerm g₂ := fun g₁ g₂ =>
    Equiv.ext fun σ => Subtype.ext (show gConj (g₁ * g₂) * σ.1 * (gConj (g₁ * g₂))⁻¹ =
      gConj g₁ * (gConj g₂ * σ.1 * (gConj g₂)⁻¹) * (gConj g₁)⁻¹ by
        simp [hcm, mul_inv_rev, mul_assoc])
  have hi : ∀ g : G, (gActPerm g)⁻¹ = gActPerm g⁻¹ := fun _ => Equiv.ext fun _ => rfl
  have hg1 : ∀ g : G, gActPerm g 1 = 1 := fun g =>
    Subtype.ext (show gConj g * 1 * (gConj g)⁻¹ = 1 by simp)
  have hgm : ∀ (g : G) (σ τ : Gam G), gAct g (σ * τ) = gAct g σ * gAct g τ := fun g σ τ =>
    Subtype.ext (show gConj g * (σ.1 * τ.1) * (gConj g)⁻¹ =
      gConj g * σ.1 * (gConj g)⁻¹ * (gConj g * τ.1 * (gConj g)⁻¹) by group)
  have hgi : ∀ (g : G) (σ : Gam G), gAct g σ⁻¹ = (gAct g σ)⁻¹ := fun g σ =>
    Subtype.ext (show gConj g * σ.1⁻¹ * (gConj g)⁻¹ = (gConj g * σ.1 * (gConj g)⁻¹)⁻¹ by group)
  refine ⟨by rw [uAct, h1, lpShift_one], fun g₁ g₂ => by rw [uAct, hm, lpShift_mul]; rfl,
    fun g => ⟨by rw [uAct, lpShift_star, ← lpShift_mul, mul_inv_cancel, lpShift_one],
              by rw [uAct, lpShift_star, ← lpShift_mul, inv_mul_cancel, lpShift_one]⟩,
    fun g => by rw [uAct, lpShift_star, hi]; rfl,
    fun g σ => by
      rw [autG, uAct, lpShift_star, lReg, lReg, ← lpShift_mul, ← lpShift_mul]; congr 1
      ext τ; change gAct g (σ * gAct g⁻¹ τ) = gAct g σ * τ
      rw [hgm]; change _ * gActPerm g ((gActPerm g).symm τ) = _; rw [Equiv.apply_symm_apply],
    fun g σ => by
      rw [uAct, rReg, rReg, ← lpShift_mul, ← lpShift_mul]; congr 1
      ext τ; change gAct g (τ * σ⁻¹) = gAct g τ * (gAct g σ)⁻¹; rw [hgm, hgi],
    fun g => by
      classical
      rw [d1G, lpS1_eq, uAct, lpShift_single, hg1]⟩

private theorem autG_props {G : Type} [Group G] :
    (∀ x, autG (1 : G) x = x) ∧
    (∀ (g₁ g₂ : G) x, autG (g₁ * g₂) x = autG g₁ (autG g₂ x)) ∧
    (∀ (g : G) x y, autG g (x * y) = autG g x * autG g y) ∧
    (∀ (g : G) x, autG g (star x) = star (autG g x)) ∧
    (∀ g : G, autG g 1 = 1) := by
  obtain ⟨h1, hm, hu, _, _, _, _⟩ := uAct_props (G := G)
  exact ⟨fun x => by simp [autG, h1],
    fun g₁ g₂ x => by simp [autG, hm, star_mul, mul_assoc],
    fun g x y => by
      simp only [autG, mul_assoc]
      rw [← mul_assoc (star (uAct g)) (uAct g), (hu g).2, one_mul],
    fun g x => by simp [autG, star_mul, mul_assoc],
    fun g => by simp [autG, (hu g).1]⟩

private noncomputable def grpVNA (G : Type) : VonNeumannAlgebra (HG G) :=
  vonNeumannGenerate (Set.range (lReg (G := G)))

private theorem rReg_comm_grpVNA {G : Type} (τ : Gam G) : rReg τ ∈ (grpVNA G).commutant := by
  have hl : ∀ σ : Gam G, rReg τ * lReg σ = lReg σ * rReg τ := fun σ => by
    rw [lReg, rReg, ← lpShift_mul, ← lpShift_mul]
    exact congrArg lpShift (Equiv.ext fun ρ => mul_assoc σ ρ τ⁻¹)
  exact mem_comm_of_gen rfl (rReg τ) fun _ ⟨σ, hσ⟩ => by
    subst hσ; exact ⟨hl σ, by rw [lReg, lpShift_star]; exact hl σ⁻¹⟩

private theorem lp_coord_eq_inner {G : Type} [DecidableEq (Gam G)] (ρ : Gam G) (f : HG G) :
    f ρ = inner ℂ (lp.single 2 ρ 1) f := by
  rw [lp.inner_eq_tsum, tsum_eq_single ρ]; · simp
  · intro τ hτ; rw [lp.single_apply, Pi.single_eq_of_ne hτ, inner_zero_left]

private theorem grpVNA_eq_rReg_comm {G : Type} (x : HG G →L[ℂ] HG G) :
    x ∈ grpVNA G ↔ ∀ τ : Gam G, x * rReg τ = rReg τ * x := by
  refine ⟨fun hx τ => (VonNeumannAlgebra.mem_commutant_iff.mp (rReg_comm_grpVNA τ)) x hx,
    fun h => ?_⟩
  classical
  have hsg : ∀ σ : Gam G, lReg σ (d1G G) = lp.single 2 σ 1 ∧
      rReg σ⁻¹ (d1G G) = lp.single 2 σ 1 := fun σ => by
    rw [d1G, lpS1_eq]; exact ⟨by simpa [lReg] using lpShift_single (Equiv.mulLeft σ) 1 1,
      by simpa [rReg] using lpShift_single (Equiv.mulRight σ) 1 1⟩
  have hli : ∀ σ : Gam G, star (lReg σ) = lReg σ⁻¹ := fun σ => by rw [lReg, lpShift_star]; rfl
  have hri : ∀ σ : Gam G, star (rReg σ) = rReg σ⁻¹ := fun σ => by rw [rReg, lpShift_star]; rfl
  have hxs : ∀ τ, star x * rReg τ = rReg τ * star x := fun τ => by
    simpa only [star_mul, hri, inv_inv] using (congrArg star (h τ⁻¹)).symm
  have hstR : ∀ σ, ((star x) (d1G G)) σ = star ((x (d1G G)) σ⁻¹) := fun σ => by
    rw [lp_coord_eq_inner, ← (hsg σ).2, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,
      show x (rReg σ⁻¹ (d1G G)) = rReg σ⁻¹ (x (d1G G)) from congrArg (· (d1G G)) (h σ⁻¹),
      ← ContinuousLinearMap.adjoint_inner_right (rReg σ⁻¹), ← ContinuousLinearMap.star_eq_adjoint,
      hri, inv_inv, show rReg σ (d1G G) = lp.single 2 σ⁻¹ 1 by simpa using (hsg σ⁻¹).2,
      ← inner_conj_symm, ← lp_coord_eq_inner]; rfl
  rw [← (grpVNA G).commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]; intro W hW
  have hWl : ∀ σ, W * lReg σ = lReg σ * W := fun σ =>
    ((VonNeumannAlgebra.mem_commutant_iff.mp hW) _ (subset_vonNeumannGenerate _ ⟨σ, rfl⟩)).symm
  have hWsl : ∀ σ, star W * lReg σ = lReg σ * star W := fun σ => by
    simpa only [star_mul, hli, inv_inv] using (congrArg star (hWl σ⁻¹)).symm
  have hstL : ∀ τ, ((star W) (d1G G)) τ = star ((W (d1G G)) τ⁻¹) := fun τ => by
    rw [lp_coord_eq_inner, ← (hsg τ).1, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,
      show W (lReg τ (d1G G)) = lReg τ (W (d1G G)) from congrArg (· (d1G G)) (hWl τ),
      ← ContinuousLinearMap.adjoint_inner_right (lReg τ), ← ContinuousLinearMap.star_eq_adjoint,
      hli, (hsg τ⁻¹).1, ← inner_conj_symm, ← lp_coord_eq_inner]; rfl
  let D : HG G →L[ℂ] HG G := x * W - W * x
  have hD0 : D = 0 := eq_of_eq_on_dense (T₁ := D) (T₂ := 0) lp_single_dense fun u hu =>
    Submodule.span_induction (p := fun u _ => D u = 0) (fun _ hf => ?_) (map_zero D)
      (fun _ _ _ _ ia ib => by rw [map_add, ia, ib, add_zero])
      (fun _ _ _ ia => by rw [map_smul, ia, smul_zero]) hu
  · exact (sub_eq_zero.mp hD0).symm
  rcases hf with ⟨σ, rfl⟩
  refine ext_inner_left ℂ fun v => by
    rw [inner_zero_right]
    exact closure_minimal (t := {v | inner ℂ v (D (lpS1 σ)) = 0})
      (fun z hz => Submodule.span_induction (p := fun z _ => inner ℂ z (D (lpS1 σ)) = 0)
        (fun _ hg => by
          rcases hg with ⟨τ, rfl⟩
          rw [lpS1_eq, lpS1_eq, sub_apply, inner_sub_right, sub_eq_zero]; symm
          have e1 : inner ℂ (lp.single 2 τ 1) (W (x (lp.single 2 σ 1))) =
              ∑' ρ, (W (d1G G)) (ρ⁻¹ * τ) * (x (d1G G)) (ρ * σ⁻¹) := by
            rw [← (hsg τ).1, ← (hsg σ).2, ← ContinuousLinearMap.adjoint_inner_left W,
              ← ContinuousLinearMap.star_eq_adjoint,
              show (star W) (lReg τ (d1G G)) = lReg τ ((star W) (d1G G)) from
                congrArg (fun S : HG G →L[ℂ] HG G => S (d1G G)) (hWsl τ),
              show x (rReg σ⁻¹ (d1G G)) = rReg σ⁻¹ (x (d1G G)) from
                congrArg (fun S : HG G →L[ℂ] HG G => S (d1G G)) (h σ⁻¹),
              lp.inner_eq_tsum]
            refine tsum_congr fun ρ => ?_
            change inner ℂ (((star W) (d1G G)) (τ⁻¹ * ρ)) ((x (d1G G)) (ρ * σ⁻¹)) = _
            rw [hstL]; simp [mul_comm]
          have e2 : inner ℂ (lp.single 2 τ 1) (x (W (lp.single 2 σ 1))) =
              ∑' a, (x (d1G G)) (τ * a⁻¹) * (W (d1G G)) (σ⁻¹ * a) := by
            rw [← (hsg τ).2, ← (hsg σ).1, ← ContinuousLinearMap.adjoint_inner_left x,
              ← ContinuousLinearMap.star_eq_adjoint,
              show (star x) (rReg τ⁻¹ (d1G G)) = rReg τ⁻¹ ((star x) (d1G G)) from
                congrArg (fun S : HG G →L[ℂ] HG G => S (d1G G)) (hxs τ⁻¹),
              show W (lReg σ (d1G G)) = lReg σ (W (d1G G)) from congrArg (fun S : HG G →L[ℂ] HG G =>
                S (d1G G)) (hWl σ),
              lp.inner_eq_tsum]
            refine tsum_congr fun a => ?_
            change inner ℂ (((star x) (d1G G)) (a * τ⁻¹)) ((W (d1G G)) (σ⁻¹ * a)) = _
            rw [hstR]; simp [mul_comm]
          let bij : Gam G ≃ Gam G :=
            { toFun := fun ρ => σ * ρ⁻¹ * τ, invFun := fun a => τ * a⁻¹ * σ
              left_inv := fun ρ => by group, right_inv := fun a => by group }
          change inner ℂ _ (W (x _)) = inner ℂ _ (x (W _))
          rw [e1, e2, ← bij.tsum_eq fun a => (x (d1G G)) (τ * a⁻¹) * (W (d1G G)) (σ⁻¹ * a)]
          refine tsum_congr fun ρ => ?_
          have hb1 : σ⁻¹ * bij ρ = ρ⁻¹ * τ := by change σ⁻¹ * (σ * ρ⁻¹ * τ) = _; group
          have hb2 : τ * (bij ρ)⁻¹ = ρ * σ⁻¹ := by change τ * (σ * ρ⁻¹ * τ)⁻¹ = _; group
          rw [hb1, hb2, mul_comm])
        (inner_zero_left _)
        (fun _ _ _ _ ia ib => by rw [inner_add_left, ia, ib, add_zero])
        (fun _ _ _ ia => by rw [inner_smul_left, ia, mul_zero]) hz)
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
      (lp_single_dense v)

private theorem autG_mem_grpVNA {G : Type} [Group G] (g : G) {x : HG G →L[ℂ] HG G}
    (hx : x ∈ grpVNA G) : autG g x ∈ grpVNA G := by
  obtain ⟨_, _, hu, hi, _, hur, _⟩ := uAct_props (G := G)
  rw [grpVNA_eq_rReg_comm] at hx ⊢; intro τ
  have h1 := hur g (gAct g⁻¹ τ)
  have hgg : gAct g (gAct g⁻¹ τ) = τ := by
    change gActPerm g ((gActPerm g).symm τ) = τ; exact (gActPerm g).apply_symm_apply τ
  rw [hgg] at h1
  have h2 : star (uAct g) * rReg τ = rReg (gAct g⁻¹ τ) * star (uAct g) := by
    rw [hi]; simpa using hur g⁻¹ τ
  simp only [autG, mul_assoc]
  rw [h2, ← mul_assoc x, hx, mul_assoc, ← mul_assoc (uAct g), h1, mul_assoc]

private theorem grpVNA_sep {G : Type} {x : HG G →L[ℂ] HG G} (hx : x ∈ grpVNA G)
    (h0 : x (d1G G) = 0) : x = 0 :=
  eq_of_eq_on_dense (T₁ := x) (T₂ := 0) lp_single_dense fun u hu =>
    Submodule.span_induction (p := fun u _ => x u = 0) (fun _ hf => by
      classical
      rcases hf with ⟨σ, rfl⟩
      have es : lpS1 σ = rReg σ⁻¹ (d1G G) := by
        rw [lpS1_eq, d1G, lpS1_eq, rReg, inv_inv, lpShift_single]; simp
      rw [es, show x (rReg σ⁻¹ (d1G G)) = rReg σ⁻¹ (x (d1G G)) from
        congrArg (fun S : HG G →L[ℂ] HG G => S (d1G G)) ((grpVNA_eq_rReg_comm x).mp hx σ⁻¹), h0,
          map_zero])
      (map_zero x) (fun _ _ _ _ ia ib => by rw [map_add, ia, ib, add_zero])
      (fun _ _ _ ia => by rw [map_smul, ia, smul_zero]) hu

private noncomputable def grpTrace (G : Type) : NormalFaithfulTracialState (grpVNA G) where
  toFun := { toFun := fun x => inner ℂ (d1G G) (x.1 (d1G G))
             map_add' := fun _ _ => by simp [inner_add_right]
             map_smul' := fun _ _ => by simp [inner_smul_right] }
  map_one := by
    classical
    change inner ℂ (d1G G) (d1G G) = 1
    rw [d1G, lpS1_eq, lp.inner_eq_tsum, tsum_eq_single (1 : Gam G)]; · simp
    · intro σ hσ; rw [lp.single_apply, Pi.single_eq_of_ne hσ, inner_zero_left]
  map_star_mul_self_nonneg x := by
    change 0 ≤ (inner ℂ (d1G G) ((star x.1) (x.1 (d1G G)))).re ∧
      (inner ℂ (d1G G) ((star x.1) (x.1 (d1G G)))).im = 0
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    exact ⟨inner_self_nonneg (𝕜 := ℂ), inner_self_im (𝕜 := ℂ) _⟩
  eq_zero_of_map_star_mul_self x hx := Subtype.ext (grpVNA_sep x.2 (inner_self_eq_zero.mp (by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    exact hx)))
  map_mul_comm x y := by
    classical
    have h1 : ∀ (ρ : Gam G) (f : HG G), f ρ = inner ℂ (lp.single 2 ρ 1) f := fun ρ f => by
      rw [lp.inner_eq_tsum, tsum_eq_single ρ]; · simp
      · intro a ha; rw [lp.single_apply, Pi.single_eq_of_ne ha, inner_zero_left]
    have es : ∀ ρ : Gam G, rReg ρ⁻¹ (d1G G) = lp.single 2 ρ 1 := fun ρ => by
      rw [d1G, lpS1_eq, rReg, inv_inv, lpShift_single]; simp
    have hst : ∀ z : (grpVNA G).toStarSubalgebra, ∀ σ,
        ((star z.1) (d1G G)) σ = star ((z.1 (d1G G)) σ⁻¹) := fun z σ => by
      have hri : star (rReg σ⁻¹) = rReg σ := by rw [rReg, lpShift_star]; rfl
      rw [h1, ← es σ, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        show z.1 (rReg σ⁻¹ (d1G G)) = rReg σ⁻¹ (z.1 (d1G G)) from
          congrArg (fun S : HG G →L[ℂ] HG G => S (d1G G)) ((grpVNA_eq_rReg_comm z.1).mp z.2 σ⁻¹),
        ← ContinuousLinearMap.adjoint_inner_right (rReg σ⁻¹), ← ContinuousLinearMap.star_eq_adjoint,
        hri, show rReg σ (d1G G) = lp.single 2 σ⁻¹ 1 by simpa using es σ⁻¹,
        ← inner_conj_symm, ← h1]; rfl
    have hev : ∀ a b : (grpVNA G).toStarSubalgebra,
        inner ℂ (d1G G) ((a * b).1 (d1G G)) = ∑' σ, (a.1 (d1G G)) σ⁻¹ * (b.1 (d1G G)) σ :=
      fun a b => by
        change inner ℂ (d1G G) (a.1 (b.1 (d1G G))) = _
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          lp.inner_eq_tsum]
        exact tsum_congr fun σ => by
          change inner ℂ (((star a.1) (d1G G)) σ) ((b.1 (d1G G)) σ) = _
          rw [hst a σ]; simp [mul_comm]
    change inner ℂ (d1G G) ((x * y).1 (d1G G)) = inner ℂ (d1G G) ((y * x).1 (d1G G))
    rw [hev x y, hev y x,
      ← (Equiv.inv (Gam G)).tsum_eq (fun σ : Gam G => (y.1 (d1G G)) σ⁻¹ * (x.1 (d1G G)) σ)]
    exact tsum_congr fun σ => by
      change _ = (y.1 (d1G G)) σ⁻¹⁻¹ * (x.1 (d1G G)) σ⁻¹; rw [inv_inv, mul_comm]
  normal _ _ _ _ hl := ((continuous_const.inner continuous_id).tendsto _).comp (hl (d1G G))

private theorem grpTrace_autG {G : Type} [Group G] (g : G) (x : (grpVNA G).toStarSubalgebra) :
    (grpTrace G).toFun ⟨autG g x.1, autG_mem_grpVNA g x.2⟩ = (grpTrace G).toFun x := by
  obtain ⟨_, _, _, _, _, _, hd⟩ := uAct_props (G := G)
  change inner ℂ (d1G G) (uAct g (x.1 ((star (uAct g)) (d1G G)))) = _
  rw [← ContinuousLinearMap.adjoint_inner_left (uAct g), ← ContinuousLinearMap.star_eq_adjoint,
    (uAct_props (G := G)).2.2.2.1 g, hd]; rfl

private noncomputable def fixVNA {G : Type} [Group G] (H₀ : Subgroup G) :
    VonNeumannAlgebra (HG G) :=
  vnaInter (grpVNA G) (vonNeumannGenerate (uAct '' (H₀ : Set G))).commutant

private theorem mem_fixVNA_iff {G : Type} [Group G] (H₀ : Subgroup G) (x : HG G →L[ℂ] HG G) :
    x ∈ fixVNA H₀ ↔ x ∈ grpVNA G ∧ ∀ h ∈ H₀, autG h x = x := by
  obtain ⟨_, _, hu, hi, _, _, _⟩ := uAct_props (G := G)
  refine ⟨fun ⟨hx, hc⟩ => ⟨hx, fun h hh => by
    have hcm := (VonNeumannAlgebra.mem_commutant_iff.mp hc) (uAct h)
      (subset_vonNeumannGenerate _ ⟨h, hh, rfl⟩)
    rw [autG, hcm, mul_assoc, (hu h).1, mul_one]⟩, fun ⟨hx, hf⟩ => ⟨hx, ?_⟩⟩
  have hcm : ∀ h ∈ H₀, x * uAct h = uAct h * x := fun h hh => by
    have := congrArg (· * uAct h) (hf h hh)
    simpa [autG, mul_assoc, (hu h).2] using this.symm
  exact mem_comm_of_gen rfl x fun _ ⟨h, hh, he⟩ => by
    subst he; exact ⟨hcm h hh, by rw [hi]; exact hcm h⁻¹ (H₀.inv_mem hh)⟩

private theorem grpVNA_intertwine {G : Type} [Group G] [Finite G]
    (H₀ : Subgroup G) (g₁ g₂ : G) {x : HG G →L[ℂ] HG G}
    (hx : x ∈ grpVNA G) (hint : ∀ y ∈ fixVNA H₀, autG g₁ y * x = x * autG g₂ y) :
    ∃ c : ℂ, x = c • 1 ∧ (g₂⁻¹ * g₁ ∉ H₀ → c = 0) := by
  classical
  cases nonempty_fintype G
  let hSw (a b : ℕ) (r : G) : Gam G :=
    ⟨{ toFun := fun p => if p.2 * r⁻¹ ∈ H₀ then (Equiv.swap a b p.1, p.2) else p
       invFun := fun p => if p.2 * r⁻¹ ∈ H₀ then (Equiv.swap a b p.1, p.2) else p
       left_inv := fun p => by by_cases h : p.2 * r⁻¹ ∈ H₀ <;> simp [h]
       right_inv := fun p => by by_cases h : p.2 * r⁻¹ ∈ H₀ <;> simp [h] },
     (({a, b} : Finset ℕ) ×ˢ (Finset.univ : Finset G)).finite_toSet.subset fun p hp => by
       simp only [Finset.coe_product, Finset.coe_insert, Finset.coe_singleton, Finset.coe_univ,
         Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, and_true]
       by_contra h; push Not at h
       exact hp (by dsimp; rw [Equiv.swap_apply_of_ne_of_ne h.1 h.2, ite_self])⟩
  have hSw_act : ∀ g a b r m q, (gAct g (hSw a b r)).1 (m, q) =
      if g⁻¹ * q * r⁻¹ ∈ H₀ then (Equiv.swap a b m, q) else (m, q) := fun g a b r m q => by
    change gConj g ((hSw a b r).1 ((gConj g).symm (m, q))) = _
    dsimp [gConj, hSw]; split_ifs <;> simp
  have hSw_fix : ∀ a b r, lReg (hSw a b r) ∈ fixVNA H₀ := fun a b r =>
    (mem_fixVNA_iff H₀ _).mpr ⟨subset_vonNeumannGenerate _ ⟨_, rfl⟩, fun h hh => by
      rw [(uAct_props (G := G)).2.2.2.2.1]; congr 1; apply Subtype.ext; apply Equiv.ext
      rintro ⟨m, q⟩
      have hiff : h⁻¹ * q * r⁻¹ ∈ H₀ ↔ q * r⁻¹ ∈ H₀ := by
        rw [mul_assoc]; exact ⟨fun hm => by simpa [← mul_assoc] using H₀.mul_mem hh hm,
          fun hm => H₀.mul_mem (H₀.inv_mem hh) hm⟩
      rw [hSw_act]; change _ = if q * r⁻¹ ∈ H₀ then (Equiv.swap a b m, q) else (m, q)
      by_cases hq : q * r⁻¹ ∈ H₀
      · have hq' : h⁻¹ * q * r⁻¹ ∈ H₀ := hiff.mpr hq; simp [hq, hq']
      · have hq' : h⁻¹ * q * r⁻¹ ∉ H₀ := mt hiff.mp hq; simp [hq, hq']⟩
  have hSw_inv : ∀ g a b r, (gAct g (hSw a b r))⁻¹ = gAct g (hSw a b r) := fun g a b r =>
    inv_eq_of_mul_eq_one_right (Subtype.ext (Equiv.ext fun ⟨m, q⟩ => by
      change (gAct g (hSw a b r)).1 ((gAct g (hSw a b r)).1 (m, q)) = (m, q)
      rw [hSw_act]; by_cases h : g⁻¹ * q * r⁻¹ ∈ H₀
      · simp only [h, ↓reduceIte, hSw_act, Equiv.swap_apply_self]
      · simp only [h, ↓reduceIte, hSw_act]))
  let f := x (d1G G)
  have hfeq : ∀ a b r (σ : Gam G),
      f (gAct g₁ (hSw a b r) * σ * gAct g₂ (hSw a b r)) = f σ := fun a b r σ => by
    have hc := congrArg (· (d1G G)) (hint _ (hSw_fix a b r))
    rw [(uAct_props (G := G)).2.2.2.2.1, (uAct_props (G := G)).2.2.2.2.1] at hc
    change lReg (gAct g₁ (hSw a b r)) f = x (lReg (gAct g₂ (hSw a b r)) (d1G G)) at hc
    have elr : lReg (gAct g₂ (hSw a b r)) (d1G G) = rReg (gAct g₂ (hSw a b r))⁻¹ (d1G G) := by
      rw [d1G, lpS1_eq, lReg, rReg, inv_inv, lpShift_single, lpShift_single]; simp
    rw [elr, show x (rReg _ (d1G G)) = rReg _ f from
      congrArg (fun S : HG G →L[ℂ] HG G => S (d1G G)) ((grpVNA_eq_rReg_comm x).mp hx _)] at hc
    have hpt := congrArg (· (gAct g₁ (hSw a b r) * σ)) hc
    change f ((gAct g₁ (hSw a b r))⁻¹ * (gAct g₁ (hSw a b r) * σ)) =
      f (gAct g₁ (hSw a b r) * σ * (gAct g₂ (hSw a b r))⁻¹) at hpt
    rw [hSw_inv g₂, inv_mul_cancel_left] at hpt; exact hpt.symm
  have hkill : ∀ (z : ℂ) (seq : ℕ → Gam G), Function.Injective seq →
      (∀ k, f (seq k) = z) → z = 0 := fun z seq hinj hseq => by
    have hs : Summable fun k : ℕ => ‖f (seq k)‖ ^ (2 : ℝ) :=
      ((lp.memℓp f).summable (by norm_num)).comp_injective hinj
    simp_rw [hseq] at hs
    have h0 := hs.tendsto_atTop_zero
    rw [tendsto_const_nhds_iff] at h0
    exact norm_eq_zero.mp (by simpa using h0)
  have hne1 : ∀ σ : Gam G, σ ≠ 1 → f σ = 0 := fun σ hσ => by
    have hex : ∃ p, σ.1 p ≠ p := by
      by_contra h; push Not at h; exact hσ (Subtype.ext (Equiv.ext h))
    obtain ⟨⟨a₀, q₀⟩, hp0⟩ := hex
    let M : ℕ := max a₀ (σ.2.toFinset.sup Prod.fst)
    have hfix : ∀ m > M, ∀ q, σ.1 (m, q) = (m, q) := fun m hm q => by
      by_contra h
      have : m ≤ σ.2.toFinset.sup Prod.fst :=
        Finset.le_sup (f := Prod.fst) (σ.2.mem_toFinset.mpr h)
      omega
    let r := g₁⁻¹ * q₀
    let seq : ℕ → Gam G := fun k =>
      gAct g₁ (hSw a₀ (M + 1 + k) r) * σ * gAct g₂ (hSw a₀ (M + 1 + k) r)
    have hmov : ∀ k, (seq k).1 (M + 1 + k, q₀) ≠ (M + 1 + k, q₀) := fun k he => by
      have h1 := congrArg (gAct g₁ (hSw a₀ (M + 1 + k) r)).1 he
      have hinv1 : ∀ p, (gAct g₁ (hSw a₀ (M + 1 + k) r)).1
          ((gAct g₁ (hSw a₀ (M + 1 + k) r)).1 p) = p := fun p => by
        have hm := mul_inv_cancel (gAct g₁ (hSw a₀ (M + 1 + k) r))
        rw [hSw_inv] at hm; exact congrArg (fun τ : Gam G => τ.1 p) hm
      change (gAct g₁ _).1 ((gAct g₁ _).1 (σ.1 ((gAct g₂ _).1 (M + 1 + k, q₀)))) = _ at h1
      have hq1 : g₁⁻¹ * q₀ * r⁻¹ ∈ H₀ := by simp [r, mul_assoc, H₀.one_mem]
      have he1 : (gAct g₁ (hSw a₀ (M + 1 + k) r)).1 (M + 1 + k, q₀) = (a₀, q₀) := by
        rw [hSw_act, ite_eq_left hq1, Equiv.swap_apply_right]
      rw [hinv1, he1, hSw_act] at h1
      by_cases h2 : g₂⁻¹ * q₀ * r⁻¹ ∈ H₀
      · rw [ite_eq_left h2, Equiv.swap_apply_right] at h1; exact hp0 h1
      · rw [ite_eq_right h2, hfix (M + 1 + k) (by omega)] at h1
        have := congrArg Prod.fst h1; dsimp at this; omega
    have hst : ∀ k k', k ≠ k' → (seq k').1 (M + 1 + k, q₀) = (M + 1 + k, q₀) :=
      fun k k' hne => by
        have n1 : M + 1 + k ≠ a₀ := by omega
        have n2 : M + 1 + k ≠ M + 1 + k' := by omega
        change (gAct g₁ _).1 (σ.1 ((gAct g₂ _).1 _)) = _
        have e2 : (gAct g₂ (hSw a₀ (M + 1 + k') r)).1 (M + 1 + k, q₀) = (M + 1 + k, q₀) := by
          rw [hSw_act, Equiv.swap_apply_of_ne_of_ne n1 n2, ite_self]
        have e1 : (gAct g₁ (hSw a₀ (M + 1 + k') r)).1 (M + 1 + k, q₀) = (M + 1 + k, q₀) := by
          rw [hSw_act, Equiv.swap_apply_of_ne_of_ne n1 n2, ite_self]
        rw [e2, hfix _ (by omega), e1]
    exact hkill (f σ) seq (fun k k' he => by
      by_contra hne; exact hmov k (by rw [he, hst k k' hne]))
      (fun k => hfeq a₀ (M + 1 + k) r σ)
  have hxsc : x = f 1 • 1 := sub_eq_zero.mp (grpVNA_sep
    ((grpVNA G).sub_mem hx ((grpVNA G).toStarSubalgebra.smul_mem (grpVNA G).one_mem _))
    (lp.ext (funext fun σ => by
      change f σ - f 1 * d1G G σ = 0
      by_cases h : σ = 1
      · subst h; simp [d1G, lpS1_eq]
      · rw [hne1 σ h, d1G, lpS1_eq, lp.single_apply, Pi.single_eq_of_ne h, mul_zero, sub_zero])))
  refine ⟨f 1, hxsc, fun hnot => ?_⟩
  let seq : ℕ → Gam G := fun k =>
    gAct g₁ (hSw (2 * k) (2 * k + 1) 1) * 1 * gAct g₂ (hSw (2 * k) (2 * k + 1) 1)
  refine hkill (f 1) seq (fun k k' he => ?_) (fun k => hfeq (2 * k) (2 * k + 1) 1 1)
  by_contra hne
  have hm : (seq k).1 (2 * k, g₁) = (2 * k + 1, g₁) := by
    change (gAct g₁ _).1 ((gAct g₂ _).1 (2 * k, g₁)) = _
    have e2 : (gAct g₂ (hSw (2 * k) (2 * k + 1) 1)).1 (2 * k, g₁) = (2 * k, g₁) := by
      rw [hSw_act, ite_eq_right (by simpa only [inv_one, mul_one] using hnot)]
    rw [e2, hSw_act, ite_eq_left (by simp [H₀.one_mem]), Equiv.swap_apply_left]
  have hs : (seq k').1 (2 * k, g₁) = (2 * k, g₁) := by
    have n1 : 2 * k ≠ 2 * k' := by omega
    have n2 : 2 * k ≠ 2 * k' + 1 := by omega
    change (gAct g₁ _).1 ((gAct g₂ _).1 (2 * k, g₁)) = _
    have e : ∀ g : G, (gAct g (hSw (2 * k') (2 * k' + 1) 1)).1 (2 * k, g₁) = (2 * k, g₁) :=
      fun g => by rw [hSw_act, Equiv.swap_apply_of_ne_of_ne n1 n2, ite_self]
    rw [e, e]
  have := congrArg (fun τ : Gam G => (τ.1 (2 * k, g₁)).1) he
  rw [hm, hs] at this; dsimp at this; omega

private theorem sot_unitary_of_partial {G : Type} [Group G] (s : G)
    (R S : ℕ → HG G →L[ℂ] HG G)
    (hinv : ∀ k, R k ∈ grpVNA G ∧ S k ∈ grpVNA G ∧ IsSelfAdjoint (R k) ∧ IsSelfAdjoint (S k) ∧
      R k * R k = R k ∧ S k * S k = 1 - R k ∧ autG s (S k) = -S k)
    (hdiff : ∀ m n, m ≤ n → (S n - S m) * (S n - S m) = R m - R n)
    (hRtr : ∀ k, inner ℂ (d1G G) (R k (d1G G)) = ((2⁻¹ : ℝ) : ℂ) ^ k) :
    ∃ v ∈ grpVNA G, IsSelfAdjoint v ∧ v * v = 1 ∧ autG s v = -v := by
  classical
  have hRsq : ∀ k (ξ : HG G), ‖R k ξ‖ ^ 2 = (inner ℂ ξ (R k ξ)).re := fun k ξ => by
    rw [← inner_self_re_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, (hinv k).2.2.1.star_eq, ← clm_mul_apply,
      (hinv k).2.2.2.2.1]
  have hRle : ∀ k (ξ : HG G), ‖R k ξ‖ ≤ ‖ξ‖ := fun k ξ => by
    have h1 : ‖R k ξ‖ ^ 2 ≤ ‖ξ‖ * ‖R k ξ‖ := (hRsq k ξ).trans_le
      ((Complex.re_le_norm _).trans (norm_inner_le_norm ξ (R k ξ)))
    by_cases h0 : ‖R k ξ‖ = 0
    · rw [h0]; exact norm_nonneg ξ
    · exact le_of_mul_le_mul_right (by nlinarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  have hRlim : ∀ ξ : HG G, Filter.Tendsto (fun k => ‖R k ξ‖) Filter.atTop (nhds 0) := fun ξ => by
    have hsp : ∀ u ∈ Submodule.span ℂ {f : HG G | ∃ σ, f = lpS1 σ},
        Filter.Tendsto (fun k => ‖R k u‖) Filter.atTop (nhds 0) := fun u hu =>
      Submodule.span_induction
        (p := fun u _ => Filter.Tendsto (fun k => ‖R k u‖) Filter.atTop (nhds 0))
        (fun _ hf => by
          rcases hf with ⟨σ, rfl⟩
          have hsq0 : Filter.Tendsto (fun k => ‖R k (lpS1 σ)‖ ^ 2) Filter.atTop (nhds 0) := by
            have heq : ∀ k, ‖R k (lpS1 σ)‖ ^ 2 = (2⁻¹ : ℝ) ^ k := fun k => by
              have es : lpS1 σ = rReg σ⁻¹ (d1G G) := by
                rw [lpS1_eq, d1G, lpS1_eq, rReg, inv_inv, lpShift_single]; simp
              rw [es, show R k (rReg σ⁻¹ (d1G G)) = rReg σ⁻¹ (R k (d1G G)) from
                  congrArg (· (d1G G)) ((grpVNA_eq_rReg_comm (R k)).mp (hinv k).1 σ⁻¹),
                ← inner_self_re_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
                ← ContinuousLinearMap.star_eq_adjoint, rReg, lpShift_star, ← clm_mul_apply,
                ← lpShift_mul, inv_mul_cancel, lpShift_one, one_apply_eq_self,
                inner_self_re_eq_norm_sq, hRsq, hRtr, ← Complex.ofReal_pow, Complex.ofReal_re]
            simp_rw [heq]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
            (Real.continuous_sqrt.tendsto 0).comp hsq0)
        (by simp)
        (fun p w _ _ ip iw => squeeze_zero (fun _ => norm_nonneg _)
          (fun k => (congrArg norm (map_add (R k) p w)).le.trans (norm_add_le _ _))
          (by simpa only [add_zero] using ip.add iw))
        (fun z p _ ip => by simpa only [map_smul, norm_smul, mul_zero] using ip.const_mul ‖z‖) hu
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨u, hu, hdu⟩ := Metric.mem_closure_iff.mp (lp_single_dense ξ) (ε / 2) (half_pos hε)
    rw [dist_eq_norm] at hdu
    filter_upwards [Metric.tendsto_nhds.mp (hsp u hu) (ε / 2) (half_pos hε)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk ⊢
    have : ‖R k ξ‖ ≤ ‖R k (ξ - u)‖ + ‖R k u‖ := by
      simpa only [map_sub, sub_add_cancel] using norm_add_le (R k (ξ - u)) (R k u)
    linarith [hRle k (ξ - u)]
  have hSsq : ∀ k (ξ : HG G), ‖S k ξ‖ ^ 2 = ‖ξ‖ ^ 2 - ‖R k ξ‖ ^ 2 := fun k ξ => by
    rw [← inner_self_re_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, (hinv k).2.2.2.1.star_eq, ← clm_mul_apply,
      (hinv k).2.2.2.2.2.1, sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re,
      inner_self_re_eq_norm_sq, hRsq]
  have hSc : ∀ ξ : HG G, CauchySeq (fun k => S k ξ) := fun ξ =>
    Metric.cauchySeq_iff.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (Metric.tendsto_nhds.mp (hRlim ξ) (ε / 2) (half_pos hε))
      refine ⟨N, fun m hm n hn => ?_⟩
      have hd : ∀ a b, a ≤ b → ‖S b ξ - S a ξ‖ ≤ ‖R a ξ‖ := fun a b hab => by
        have hsq : ‖S b ξ - S a ξ‖ ^ 2 = ‖R a ξ‖ ^ 2 - ‖R b ξ‖ ^ 2 := by
          rw [← sub_apply, ← inner_self_re_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
            ← ContinuousLinearMap.star_eq_adjoint, star_sub, (hinv b).2.2.2.1.star_eq,
            (hinv a).2.2.2.1.star_eq, ← clm_mul_apply, hdiff a b hab, sub_apply,
            inner_sub_right, Complex.sub_re, hRsq, hRsq]
        exact le_of_sq_le_sq (by linarith [sq_nonneg ‖R b ξ‖]) (norm_nonneg _)
      have hN' : ∀ k ≥ N, ‖R k ξ‖ < ε / 2 := fun k hk => by
        have := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
      rw [dist_eq_norm]
      rcases le_total m n with h | h
      · rw [norm_sub_rev]; linarith [hd m n h, hN' m hm]
      · linarith [hd n m h, hN' n hn]
  choose vf hv using fun ξ => cauchySeq_tendsto_of_complete (hSc ξ)
  let v : HG G →L[ℂ] HG G := LinearMap.mkContinuous
    { toFun := vf
      map_add' := fun ξ η => tendsto_nhds_unique (hv (ξ + η))
        (by simpa only [map_add] using (hv ξ).add (hv η))
      map_smul' := fun z ξ => tendsto_nhds_unique (hv (z • ξ))
        (by simpa only [map_smul, RingHom.id_apply] using (hv ξ).const_smul z) }
    1 fun ξ => by
      rw [one_mul]
      exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hv ξ))
        (Filter.Eventually.of_forall fun k =>
          le_of_sq_le_sq (by dsimp; linarith [hSsq k ξ, sq_nonneg ‖R k ξ‖]) (norm_nonneg ξ))
  have hvsa : IsSelfAdjoint v := ContinuousLinearMap.ext fun η => ext_inner_left ℂ fun ξ => by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    refine tendsto_nhds_unique (Filter.Tendsto.inner (hv ξ) tendsto_const_nhds)
      ((Filter.Tendsto.inner tendsto_const_nhds (hv η)).congr fun k => ?_)
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      (hinv k).2.2.2.1.star_eq]
  have hvnm : ∀ ξ, ‖v ξ‖ ^ 2 = ‖ξ‖ ^ 2 := fun ξ => tendsto_nhds_unique
    ((continuous_pow 2).continuousAt.tendsto.comp (continuous_norm.continuousAt.tendsto.comp (hv
      ξ)))
    (by have h0 : Filter.Tendsto (fun k => ‖R k ξ‖ ^ 2) Filter.atTop (nhds (0 ^ 2)) :=
          ((continuous_pow 2).tendsto 0).comp (hRlim ξ)
        simpa only [Function.comp_def, hSsq, zero_pow (by norm_num : 2 ≠ 0), sub_zero] using
          tendsto_const_nhds.sub h0)
  refine ⟨v, (grpVNA_eq_rReg_comm v).mpr fun τ => ContinuousLinearMap.ext fun ξ =>
      tendsto_nhds_unique (hv (rReg τ ξ))
        ((((rReg τ).continuous.tendsto (v ξ)).comp (hv ξ)).congr fun k =>
          congrArg (· ξ) ((grpVNA_eq_rReg_comm (S k)).mp (hinv k).2.1 τ).symm),
    hvsa, ContinuousLinearMap.ext fun η => ext_inner_left ℂ fun ξ => by
      change inner ℂ ξ (v (v η)) = inner ℂ ξ η
      rw [← ContinuousLinearMap.adjoint_inner_left v, ← ContinuousLinearMap.star_eq_adjoint,
        hvsa.star_eq]
      have hre : ∀ w, (inner ℂ (v w) (v w)).re = (inner ℂ w w).re := fun w => by
        rw [inner_self_re_eq_norm_sq, inner_self_re_eq_norm_sq, hvnm]
      have h1 := hre (ξ + η); have h2 := hre (ξ + Complex.I • η)
      have h3 := hre ξ; have h4 := hre η
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_I, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
        h3, h4] at h1 h2
      have hcr : ∀ a b : HG G, (inner ℂ b a).re = (inner ℂ a b).re ∧
          (inner ℂ b a).im = -(inner ℂ a b).im := fun a b => by
        rw [← inner_conj_symm b a]; exact ⟨Complex.conj_re _, Complex.conj_im _⟩
      rw [(hcr (v ξ) (v η)).1, (hcr ξ η).1] at h1
      rw [(hcr (v ξ) (v η)).2, (hcr ξ η).2] at h2
      exact Complex.ext (by linarith) (by linarith),
    ContinuousLinearMap.ext fun ξ => tendsto_nhds_unique
      (((uAct s).continuous.tendsto _).comp (hv ((star (uAct s)) ξ)))
      ((hv ξ).neg.congr fun k => (congrArg (· ξ) (hinv k).2.2.2.2.2.2).symm)⟩

private theorem exists_anti_unitary {G : Type} [Group G] {s : G}
    (hs1 : s ≠ 1) (hs2 : s * s = 1) :
    ∃ v ∈ grpVNA G, IsSelfAdjoint v ∧ v * v = 1 ∧ autG s v = -v := by
  classical
  let sw (m : ℕ) (g : G) : Gam G := ⟨Equiv.swap (2 * m, g) (2 * m + 1, g),
    ({(2 * m, g), (2 * m + 1, g)} : Finset _).finite_toSet.subset fun p hp => by
      by_contra h
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at h
      exact hp (Equiv.swap_apply_of_ne_of_ne h.1 h.2)⟩
  have hsw2 : ∀ m g, sw m g * sw m g = 1 := fun m g =>
    Subtype.ext (Equiv.ext fun p => Equiv.swap_apply_self _ _ p)
  have hsw_cm : ∀ m₁ g₁ m₂ g₂, sw m₁ g₁ * sw m₂ g₂ = sw m₂ g₂ * sw m₁ g₁ :=
    fun m₁ g₁ m₂ g₂ => by
      by_cases h : (m₁, g₁) = (m₂, g₂)
      · cases h; rfl
      · refine Subtype.ext (Equiv.ext fun p => ?_)
        have hne : ∀ a b : ℕ, a < 2 → b < 2 → (2 * m₁ + a, g₁) ≠ (2 * m₂ + b, g₂) :=
          fun a b _ _ e => h (Prod.ext (by have := congrArg Prod.fst e; dsimp at this; omega)
            (congrArg Prod.snd e : g₁ = g₂))
        have d00 := hne 0 0 (by omega) (by omega); have d01 := hne 0 1 (by omega) (by omega)
        have d10 := hne 1 0 (by omega) (by omega); have d11 := hne 1 1 (by omega) (by omega)
        simp only [add_zero] at d00 d01 d10
        change Equiv.swap (2 * m₁, g₁) (2 * m₁ + 1, g₁)
            (Equiv.swap (2 * m₂, g₂) (2 * m₂ + 1, g₂) p) =
          Equiv.swap (2 * m₂, g₂) (2 * m₂ + 1, g₂)
            (Equiv.swap (2 * m₁, g₁) (2 * m₁ + 1, g₁) p)
        rcases eq_or_ne p (2 * m₁, g₁) with rfl | h1
        · rw [Equiv.swap_apply_of_ne_of_ne d00 d01, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne d10 d11]
        · rcases eq_or_ne p (2 * m₁ + 1, g₁) with rfl | h2
          · rw [Equiv.swap_apply_of_ne_of_ne d10 d11, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne d00 d01]
          · rcases eq_or_ne p (2 * m₂, g₂) with rfl | h3
            · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne d01.symm d11.symm,
                Equiv.swap_apply_of_ne_of_ne d00.symm d10.symm, Equiv.swap_apply_left]
            · rcases eq_or_ne p (2 * m₂ + 1, g₂) with rfl | h4
              · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d00.symm d10.symm,
                  Equiv.swap_apply_of_ne_of_ne d01.symm d11.symm, Equiv.swap_apply_right]
              · rw [Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h1 h2,
                  Equiv.swap_apply_of_ne_of_ne h3 h4]
  have hlM : ∀ σ τ : Gam G, lReg σ * lReg τ = lReg (σ * τ) := fun σ τ =>
    (lpShift_mul _ _).symm.trans (congrArg lpShift (Equiv.ext fun _ => (mul_assoc σ τ _).symm))
  have hl1 : lReg (1 : Gam G) = 1 := lpShift_one
  have hlS : ∀ m g, IsSelfAdjoint (lReg (sw m g)) := fun m g => by
    rw [IsSelfAdjoint, lReg, lpShift_star]; exact congrArg lpShift (Equiv.ext fun ρ =>
      congrArg (· * ρ) (inv_eq_of_mul_eq_one_right (hsw2 m g)))
  have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs2
  have hact : ∀ m g, autG s (lReg (sw m g)) = lReg (sw m (s * g)) := fun m g => by
    rw [(uAct_props (G := G)).2.2.2.2.1]; congr 1; refine Subtype.ext (Equiv.ext fun ⟨k, r⟩ => ?_)
    have hsg : ∀ r', s * r' = g ↔ r' = s * g := fun r' =>
      ⟨fun e => by rw [← e, ← mul_assoc, hs2, one_mul],
       fun e => by rw [e, ← mul_assoc, hs2, one_mul]⟩
    change gConj s ((sw m g).1 (k, s⁻¹ * r)) = Equiv.swap (2 * m, s * g) (2 * m + 1, s * g) (k, r)
    rw [hsi]; dsimp [gConj, sw]
    by_cases h1 : k = 2 * m ∧ r = s * g
    · rw [h1.1, h1.2, ← mul_assoc, hs2, one_mul, Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases h2 : k = 2 * m + 1 ∧ r = s * g
      · rw [h2.1, h2.2, ← mul_assoc, hs2, one_mul, Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne
              (fun e => h1 ⟨congrArg Prod.fst e, (hsg r).mp (congrArg Prod.snd e)⟩)
              (fun e => h2 ⟨congrArg Prod.fst e, (hsg r).mp (congrArg Prod.snd e)⟩),
            Equiv.swap_apply_of_ne_of_ne (fun e => h1 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)
              (fun e => h2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩), ← mul_assoc, hs2, one_mul]
  let a (m : ℕ) : HG G →L[ℂ] HG G := lReg (sw m 1)
  let b (m : ℕ) : HG G →L[ℂ] HG G := lReg (sw m s)
  let c (m : ℕ) : HG G →L[ℂ] HG G := lReg (sw m 1 * sw m s)
  let d (m : ℕ) : HG G →L[ℂ] HG G := (2⁻¹ : ℂ) • (a m - b m)
  let q (m : ℕ) : HG G →L[ℂ] HG G := (2⁻¹ : ℂ) • (1 + c m)
  have hab : ∀ m, a m * b m = c m ∧ b m * a m = c m ∧ a m * a m = 1 ∧ b m * b m = 1 ∧
      c m * c m = 1 := fun m =>
    ⟨hlM _ _, (hlM _ _).trans (congrArg lReg (hsw_cm _ _ _ _)),
     (hlM _ _).trans ((congrArg lReg (hsw2 m 1)).trans hl1),
     (hlM _ _).trans ((congrArg lReg (hsw2 m s)).trans hl1),
     (hlM _ _).trans ((congrArg lReg (by
       rw [mul_assoc, ← mul_assoc (sw m s), hsw_cm m s m 1, mul_assoc, hsw2, mul_one,
         hsw2])).trans hl1)⟩
  have h2c : (2⁻¹ : ℂ) * 2⁻¹ = 4⁻¹ := by norm_num
  have h2s : (4⁻¹ : ℂ) + 4⁻¹ = 2⁻¹ := by norm_num
  have hstep_alg : ∀ m, d m * d m = 1 - q m ∧ q m * q m = q m ∧ d m * q m = 0 ∧ q m * d m = 0 ∧
      IsSelfAdjoint (d m) ∧ IsSelfAdjoint (q m) ∧ autG s (d m) = -d m := fun m => by
    obtain ⟨e1, e2, ea, eb, ec⟩ := hab m
    have hac : a m * c m = b m := by rw [← e1, ← mul_assoc, ea, one_mul]
    have hbc : b m * c m = a m := by rw [← e2, ← mul_assoc, eb, one_mul]
    have hca : c m * a m = b m := by rw [← e2, mul_assoc, ea, mul_one]
    have hcb : c m * b m = a m := by rw [← e1, mul_assoc, eb, mul_one]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [d, q]; simp only [smul_mul_smul_comm, h2c, sub_mul, mul_sub, ea, eb, e1, e2]
      rw [show (1 - c m - (c m - 1) : HG G →L[ℂ] HG G) = (1 + 1) - (c m + c m) by abel,
        smul_sub, smul_add, smul_add, ← add_smul, ← add_smul, h2s, smul_add,
        show (1 : HG G →L[ℂ] HG G) - ((2⁻¹ : ℂ) • 1 + (2⁻¹ : ℂ) • c m) =
          ((1 - 2⁻¹ : ℂ) • 1) - (2⁻¹ : ℂ) • c m by rw [sub_smul, one_smul]; abel]
      norm_num
    · dsimp [q]; simp only [smul_mul_smul_comm, h2c, add_mul, mul_add, mul_one, one_mul, ec]
      rw [show (1 + c m + (c m + 1) : HG G →L[ℂ] HG G) = (1 + 1) + (c m + c m) by abel,
        smul_add, smul_add, smul_add, ← add_smul, ← add_smul, h2s, ← smul_add]
    · dsimp [d, q]; simp only [smul_mul_smul_comm, sub_mul, mul_add, mul_one, hac, hbc]
      rw [show a m - b m + (b m - a m) = 0 by abel, smul_zero]
    · dsimp [d, q]; simp only [smul_mul_smul_comm, add_mul, mul_sub, one_mul, hca, hcb]
      rw [show a m + b m - (b m + a m) = 0 by abel, smul_zero]
    · dsimp [d]; rw [IsSelfAdjoint, star_smul, star_sub, (hlS m 1).star_eq, (hlS m s).star_eq,
        show star (2⁻¹ : ℂ) = 2⁻¹ by simp]
    · dsimp [q]; rw [IsSelfAdjoint, star_smul, star_add, star_one, show star (c m) = c m by
          rw [show star (c m) = star (a m * b m) from congrArg star e1.symm, star_mul,
            (hlS m 1).star_eq, (hlS m s).star_eq, e2],
        show star (2⁻¹ : ℂ) = 2⁻¹ by simp]
    · have ha : autG s (a m) = b m := by simpa using hact m 1
      have hb : autG s (b m) = a m := by simpa [hs2] using hact m s
      have hlin : autG s (d m) = (2⁻¹ : ℂ) • (autG s (a m) - autG s (b m)) := by
        simp only [d, autG, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
      rw [hlin, ha, hb, ← smul_neg, neg_sub]
  let R : ℕ → HG G →L[ℂ] HG G := Nat.rec 1 fun k rk => rk * q k
  let S : ℕ → HG G →L[ℂ] HG G := Nat.rec 0 fun k sk => sk + R k * d k
  let spSet (k : ℕ) : Set (HG G →L[ℂ] HG G) :=
    {T | ∃ σ : Gam G, (∀ m ≥ k, ∀ g, σ.1 (2 * m, g) = (2 * m, g) ∧
      σ.1 (2 * m + 1, g) = (2 * m + 1, g)) ∧ T = lReg σ}
  have hsup : ∀ k, R k ∈ Submodule.span ℂ (spSet k) := by
    intro k; induction k with
    | zero => exact Submodule.subset_span ⟨1, fun _ _ _ => ⟨rfl, rfl⟩, hl1.symm⟩
    | succ k ih =>
      refine Submodule.span_induction (p := fun T _ => T * q k ∈ Submodule.span ℂ (spSet (k + 1)))
        (fun _ h => ?_) (by rw [zero_mul]; exact Submodule.zero_mem _)
        (fun _ _ _ _ ia ib => by rw [add_mul]; exact Submodule.add_mem _ ia ib)
        (fun z _ _ ia => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ z ia) ih
      rcases h with ⟨σ, hσ, rfl⟩
      dsimp [q]; rw [mul_smul_comm, mul_add, mul_one, hlM]
      refine Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.subset_span ⟨σ, fun m hm => hσ m (by omega), rfl⟩)
        (Submodule.subset_span ⟨σ * (sw k 1 * sw k s), fun m hm g => ?_, rfl⟩))
      have hfx : ∀ r : ℕ, 2 * (k + 1) ≤ r → (sw k 1 * sw k s).1 (r, g) = (r, g) := fun r hr => by
        have n0 : r ≠ 2 * k := by omega
        have n1 : r ≠ 2 * k + 1 := by omega
        have hsw0 : ∀ x : G, Equiv.swap (2 * k, x) (2 * k + 1, x) (r, g) = (r, g) := fun x =>
          Equiv.swap_apply_of_ne_of_ne (fun e => n0 (congrArg Prod.fst e))
            (fun e => n1 (congrArg Prod.fst e))
        change Equiv.swap (2 * k, 1) (2 * k + 1, 1) (Equiv.swap (2 * k, s) (2 * k + 1, s) (r, g)) =
          _
        rw [hsw0, hsw0]
      exact ⟨by
        change σ.1 ((sw k 1 * sw k s).1 _) = _; rw [hfx _ (by omega), (hσ m (by omega) g).1],
             by
               change σ.1 ((sw k 1 * sw k s).1 _) = _; rw [hfx _ (by omega), (hσ m (by omega) g).2]⟩
  have hRc : ∀ k m, k ≤ m → R k * a m = a m * R k ∧ R k * b m = b m * R k ∧
      R k * d m = d m * R k ∧ R k * q m = q m * R k := by
    intro k; induction k with
    | zero => intro m _; simp [R]
    | succ k ih =>
      intro m hkm
      have hcm : ∀ g₁ g₂, lReg (sw k g₁) * lReg (sw m g₂) = lReg (sw m g₂) * lReg (sw k g₁) :=
        fun g₁ g₂ => by rw [hlM, hlM, hsw_cm]
      have hcq : ∀ g₂, q k * lReg (sw m g₂) = lReg (sw m g₂) * q k := fun g₂ => by
        dsimp [q]; rw [← (hab k).1, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
          one_mul, mul_one, mul_assoc, hcm s g₂, ← mul_assoc, hcm 1 g₂, mul_assoc]
      obtain ⟨ia, ib, _, _⟩ := ih m (by omega)
      have ha' : R (k + 1) * a m = a m * R (k + 1) := by
        change R k * q k * a m = a m * (R k * q k); rw [mul_assoc, hcq, ← mul_assoc, ia, mul_assoc]
      have hb' : R (k + 1) * b m = b m * R (k + 1) := by
        change R k * q k * b m = b m * (R k * q k); rw [mul_assoc, hcq, ← mul_assoc, ib, mul_assoc]
      refine ⟨ha', hb', by simp only [d, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, ha', hb'],
        by dsimp [q]; rw [← (hab m).1]; simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
             mul_one, one_mul, ← mul_assoc, ha']; simp only [mul_assoc, hb']⟩
  have hqfix : ∀ j, autG s (q j) = q j := fun j => by
    have hc' : autG s (c j) = c j := by
      have ec : autG s (c j) = autG s (a j * b j) := congrArg (autG s) (hab j).1.symm
      rw [ec, (autG_props (G := G)).2.2.1, show autG s (a j) = b j by simpa using hact j 1,
        show autG s (b j) = a j by simpa [hs2] using hact j s, (hab j).2.1]
    have hlin : autG s (q j) = (2⁻¹ : ℂ) • (autG s 1 + autG s (c j)) := by
      simp only [q, autG, mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
    rw [hlin, (autG_props (G := G)).2.2.2.2 s, hc']
  have hRqa : ∀ k, autG s (R k) = R k := by
    intro k; induction k with
    | zero => exact (autG_props (G := G)).2.2.2.2 s
    | succ j ij => change autG s (R j * q j) = _; rw [(autG_props (G := G)).2.2.1, ij, hqfix]
  have hinv : ∀ k, R k ∈ grpVNA G ∧ S k ∈ grpVNA G ∧ IsSelfAdjoint (R k) ∧ IsSelfAdjoint (S k) ∧
      R k * R k = R k ∧ S k * S k = 1 - R k ∧ S k * R k = 0 ∧ R k * S k = 0 ∧
      autG s (S k) = -S k := by
    intro k; induction k with
    | zero =>
      refine ⟨(grpVNA G).one_mem, (grpVNA G).zero_mem, IsSelfAdjoint.one _, IsSelfAdjoint.zero _,
        mul_one 1, by simp [R, S], zero_mul 1, mul_zero 1, by simp [S, autG]⟩
    | succ k ih =>
      obtain ⟨hRG, hSG, hRs, hSs, hR2, hS2, hSR, hRS, hSa⟩ := ih
      obtain ⟨hd2, hq2, hdq, hqd, hds, hqs, hda⟩ := hstep_alg k
      obtain ⟨_, _, hRd, hRq⟩ := hRc k k le_rfl
      let hG := grpVNA G
      have hlG : ∀ σ : Gam G, lReg σ ∈ grpVNA G := fun σ => subset_vonNeumannGenerate _ ⟨σ, rfl⟩
      have hdG : d k ∈ grpVNA G := hG.toStarSubalgebra.smul_mem (hG.sub_mem (hlG _) (hlG _)) _
      have hqG : q k ∈ grpVNA G := hG.toStarSubalgebra.smul_mem (hG.add_mem hG.one_mem (hlG _)) _
      refine ⟨hG.mul_mem hRG hqG, hG.add_mem hSG (hG.mul_mem hRG hdG),
        by change star (R k * q k) = _; rw [star_mul, hqs.star_eq, hRs.star_eq, ← hRq],
        hSs.add (by rw [IsSelfAdjoint, star_mul, hds.star_eq, hRs.star_eq, ← hRd]),
        by change R k * q k * (R k * q k) = _; rw [mul_assoc, ← mul_assoc (q k), ← hRq,
             mul_assoc, hq2, ← mul_assoc, hR2],
        by change (S k + R k * d k) * (S k + R k * d k) = 1 - R k * q k
           rw [add_mul, mul_add, mul_add, hS2, ← mul_assoc (S k), hSR, zero_mul, add_zero,
             show R k * d k * S k = 0 by rw [hRd, mul_assoc, hRS, mul_zero], zero_add,
             show R k * d k * (R k * d k) = R k * (1 - q k) by
               rw [mul_assoc, ← mul_assoc (d k), ← hRd, mul_assoc (R k), hd2, ← mul_assoc, hR2],
             mul_sub, mul_one]; abel,
        by change (S k + R k * d k) * (R k * q k) = 0
           rw [add_mul, ← mul_assoc, hSR, zero_mul, zero_add, mul_assoc (R k),
             ← mul_assoc (d k), ← hRd, mul_assoc, hdq, mul_zero, mul_zero],
        by change R k * q k * (S k + R k * d k) = 0
           rw [mul_add, show R k * q k * S k = 0 by rw [hRq, mul_assoc, hRS, mul_zero], zero_add,
             show R k * q k * (R k * d k) = 0 by
               rw [mul_assoc, ← mul_assoc (q k), ← hRq, mul_assoc (R k) (q k), hqd, mul_zero,
                 mul_zero]],
        by change autG s (S k + R k * d k) = -(S k + R k * d k)
           have : autG s (S k + R k * d k) = autG s (S k) + autG s (R k * d k) := by
             simp only [autG, mul_add, add_mul]
           rw [this, hSa, (autG_props (G := G)).2.2.1, hRqa k, hda, mul_neg, neg_add]⟩
  have hSq : ∀ m k, m ≤ k → S m * q k = q k * S m := by
    intro m; induction m with
    | zero => intro _ _; simp [S]
    | succ j ij =>
      intro k hjk
      have hcm : ∀ g₁ g₂, lReg (sw j g₁) * lReg (sw k g₂) =
        lReg (sw k g₂) * lReg (sw j g₁) := fun g₁ g₂ => by rw [hlM, hlM, hsw_cm]
      have hdj : d j * q k = q k * d j := by
        have h1 : ∀ g, lReg (sw j g) * c k = c k * lReg (sw j g) := fun g => by
          have ec : c k = a k * b k := (hab k).1.symm
          rw [ec, ← mul_assoc, hcm g 1, mul_assoc, hcm g s, ← mul_assoc]
        have h1a : a j * c k = c k * a j := h1 1
        have h1b : b j * c k = c k * b j := h1 s
        dsimp [d, q]
        simp only [smul_mul_smul_comm, sub_mul, mul_sub, mul_add, add_mul, mul_one, one_mul,
          h1a, h1b]
        exact congrArg ((2⁻¹ * 2⁻¹ : ℂ) • ·) (by abel)
      change (S j + R j * d j) * q k = q k * (S j + R j * d j)
      rw [add_mul, mul_add, ij k (by omega), mul_assoc, hdj, ← mul_assoc,
        (hRc j k (by omega)).2.2.2, mul_assoc]
  have hSRm : ∀ m k, m ≤ k → R k * S m = 0 := fun m k hmk => by
    induction k, hmk using Nat.le_induction with
    | base => exact (hinv m).2.2.2.2.2.2.2.1
    | succ k hmk' ih =>
      change R k * q k * S m = 0; rw [mul_assoc, ← hSq m k hmk', ← mul_assoc, ih, zero_mul]
  refine sot_unitary_of_partial s R S
    (fun k => ⟨(hinv k).1, (hinv k).2.1, (hinv k).2.2.1, (hinv k).2.2.2.1, (hinv k).2.2.2.2.1,
      (hinv k).2.2.2.2.2.1, (hinv k).2.2.2.2.2.2.2.2⟩)
    (fun m n hmn => by
      have hmn1 : S n * S m = S m * S m := by
        induction n, hmn using Nat.le_induction with
        | base => rfl
        | succ k hmk' ik =>
          change (S k + R k * d k) * S m = _
          rw [add_mul, ik, (hRc k k le_rfl).2.2.1, mul_assoc, hSRm m k hmk', mul_zero, add_zero]
      have hmn2 : S m * S n = S m * S m := by
        simpa only [star_mul, (hinv m).2.2.2.1.star_eq, (hinv n).2.2.2.1.star_eq] using
          congrArg star hmn1
      rw [sub_mul, mul_sub, mul_sub, (hinv n).2.2.2.2.2.1, hmn1, hmn2, (hinv m).2.2.2.2.2.1]; abel)
    (fun k => by
      induction k with
      | zero => rw [pow_zero]; exact (grpTrace G).map_one
      | succ k ih =>
        have h0 : inner ℂ (d1G G) ((R k * c k) (d1G G)) = 0 :=
          Submodule.span_induction (p := fun T _ => inner ℂ (d1G G) ((T * c k) (d1G G)) = 0)
            (fun _ h => by
              rcases h with ⟨σ, hσ, rfl⟩
              rw [hlM, d1G, lpS1_eq, lReg, lpShift_single,
                show Equiv.mulLeft (σ * (sw k 1 * sw k s)) 1 = σ * (sw k 1 * sw k s) from mul_one _,
                ← lp_coord_eq_inner, lp.single_apply, Pi.single_eq_of_ne]
              intro he; have h2 := congrArg (fun τ : Gam G => (τ.1 (2 * k, 1)).1) he.symm
              change (σ.1 (Equiv.swap (2 * k, 1) (2 * k + 1, 1)
                (Equiv.swap (2 * k, s) (2 * k + 1, s) (2 * k, 1)))).1 = 2 * k at h2
              have hsws : Equiv.swap (2 * k, s) (2 * k + 1, s) (2 * k, 1) = (2 * k, 1) :=
                Equiv.swap_apply_of_ne_of_ne (fun e => hs1 (congrArg Prod.snd e).symm)
                  (fun e => hs1 (congrArg Prod.snd e).symm)
              rw [hsws, Equiv.swap_apply_left, (hσ k le_rfl 1).2] at h2
              exact Nat.succ_ne_self (2 * k) h2)
            (by simp)
            (fun _ _ _ _ ia ib => by rw [add_mul, add_apply, inner_add_right, ia, ib, add_zero])
            (fun z _ _ ia => by rw [smul_mul_assoc, smul_apply, inner_smul_right, ia, mul_zero])
            (hsup k)
        change inner ℂ (d1G G) ((R k * ((2⁻¹ : ℂ) • (1 + c k))) (d1G G)) = _
        rw [mul_smul_comm, mul_add, mul_one, smul_apply, inner_smul_right, add_apply,
          inner_add_right, ih, h0, add_zero, pow_succ']; push_cast; ring)

private theorem clm_id_comp {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (f : E →L[ℂ] F) :
    (1 : F →L[ℂ] F).comp f = f := rfl

private theorem clm_comp_id {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (f : E →L[ℂ] F) :
    f.comp (1 : E →L[ℂ] E) = f := rfl

private theorem clm_sum_comp {α E F K : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (s : Finset α) (f : α → F →L[ℂ] K) (g : E →L[ℂ] F) :
    (∑ a ∈ s, f a).comp g = ∑ a ∈ s, (f a).comp g :=
  ContinuousLinearMap.ext fun x => by simp [sum_apply]

private theorem clm_comp_sum {α E F K : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (f : F →L[ℂ] K) (s : Finset α) (g : α → E →L[ℂ] F) :
    f.comp (∑ a ∈ s, g a) = ∑ a ∈ s, f.comp (g a) :=
  ContinuousLinearMap.ext fun x => by simp [sum_apply, map_sum]

private abbrev HMC (I : Type) {G : Type} [Group G] (P : Subgroup G) : Type :=
  lp (fun _ : (I × P) × Gam G => ℂ) 2

private noncomputable def mcEmb {I G : Type} [Group G] {P : Subgroup G} [DecidableEq I]
    [DecidableEq P] (i : I) (p : P) : HG G →L[ℂ] HMC I P :=
  have hm : ∀ f : HG G, Memℓp (fun q : (I × P) × Gam G => if q.1 = (i, p) then f q.2 else 0) 2 :=
    fun f => memℓp_gen (by
      refine (Function.Injective.summable_iff (f := fun q : (I × P) × Gam G =>
        ‖if q.1 = (i, p) then f q.2 else 0‖ ^ (2 : ℝ))
        (g := fun σ : Gam G => ((i, p), σ)) (fun _ _ h => (Prod.mk.inj h).2) ?_).mp ?_
      · intro q hq; rw [ite_eq_right fun he => hq ⟨q.2, Prod.ext he.symm rfl⟩]; simp
      · simpa [Function.comp_def] using (lp.memℓp f).summable (by norm_num))
  LinearMap.mkContinuous
    ⟨⟨fun f => ⟨fun q => if q.1 = (i, p) then f q.2 else 0, hm f⟩,
      fun f g => lp.ext (funext fun q => by
        change (if q.1 = (i, p) then (f + g) q.2 else 0) =
          (if q.1 = (i, p) then f q.2 else 0) + if q.1 = (i, p) then g q.2 else 0
        split_ifs <;> simp)⟩,
      fun c f => lp.ext (funext fun q => by
        change (if q.1 = (i, p) then (c • f) q.2 else 0) =
          c * if q.1 = (i, p) then f q.2 else 0
        split_ifs <;> simp)⟩
    1 (fun f => by
      rw [one_mul]; refine le_of_sq_le_sq (le_of_eq ?_) (norm_nonneg f)
      rw [lp2_norm_sq, lp2_norm_sq]
      refine tsum_eq_tsum_of_ne_zero_bij (fun σ => ((i, p), σ.1))
        (fun _ _ h => Subtype.ext (Prod.mk.inj h).2) (fun q hq => ?_)
        (fun σ => by change ‖if ((i, p) : I × P) = (i, p) then f σ.1 else 0‖ ^ 2 = _; simp)
      simp only [Function.mem_support, ne_eq] at hq
      have he : q.1 = (i, p) := by
        by_contra h; exact hq (by change ‖if q.1 = (i, p) then f q.2 else 0‖ ^ 2 = 0; simp [h])
      exact Set.mem_range.mpr ⟨⟨q.2, by
        change ‖if q.1 = (i, p) then f q.2 else 0‖ ^ 2 ≠ 0 at hq; simpa [he] using hq⟩,
        Prod.ext he.symm rfl⟩)

private noncomputable def mcProj {I G : Type} [Group G] {P : Subgroup G} (i : I) (p : P) :
    HMC I P →L[ℂ] HG G :=
  have hm : ∀ F : HMC I P, Memℓp (fun σ => F ((i, p), σ)) 2 := fun F =>
    memℓp_gen (((lp.memℓp F).summable (by norm_num)).comp_injective fun _ _ h => (Prod.mk.inj h).2)
  LinearMap.mkContinuous
    ⟨⟨fun F => ⟨fun σ => F ((i, p), σ), hm F⟩, fun _ _ => by ext; rfl⟩, fun _ _ => by ext; rfl⟩
    1 (fun F => by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg F)
      have hs : Summable fun q => ‖F q‖ ^ 2 := by simpa using (lp.memℓp F).summable (by norm_num)
      rw [lp2_norm_sq, lp2_norm_sq]
      exact Summable.tsum_le_tsum_of_inj (fun σ => ((i, p), σ)) (fun _ _ h => (Prod.mk.inj h).2)
        (fun _ _ => sq_nonneg _) (fun _ => le_rfl)
        (hs.comp_injective fun _ _ h => (Prod.mk.inj h).2) hs)

private theorem mcEmb_proj {I G : Type} [Group G] {P : Subgroup G} [Fintype I] [Fintype P]
    [DecidableEq I] [DecidableEq P] :
    (∀ i p, ContinuousLinearMap.adjoint (mcEmb (I := I) (P := P) i p) = mcProj i p) ∧
    (∀ i p j q, (mcProj i p).comp (mcEmb (I := I) (P := P) j q) =
      if (i, p) = (j, q) then 1 else 0) ∧
    (∑ ip : I × P, (mcEmb (I := I) (P := P) ip.1 ip.2).comp (mcProj ip.1 ip.2) = 1) :=
  ⟨fun i p => ContinuousLinearMap.ext fun F => ext_inner_left ℂ fun f => by
      rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_eq_tsum_of_ne_zero_bij (fun σ => ((i, p), σ.1))
        (fun _ _ h => Subtype.ext (Prod.mk.inj h).2) (fun q hq => ?_)
        (fun σ => by
            change inner ℂ (if ((i, p) : I × P) = (i, p) then f σ.1 else 0) _ = _
            rw [ite_eq_left rfl]
            rfl)
      rcases q with ⟨q1, σ⟩; simp only [Function.mem_support, ne_eq] at hq
      have he : q1 = (i, p) := by
        by_contra h; exact hq (by change inner ℂ (if q1 = (i, p) then f σ else 0) _ = 0; simp [h])
      subst he; exact Set.mem_range.mpr ⟨⟨σ, by
        change inner ℂ (if ((i, p) : I × P) = (i, p) then f σ else 0) _ ≠ 0 at hq
        rw [ite_eq_left rfl] at hq; exact hq⟩, rfl⟩,
   fun i p j q => ContinuousLinearMap.ext fun f => lp.ext (funext fun σ => by
      by_cases h : (i, p) = (j, q) <;> simp [h, mcProj, mcEmb]),
   ContinuousLinearMap.ext fun F => lp.ext (funext fun ⟨⟨i, p⟩, σ⟩ => by
      simp only [sum_apply, ContinuousLinearMap.comp_apply, lp.coeFn_sum,
        Finset.sum_apply, one_apply_eq_self]
      rw [Finset.sum_eq_single (i, p)]
      · change (if (i, p) = (i, p) then F ((i, p), σ) else 0) = _; simp
      · intro b _ hb; change (if (i, p) = b then _ else 0) = 0; exact ite_eq_right (Ne.symm hb)
      · intro h; exact absurd (Finset.mem_univ _) h)⟩

private noncomputable def mcDiag {I G : Type} [Group G] {P : Subgroup G} [Fintype I] [Fintype P]
    [DecidableEq I] [DecidableEq P] (i j : I) (x : HG G →L[ℂ] HG G) : HMC I P →L[ℂ] HMC I P :=
  ∑ p : P, (mcEmb i p).comp ((autG p.1⁻¹ x).comp (mcProj j p))

private noncomputable def mcGrp {I G : Type} [Group G] {P : Subgroup G} [Fintype I] [Fintype P]
    [DecidableEq I] [DecidableEq P] (q : P) : HMC I P →L[ℂ] HMC I P :=
  ∑ ip : I × P, (mcEmb ip.1 (q * ip.2)).comp (mcProj ip.1 ip.2)

private theorem mc_alg {I G : Type} [Group G] {P : Subgroup G} [Fintype I] [Fintype P]
    [DecidableEq I] [DecidableEq P] :
    (∀ i j k l x y, mcDiag (I := I) (P := P) i j x * mcDiag k l y =
      if j = k then mcDiag i l (x * y) else 0) ∧
    (∀ i j x, star (mcDiag (I := I) (P := P) i j x) = mcDiag j i (star x)) ∧
    (∀ q₁ q₂ : P, mcGrp (I := I) q₁ * mcGrp q₂ = mcGrp (q₁ * q₂)) ∧
    (∀ q : P, star (mcGrp (I := I) q) = mcGrp q⁻¹) ∧
    (mcGrp (I := I) (1 : P) = 1) ∧
    (∀ (q : P) i j x, mcGrp (I := I) q * mcDiag i j x = mcDiag i j (autG q.1 x) * mcGrp q) ∧
    (∑ i : I, mcDiag (I := I) (P := P) i i 1 = 1) := by
  obtain ⟨hst, hpe, hid⟩ := mcEmb_proj (I := I) (G := G) (P := P)
  have hst' : ∀ i p, ContinuousLinearMap.adjoint (mcProj (I := I) (P := P) i p) = mcEmb i p :=
    fun i p => by rw [← hst, ContinuousLinearMap.adjoint_adjoint]
  have hbm : ∀ i p j q k r l s (x y : HG G →L[ℂ] HG G),
      (mcEmb (I := I) (P := P) i p).comp (x.comp (mcProj j q)) *
        (mcEmb k r).comp (y.comp (mcProj l s)) =
      if (j, q) = (k, r) then (mcEmb i p).comp ((x * y).comp (mcProj l s)) else 0 :=
    fun i p j q k r l s x y => by
      change (mcEmb i p).comp ((x.comp (mcProj j q)).comp ((mcEmb k r).comp (y.comp (mcProj l s))))
        = _
      simp only [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (mcProj j q), hpe]
      split_ifs <;> simp [clm_id_comp, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  have hep_m : ∀ i p j q k r l s,
      (mcEmb (I := I) (P := P) i p).comp (mcProj j q) * (mcEmb k r).comp (mcProj l s) =
      if (j, q) = (k, r) then (mcEmb i p).comp (mcProj l s) else 0 := fun i p j q k r l s => by
    simpa [clm_id_comp] using hbm i p j q k r l s 1 1
  have hbs : ∀ i p j q (x : HG G →L[ℂ] HG G),
      star ((mcEmb (I := I) (P := P) i p).comp (x.comp (mcProj j q))) =
      (mcEmb j q).comp ((star x).comp (mcProj i p)) := fun i p j q x => by
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp, hst, hst',
      ContinuousLinearMap.comp_assoc]
  refine ⟨fun i j k l x y => by
      dsimp [mcDiag]; simp_rw [Finset.sum_mul, Finset.mul_sum, hbm]
      by_cases hjk : j = k
      · subst hjk; rw [ite_eq_left rfl]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single p]; · simp [← autG_props.2.2.1]
        · intro q _ hq; exact ite_eq_right (by simp [hq.symm])
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hjk]; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          ite_eq_right (by simp [hjk]),
    fun i j x => by
      dsimp [mcDiag]; rw [star_sum]; exact Finset.sum_congr rfl fun p _ => by
        rw [hbs, ← autG_props.2.2.2.1],
    fun q₁ q₂ => by
      dsimp [mcGrp]; simp_rw [Finset.sum_mul, Finset.mul_sum, hep_m]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ip _ => ?_
      rw [Finset.sum_eq_single (ip.1, q₂ * ip.2)]; · simp [mul_assoc]
      · intro b _ hb; exact ite_eq_right hb
      · intro h; exact absurd (Finset.mem_univ _) h,
    fun q => by
      dsimp [mcGrp]; rw [star_sum]
      exact (Finset.sum_congr rfl fun ip _ => by
          simpa [clm_id_comp] using hbs ip.1 (q * ip.2) ip.1 ip.2 1).trans
        (by conv_rhs => rw [← Equiv.sum_comp (Equiv.prodCongr (Equiv.refl I) (Equiv.mulLeft q))
              (fun ip : I × P => (mcEmb ip.1 (q⁻¹ * ip.2)).comp (mcProj ip.1 ip.2))]
            exact Finset.sum_congr rfl fun ip _ => by simp [inv_mul_cancel_left]),
    by dsimp [mcGrp]; simp_rw [one_mul]; exact hid,
    fun q i j x => by
      have lhs : mcGrp (I := I) q * mcDiag i j x =
          ∑ p : P, (mcEmb i (q * p)).comp ((autG p.1⁻¹ x).comp (mcProj j p)) := by
        dsimp [mcGrp, mcDiag]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single (i, p)]
        · simpa [clm_id_comp] using hbm i (q * p) i p i p j p 1 (autG p.1⁻¹ x)
        · intro b _ hb
          simpa [clm_id_comp, hb] using hbm b.1 (q * b.2) b.1 b.2 i p j p 1 (autG p.1⁻¹ x)
        · intro h; exact absurd (Finset.mem_univ _) h
      have rhs : mcDiag (I := I) (P := P) i j (autG q.1 x) * mcGrp q =
          ∑ p : P, (mcEmb i (q * p)).comp ((autG p.1⁻¹ x).comp (mcProj j p)) := by
        dsimp [mcGrp, mcDiag]; simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine (Equiv.sum_comp (Equiv.mulLeft q) _).symm.trans (Finset.sum_congr rfl fun p _ => ?_)
        rw [Finset.sum_eq_single (j, p)]
        · have he : q * p = q * p := rfl
          simpa [clm_id_comp, ← autG_props.2.1, mul_assoc] using
            hbm i (q * p) j (q * p) j (q * p) j p (autG (q * p).1⁻¹ (autG q.1 x)) 1
        · intro b _ hb
          have hne : (j, q * p) ≠ (b.1, q * b.2) := fun e =>
            hb (Prod.ext (Prod.mk.inj e).1.symm (mul_left_cancel (Prod.mk.inj e).2.symm))
          simpa [clm_id_comp, hne] using hbm i (q * p) j (q * p) b.1 (q * b.2) b.1 b.2
            (autG (q * p).1⁻¹ (autG q.1 x)) 1
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [lhs, rhs],
    by dsimp [mcDiag]; simp_rw [autG_props.2.2.2.2, clm_id_comp]
       rw [← hid, Fintype.sum_prod_type]⟩

private noncomputable def matCross (I : Type) {G : Type} [Group G] (P : Subgroup G)
    [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P] : VonNeumannAlgebra (HMC I P) :=
  vonNeumannGenerate ({T | ∃ i j, ∃ x ∈ grpVNA G, T = mcDiag (I := I) (P := P) i j x} ∪
    Set.range (mcGrp (I := I) (P := P)))

private noncomputable def mcSlice {I G : Type} [Group G] {P : Subgroup G} [Fintype I] [Fintype P]
    [DecidableEq I] [DecidableEq P] (Z : HMC I P →L[ℂ] HMC I P) (i j : I) (p : P) :
    HG G →L[ℂ] HG G :=
  autG p.1 ((mcProj i p).comp (Z.comp (mcEmb j 1)))

private theorem matCross_decomp {I G : Type} [Group G] {P : Subgroup G} [Fintype I] [Fintype P]
    [DecidableEq I] [DecidableEq P] {Z : HMC I P →L[ℂ] HMC I P} (hZ : Z ∈ matCross I P) :
    (∀ i j p, mcSlice Z i j p ∈ grpVNA G) ∧
    Z = ∑ i : I, ∑ j : I, ∑ p : P, mcDiag i j (mcSlice Z i j p) * mcGrp p := by
  obtain ⟨_, hpe, hid⟩ := mcEmb_proj (I := I) (G := G) (P := P)
  have hmc_grp : ∀ (q : P) j r, (mcGrp (I := I) q).comp (mcEmb j r) = mcEmb j (q * r) :=
    fun q j r => by
      dsimp [mcGrp]; rw [clm_sum_comp, Finset.sum_eq_single (j, r)]
      · rw [ContinuousLinearMap.comp_assoc, hpe, ite_eq_left rfl]; rfl
      · intro b _ hb; rw [ContinuousLinearMap.comp_assoc, hpe, ite_eq_right (by simpa using hb),
          ContinuousLinearMap.comp_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hmc_diag : ∀ i j x k r, (mcDiag (I := I) (P := P) i j x).comp (mcEmb k r) =
      if j = k then (mcEmb i r).comp (autG r.1⁻¹ x) else 0 := fun i j x k r => by
    dsimp [mcDiag]; rw [clm_sum_comp]
    by_cases hjk : j = k
    · subst hjk; rw [ite_eq_left rfl, Finset.sum_eq_single r]
      · rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hpe, ite_eq_left rfl]
        rfl
      · intro p _ hp; rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hpe,
          ite_eq_right (by simp [hp]), ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hjk]; exact Finset.sum_eq_zero fun p _ => by
        rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hpe,
          ite_eq_right (by simp [hjk]), ContinuousLinearMap.comp_zero,
          ContinuousLinearMap.comp_zero]
  let rt (τ : Gam G) : HMC I P →L[ℂ] HMC I P :=
    ∑ ip : I × P, (mcEmb ip.1 ip.2).comp ((rReg τ).comp (mcProj ip.1 ip.2))
  let rq (q : P) : HMC I P →L[ℂ] HMC I P :=
    ∑ ip : I × P, (mcEmb ip.1 (ip.2 * q)).comp ((uAct q.1⁻¹).comp (mcProj ip.1 ip.2))
  have hrt_e : ∀ τ i p, (rt τ).comp (mcEmb i p) = (mcEmb i p).comp (rReg τ) ∧
      (mcProj i p).comp (rt τ) = (rReg τ).comp (mcProj i p) := fun τ i p =>
    ⟨by dsimp [rt]; rw [clm_sum_comp, Finset.sum_eq_single (i, p)]
        · rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hpe, ite_eq_left rfl]
          rfl
        · intro b _ hb; rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hpe,
            ite_eq_right (by simpa using hb), ContinuousLinearMap.comp_zero,
              ContinuousLinearMap.comp_zero]
        · intro h; exact absurd (Finset.mem_univ _) h,
     by dsimp [rt]; rw [clm_comp_sum, Finset.sum_eq_single (i, p)]
        · rw [← ContinuousLinearMap.comp_assoc, hpe, ite_eq_left rfl]; rfl
        · intro b _ hb; rw [← ContinuousLinearMap.comp_assoc, hpe,
            ite_eq_right (by simpa using Ne.symm hb), ContinuousLinearMap.zero_comp]
        · intro h; exact absurd (Finset.mem_univ _) h⟩
  have hrq_e : ∀ q i p, (rq q).comp (mcEmb i p) = (mcEmb i (p * q)).comp (uAct q.1⁻¹) ∧
      (mcProj i (p * q)).comp (rq q) = (uAct q.1⁻¹).comp (mcProj i p) := fun q i p =>
    ⟨by dsimp [rq]; rw [clm_sum_comp, Finset.sum_eq_single (i, p)]
        · rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hpe, ite_eq_left rfl]
          rfl
        · intro b _ hb; rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hpe,
            ite_eq_right (by simpa using hb), ContinuousLinearMap.comp_zero,
              ContinuousLinearMap.comp_zero]
        · intro h; exact absurd (Finset.mem_univ _) h,
     by dsimp [rq]; rw [clm_comp_sum, Finset.sum_eq_single (i, p)]
        · rw [← ContinuousLinearMap.comp_assoc, hpe, ite_eq_left rfl]; rfl
        · intro b _ hb; rw [← ContinuousLinearMap.comp_assoc, hpe,
            ite_eq_right fun e => hb (Prod.ext (Prod.mk.inj e).1.symm
              (mul_right_cancel (Prod.mk.inj e).2.symm)), ContinuousLinearMap.zero_comp]
        · intro h; exact absurd (Finset.mem_univ _) h⟩
  have heq_emb : ∀ A B : HMC I P →L[ℂ] HMC I P,
      (∀ k r, A.comp (mcEmb k r) = B.comp (mcEmb k r)) → A = B := fun A B h => by
    rw [← mul_one A, ← mul_one B, ← hid]; simp only [ContinuousLinearMap.mul_def,
      clm_comp_sum, ← ContinuousLinearMap.comp_assoc]
    exact Finset.sum_congr rfl fun ip _ => by rw [h]
  have hgen_cm : ∀ R : HMC I P →L[ℂ] HMC I P,
      (∀ i j, ∀ x ∈ grpVNA G, R * mcDiag i j x = mcDiag i j x * R) →
      (∀ q : P, R * mcGrp q = mcGrp q * R) → R * Z = Z * R := fun R hd hg =>
    (VonNeumannAlgebra.mem_commutant_iff.mp (mem_comm_of_gen rfl R fun _ hT => by
      rcases hT with ⟨i, j, x, hx, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨hd i j x hx, (mc_alg (I := I) (P := P)).2.1 i j x ▸ hd j i (star x) ((grpVNA
          G).star_mem' hx)⟩
      · exact ⟨hg q, (mc_alg (I := I) (P := P)).2.2.2.1 q ▸ hg q⁻¹⟩) Z hZ).symm
  have hZrt : ∀ τ, rt τ * Z = Z * rt τ := fun τ => hgen_cm (rt τ)
    (fun i j x hx => heq_emb _ _ fun k r => by
      change (rt τ).comp ((mcDiag i j x).comp (mcEmb k r)) =
        (mcDiag i j x).comp ((rt τ).comp (mcEmb k r))
      rw [hmc_diag, (hrt_e τ k r).1, ← ContinuousLinearMap.comp_assoc, hmc_diag]
      by_cases hjk : j = k
      · rw [ite_eq_left hjk, ← ContinuousLinearMap.comp_assoc, (hrt_e τ i r).1,
          ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
        exact congrArg ((mcEmb i r).comp ·)
          ((grpVNA_eq_rReg_comm _).mp (autG_mem_grpVNA r.1⁻¹ hx) τ).symm
      · simp [hjk])
    (fun q => heq_emb _ _ fun k r => by
      change (rt τ).comp ((mcGrp q).comp (mcEmb k r)) = (mcGrp q).comp ((rt τ).comp (mcEmb k r))
      rw [hmc_grp, (hrt_e τ k (q * r)).1, (hrt_e τ k r).1, ← ContinuousLinearMap.comp_assoc,
        hmc_grp])
  obtain ⟨_, um, uu, ui, _, _, _⟩ := uAct_props (G := G)
  have hZrq : ∀ q, rq q * Z = Z * rq q := fun q => hgen_cm (rq q)
    (fun i j x _ => heq_emb _ _ fun k r => by
      change (rq q).comp ((mcDiag i j x).comp (mcEmb k r)) =
        (mcDiag i j x).comp ((rq q).comp (mcEmb k r))
      rw [hmc_diag, (hrq_e q k r).1, ← ContinuousLinearMap.comp_assoc, hmc_diag]
      by_cases hjk : j = k
      · rw [ite_eq_left hjk, ← ContinuousLinearMap.comp_assoc, (hrq_e q i r).1, ite_eq_left hjk,
          ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
        refine congrArg ((mcEmb i (r * q)).comp ·) ?_
        change uAct q.1⁻¹ * autG r.1⁻¹ x = autG (r * q).1⁻¹ x * uAct q.1⁻¹
        rw [show autG (r * q).1⁻¹ x = uAct q.1⁻¹ * (autG r.1⁻¹ x * star (uAct q.1⁻¹)) by
          simp only [autG, Subgroup.coe_mul, mul_inv_rev, um, star_mul, mul_assoc],
          mul_assoc, mul_assoc, (uu q.1⁻¹).2, mul_one]
      · simp [hjk])
    (fun p => heq_emb _ _ fun k r => by
      change (rq q).comp ((mcGrp p).comp (mcEmb k r)) = (mcGrp p).comp ((rq q).comp (mcEmb k r))
      rw [hmc_grp, (hrq_e q k (p * r)).1, (hrq_e q k r).1, ← ContinuousLinearMap.comp_assoc,
        hmc_grp, mul_assoc])
  refine ⟨fun i j p => autG_mem_grpVNA p.1 ((grpVNA_eq_rReg_comm _).mpr fun τ => by
      change (mcProj i p).comp (Z.comp ((mcEmb j 1).comp (rReg τ))) =
        ((rReg τ).comp (mcProj i p)).comp (Z.comp (mcEmb j 1))
      rw [← (hrt_e τ j 1).1, ← (hrt_e τ i p).2, ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc Z (rt τ), ← ContinuousLinearMap.mul_def Z,
        ← hZrt τ]; rfl),
    heq_emb _ _ fun j q => ?_⟩
  have hterm : ∀ i k p, (mcDiag (I := I) (P := P) i k (mcSlice Z i k p) * mcGrp p).comp
      (mcEmb j q) = if k = j then (mcEmb i (p * q)).comp (autG (p * q).1⁻¹ (mcSlice Z i k p))
      else 0 := fun i k p => by
    change (mcDiag i k (mcSlice Z i k p)).comp ((mcGrp p).comp (mcEmb j q)) = _
    rw [hmc_grp, hmc_diag]
  simp_rw [clm_sum_comp, hterm]
  conv_lhs => rw [← one_mul Z, ← hid]
  simp only [ContinuousLinearMap.mul_def, clm_sum_comp, Fintype.sum_prod_type,
    ContinuousLinearMap.comp_assoc]
  refine Finset.sum_congr rfl fun i _ => (Equiv.sum_comp (Equiv.mulRight q)
    (fun r : P => (mcEmb i r).comp ((mcProj i r).comp (Z.comp (mcEmb j q))))).symm.trans ?_
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [ite_eq_left rfl]; congr 1
    have hq1 : (mcProj i (p * q)).comp (Z.comp (mcEmb j q)) =
        uAct q.1⁻¹ * (mcProj i p).comp (Z.comp (mcEmb j 1)) * star (uAct q.1⁻¹) := by
      have he := congrArg (fun T => ((mcProj i (p * q)).comp (T.comp (mcEmb j 1))) *
        star (uAct q.1⁻¹)) (hZrq q).symm
      have hl : (mcProj i (p * q)).comp ((Z * rq q).comp (mcEmb j 1)) * star (uAct q.1⁻¹) =
          (mcProj i (p * q)).comp (Z.comp (mcEmb j q)) := by
        change ((mcProj i (p * q)).comp (Z.comp ((rq q).comp (mcEmb j 1)))).comp
          (star (uAct q.1⁻¹)) = _
        rw [(hrq_e q j 1).1, one_mul]; simp only [ContinuousLinearMap.comp_assoc]
        rw [show (uAct q.1⁻¹).comp (star (uAct q.1⁻¹)) = 1 from (uu q.1⁻¹).1]; rfl
      have hr : (mcProj i (p * q)).comp ((rq q * Z).comp (mcEmb j 1)) * star (uAct q.1⁻¹) =
          uAct q.1⁻¹ * (mcProj i p).comp (Z.comp (mcEmb j 1)) * star (uAct q.1⁻¹) := by
        change (((mcProj i (p * q)).comp (rq q)).comp (Z.comp (mcEmb j 1))) * _ = _
        rw [(hrq_e q i p).2]; rfl
      exact hl.symm.trans (he.trans hr)
    change (mcProj i (p * q)).comp (Z.comp (mcEmb j q)) = _
    rw [hq1]; change autG q.1⁻¹ _ = _; rw [mcSlice, ← autG_props.2.1]
    exact congrArg (autG · _) (by simp [mul_assoc])
  · intro k _ hk; exact Finset.sum_eq_zero fun _ _ => ite_eq_right hk
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem mcSlice_eval {I G : Type} [Group G] {P : Subgroup G} [Fintype I] [Fintype P]
    [DecidableEq I] [DecidableEq P] :
    (∀ i j x p i' j' p', mcSlice (mcDiag (I := I) (P := P) i j x * mcGrp p) i' j' p' =
      if i' = i ∧ j' = j ∧ p' = p then x else 0) ∧
    (∀ i j p, mcSlice (1 : HMC I P →L[ℂ] HMC I P) i j p =
      if i = j ∧ p = 1 then 1 else 0) := by
  obtain ⟨_, hpe, _⟩ := mcEmb_proj (I := I) (G := G) (P := P)
  refine ⟨fun i j x p i' j' p' => by
      have hg : (mcGrp (I := I) p).comp (mcEmb j' 1) = mcEmb j' p := by
        dsimp [mcGrp]; rw [clm_sum_comp, Finset.sum_eq_single (j', 1)]
        · rw [ContinuousLinearMap.comp_assoc, hpe, ite_eq_left rfl, mul_one]; rfl
        · intro b _ hb; rw [ContinuousLinearMap.comp_assoc, hpe, ite_eq_right (by simpa using hb),
            ContinuousLinearMap.comp_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hcut : ∀ r : P, (mcProj i' p').comp
          (((mcEmb i r).comp ((autG r.1⁻¹ x).comp (mcProj j r))).comp (mcEmb j' p)) =
          if (i', p') = (i, r) ∧ (j, r) = (j', p) then autG r.1⁻¹ x else 0 := fun r => by
        rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc (autG _ x), hpe]
        by_cases h2 : (j, r) = (j', p)
        · rw [ite_eq_left h2, clm_comp_id, ← ContinuousLinearMap.comp_assoc, hpe]
          by_cases h1 : (i', p') = (i, r) <;> simp [h1, h2, clm_id_comp]
        · simp [h2]
      dsimp [mcSlice]; rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc, hg]
      dsimp [mcDiag]; simp_rw [clm_sum_comp, clm_comp_sum, hcut]
      by_cases hc : i' = i ∧ j' = j ∧ p' = p
      · rcases hc with ⟨rfl, rfl, rfl⟩; rw [ite_eq_left ⟨rfl, rfl, rfl⟩, Finset.sum_eq_single p']
        · simp only [and_self, ite_true, ← autG_props.2.1, mul_inv_cancel, autG_props.1]
        · intro r _ hr; exact ite_eq_right (by simp [hr.symm])
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hc, Finset.sum_eq_zero fun r _ => ite_eq_right fun ⟨e1, e2⟩ => hc
          ⟨(Prod.mk.inj e1).1, (Prod.mk.inj e2).1.symm,
           (Prod.mk.inj e1).2.trans (Prod.mk.inj e2).2⟩]; simp [autG],
    fun i j p => by
      dsimp [mcSlice]; rw [clm_id_comp, hpe]
      by_cases h : i = j ∧ p = 1
      · rcases h with ⟨rfl, rfl⟩; simp [autG_props.1]
      · rw [ite_eq_right h, ite_eq_right fun e => h ⟨(Prod.mk.inj e).1, (Prod.mk.inj e).2⟩]
        simp [autG]⟩

private theorem mcSlice_smul {I G : Type} [Group G] {P : Subgroup G} [Fintype I] [Fintype P]
    [DecidableEq I] [DecidableEq P] (z : ℂ) (Z : HMC I P →L[ℂ] HMC I P) (i j : I) (p : P) :
    mcSlice (z • Z) i j p = z • mcSlice Z i j p := by
  simp only [mcSlice, autG, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    mul_smul_comm, smul_mul_assoc]

private theorem mcSlice_zero {I G : Type} [Group G] {P : Subgroup G} [Fintype I] [Fintype P]
    [DecidableEq I] [DecidableEq P] (i j : I) (p : P) :
    mcSlice (0 : HMC I P →L[ℂ] HMC I P) i j p = 0 :=
  ContinuousLinearMap.ext fun _ => by simp [mcSlice, autG]

private theorem mcSlice_sum {α I G : Type} [Group G] {P : Subgroup G} [Fintype I] [Fintype P]
    [DecidableEq I] [DecidableEq P] (s : Finset α) (f : α → HMC I P →L[ℂ] HMC I P)
    (i j : I) (p : P) :
    mcSlice (∑ a ∈ s, f a) i j p = ∑ a ∈ s, mcSlice (f a) i j p := by
  simp only [mcSlice, autG, clm_sum_comp, clm_comp_sum, Finset.mul_sum, Finset.sum_mul]

private theorem mcSlice_mul {I G : Type} [Group G] {P : Subgroup G} [Fintype I] [Fintype P]
    [DecidableEq I] [DecidableEq P] {A B : HMC I P →L[ℂ] HMC I P}
    (hA : A ∈ matCross I P) (hB : B ∈ matCross I P) (i l : I) (r : P) :
    mcSlice (A * B) i l r =
    ∑ j : I, ∑ p : P, mcSlice A i j p * autG p.1 (mcSlice B j l (p⁻¹ * r)) := by
  have hterm : ∀ i' j p k l' q (x y : HG G →L[ℂ] HG G),
      mcSlice (mcDiag (I := I) (P := P) i' j x * mcGrp p * (mcDiag k l' y * mcGrp q)) i l r =
      if i = i' ∧ j = k ∧ l = l' ∧ r = p * q then x * autG p.1 y else 0 :=
    fun i' j p k l' q x y => by
      rw [mul_assoc, ← mul_assoc (mcGrp p), mc_alg.2.2.2.2.2.1,
        mul_assoc (mcDiag k l' _), mc_alg.2.2.1, ← mul_assoc, mc_alg.1]
      by_cases hjk : j = k
      · rw [ite_eq_left hjk, (mcSlice_eval (I := I) (P := P)).1]
        by_cases h1 : i = i' <;> by_cases h2 : l = l' <;> by_cases h3 : r = p * q <;>
          simp [hjk, h1, h2, h3]
      · simp [hjk, mcSlice, autG]
  conv_lhs => rw [(matCross_decomp hA).2, (matCross_decomp hB).2]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mcSlice_sum, hterm]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single j, Finset.sum_eq_single l, Finset.sum_eq_single (p⁻¹ * r)]
    · simp
    · intro q _ hq; exact ite_eq_right fun e => hq (by rw [e.2.2.2, inv_mul_cancel_left])
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro l' _ hl; simp [hl.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; simp [hk.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i' _ hi'; simp [hi'.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem mcSlice_diag_mul {I G : Type} [Group G] {P : Subgroup G} [Fintype I] [Fintype P]
    [DecidableEq I] [DecidableEq P] (f : I → HG G →L[ℂ] HG G) (W : HMC I P →L[ℂ] HMC I P)
    (i j : I) (p : P) :
    mcSlice ((∑ k : I, mcDiag k k (f k)) * W) i j p = f i * mcSlice W i j p ∧
    mcSlice (W * ∑ k : I, mcDiag k k (f k)) i j p = mcSlice W i j p * autG p.1 (f j) := by
  have hpe := (mcEmb_proj (I := I) (G := G) (P := P)).2.1
  refine ⟨?_, ?_⟩
  · have hL : (mcProj i p).comp (∑ k : I, mcDiag (I := I) (P := P) k k (f k)) =
        (autG p.1⁻¹ (f i)).comp (mcProj i p) := by
      dsimp [mcDiag]; simp_rw [clm_comp_sum]; rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single p]
        · rw [← ContinuousLinearMap.comp_assoc, hpe, ite_eq_left rfl, clm_id_comp]
        · intro r _ hr
          rw [← ContinuousLinearMap.comp_assoc, hpe,
            ite_eq_right (fun e => hr (Prod.mk.inj e).2.symm),
            ContinuousLinearMap.zero_comp]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; exact Finset.sum_eq_zero fun _ _ => by
          rw [← ContinuousLinearMap.comp_assoc, hpe,
            ite_eq_right (fun e => hk (Prod.mk.inj e).1.symm),
            ContinuousLinearMap.zero_comp]
      · intro h; exact absurd (Finset.mem_univ _) h
    dsimp [mcSlice]; rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (mcProj i p), hL, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.mul_def, autG_props.2.2.1, ← autG_props.2.1, mul_inv_cancel,
      autG_props.1]
  · have hR : (∑ k : I, mcDiag (I := I) (P := P) k k (f k)).comp (mcEmb j 1) =
        (mcEmb j 1).comp (f j) := by
      dsimp [mcDiag]; simp_rw [clm_sum_comp]; rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single 1]
        · rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hpe, ite_eq_left rfl,
            clm_comp_id, Subgroup.coe_one, inv_one, autG_props.1]
        · intro r _ hr; rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hpe,
            ite_eq_right (fun e => hr (Prod.mk.inj e).2), ContinuousLinearMap.comp_zero,
            ContinuousLinearMap.comp_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; exact Finset.sum_eq_zero fun _ _ => by
          rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hpe,
            ite_eq_right (by simp [hk]), ContinuousLinearMap.comp_zero,
            ContinuousLinearMap.comp_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    dsimp [mcSlice]; rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc, hR,
      ← ContinuousLinearMap.comp_assoc W, ← ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.mul_def, autG_props.2.2.1]

private noncomputable def mcTrace (I : Type) {G : Type} [Group G] (P : Subgroup G)
    [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P] [Nonempty I] :
    NormalFaithfulTracialState (matCross I P) :=
  let c : ℂ := (Fintype.card I : ℂ)⁻¹
  have hcpos : (0 : ℝ) < (Fintype.card I : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  let v (i : I) : HMC I P := mcEmb i 1 (d1G G)
  have hveq : ∀ Z : (matCross I P).toStarSubalgebra, ∀ i,
      inner ℂ (v i) (Z.1 (v i)) =
      (grpTrace G).toFun ⟨mcSlice Z.1 i i 1, (matCross_decomp Z.2).1 i i 1⟩ := fun Z i => by
    change inner ℂ (v i) (Z.1 (v i)) = inner ℂ (d1G G) (mcSlice Z.1 i i 1 (d1G G))
    dsimp [v, mcSlice]; rw [autG_props.1]
    change _ = inner ℂ (d1G G) (mcProj i 1 (Z.1 (mcEmb i 1 (d1G G))))
    rw [← (mcEmb_proj (I := I) (P := P)).1, ContinuousLinearMap.adjoint_inner_right]
  { toFun := ⟨⟨fun Z => c * ∑ i : I, inner ℂ (v i) (Z.1 (v i)),
      fun _ _ => by simp [inner_add_right, Finset.sum_add_distrib, mul_add]⟩,
      fun _ _ => by simp [inner_smul_right, ← Finset.mul_sum, mul_left_comm]⟩
    map_one := by
      have h1 : ∀ i : I, inner ℂ (v i) (((1 : (matCross I P).toStarSubalgebra)).1 (v i)) = 1 :=
        fun i => (hveq 1 i).trans ((congrArg (grpTrace G).toFun (Subtype.ext
          (by simpa using (mcSlice_eval (I := I) (P := P)).2 i i 1))).trans (grpTrace G).map_one)
      change c * ∑ i : I, inner ℂ (v i) (((1 : (matCross I P).toStarSubalgebra)).1 (v i)) = 1
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    map_star_mul_self_nonneg Z := by
      have h : ∀ i, inner ℂ (v i) ((star Z * Z).1 (v i)) = ((‖Z.1 (v i)‖ ^ 2 : ℝ) : ℂ) := fun i =>
        by
        change inner ℂ (v i) ((star Z.1) (Z.1 (v i))) = _
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          inner_self_eq_norm_sq_to_K]; push_cast; rfl
      have he : c * ∑ i : I, inner ℂ (v i) ((star Z * Z).1 (v i)) =
          (((Fintype.card I : ℝ)⁻¹ * ∑ i : I, ‖Z.1 (v i)‖ ^ 2 : ℝ) : ℂ) := by
        simp_rw [h]; simp [c]
      change 0 ≤ (c * ∑ i, inner ℂ (v i) ((star Z * Z).1 (v i))).re ∧
        (c * ∑ i, inner ℂ (v i) ((star Z * Z).1 (v i))).im = 0
      rw [he, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨mul_nonneg hcpos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _), rfl⟩
    eq_zero_of_map_star_mul_self Z h0 := Subtype.ext (by
      have h : ∀ i, inner ℂ (v i) ((star Z * Z).1 (v i)) = ((‖Z.1 (v i)‖ ^ 2 : ℝ) : ℂ) := fun i =>
        by
        change inner ℂ _ ((star Z.1) (Z.1 _)) = _
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          inner_self_eq_norm_sq_to_K]; push_cast; rfl
      change c * ∑ i, inner ℂ (v i) ((star Z * Z).1 (v i)) = 0 at h0
      have hs : ∑ i : I, ‖Z.1 (v i)‖ ^ 2 = 0 := by
        have hr := congrArg Complex.re h0
        rw [show c * ∑ i : I, inner ℂ (v i) ((star Z * Z).1 (v i)) =
          (((Fintype.card I : ℝ)⁻¹ * ∑ i : I, ‖Z.1 (v i)‖ ^ 2 : ℝ) : ℂ) by
            simp_rw [h]; simp [c], Complex.ofReal_re, Complex.zero_re, mul_eq_zero] at hr
        exact hr.resolve_left hcpos.ne'
      have hv0 : ∀ j, Z.1 (v j) = 0 := fun j => norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp hs j (Finset.mem_univ j)))
      obtain ⟨hsl, hdec⟩ := matCross_decomp Z.2
      have hsl0 : ∀ i j p, mcSlice Z.1 i j p = 0 := fun i j p => grpVNA_sep (hsl i j p) (by
        obtain ⟨_, _, _, hi, _, _, hd⟩ := uAct_props (G := G)
        dsimp [mcSlice, autG]
        change uAct p.1 (mcProj i p (Z.1 (mcEmb j 1 ((star (uAct p.1)) (d1G G))))) = 0
        rw [hi, hd, hv0 j, map_zero, map_zero])
      conv_lhs => rw [hdec]
      simp [hsl0, mcDiag, autG])
    map_mul_comm X Y := by
      have hcs : ∀ {α : Type} (s : Finset α) (f : α → (grpVNA G).toStarSubalgebra),
          (∑ a ∈ s, f a).1 = ∑ a ∈ s, (f a).1 := fun s f => by
        classical
        induction s using Finset.induction_on with
        | empty => rfl
        | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
      have hexp : ∀ A B : (matCross I P).toStarSubalgebra,
          ∑ i : I, (grpTrace G).toFun
            ⟨mcSlice (A.1 * B.1) i i 1, (matCross_decomp ((matCross I P).mul_mem A.2 B.2)).1 i i 1⟩
              =
          ∑ i : I, ∑ j : I, ∑ p : P, (grpTrace G).toFun
            (⟨mcSlice A.1 i j p, (matCross_decomp A.2).1 i j p⟩ *
             ⟨autG p.1 (mcSlice B.1 j i p⁻¹), autG_mem_grpVNA _ ((matCross_decomp B.2).1 j i p⁻¹)⟩)
               :=
        fun A B => Finset.sum_congr rfl fun i _ => by
          have hval : (∑ j : I, ∑ p : P, (⟨mcSlice A.1 i j p, (matCross_decomp A.2).1 i j p⟩ *
              ⟨autG p.1 (mcSlice B.1 j i p⁻¹),
                autG_mem_grpVNA _ ((matCross_decomp B.2).1 j i p⁻¹)⟩ :
              (grpVNA G).toStarSubalgebra)).1 = mcSlice (A.1 * B.1) i i 1 := by
            rw [mcSlice_mul A.2 B.2 i i 1, hcs]
            exact Finset.sum_congr rfl fun j _ =>
              (hcs _ _).trans (Finset.sum_congr rfl fun p _ => by rw [mul_one]; rfl)
          rw [show (⟨mcSlice (A.1 * B.1) i i 1, _⟩ : (grpVNA G).toStarSubalgebra) = _ from
            Subtype.ext hval.symm, trace_sum]
          exact Finset.sum_congr rfl fun _ _ => trace_sum _ _ _
      change c * ∑ i, inner ℂ (v i) ((X * Y).1 (v i)) = c * ∑ i, inner ℂ (v i) ((Y * X).1 (v i))
      congr 1; simp_rw [hveq]; refine (hexp X Y).trans (Eq.trans ?_ (hexp Y X).symm)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [← Equiv.sum_comp (Equiv.inv P) (fun p : P => (grpTrace G).toFun
        (⟨mcSlice Y.1 j i p, (matCross_decomp Y.2).1 j i p⟩ *
         ⟨autG p.1 (mcSlice X.1 i j p⁻¹),
           autG_mem_grpVNA _ ((matCross_decomp X.2).1 i j p⁻¹)⟩))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [(grpTrace G).map_mul_comm, ← grpTrace_autG p.1⁻¹]
      refine congrArg (grpTrace G).toFun (Subtype.ext ?_)
      change autG p.1⁻¹ (autG p.1 _ * _) = mcSlice Y.1 j i p⁻¹ * autG p.1⁻¹ (mcSlice X.1 i j p⁻¹⁻¹)
      rw [(autG_props (G := G)).2.2.1, ← (autG_props (G := G)).2.1, inv_mul_cancel,
        (autG_props (G := G)).1, inv_inv]
    normal _ _ _ _ hl := (tendsto_finsetSum _ fun i _ =>
      ((continuous_const.inner continuous_id).tendsto _).comp (hl (v i))).const_mul c }

private theorem matCross_isII1Factor (I : Type) {G : Type} [Group G] [Finite G]
    (P : Subgroup G) [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P] [Nonempty I] :
    IsII1Factor (matCross I P) := by
  cases nonempty_fintype G; classical
  let i₀ : I := Classical.arbitrary I
  have hnfd : ¬ FiniteDimensional ℂ (matCross I P).toStarSubalgebra := by
    let τ (m : ℕ) : Gam G := ⟨Equiv.swap (2 * m, 1) (2 * m + 1, 1),
      ({(2 * m, (1 : G)), (2 * m + 1, 1)} : Finset _).finite_toSet.subset fun q hq => by
        by_contra h; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or] at h
        exact hq (Equiv.swap_apply_of_ne_of_ne h.1 h.2)⟩
    have hne : ∀ a b, a ≠ b → τ a ≠ τ b := fun a b h e => by
      have h1 := congrArg (fun σ : Gam G => (σ.1 (2 * a, 1)).1) e
      change (Equiv.swap (2 * a, (1 : G)) (2 * a + 1, 1) (2 * a, 1)).1 =
        (Equiv.swap (2 * b, (1 : G)) (2 * b + 1, 1) (2 * a, 1)).1 at h1
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne
        (fun e' => by have := congrArg Prod.fst e'; dsimp at this; omega)
        (fun e' => by have := congrArg Prod.fst e'; dsimp at this; omega)] at h1
      dsimp at h1; omega
    let f (m : ℕ) : (matCross I P).toStarSubalgebra :=
      ⟨mcDiag i₀ i₀ (lReg (τ m)), subset_vonNeumannGenerate _
        (Or.inl ⟨i₀, i₀, _, subset_vonNeumannGenerate _ ⟨τ m, rfl⟩, rfl⟩)⟩
    have hli : LinearIndependent ℂ f := linearIndependent_iff'.mpr fun s c hsc m hm => by
      have hev := congrArg (fun Z : (matCross I P).toStarSubalgebra =>
        (mcSlice Z.1 i₀ i₀ 1 (d1G G)) (τ m)) hsc
      have h1 : ∀ k, (mcSlice (f k).1 i₀ i₀ 1 (d1G G)) (τ m) = if k = m then 1 else 0 := fun k => by
        have hs : mcSlice (f k).1 i₀ i₀ 1 = lReg (τ k) := by
          simpa [f, mc_alg.2.2.2.2.1] using
            (mcSlice_eval (I := I) (P := P)).1 i₀ i₀ (lReg (τ k)) 1 i₀ i₀ 1
        rw [hs, d1G, lpS1_eq, lReg, lpShift_single, show Equiv.mulLeft (τ k) 1 = τ k from mul_one _,
          lp.single_apply, Pi.single_apply]
        by_cases hkm : k = m
        · simp [hkm]
        · rw [ite_eq_right hkm, ite_eq_right (hne k m hkm).symm]
      have hsm : mcSlice (∑ k ∈ s, c k • (f k).1) i₀ i₀ 1 =
          ∑ k ∈ s, c k • mcSlice (f k).1 i₀ i₀ 1 := by
        rw [mcSlice_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [mcSlice, autG]
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero] at hev
      rw [hsm, show mcSlice (0 : HMC I P →L[ℂ] _) i₀ i₀ 1 = 0 by simp [mcSlice, autG]] at hev
      simp only [sum_apply, smul_apply, zero_apply, lp.coeFn_sum, lp.coeFn_smul,
        lp.coeFn_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, h1, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq' s m, ite_eq_left hm] at hev
      exact hev
    exact fun _ =>
      let n := Module.finrank ℂ (matCross I P).toStarSubalgebra + 1
      have hle := (hli.comp (fun j : Fin n => j.1) Fin.val_injective).fintype_card_le_finrank
      by rw [Fintype.card_fin] at hle; omega
  refine ⟨⟨⟨⟨mcEmb i₀ 1 (d1G G), 0, fun h => zero_ne_one (α := ℂ) (by
      have := congrArg (fun f : HMC I P => f ((i₀, (1 : P)), (1 : Gam G))) h
      simpa [mcEmb, d1G, lpS1_eq] using this.symm)⟩⟩, fun Z hZ hZc => ?_⟩, hnfd, ⟨mcTrace I P⟩⟩
  obtain ⟨hsl, hdec⟩ := matCross_decomp hZ
  have hmemD : ∀ i j, ∀ x ∈ grpVNA G, mcDiag (I := I) (P := P) i j x ∈ matCross I P :=
    fun i j x hx => subset_vonNeumannGenerate _ (Or.inl ⟨i, j, x, hx, rfl⟩)
  have hsc : ∀ i j p, ∃ c : ℂ, mcSlice Z i j p = c • 1 ∧ (p ≠ 1 → c = 0) := fun i j p => by
    obtain ⟨c, hc, h0⟩ := grpVNA_intertwine (⊥ : Subgroup G) 1 p.1 (hsl i j p) fun y hy => by
      have hcm := (VonNeumannAlgebra.mem_commutant_iff.mp hZc) (∑ k : I, mcDiag k k y)
        ((matCross I P).toStarSubalgebra.sum_mem fun k _ => hmemD k k y hy.1)
      rw [autG_props.1, ← (mcSlice_diag_mul (fun _ : I => y) Z i j p).1,
        ← (mcSlice_diag_mul (fun _ : I => y) Z i j p).2, hcm.symm]
    exact ⟨c, hc, fun hp => h0 (fun e => hp (Subtype.ext (inv_eq_one.mp (by
        simpa [Subgroup.mem_bot] using e))))⟩
  choose c hc hc0 using hsc
  have hZ1 : Z = ∑ i : I, ∑ j : I, c i j 1 • mcDiag i j 1 := by
    rw [hdec]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single 1]
    · rw [hc, mc_alg.2.2.2.2.1, mul_one]; simp [mcDiag, autG, Finset.smul_sum]
    · intro p _ hp; rw [hc, hc0 i j p hp, zero_smul]; simp [mcDiag, autG]
    · intro h; exact absurd (Finset.mem_univ _) h
  let i₀ : I := Classical.arbitrary I
  have hcij : ∀ i j, c i j 1 = if i = j then c i₀ i₀ 1 else 0 := fun i j => by
    have hcm := (VonNeumannAlgebra.mem_commutant_iff.mp hZc) (mcDiag i₀ i 1)
      (hmemD i₀ i 1 (grpVNA G).one_mem)
    have e := congrArg (fun T => mcSlice T i₀ j 1) hcm
    rw [hZ1] at e
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc, mc_alg.1] at e
    have hsl_s : ∀ (f : I → I → HMC I P →L[ℂ] HMC I P),
        mcSlice (∑ a, ∑ b, f a b) i₀ j 1 = ∑ a, ∑ b, mcSlice (f a b) i₀ j 1 := fun f => by
      simp [mcSlice_sum]
    have hsl_1 : ∀ a b (z : ℂ), mcSlice (z • mcDiag (I := I) (P := P) a b 1) i₀ j 1 =
        if i₀ = a ∧ j = b then z • 1 else 0 := fun a b z => by
      have h0 : mcSlice (mcDiag (I := I) (P := P) a b 1) i₀ j 1 =
          if i₀ = a ∧ j = b then 1 else 0 := by
        have h1 := (mcSlice_eval (I := I) (G := G) (P := P)).1 a b (1 : HG G →L[ℂ] HG G) (1 : P) i₀
          j 1
        rw [(mc_alg (I := I) (G := G) (P := P)).2.2.2.2.1, mul_one] at h1
        exact h1.trans (if_congr (and_congr_right fun _ => and_iff_left rfl) rfl rfl)
      rw [mcSlice_smul, h0, smul_ite, smul_zero]
    rw [hsl_s, hsl_s] at e
    have lhs' : ∑ a : I, ∑ b : I,
        mcSlice (c a b 1 • (if b = i₀ then mcDiag (I := I) (P := P) a i (1 * 1) else 0))
        i₀ j 1 = if i = j then c i₀ i₀ 1 • 1 else 0 := by
      rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
      · rw [ite_eq_left rfl, mul_one, hsl_1]; simp only [true_and, eq_comm (a := j)]
      · intro b _ hb; rw [ite_eq_right hb]; simp [mcSlice, autG]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha; refine Finset.sum_eq_zero fun b _ => ?_
        split_ifs
        · rw [mul_one, hsl_1, ite_eq_right (fun h => ha h.1.symm)]
        · simp [mcSlice, autG]
      · intro h; exact absurd (Finset.mem_univ _) h
    have rhs' : ∑ a : I, ∑ b : I,
        mcSlice (c a b 1 • (if i = a then mcDiag (I := I) (P := P) i₀ b (1 * 1) else 0))
        i₀ j 1 = c i j 1 • 1 := by
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · rw [ite_eq_left rfl, mul_one, hsl_1, ite_eq_left ⟨rfl, rfl⟩]
      · intro b _ hb; rw [ite_eq_left rfl, mul_one, hsl_1, ite_eq_right (fun h => hb h.2.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha; refine Finset.sum_eq_zero fun b _ => by
          rw [ite_eq_right ha.symm]; simp [mcSlice, autG]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [lhs', rhs'] at e
    have h1 : (1 : HG G →L[ℂ] HG G) ≠ 0 := fun h => zero_ne_one (α := ℂ) (by
      simpa [d1G, lpS1_eq] using congrArg (fun T : HG G →L[ℂ] HG G => T (d1G G) (1 : Gam G)) h.symm)
    by_cases hij : i = j
    · rw [ite_eq_left hij] at e ⊢
      exact sub_eq_zero.mp ((smul_eq_zero.mp (by
          rw [sub_smul, sub_eq_zero]; exact e)).resolve_right h1)
    · rw [ite_eq_right hij] at e ⊢; exact (smul_eq_zero.mp e).resolve_right h1
  refine ⟨c i₀ i₀ 1, ?_⟩
  rw [hZ1, ← mc_alg.2.2.2.2.2.2, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]; · rw [hcij, ite_eq_left rfl]
  · intro j _ hj; rw [hcij, ite_eq_right hj.symm, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem center_sum_val {E β : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {R : VonNeumannAlgebra E}
    (s : Finset β) (f : β → Subalgebra.center ℂ R.toStarSubalgebra.toSubalgebra) :
    (∑ r ∈ s, f r).1.1 = ∑ r ∈ s, (f r).1.1 := by
  classical
  exact Finset.induction_on s rfl fun a s ha ih => by
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

private theorem center_finrank_eq {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {R : VonNeumannAlgebra E} [Fintype ι]
    (cb : ι → Subalgebra.center ℂ R.toStarSubalgebra.toSubalgebra)
    (hli : ∀ α : ι → ℂ, ∑ i, α i • (cb i).1.1 = 0 → ∀ i, α i = 0)
    (hsp : ∀ w : Subalgebra.center ℂ R.toStarSubalgebra.toSubalgebra,
      ∃ α : ι → ℂ, w.1.1 = ∑ i, α i • (cb i).1.1) :
    Module.finrank ℂ (Subalgebra.center ℂ R.toStarSubalgebra.toSubalgebra) = Fintype.card ι :=
  let C := Subalgebra.center ℂ R.toStarSubalgebra.toSubalgebra
  let _ : AddCommGroup C := C.toSubmodule.addCommGroup
  let _ : Module ℂ C := C.toSubmodule.module
  Module.finrank_eq_card_basis (Module.Basis.mk
    (Fintype.linearIndependent_iff.mpr fun α hα =>
      hli α ((center_sum_val Finset.univ (fun i => α i • cb i)).symm.trans
        (congrArg (fun w => w.1.1) hα)))
    fun w _ => by
      obtain ⟨α, hα⟩ := hsp w
      rw [show w = ∑ i, α i • cb i from Subtype.ext (Subtype.ext
        (hα.trans (center_sum_val Finset.univ fun i => α i • cb i).symm))]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

private theorem matCross_relComm_mem {I G : Type} [Group G] [Finite G]
    (H₀ P : Subgroup G) [DecidablePred (· ∈ H₀)] [Fintype I] [Fintype P]
    [DecidableEq I] [DecidableEq P] [Nonempty I] (g : I → G) (Z : HMC I P →L[ℂ] HMC I P) :
    Z ∈ vnaInter (matCross I P) (vonNeumannGenerate {T : HMC I P →L[ℂ] HMC I P |
      ∃ y ∈ fixVNA H₀, T = ∑ i : I, mcDiag i i (autG (g i) y)}).commutant ↔
    ∃ c : {t : I × I × P // (g t.1)⁻¹ * t.2.2.1 * g t.2.1 ∈ H₀} → ℂ,
      Z = ∑ t, c t • (mcDiag t.1.1 t.1.2.1 1 * mcGrp t.1.2.2) := by
  classical
  cases nonempty_fintype G
  classical
  let B := vonNeumannGenerate {T : HMC I P →L[ℂ] HMC I P |
    ∃ y ∈ fixVNA H₀, T = ∑ i : I, mcDiag i i (autG (g i) y)}
  let A := vnaInter (matCross I P) B.commutant
  let ok (i j : I) (p : P) : Prop := (g i)⁻¹ * p.1 * g j ∈ H₀
  let basis (t : {t : I × I × P // ok t.1 t.2.1 t.2.2}) : HMC I P →L[ℂ] HMC I P :=
    mcDiag t.1.1 t.1.2.1 1 * mcGrp t.1.2.2
  have hbA : ∀ t, basis t ∈ A := fun ⟨⟨i, j, p⟩, hok⟩ =>
    ⟨(matCross I P).mul_mem (subset_vonNeumannGenerate _ (Or.inl ⟨i, j, 1, (grpVNA G).one_mem,
      rfl⟩))
      (subset_vonNeumannGenerate _ (Or.inr ⟨p, rfl⟩)), by
      have hcb : ∀ y ∈ fixVNA H₀,
          basis ⟨(i, j, p), hok⟩ * (∑ k : I, mcDiag k k (autG (g k) y)) =
          (∑ k : I, mcDiag k k (autG (g k) y)) * basis ⟨(i, j, p), hok⟩ := fun y hy => by
        dsimp [basis]
        simp_rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc, mc_alg.1,
          mul_assoc (mcDiag i j 1), mc_alg.2.2.2.2.2.1, ← mul_assoc, mc_alg.1]
        rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
        · simp only [ite_true, mul_one, one_mul, ← autG_props.2.1]
          have he : autG (p.1 * g j) y = autG (g i) y := by
            have hf := congrArg (autG (g i)) (((mem_fixVNA_iff H₀ y).mp hy).2 _ hok)
            have hg : g i * ((g i)⁻¹ * p.1 * g j) = p.1 * g j := by
              rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
            rwa [← (autG_props (G := G)).2.1, hg] at hf
          rw [he]
        · intro k _ hk; rw [ite_eq_right hk, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hk; rw [ite_eq_right hk.symm, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact mem_comm_of_gen rfl (basis ⟨(i, j, p), hok⟩) fun _ ⟨y, hy, he⟩ => by
        subst he; exact ⟨hcb y hy, by
          simpa [star_sum, mc_alg.2.1, autG_props.2.2.2.1] using
            hcb (star y) ((fixVNA H₀).star_mem' hy)⟩⟩
  refine ⟨fun ⟨hZ, hZc⟩ => ?_, fun ⟨c, hc⟩ => hc ▸ A.toStarSubalgebra.sum_mem fun t _ =>
    A.toStarSubalgebra.smul_mem (hbA t) _⟩
  obtain ⟨hsl, hdec⟩ := matCross_decomp hZ
  have hok_iff : ∀ i j (p : P), (p.1 * g j)⁻¹ * g i ∈ H₀ ↔ ok i j p := fun i j p => by
    dsimp [ok]; rw [mul_inv_rev, mul_assoc]
    exact ⟨fun h => by simpa [mul_assoc] using H₀.inv_mem h,
           fun h => by simpa [mul_assoc] using H₀.inv_mem h⟩
  have hsc : ∀ i j p, ∃ c : ℂ, mcSlice Z i j p = c • 1 ∧ (¬ok i j p → c = 0) := fun i j p => by
    obtain ⟨c, hc, h0⟩ := grpVNA_intertwine H₀ (g i) (p.1 * g j) (hsl i j p) fun y hy => by
      have hcm := (VonNeumannAlgebra.mem_commutant_iff.mp hZc) _
        (subset_vonNeumannGenerate _ ⟨y, hy, rfl⟩)
      rw [← (mcSlice_diag_mul (fun k => autG (g k) y) Z i j p).1, autG_props.2.1,
        ← (mcSlice_diag_mul (fun k => autG (g k) y) Z i j p).2, hcm.symm]
    exact ⟨c, hc, fun hn => h0 (mt (hok_iff i j p).mp hn)⟩
  choose c hc hc0 using hsc
  refine ⟨fun t => c t.1.1 t.1.2.1 t.1.2.2, ?_⟩
  rw [hdec]; simp_rw [hc]
  have hsm_d : ∀ i j (z : ℂ) p, mcDiag (I := I) (P := P) i j (z • 1) * mcGrp p =
      z • (mcDiag i j 1 * mcGrp p) := fun _ _ _ _ => by
    simp [mcDiag, autG, Finset.smul_sum, Finset.sum_mul]
  simp_rw [hsm_d, ← Fintype.sum_prod_type']
  rw [← Finset.sum_filter_of_ne (p := fun t : I × I × P => ok t.1 t.2.1 t.2.2) fun t _ hne => by
    by_contra hn; exact hne (by rw [hc0 t.1 t.2.1 t.2.2 hn, zero_smul])]
  exact Finset.sum_subtype (Finset.univ.filter fun t : I × I × P => ok t.1 t.2.1 t.2.2)
    (fun _ => Finset.mem_filter_univ _)
    (fun t : I × I × P => c t.1 t.2.1 t.2.2 • (mcDiag t.1 t.2.1 1 * mcGrp t.2.2))

private theorem matCross_relComm_center_coeff {I G : Type} [Group G] [Finite G]
    (H₀ P : Subgroup G) [DecidablePred (· ∈ H₀)] [Fintype I] [Fintype P]
    [DecidableEq I] [DecidableEq P] (hPab : ∀ p q : P, p * q = q * p) (g : I → G)
    (c : {t : I × I × P // (g t.1)⁻¹ * t.2.2.1 * g t.2.1 ∈ H₀} → ℂ)
    (hcomm : ∀ s₀ : {t : I × I × P // (g t.1)⁻¹ * t.2.2.1 * g t.2.1 ∈ H₀},
      (mcDiag (I := I) (P := P) s₀.1.1 s₀.1.2.1 1 * mcGrp s₀.1.2.2) *
        (∑ s, c s • (mcDiag s.1.1 s.1.2.1 1 * mcGrp s.1.2.2)) =
      (∑ s, c s • (mcDiag s.1.1 s.1.2.1 1 * mcGrp s.1.2.2)) *
        (mcDiag s₀.1.1 s₀.1.2.1 1 * mcGrp s₀.1.2.2)) :
    (∀ t, t.1.1 ≠ t.1.2.1 → c t = 0) ∧
    (∀ i j p (hi : (g i)⁻¹ * p.1 * g i ∈ H₀) (hj : (g j)⁻¹ * p.1 * g j ∈ H₀),
      (∃ q : P, (g i)⁻¹ * q.1 * g j ∈ H₀) → c ⟨(i, i, p), hi⟩ = c ⟨(j, j, p), hj⟩) := by
  classical
  cases nonempty_fintype G
  classical
  let ok (i j : I) (p : P) : Prop := (g i)⁻¹ * p.1 * g j ∈ H₀
  have h1ne : (1 : HG G →L[ℂ] HG G) ≠ 0 := fun h => zero_ne_one (α := ℂ) (by
    simpa [d1G, lpS1_eq] using congrArg (fun T : HG G →L[ℂ] HG G => T (d1G G) (1 : Gam G)) h.symm)
  have hsm_inj : ∀ a b : ℂ, a • (1 : HG G →L[ℂ] HG G) = b • 1 → a = b := fun a b h =>
    sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact h)).resolve_right h1ne)
  have bmul : ∀ t₁ t₂ : {t : I × I × P // ok t.1 t.2.1 t.2.2},
      (mcDiag (I := I) (P := P) t₁.1.1 t₁.1.2.1 1 * mcGrp t₁.1.2.2) *
        (mcDiag t₂.1.1 t₂.1.2.1 1 * mcGrp t₂.1.2.2) =
      if t₁.1.2.1 = t₂.1.1 then
        mcDiag t₁.1.1 t₂.1.2.1 1 * mcGrp (t₁.1.2.2 * t₂.1.2.2) else 0 := fun t₁ t₂ => by
    rw [mul_assoc, ← mul_assoc (mcGrp _), mc_alg.2.2.2.2.2.1, autG_props.2.2.2.2,
      mul_assoc (mcDiag _ _ 1), mc_alg.2.2.1, ← mul_assoc, mc_alg.1, mul_one]
    by_cases h : t₁.1.2.1 = t₂.1.1 <;> simp [h]
  have hsl_c : ∀ (z : ℂ) (a b : I) (r : P) (i' j' : I) (p' : P),
      mcSlice (z • (mcDiag (I := I) (P := P) a b 1 * mcGrp r)) i' j' p' =
      if i' = a ∧ j' = b ∧ p' = r then z • 1 else 0 := fun z a b r i' j' p' => by
    rw [mcSlice_smul, (mcSlice_eval (I := I) (P := P)).1, smul_ite, smul_zero]
  have hdiag : ∀ t : {t : I × I × P // ok t.1 t.2.1 t.2.2}, t.1.1 ≠ t.1.2.1 → c t = 0 :=
    fun t hne => by
      let e0 : {s : I × I × P // ok s.1 s.2.1 s.2.2} := ⟨(t.1.1, t.1.1, 1), by
          simp [ok, H₀.one_mem]⟩
      have hc := congrArg (fun W => mcSlice W t.1.1 t.1.2.1 t.1.2.2) (hcomm e0)
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, bmul,
        mcSlice_sum] at hc
      rw [Finset.sum_eq_single t, Finset.sum_eq_zero] at hc
      · dsimp only [e0] at hc
        rw [ite_eq_left rfl, hsl_c, ite_eq_left ⟨rfl, rfl, (one_mul _).symm⟩] at hc
        exact hsm_inj _ _ (hc.trans (zero_smul ℂ 1).symm)
      · intro s _; dsimp only [e0]; by_cases h : s.1.2.1 = t.1.1
        · rw [ite_eq_left h, hsl_c, ite_eq_right (fun e => hne e.2.1.symm)]
        · rw [ite_eq_right h, smul_zero]; exact mcSlice_zero _ _ _
      · intro s _ hs; dsimp only [e0]; by_cases h : t.1.1 = s.1.1
        · rw [ite_eq_left h, hsl_c, ite_eq_right (fun e => hs (Subtype.ext (Prod.ext h.symm
            (Prod.ext e.2.1.symm ((one_mul s.1.2.2).symm.trans e.2.2.symm)))))]
        · rw [ite_eq_right h, smul_zero]; exact mcSlice_zero _ _ _
      · intro hm; exact absurd (Finset.mem_univ _) hm
  refine ⟨hdiag, fun i j p hi hj ⟨q, hq⟩ => ?_⟩
  let eq : {s : I × I × P // ok s.1 s.2.1 s.2.2} := ⟨(i, j, q), hq⟩
  have hc := congrArg (fun W => mcSlice W i j (q * p)) (hcomm eq)
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, bmul, mcSlice_sum] at hc
  rw [Finset.sum_eq_single ⟨(j, j, p), hj⟩, Finset.sum_eq_single ⟨(i, i, p), hi⟩] at hc
  · dsimp only [eq] at hc
    rw [ite_eq_left rfl, ite_eq_left rfl, hsl_c, hsl_c, ite_eq_left ⟨rfl, rfl, rfl⟩,
      ite_eq_left ⟨rfl, rfl, (hPab p q).symm⟩] at hc
    exact hsm_inj _ _ hc.symm
  · intro s _ hs; by_cases hd : s.1.1 = s.1.2.1
    · dsimp only [eq]; by_cases h : s.1.2.1 = i
      · rw [ite_eq_left h, hsl_c, ite_eq_right (fun e => hs (Subtype.ext (Prod.ext (hd.trans h)
          (Prod.ext h (mul_left_cancel ((hPab q s.1.2.2).trans e.2.2.symm))))))]
      · rw [ite_eq_right h, smul_zero]; exact mcSlice_zero _ _ _
    · rw [hdiag s hd, zero_smul]; exact mcSlice_zero _ _ _
  · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro s _ hs; by_cases hd : s.1.1 = s.1.2.1
    · dsimp only [eq]; by_cases h : j = s.1.1
      · rw [ite_eq_left h, hsl_c, ite_eq_right (fun e => hs (Subtype.ext (Prod.ext h.symm
          (Prod.ext e.2.1.symm (mul_left_cancel e.2.2.symm)))))]
      · rw [ite_eq_right h, smul_zero]; exact mcSlice_zero _ _ _
    · rw [hdiag s hd, zero_smul]; exact mcSlice_zero _ _ _
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem matCross_relComm_cb_comm {I G : Type} [Group G]
    (H₀ P : Subgroup G) [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P] [Nonempty I]
    (hPab : ∀ p q : P, p * q = q * p) (g : I → G)
    (hs : Setoid I) (hhs : ∀ i j, hs.r i j ↔ ∃ p : P, (g i)⁻¹ * p.1 * g j ∈ H₀)
    [Fintype {t : I × I × P // (g t.1)⁻¹ * t.2.2.1 * g t.2.1 ∈ H₀}]
    (qp : {qp : Quotient hs × P //
      ∀ i : I, @Quotient.mk' I hs i = qp.1 → (g i)⁻¹ * qp.2.1 * g i ∈ H₀})
    (cf : {t : I × I × P // (g t.1)⁻¹ * t.2.2.1 * g t.2.1 ∈ H₀} → ℂ)
    (hcf1 : ∀ t, t.1.1 = t.1.2.1 ∧ @Quotient.mk' I hs t.1.1 = qp.1.1 ∧ t.1.2.2 = qp.1.2 →
      cf t = 1)
    (hcf0 : ∀ t, ¬(t.1.1 = t.1.2.1 ∧ @Quotient.mk' I hs t.1.1 = qp.1.1 ∧ t.1.2.2 = qp.1.2) →
      cf t = 0)
    (s : {t : I × I × P // (g t.1)⁻¹ * t.2.2.1 * g t.2.1 ∈ H₀}) :
    let basis (t : {t : I × I × P // (g t.1)⁻¹ * t.2.2.1 * g t.2.1 ∈ H₀}) :
        HMC I P →L[ℂ] HMC I P :=
      mcDiag t.1.1 t.1.2.1 1 * mcGrp t.1.2.2
    basis s * (∑ t, cf t • basis t) = (∑ t, cf t • basis t) * basis s := by
  classical
  intro basis
  have bmul : ∀ t₁ t₂ : {t : I × I × P // (g t.1)⁻¹ * t.2.2.1 * g t.2.1 ∈ H₀},
      basis t₁ * basis t₂ = if t₁.1.2.1 = t₂.1.1 then
        mcDiag t₁.1.1 t₂.1.2.1 1 * mcGrp (t₁.1.2.2 * t₂.1.2.2) else 0 := fun t₁ t₂ => by
    dsimp [basis]; simp only [mul_assoc]; rw [← mul_assoc (mcGrp _), mc_alg.2.2.2.2.2.1,
      autG_props.2.2.2.2, mul_assoc (mcDiag _ _ 1), mc_alg.2.2.1, ← mul_assoc, mc_alg.1, mul_one]
    split_ifs <;> simp
  have hrel : @Quotient.mk' I hs s.1.1 = @Quotient.mk' I hs s.1.2.1 :=
    Quotient.sound ((hhs _ _).mpr ⟨s.1.2.2, s.2⟩)
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, bmul]
  by_cases hq : @Quotient.mk' I hs s.1.1 = qp.1.1
  · have hq2 : @Quotient.mk' I hs s.1.2.1 = qp.1.1 := hrel.symm.trans hq
    rw [Finset.sum_eq_single ⟨(s.1.2.1, s.1.2.1, qp.1.2), qp.2 _ hq2⟩,
        Finset.sum_eq_single ⟨(s.1.1, s.1.1, qp.1.2), qp.2 _ hq⟩]
    · rw [hcf1 ⟨(s.1.2.1, s.1.2.1, qp.1.2), qp.2 _ hq2⟩ ⟨rfl, hq2, rfl⟩,
        hcf1 ⟨(s.1.1, s.1.1, qp.1.2), qp.2 _ hq⟩ ⟨rfl, hq, rfl⟩,
        one_smul, one_smul, ite_eq_left rfl, ite_eq_left rfl, hPab]
    · intro t _ ht; by_cases h1 : t.1.1 = t.1.2.1 ∧
        @Quotient.mk' I hs t.1.1 = qp.1.1 ∧ t.1.2.2 = qp.1.2
      · rw [hcf1 t h1, one_smul, ite_eq_right fun h2 => ht (Subtype.ext
          (Prod.ext (h1.1.trans h2) (Prod.ext h2 h1.2.2)))]
      · rw [hcf0 t h1, zero_smul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro t _ ht; by_cases h1 : t.1.1 = t.1.2.1 ∧
        @Quotient.mk' I hs t.1.1 = qp.1.1 ∧ t.1.2.2 = qp.1.2
      · rw [hcf1 t h1, one_smul, ite_eq_right fun h2 => ht (Subtype.ext
          (Prod.ext h2.symm (Prod.ext (h1.1.symm.trans h2.symm) h1.2.2)))]
      · rw [hcf0 t h1, zero_smul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · have hq2 : @Quotient.mk' I hs s.1.2.1 ≠ qp.1.1 := fun e => hq (hrel.trans e)
    rw [Finset.sum_eq_zero fun t _ => by
        by_cases h1 : t.1.1 = t.1.2.1 ∧ @Quotient.mk' I hs t.1.1 = qp.1.1 ∧
            t.1.2.2 = qp.1.2
        · rw [hcf1 t h1, one_smul, ite_eq_right fun h2 => hq2 (by rw [h2]; exact h1.2.1)]
        · rw [hcf0 t h1, zero_smul],
      Finset.sum_eq_zero fun t _ => by
        by_cases h1 : t.1.1 = t.1.2.1 ∧ @Quotient.mk' I hs t.1.1 = qp.1.1 ∧
            t.1.2.2 = qp.1.2
        · rw [hcf1 t h1, one_smul,
            ite_eq_right fun h2 => hq (by rw [← h2, ← h1.1]; exact h1.2.1)]
        · rw [hcf0 t h1, zero_smul]]

private theorem matCross_relComm_center_span {I G : Type} [Group G]
    (H₀ P : Subgroup G) [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P] [Nonempty I]
    (hPab : ∀ p q : P, p * q = q * p) (g : I → G)
    (hs : Setoid I) (hhs : ∀ i j, hs.r i j ↔ ∃ p : P, (g i)⁻¹ * p.1 * g j ∈ H₀)
    [Fintype {t : I × I × P // (g t.1)⁻¹ * t.2.2.1 * g t.2.1 ∈ H₀}]
    [Fintype {qp : Quotient hs × P //
      ∀ i : I, @Quotient.mk' I hs i = qp.1 → (g i)⁻¹ * qp.2.1 * g i ∈ H₀}]
    (cf : {qp : Quotient hs × P //
      ∀ i : I, @Quotient.mk' I hs i = qp.1 → (g i)⁻¹ * qp.2.1 * g i ∈ H₀} →
      {t : I × I × P // (g t.1)⁻¹ * t.2.2.1 * g t.2.1 ∈ H₀} → ℂ)
    (hcf1 : ∀ qp t, t.1.1 = t.1.2.1 ∧ @Quotient.mk' I hs t.1.1 = qp.1.1 ∧ t.1.2.2 = qp.1.2 →
      cf qp t = 1)
    (hcf0 : ∀ qp t, ¬(t.1.1 = t.1.2.1 ∧ @Quotient.mk' I hs t.1.1 = qp.1.1 ∧ t.1.2.2 = qp.1.2) →
      cf qp t = 0)
    (c : {t : I × I × P // (g t.1)⁻¹ * t.2.2.1 * g t.2.1 ∈ H₀} → ℂ)
    (hdiag : ∀ t, t.1.1 ≠ t.1.2.1 → c t = 0)
    (hceq : ∀ i j p (hi : (g i)⁻¹ * p.1 * g i ∈ H₀) (hj : (g j)⁻¹ * p.1 * g j ∈ H₀),
      (∃ q : P, (g i)⁻¹ * q.1 * g j ∈ H₀) → c ⟨(i, i, p), hi⟩ = c ⟨(j, j, p), hj⟩) :
    let ok (i j : I) (p : P) : Prop := (g i)⁻¹ * p.1 * g j ∈ H₀
    let basis (t : {t : I × I × P // ok t.1 t.2.1 t.2.2}) : HMC I P →L[ℂ] HMC I P :=
      mcDiag t.1.1 t.1.2.1 1 * mcGrp t.1.2.2
    ∃ α : {qp : Quotient hs × P // ∀ i : I, @Quotient.mk' I hs i = qp.1 → ok i i qp.2} → ℂ,
      ∑ t, c t • basis t =
      ∑ qp : {qp : Quotient hs × P // ∀ i : I, @Quotient.mk' I hs i = qp.1 → ok i i qp.2},
        α qp • ∑ t, cf qp t • basis t := by
  intro ok basis
  let Idx := {qp : Quotient hs × P // ∀ i : I, @Quotient.mk' I hs i = qp.1 → ok i i qp.2}
  have hok_inv : ∀ i j p, (∃ q : P, (g i)⁻¹ * q.1 * g j ∈ H₀) → ok i i p → ok j j p :=
    fun i j p ⟨q, hq⟩ hi => by
      dsimp only [ok] at hi ⊢
      have hm := H₀.mul_mem (H₀.mul_mem (H₀.inv_mem hq) hi) hq
      have e1 : p.1 * (q.1 * g j) = q.1 * (p.1 * g j) := by
        rw [← mul_assoc, show p.1 * q.1 = q.1 * p.1 from congrArg Subtype.val (hPab p q),
          mul_assoc]
      have hg : ((g i)⁻¹ * q.1 * g j)⁻¹ * ((g i)⁻¹ * p.1 * g i) * ((g i)⁻¹ * q.1 * g j) =
          (g j)⁻¹ * p.1 * g j := by
        simp only [mul_inv_rev, inv_inv, mul_assoc]
        rw [mul_inv_cancel_left (g i), mul_inv_cancel_left (g i), e1, inv_mul_cancel_left]
      rwa [hg] at hm
  let α : Idx → ℂ := fun qp =>
    c ⟨((Quotient.exists_rep qp.1.1).choose, (Quotient.exists_rep qp.1.1).choose, qp.1.2),
      qp.2 _ (Quotient.exists_rep qp.1.1).choose_spec⟩
  have hsc_eq : ∀ t, ∑ qp : Idx, α qp * cf qp t = c t := fun t => by
    by_cases hd : t.1.1 = t.1.2.1
    · have hqp : ∀ i, @Quotient.mk' I hs i = @Quotient.mk' I hs t.1.1 → ok i i t.1.2.2 :=
        fun i hi => hok_inv t.1.1 i t.1.2.2 ((hhs _ _).mp (Quotient.exact hi.symm)) (hd ▸ t.2)
      let qp0 : Idx := ⟨(@Quotient.mk' I hs t.1.1, t.1.2.2), hqp⟩
      rw [Finset.sum_eq_single qp0]
      · rw [hcf1 qp0 t ⟨hd, rfl, rfl⟩, mul_one]
        have hch := (Quotient.exists_rep (@Quotient.mk' I hs t.1.1)).choose_spec
        exact (hceq _ t.1.1 t.1.2.2 _ (hd ▸ t.2) ((hhs _ _).mp (Quotient.exact hch))).trans
          (congrArg c (Subtype.ext (Prod.ext rfl (Prod.ext hd rfl))))
      · intro qp _ hne
        rw [hcf0 qp t fun h => hne (Subtype.ext (Prod.ext h.2.1.symm h.2.2.symm)), mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [hdiag t hd]; exact Finset.sum_eq_zero fun qp _ => by
        rw [hcf0 qp t fun h => hd h.1, mul_zero]
  exact ⟨α, (Finset.sum_congr rfl fun t _ => by rw [← hsc_eq t, Finset.sum_smul]).trans
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun qp _ =>
      (Finset.sum_congr rfl fun t _ => mul_smul (α qp) (cf qp t) (basis t)).trans
        Finset.smul_sum.symm))⟩

private theorem matCross_relComm_centerDim {I G : Type} [Group G] [Finite G]
    (H₀ P : Subgroup G) [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P] [Nonempty I]
    (hPab : ∀ p q : P, p * q = q * p) (g : I → G) :
    let B := vonNeumannGenerate {T : HMC I P →L[ℂ] HMC I P |
      ∃ y ∈ fixVNA H₀, T = ∑ i : I, mcDiag i i (autG (g i) y)}
    let rel (i j : I) : Prop := ∃ p : P, (g i)⁻¹ * p.1 * g j ∈ H₀
    (Fintype.card I = 1 → (∀ p : P, (g (Classical.arbitrary I))⁻¹ * p.1 *
        g (Classical.arbitrary I) ∈ H₀ → p = 1) →
      ∀ Z ∈ vnaInter (matCross I P) B.commutant, ∃ c : ℂ, Z = c • 1) ∧
    (∃ s : Setoid I,
      (∀ i j, s.r i j ↔ rel i j) ∧
      Module.finrank ℂ (Subalgebra.center ℂ
        (vnaInter (matCross I P) B.commutant).toStarSubalgebra.toSubalgebra) =
      @Fintype.card {qp : Quotient s × P //
        ∀ i : I, @Quotient.mk' I s i = qp.1 → (g i)⁻¹ * qp.2.1 * g i ∈ H₀}
        (Classical.choice (by classical exact ⟨inferInstance⟩))) := by
  classical
  cases nonempty_fintype G
  classical
  intro B rel
  let A := vnaInter (matCross I P) B.commutant
  let ok (i j : I) (p : P) : Prop := (g i)⁻¹ * p.1 * g j ∈ H₀
  let basis (t : {t : I × I × P // ok t.1 t.2.1 t.2.2}) : HMC I P →L[ℂ] HMC I P :=
    mcDiag t.1.1 t.1.2.1 1 * mcGrp t.1.2.2
  have hmemA : ∀ Z : HMC I P →L[ℂ] HMC I P, Z ∈ A ↔
      ∃ c : {t : I × I × P // ok t.1 t.2.1 t.2.2} → ℂ, Z = ∑ t, c t • basis t :=
    matCross_relComm_mem H₀ P g
  have h1ne : (1 : HG G →L[ℂ] HG G) ≠ 0 := fun h => zero_ne_one (α := ℂ) (by
    simpa [d1G, lpS1_eq] using congrArg (fun T : HG G →L[ℂ] HG G => T (d1G G) (1 : Gam G)) h.symm)
  have hcoeff : ∀ (c : {t : I × I × P // ok t.1 t.2.1 t.2.2} → ℂ) i j p,
      mcSlice (∑ t, c t • basis t) i j p =
      (if h : ok i j p then c ⟨(i, j, p), h⟩ else 0) • 1 := fun c i j p => by
    have : mcSlice (∑ t, c t • basis t) i j p = ∑ t, c t • mcSlice (basis t) i j p := by
      rw [mcSlice_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [mcSlice, autG]
    rw [this]; by_cases h : ok i j p
    · rw [dite_eq_left h, Finset.sum_eq_single ⟨(i, j, p), h⟩]
      · simp [basis, mcSlice_eval.1]
      · intro t _ ht; dsimp only [basis]; rw [mcSlice_eval.1, ite_eq_right (fun e => ht (Subtype.ext
          (Prod.ext e.1.symm (Prod.ext e.2.1.symm e.2.2.symm)))), smul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [dite_eq_right h, zero_smul]; refine Finset.sum_eq_zero fun t _ => ?_
      dsimp only [basis]; rw [mcSlice_eval.1,
        ite_eq_right (fun e => h (by rcases e with ⟨rfl, rfl, rfl⟩; exact t.2)), smul_zero]
  let hs : Setoid I :=
    { r := rel
      iseqv := ⟨fun i => ⟨1, by simp [H₀.one_mem]⟩,
        fun ⟨p, hp⟩ => ⟨p⁻¹, by
          have hi := H₀.inv_mem hp
          rwa [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc] at hi⟩,
        fun {a b c} ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p * q, by
          rw [Subgroup.coe_mul, show (g a)⁻¹ * (p.1 * q.1) * g c =
            (g a)⁻¹ * p.1 * g b * ((g b)⁻¹ * q.1 * g c) by simp [mul_assoc]]
          exact H₀.mul_mem hp hq⟩⟩ }
  refine ⟨fun h1 hint Z hZA => ?_, hs, fun _ _ => Iff.rfl, ?_⟩
  · obtain ⟨c, rfl⟩ := (hmemA Z).mp hZA
    let i₀ : I := Classical.arbitrary I
    have hi : ∀ i, i = i₀ := fun i => Fintype.card_le_one_iff.mp h1.le i i₀
    have h1ok : ok i₀ i₀ 1 := by simp [ok, H₀.one_mem]
    refine ⟨c ⟨(i₀, i₀, 1), h1ok⟩, ?_⟩
    rw [Finset.sum_eq_single ⟨(i₀, i₀, 1), h1ok⟩]
    · congr 1; dsimp [basis]; rw [mc_alg.2.2.2.2.1, mul_one, ← mc_alg.2.2.2.2.2.2,
        Finset.sum_eq_single i₀]; · intro i _ hne; exact absurd (hi i) hne
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rintro ⟨⟨i, j, p⟩, hok⟩ _ hne; exfalso; apply hne; apply Subtype.ext
      have hi' := hi i; have hj' := hi j; subst hi' hj'
      exact Prod.ext rfl (Prod.ext rfl (hint p hok))
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · let C := Subalgebra.center ℂ A.toStarSubalgebra.toSubalgebra
    let Idx := {qp : Quotient hs × P //
      ∀ i : I, @Quotient.mk' I hs i = qp.1 → ok i i qp.2}
    let cb : Idx → C := fun qp =>
      ⟨⟨∑ t : {t : I × I × P // ok t.1 t.2.1 t.2.2},
          (if t.1.1 = t.1.2.1 ∧ @Quotient.mk' I hs t.1.1 = qp.1.1 ∧ t.1.2.2 = qp.1.2
           then (1 : ℂ) else 0) • basis t, (hmemA _).mpr ⟨_, rfl⟩⟩,
        Subalgebra.mem_center_iff.mpr fun ⟨W, hWA⟩ => Subtype.ext (by
          obtain ⟨c, rfl⟩ := (hmemA W).mp hWA
          change (∑ s, c s • basis s) * _ = _ * ∑ s, c s • basis s
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by
            rw [smul_mul_assoc, mul_smul_comm,
              matCross_relComm_cb_comm H₀ P hPab g hs (fun _ _ => Iff.rfl) qp _
                (fun _ h => ite_eq_left h) (fun _ h => ite_eq_right h) s])⟩
    refine (center_finrank_eq cb (fun α hα qp => ?_) (fun ⟨⟨Z, hZA⟩, hZC⟩ => ?_)).trans
      (by congr 1; exact Subsingleton.elim _ _)
    · obtain ⟨i, hi⟩ := Quotient.exists_rep qp.1.1
      have h := congrArg (fun W => mcSlice W i i qp.1.2) hα
      have hcb_sl : ∀ r : Idx, mcSlice (cb r).1.1 i i qp.1.2 =
          if r = qp then 1 else 0 := fun r => by
        dsimp only [cb]; rw [hcoeff, dite_eq_left (qp.2 i hi)]
        by_cases hr : r = qp
        · subst hr; rw [ite_eq_left ⟨rfl, hi, rfl⟩, ite_eq_left rfl, one_smul]
        · rw [ite_eq_right hr, ite_eq_right fun h2 => hr (Subtype.ext
            (Prod.ext (h2.2.1.symm.trans hi) h2.2.2.symm)), zero_smul]
      rw [mcSlice_sum, mcSlice_zero, Finset.sum_eq_single qp] at h
      · rw [mcSlice_smul, hcb_sl qp, ite_eq_left rfl] at h
        exact (smul_eq_zero.mp h).resolve_right h1ne
      · intro r _ hr; rw [mcSlice_smul, hcb_sl r, ite_eq_right hr, smul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · obtain ⟨c, rfl⟩ := (hmemA Z).mp hZA
      obtain ⟨hdiag, hceq⟩ := matCross_relComm_center_coeff H₀ P hPab g c fun s₀ =>
        congrArg Subtype.val ((Subalgebra.mem_center_iff.mp hZC)
          ⟨basis s₀, (hmemA _).mpr ⟨fun s => if s = s₀ then 1 else 0, by
            rw [Finset.sum_eq_single s₀
              (fun s _ hne => by dsimp only; rw [ite_eq_right hne, zero_smul])
              (fun hm => absurd (Finset.mem_univ _) hm)]
            dsimp only; rw [ite_eq_left rfl, one_smul]⟩⟩)
      exact matCross_relComm_center_span H₀ P hPab g hs (fun _ _ => Iff.rfl) _
        (fun _ _ h => ite_eq_left h) (fun _ _ h => ite_eq_right h) c hdiag hceq

private noncomputable def stepHom {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (P Q : Subgroup G) [Fintype P] [Fintype Q] :
    (matCross I P).toStarSubalgebra →⋆ₐ[ℂ] (matCross (I × P) Q).toStarSubalgebra where
  toFun Z := ⟨∑ i : I, ∑ j : I, ∑ p : P, ∑ q : P,
    mcDiag (i, q) (j, q * p) (autG q.1 (mcSlice Z.1 i j p)),
    (matCross (I × P) Q).toStarSubalgebra.sum_mem fun _ _ =>
      (matCross (I × P) Q).toStarSubalgebra.sum_mem fun _ _ =>
        (matCross (I × P) Q).toStarSubalgebra.sum_mem fun _ _ =>
          (matCross (I × P) Q).toStarSubalgebra.sum_mem fun _ _ =>
            subset_vonNeumannGenerate _ (Or.inl ⟨_, _, _,
              autG_mem_grpVNA _ ((matCross_decomp Z.2).1 _ _ _), rfl⟩)⟩
  map_one' := Subtype.ext (by
    change ∑ i : I, ∑ j : I, ∑ p : P, ∑ q : P,
      mcDiag (i, q) (j, q * p) (autG q.1 (mcSlice (1 : HMC I P →L[ℂ] HMC I P) i j p)) = 1
    simp_rw [(mcSlice_eval (G := G) (I := I) (P := P)).2]
    rw [← (mc_alg (I := I × P) (P := Q)).2.2.2.2.2.2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i, Finset.sum_eq_single 1]
    · simp [autG_props.2.2.2.2]
    · intro p _ hp; simp [hp, mcDiag, autG]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj; simp [hj.symm, mcDiag, autG]
    · intro h; exact absurd (Finset.mem_univ _) h)
  map_zero' := Subtype.ext (by
    change ∑ i : I, _ = (0 : HMC (I × P) Q →L[ℂ] _); simp [mcSlice, mcDiag, autG])
  map_add' X Y := Subtype.ext (by
    change ∑ i : I, _ = (∑ i : I, _) + ∑ i : I, _
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        simp [mcSlice, mcDiag, autG, mul_add, add_mul, Finset.sum_add_distrib])
  commutes' z := Subtype.ext (by
    simp_rw [Algebra.algebraMap_eq_smul_one]
    change ∑ i : I, _ = z • (1 : HMC (I × P) Q →L[ℂ] _)
    have hsm : ∀ i j p, mcSlice (z • (1 : HMC I P →L[ℂ] _)) i j p =
        z • mcSlice (1 : HMC I P →L[ℂ] _) i j p := fun _ _ _ => by
      exact mcSlice_smul _ _ _ _ _
    simp_rw [SetLike.val_smul, OneMemClass.coe_one, hsm, mcSlice_eval.2]
    rw [← mc_alg.2.2.2.2.2.2, Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i, Finset.sum_eq_single 1, Finset.smul_sum]
    · exact Finset.sum_congr rfl fun _ _ => by
        simp [mcDiag, autG, ((uAct_props (G := G)).2.2.1 _).1, Finset.smul_sum]
    · intro p _ hp; simp [hp, mcDiag, autG]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj; simp [hj.symm, mcDiag, autG]
    · intro h; exact absurd (Finset.mem_univ _) h)
  map_mul' X Y := Subtype.ext (by
    change ∑ i : I, _ = (∑ i : I, _) * ∑ i : I, _
    have hs : ∀ {α : Type} (s : Finset α) (f : α → HMC I P →L[ℂ] HMC I P) i l r,
        mcSlice (∑ a ∈ s, f a) i l r = ∑ a ∈ s, mcSlice (f a) i l r := fun _ _ _ _ _ => by
      exact mcSlice_sum _ _ _ _ _
    have hbas : ∀ i₁ j₁ p₁ x₁ i₂ j₂ p₂ x₂,
        (∑ q₁ : P, mcDiag (I := I × P) (P := Q) (i₁, q₁) (j₁, q₁ * p₁) (autG q₁.1 x₁)) *
        (∑ q₂ : P, mcDiag (i₂, q₂) (j₂, q₂ * p₂) (autG q₂.1 x₂)) =
        if j₁ = i₂ then ∑ q₁ : P, mcDiag (i₁, q₁) (j₂, q₁ * (p₁ * p₂))
          (autG q₁.1 (x₁ * autG p₁.1 x₂)) else 0 := fun i₁ j₁ p₁ x₁ i₂ j₂ p₂ x₂ => by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mc_alg.1]
      by_cases h : j₁ = i₂
      · subst h; rw [ite_eq_left rfl]; refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.sum_eq_single (q₁ * p₁)]
        · simp [mul_assoc, autG_props.2.2.1, autG_props.2.1]
        · intro q₂ _ hq; rw [ite_eq_right (by simp [hq.symm])]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [ite_eq_right h]; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          ite_eq_right (by simp [h])
    have hd_sum : ∀ {α : Type} (a b : I × P) (s : Finset α) (f : α → HG G →L[ℂ] HG G),
        mcDiag (I := I × P) (P := Q) a b (∑ x ∈ s, f x) = ∑ x ∈ s, mcDiag a b (f x) :=
      fun _ _ _ _ => by
        simp only [mcDiag, autG, clm_sum_comp, clm_comp_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_comm
    let B : I → I → P → (HG G →L[ℂ] HG G) → (HMC (I × P) Q →L[ℂ] HMC (I × P) Q) :=
      fun i j p x => ∑ q : P, mcDiag (i, q) (j, q * p) (autG q.1 x)
    change (∑ i : I, ∑ l : I, ∑ r : P, B i l r (mcSlice (X.1 * Y.1) i l r)) =
      (∑ i : I, ∑ j : I, ∑ p : P, B i j p (mcSlice X.1 i j p)) *
      (∑ k : I, ∑ l : I, ∑ s : P, B k l s (mcSlice Y.1 k l s))
    have hBsum : ∀ {α : Type} i l r (s : Finset α) (f : α → HG G →L[ℂ] HG G),
        B i l r (∑ x ∈ s, f x) = ∑ x ∈ s, B i l r (f x) := fun i l r s f => by
      dsimp [B]
      have ha : ∀ q : P, autG q.1 (∑ x ∈ s, f x) = ∑ x ∈ s, autG q.1 (f x) := fun q => by
        dsimp only [autG]; rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [ha, hd_sum]; exact Finset.sum_comm
    have hBmul : ∀ i₁ j₁ p₁ x₁ i₂ j₂ p₂ x₂, B i₁ j₁ p₁ x₁ * B i₂ j₂ p₂ x₂ =
        if j₁ = i₂ then B i₁ j₂ (p₁ * p₂) (x₁ * autG p₁.1 x₂) else 0 := hbas
    simp_rw [mcSlice_mul X.2 Y.2, hBsum, Finset.sum_mul, Finset.mul_sum, hBmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsw : ∀ (f : I → P → I → P → HMC (I × P) Q →L[ℂ] HMC (I × P) Q),
        (∑ l, ∑ r, ∑ j, ∑ p, f l r j p) = ∑ j, ∑ p, ∑ l, ∑ r, f l r j p := fun f => by
      calc (∑ l, ∑ r, ∑ j, ∑ p, f l r j p)
          = ∑ l, ∑ j, ∑ r, ∑ p, f l r j p := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j, ∑ l, ∑ r, ∑ p, f l r j p := Finset.sum_comm
        _ = ∑ j, ∑ l, ∑ p, ∑ r, f l r j p := Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j, ∑ p, ∑ l, ∑ r, f l r j p := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => Eq.symm ?_
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun l _ => ?_
      simp only [↓reduceIte]
      exact (Finset.sum_congr rfl fun x _ => by
        change B i l (p * x) (mcSlice X.1 i j p * autG p.1 (mcSlice Y.1 j l x)) =
          B i l (p * x) (mcSlice X.1 i j p * autG p.1 (mcSlice Y.1 j l (p⁻¹ * (p * x))))
        rw [inv_mul_cancel_left]).trans (Equiv.sum_comp (Equiv.mulLeft p)
          fun r => B i l r (mcSlice X.1 i j p * autG p.1 (mcSlice Y.1 j l (p⁻¹ * r))))
    · intro k _ hk; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        ite_eq_right hk.symm
    · intro hm; exact absurd (Finset.mem_univ _) hm)
  map_star' Z := Subtype.ext (by
    change ∑ i : I, _ = star (∑ i : I, _)
    have hst_sl : ∀ i j p, mcSlice (star Z.1) i j p =
        autG p.1 (star (mcSlice Z.1 j i p⁻¹)) := fun i j p => by
      conv_lhs => rw [(matCross_decomp Z.2).2]
      have ha := mc_alg (G := G) (I := I) (P := P)
      simp_rw [star_sum, star_mul, ha.2.2.2.1, ha.2.1, ha.2.2.2.2.2.1, mcSlice_sum]
      exact (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun q _ => (mcSlice_eval (G := G) (I := I) (P :=
          P)).1 s r _ q⁻¹ i j p).trans (by
      rw [Finset.sum_eq_single j, Finset.sum_eq_single i, Finset.sum_eq_single p⁻¹]
      · rw [ite_eq_left ⟨rfl, rfl, (inv_inv p).symm⟩, inv_inv]
      · intro r _ hr; exact ite_eq_right fun e => hr (inv_eq_iff_eq_inv.mp e.2.2.symm)
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro k _ hk; exact Finset.sum_eq_zero fun _ _ => ite_eq_right (by simp [hk.symm])
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro k _ hk; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          ite_eq_right (by simp [hk.symm])
      · intro hm; exact absurd (Finset.mem_univ _) hm)
    have hap := autG_props (G := G)
    simp_rw [star_sum, (mc_alg (G := G) (I := I × P) (P := Q)).2.1]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ =>
        (Equiv.sum_comp (Equiv.inv P) _).symm.trans (Finset.sum_congr rfl fun p _ =>
          (Equiv.sum_comp (Equiv.mulRight p) _).symm.trans (Finset.sum_congr rfl fun q _ => by
            rw [show (Equiv.inv P) p = p⁻¹ from rfl, show (star Z).1 = star Z.1 from rfl,
              hst_sl j i p⁻¹, inv_inv, ← hap.2.1, hap.2.2.2.1]
            simp [mul_assoc])))

private theorem mcTrace_eq_slice {G : Type} [Group G] [Finite G] [DecidableEq G]
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (P : Subgroup G) [Fintype P]
    (W : (matCross I P).toStarSubalgebra) :
    (mcTrace I P).toFun W = (Fintype.card I : ℂ)⁻¹ * ∑ j : I,
      (grpTrace G).toFun ⟨mcSlice W.1 j j 1, (matCross_decomp W.2).1 j j 1⟩ := by
  cases nonempty_fintype G
  change _ * ∑ j, inner ℂ _ _ = _ * ∑ j, inner ℂ (d1G G) (mcSlice W.1 j j 1 (d1G G))
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [mcSlice]; rw [autG_props.1]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← (mcEmb_proj (I := I) (P := P)).1, ContinuousLinearMap.adjoint_inner_right]

private theorem mcSlice_stepHom {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (P Q : Subgroup G) [Fintype P] [Fintype Q]
    (X : (matCross I P).toStarSubalgebra) (a b : I × P) (r : Q) :
    mcSlice (stepHom P Q X).1 a b r =
    if r = 1 then autG a.2.1 (mcSlice X.1 a.1 b.1 (a.2⁻¹ * b.2)) else 0 := by
  dsimp [stepHom]
  have hs : ∀ {α : Type} (s : Finset α) (f : α → HMC (I × P) Q →L[ℂ] _),
      mcSlice (∑ x ∈ s, f x) a b r = ∑ x ∈ s, mcSlice (f x) a b r := fun _ _ => by
    exact mcSlice_sum _ _ _ _ _
  have h1 : ∀ c d x, mcSlice (mcDiag (I := I × P) (P := Q) c d x) a b r =
      if a = c ∧ b = d ∧ r = 1 then x else 0 := fun c d x => by
    simpa [mc_alg.2.2.2.2.1] using mcSlice_eval.1 c d x (1 : Q) a b r
  simp_rw [hs, h1]
  rw [Finset.sum_eq_single a.1, Finset.sum_eq_single b.1,
      Finset.sum_eq_single (a.2⁻¹ * b.2), Finset.sum_eq_single a.2]
  · by_cases hr : r = 1 <;> simp [hr]
  · intro q _ hq; exact ite_eq_right fun e => hq (Prod.mk.inj e.1).2.symm
  · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro p _ hp; exact Finset.sum_eq_zero fun q _ => ite_eq_right fun e => hp (by
      rw [(Prod.mk.inj e.1).2, (Prod.mk.inj e.2.1).2, inv_mul_cancel_left])
  · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro j _ hj; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      ite_eq_right fun e => hj (Prod.mk.inj e.2.1).1.symm
  · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro i _ hi; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => ite_eq_right fun e => hi (Prod.mk.inj e.1).1.symm
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem stepHom_basis {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (P Q : Subgroup G) [Fintype P] [Fintype Q]
    (a b : I) (x : HG G →L[ℂ] HG G) (hx : x ∈ grpVNA G) (p : P) :
    (stepHom (I := I) P Q ⟨mcDiag a b x * mcGrp p, (matCross I P).mul_mem
      (subset_vonNeumannGenerate _ (Or.inl ⟨a, b, x, hx, rfl⟩))
      (subset_vonNeumannGenerate _ (Or.inr ⟨p, rfl⟩))⟩).1 =
    ∑ q : P, mcDiag (a, q) (b, q * p) (autG q.1 x) := by
  dsimp [stepHom]; simp_rw [mcSlice_eval.1]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b, Finset.sum_eq_single p]
  · simp
  · intro r _ hr; simp [hr, mcDiag, autG]
  · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro c _ hc; simp [hc, mcDiag, autG]
  · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro c _ hc; simp [hc, mcDiag, autG]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem stepHom_trace {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (P Q : Subgroup G) [Fintype P] [Fintype Q]
    (Z : (matCross I P).toStarSubalgebra) :
    (mcTrace (I × P) Q).toFun (stepHom P Q Z) = (mcTrace I P).toFun Z := by
  rw [mcTrace_eq_slice, mcTrace_eq_slice, Fintype.card_prod, Nat.cast_mul, mul_inv,
    Fintype.sum_prod_type]
  have hrow : ∀ i : I, ∑ q : P, (grpTrace G).toFun ⟨mcSlice (stepHom P Q Z).1 (i, q) (i, q) 1,
      (matCross_decomp (stepHom P Q Z).2).1 (i, q) (i, q) 1⟩ =
      (Fintype.card P : ℂ) * (grpTrace G).toFun ⟨mcSlice Z.1 i i 1,
        (matCross_decomp Z.2).1 i i 1⟩ := fun i => by
    have h1 : ∀ q : P, (grpTrace G).toFun ⟨mcSlice (stepHom P Q Z).1 (i, q) (i, q) 1,
        (matCross_decomp (stepHom P Q Z).2).1 (i, q) (i, q) 1⟩ =
        (grpTrace G).toFun ⟨mcSlice Z.1 i i 1, (matCross_decomp Z.2).1 i i 1⟩ := fun q => by
      have he : (⟨mcSlice (stepHom P Q Z).1 (i, q) (i, q) 1,
          (matCross_decomp (stepHom P Q Z).2).1 (i, q) (i, q) 1⟩ : (grpVNA G).toStarSubalgebra) =
          ⟨autG q.1 (mcSlice Z.1 i i 1), autG_mem_grpVNA _ ((matCross_decomp Z.2).1 i i 1)⟩ :=
        Subtype.ext (by
          change mcSlice (stepHom P Q Z).1 (i, q) (i, q) 1 = autG q.1 (mcSlice Z.1 i i 1)
          rw [mcSlice_stepHom, ite_eq_left rfl, inv_mul_cancel])
      rw [he]; exact grpTrace_autG q.1 ⟨mcSlice Z.1 i i 1, (matCross_decomp Z.2).1 i i 1⟩
    simp_rw [h1]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hrow, ← Finset.mul_sum]
  have hp : (Fintype.card P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, mul_assoc (Fintype.card I : ℂ)⁻¹, inv_mul_cancel₀ hp, mul_one]

private noncomputable def stepImg {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (P Q : Subgroup G) [Fintype P] [Fintype Q] :
    VonNeumannAlgebra (HMC (I × P) Q) :=
  vonNeumannGenerate (Set.range fun Z => (stepHom (I := I) P Q Z).1)

private theorem stepImg_le {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (P Q : Subgroup G) [Fintype P] [Fintype Q] :
    stepImg (I := I) P Q ≤ matCross (I × P) Q :=
  vonNeumannGenerate_le_iff.mpr fun _ ⟨Z, hZ⟩ => hZ ▸ (stepHom P Q Z).2

private noncomputable def starAlgHom_cod {E₁ E₂ : Type}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {R₁ : VonNeumannAlgebra E₁} {R₂ R₃ : VonNeumannAlgebra E₂}
    (φ : R₁.toStarSubalgebra →⋆ₐ[ℂ] R₃.toStarSubalgebra) (hm : ∀ x, (φ x).1 ∈ R₂) :
    R₁.toStarSubalgebra →⋆ₐ[ℂ] R₂.toStarSubalgebra where
  toFun x := ⟨(φ x).1, hm x⟩
  map_one' := Subtype.ext (show (φ 1).1 = 1 from congrArg Subtype.val (map_one φ))
  map_mul' a b := Subtype.ext (show (φ (a * b)).1 = (φ a).1 * (φ b).1 from
    congrArg Subtype.val (map_mul φ a b))
  map_zero' := Subtype.ext (show (φ 0).1 = 0 from congrArg Subtype.val (map_zero φ))
  map_add' a b := Subtype.ext (show (φ (a + b)).1 = (φ a).1 + (φ b).1 from
    congrArg Subtype.val (map_add φ a b))
  commutes' z := Subtype.ext (by
    change (φ (algebraMap ℂ _ z)).1 = z • 1
    rw [AlgHomClass.commutes φ z, Algebra.algebraMap_eq_smul_one]; rfl)
  map_star' a := Subtype.ext (show (φ (star a)).1 = star (φ a).1 from
    congrArg Subtype.val (map_star φ a))

private theorem mcSlice_d1_sq_le {G J : Type} [Group G] [Finite G] [DecidableEq G]
    [Fintype J] [DecidableEq J] [Nonempty J] (Q : Subgroup G) [Fintype Q]
    (D : (matCross J Q).toStarSubalgebra) (a b : J) (r : Q) :
    ‖mcSlice D.1 a b r (d1G G)‖ ^ 2 ≤
    (Fintype.card J : ℝ) * ((mcTrace J Q).toFun (star D * D)).re := by
  cases nonempty_fintype G
  have hu : ∀ g (f : HG G), ‖uAct g f‖ = ‖f‖ := fun g f =>
    le_antisymm (le_of_sq_le_sq (by
      rw [← inner_self_re_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, ← clm_mul_apply,
        ((uAct_props (G := G)).2.2.1 g).2, one_apply_eq_self, inner_self_re_eq_norm_sq])
      (norm_nonneg f)) (le_of_sq_le_sq (by
      rw [← inner_self_re_eq_norm_sq (uAct g f), ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, ← clm_mul_apply,
        ((uAct_props (G := G)).2.2.1 g).2, one_apply_eq_self, inner_self_re_eq_norm_sq])
      (norm_nonneg _))
  dsimp [mcSlice, autG]
  rw [show (uAct r.1 * ((mcProj a r).comp (D.1.comp (mcEmb b 1))) * star (uAct r.1)) (d1G G) =
    uAct r.1 (mcProj a r (D.1 (mcEmb b 1 (d1G G)))) by
      simp only [clm_mul_apply, ContinuousLinearMap.comp_apply, (uAct_props (G := G)).2.2.2.1,
        (uAct_props (G := G)).2.2.2.2.2.2], hu]
  let ξ := D.1 (mcEmb b 1 (d1G G))
  have hsumξ : Summable fun t => ‖ξ t‖ ^ 2 := by
    simpa using (lp.memℓp ξ).summable (by norm_num)
  have hp : ‖mcProj a r ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    rw [lp2_norm_sq, lp2_norm_sq]
    exact Summable.tsum_le_tsum_of_inj (fun σ => ((a, r), σ)) (fun _ _ h => (Prod.mk.inj h).2)
      (fun _ _ => sq_nonneg _) (fun _ => le_rfl)
      (hsumξ.comp_injective fun _ _ h => (Prod.mk.inj h).2) hsumξ
  have htr : ((mcTrace J Q).toFun (star D * D)).re =
      (Fintype.card J : ℝ)⁻¹ * ∑ c : J, ‖D.1 (mcEmb c 1 (d1G G))‖ ^ 2 := by
    have h1 : ∀ c : J, inner ℂ (mcEmb c 1 (d1G G)) ((star D * D).1 (mcEmb c 1 (d1G G))) =
        ((‖D.1 (mcEmb c 1 (d1G G))‖ ^ 2 : ℝ) : ℂ) := fun c => by
      change inner ℂ _ ((star D.1) (D.1 _)) = _
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]; push_cast; rfl
    change ((Fintype.card J : ℂ)⁻¹ * ∑ c, inner ℂ _ _).re = _
    simp_rw [h1]
    rw [show (Fintype.card J : ℂ)⁻¹ * ∑ c : J, ((‖D.1 (mcEmb c 1 (d1G G))‖ ^ 2 : ℝ) : ℂ) =
      (((Fintype.card J : ℝ)⁻¹ * ∑ c : J, ‖D.1 (mcEmb c 1 (d1G G))‖ ^ 2 : ℝ) : ℂ) by
        push_cast; rfl, Complex.ofReal_re]
  rw [htr, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  exact hp.trans (Finset.single_le_sum (f := fun c : J => ‖D.1 (mcEmb c 1 (d1G G))‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ b))

private noncomputable def rangeStarSubalg {E₁ E₂ : Type}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {R₁ : VonNeumannAlgebra E₁} {R₂ : VonNeumannAlgebra E₂}
    (φ : R₁.toStarSubalgebra →⋆ₐ[ℂ] R₂.toStarSubalgebra) :
    StarSubalgebra ℂ (E₂ →L[ℂ] E₂) where
  carrier := Set.range fun x => (φ x).1
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, congrArg Subtype.val (map_mul φ a b)⟩
  one_mem' := ⟨1, congrArg Subtype.val (map_one φ)⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, congrArg Subtype.val (map_add φ a b)⟩
  zero_mem' := ⟨0, congrArg Subtype.val (map_zero φ)⟩
  algebraMap_mem' z := ⟨algebraMap ℂ _ z, by
    change (φ (algebraMap ℂ _ z)).1 = algebraMap ℂ _ z
    rw [AlgHomClass.commutes φ z, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl⟩
  star_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨star a, congrArg Subtype.val (map_star φ a)⟩

private theorem mcSlice_mk_sum {G I : Type} [Group G] [Finite G] [DecidableEq G]
    [Fintype I] [DecidableEq I] [Nonempty I] (P : Subgroup G) [Fintype P]
    (f : I → I → P → HG G →L[ℂ] HG G) (hf : ∀ i j p, f i j p ∈ grpVNA G) (i j : I) (p : P) :
    mcSlice (∑ i' : I, ∑ j' : I, ∑ p' : P, mcDiag i' j' (f i' j' p') * mcGrp p') i j p =
    f i j p := by
  cases nonempty_fintype G
  simp_rw [mcSlice_sum]
  refine (Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ =>
    Finset.sum_congr rfl fun p' _ =>
      (mcSlice_eval (G := G) (I := I) (P := P)).1 i' j' (f i' j' p') p' i j p).trans ?_
  have _ := hf
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j, Finset.sum_eq_single p]
  · simp
  · intro p' _ hp; exact ite_eq_right fun e => hp e.2.2.symm
  · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro j' _ hj; exact Finset.sum_eq_zero fun _ _ => ite_eq_right fun e => hj e.2.1.symm
  · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro i' _ hi; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      ite_eq_right fun e => hi e.1.symm
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem mcSlice_tendsto_of_L2 {G J : Type} [Group G] [Finite G] [DecidableEq G]
    [Fintype J] [DecidableEq J] [Nonempty J] (Q : Subgroup G) [Fintype Q]
    (W : (matCross J Q).toStarSubalgebra) (u : ℕ → (matCross J Q).toStarSubalgebra)
    (hu : ∀ n, ((mcTrace J Q).toFun (star (W - u n) * (W - u n))).re < ((1 / 2 : ℝ) ^ n) ^ 2)
    (a b : J) (r : Q) :
    Filter.Tendsto (fun n => mcSlice (u n).1 a b r (d1G G))
      Filter.atTop (nhds (mcSlice W.1 a b r (d1G G))) :=
  Metric.tendsto_nhds.mpr fun ε hε => by
    cases nonempty_fintype G
    have ht : Filter.Tendsto (fun n : ℕ => (Fintype.card J : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2)
        Filter.atTop (nhds 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).pow 2).const_mul (Fintype.card J : ℝ)
    filter_upwards [Metric.tendsto_nhds.mp ht (ε ^ 2) (sq_pos_of_pos hε)] with n hn
    have hneg : mcSlice (u n).1 a b r (d1G G) - mcSlice W.1 a b r (d1G G) =
        -(mcSlice (W.1 - (u n).1) a b r (d1G G)) := by simp [mcSlice, autG, mul_sub, sub_mul]
    rw [dist_eq_norm, hneg, norm_neg]
    have hb : ‖mcSlice (W.1 - (u n).1) a b r (d1G G)‖ ^ 2 <
        (Fintype.card J : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2 :=
      (mcSlice_d1_sq_le Q (W - u n) a b r).trans_lt
        (mul_lt_mul_of_pos_left (hu n) (Nat.cast_pos.mpr Fintype.card_pos))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
    nlinarith [norm_nonneg (mcSlice (W.1 - (u n).1) a b r (d1G G))]

private theorem stepHom_surj {G I : Type} [Group G] [Fintype G] [DecidableEq G]
    [Fintype I] [DecidableEq I] [Nonempty I] (P Q : Subgroup G) [Fintype P] [Fintype Q]
    (W : (stepImg (I := I) P Q).toStarSubalgebra) :
    ∃ Z : (matCross I P).toStarSubalgebra, (stepHom P Q Z).1 = W.1 := by
  have hle := stepImg_le (I := I) P Q
  have hCau : ∀ n : ℕ, ∃ Z, ((mcTrace (I × P) Q).toFun
      (star (⟨W.1, hle W.2⟩ - stepHom P Q Z) * (⟨W.1, hle W.2⟩ - stepHom P Q Z))).re <
      ((1 / 2 : ℝ) ^ n) ^ 2 := fun n => by
    obtain ⟨_, ⟨Z, rfl⟩, ha⟩ := trace_starSubalgebra_L2_approx _
      (restrictTrace hle (mcTrace (I × P) Q)) (rangeStarSubalg (stepHom (I := I) P Q))
      (fun _ h => subset_vonNeumannGenerate _ h) le_rfl W
      (by positivity : (0 : ℝ) < ((1 / 2 : ℝ) ^ n) ^ 2)
    exact ⟨Z, ha⟩
  choose seq hseq using hCau
  have hsl_lim := mcSlice_tendsto_of_L2 Q ⟨W.1, hle W.2⟩ (fun n => stepHom P Q (seq n)) hseq
  let Z : (matCross I P).toStarSubalgebra :=
    ⟨∑ i : I, ∑ j : I, ∑ p : P, mcDiag i j (mcSlice W.1 (i, 1) (j, p) 1) * mcGrp p,
      (matCross I P).toStarSubalgebra.sum_mem fun i _ =>
        (matCross I P).toStarSubalgebra.sum_mem fun j _ =>
          (matCross I P).toStarSubalgebra.sum_mem fun p _ =>
            (matCross I P).mul_mem (subset_vonNeumannGenerate _
              (Or.inl ⟨i, j, _, (matCross_decomp (hle W.2)).1 _ _ _, rfl⟩))
              (subset_vonNeumannGenerate _ (Or.inr ⟨p, rfl⟩))⟩
  refine ⟨Z, ?_⟩
  rw [(matCross_decomp (stepHom P Q Z).2).2, (matCross_decomp (hle W.2)).2]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun r _ => congrArg (mcDiag a b · * mcGrp r) ?_
  rw [mcSlice_stepHom P Q Z a b r]; refine sub_eq_zero.mp (grpVNA_sep ((grpVNA G).sub_mem
    (by split_ifs <;> [exact autG_mem_grpVNA _ ((matCross_decomp Z.2).1 _ _ _);
                       exact (grpVNA G).zero_mem])
    ((matCross_decomp (hle W.2)).1 a b r)) (sub_eq_zero.mpr ?_))
  by_cases hr : r = 1
  · subst hr; rw [ite_eq_left rfl, mcSlice_mk_sum P
      (fun i j p => mcSlice W.1 (i, 1) (j, p) 1)
      (fun i j p => (matCross_decomp (hle W.2)).1 _ _ _) a.1 b.1 (a.2⁻¹ * b.2)]
    have had1 : ∀ g (x : HG G →L[ℂ] HG G), autG g x (d1G G) = uAct g (x (d1G G)) := fun g x => by
      dsimp [autG]; rw [clm_mul_apply, clm_mul_apply, (uAct_props (G := G)).2.2.2.1,
        (uAct_props (G := G)).2.2.2.2.2.2]
    have l1 := hsl_lim a b 1
    have l2 := ((uAct a.2.1).continuous.tendsto _).comp (hsl_lim (a.1, 1) (b.1, a.2⁻¹ * b.2) 1)
    have heq : ∀ n, mcSlice (stepHom P Q (seq n)).1 a b 1 (d1G G) =
        uAct a.2.1 (mcSlice (stepHom P Q (seq n)).1 (a.1, 1) (b.1, a.2⁻¹ * b.2) 1 (d1G G)) :=
      fun n => by
        rw [mcSlice_stepHom, ite_eq_left rfl, mcSlice_stepHom, ite_eq_left rfl, Subgroup.coe_one,
          autG_props.1, inv_one, one_mul, had1]
    exact (had1 a.2.1 _).trans (tendsto_nhds_unique l1 (l2.congr fun n => (heq n).symm)).symm
  · rw [ite_eq_right hr]; change (0 : HG G) = mcSlice W.1 a b r (d1G G)
    exact (tendsto_nhds_unique (hsl_lim a b r)
      (tendsto_const_nhds.congr fun _ => by rw [mcSlice_stepHom, ite_eq_right hr, zero_apply])).symm

private theorem stepHom_equiv {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (P Q : Subgroup G) [Fintype P] [Fintype Q] :
    ∃ E : (matCross I P).toStarSubalgebra ≃⋆ₐ[ℂ] (stepImg (I := I) P Q).toStarSubalgebra,
      ∀ Z, (E Z).1 = (stepHom P Q Z).1 := by
  let hom := starAlgHom_cod (R₂ := stepImg (I := I) P Q) (stepHom (I := I) P Q)
    fun Z => subset_vonNeumannGenerate _ ⟨Z, rfl⟩
  have hinj : Function.Injective hom := fun X Y h =>
    sub_eq_zero.mp ((mcTrace I P).eq_zero_of_map_star_mul_self (X - Y) (by
      have he : stepHom P Q X = stepHom P Q Y :=
        Subtype.ext (show (hom X).1 = (hom Y).1 from congrArg Subtype.val h)
      have h0 : stepHom P Q (star (X - Y) * (X - Y)) = 0 := by
        rw [map_mul, map_star, map_sub, he, sub_self, mul_zero]
      rw [← stepHom_trace P Q, h0, trace_map_zero]))
  exact ⟨StarAlgEquiv.ofBijective hom ⟨hinj, fun W =>
    let ⟨Z, hZ⟩ := stepHom_surj P Q W; ⟨Z, Subtype.ext hZ⟩⟩, fun _ => rfl⟩

theorem isStandardBasicConstruction_pullback
    {H₁ H₂ K : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {N₁ M₁ : VonNeumannAlgebra H₁} {N₂ M₂ : VonNeumannAlgebra H₂}
    {M₀ M₃ : VonNeumannAlgebra K} {Φ : M₂.toStarSubalgebra ≃⋆ₐ[ℂ] M₀.toStarSubalgebra}
    {Ω : K} {lam : ℝ} (hNM₁ : N₁ ≤ M₁) (E : M₁.toStarSubalgebra ≃⋆ₐ[ℂ] M₂.toStarSubalgebra)
    (hiff : ∀ Z : M₁.toStarSubalgebra, Z.1 ∈ N₁ ↔ (E Z).1 ∈ N₂)
    (hbc : IsStandardBasicConstruction N₂ M₂ M₀ M₃ Φ Ω lam) :
    IsStandardBasicConstruction N₁ M₁ M₀ M₃ (E.trans Φ) Ω lam := by
  have hJs : jonesSubspace N₁ M₁ M₀ (E.trans Φ) Ω = jonesSubspace N₂ M₂ M₀ Φ Ω := by
    dsimp [jonesSubspace]; congr 2; ext ξ
    exact ⟨fun ⟨Z, hZ, hξ⟩ => ⟨E Z, (hiff Z).mp hZ, hξ⟩,
           fun ⟨W, hW, hξ⟩ => ⟨E.symm W, (hiff _).mpr (by simpa using hW), by simpa using hξ⟩⟩
  have hJ : jonesProjection N₁ M₁ M₀ (E.trans Φ) Ω = jonesProjection N₂ M₂ M₀ Φ Ω := by
    unfold jonesProjection; simp_rw [hJs]
  obtain ⟨hlam, _, hd, ⟨τQ, htrQ⟩, hM₁g, hM₁II, ⟨τ₁, hτ₁₀, hτ₁e⟩⟩ := hbc
  exact ⟨hlam, hNM₁,
    by convert hd using 1; ext u; exact ⟨fun ⟨Z, h⟩ => ⟨E Z, h⟩,
         fun ⟨W, h⟩ => ⟨E.symm W, by simpa using h⟩⟩,
    ⟨starAlgEquivPullbackTrace E τQ, fun Z => htrQ (E Z)⟩,
    hJ.symm ▸ hM₁g, hM₁II,
    ⟨τ₁, fun Z hZ => hτ₁₀ (E Z) hZ, fun Z hZ =>
      (congrArg τ₁.toFun (Subtype.ext (congrArg (((E.trans Φ) Z).1 * ·) hJ))).trans
        (hτ₁e (E Z) (hJ ▸ hZ))⟩⟩

private theorem step_markov_bc {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (P Q : Subgroup G) [Fintype P] [Fintype Q]
    (B : VonNeumannAlgebra (HMC I P)) (hB : B ≤ matCross I P)
    {lam : ℝ} (hlam : 0 < lam) (e : HMC (I × P) Q →L[ℂ] HMC (I × P) Q)
    (heM : e ∈ matCross (I × P) Q) (hesa : IsSelfAdjoint e) (heid : e * e = e)
    (hgen : matCross (I × P) Q = vonNeumannGenerate ((stepImg (I := I) P Q : Set _) ∪ {e}))
    (hmk : ∀ Z : (matCross I P).toStarSubalgebra,
      (mcTrace (I × P) Q).toFun ⟨(stepHom P Q Z).1 * e,
        (matCross (I × P) Q).mul_mem (stepHom P Q Z).2 heM⟩ =
      ((lam⁻¹ : ℝ) : ℂ) * (mcTrace I P).toFun Z)
    (hcm : ∀ Z : (matCross I P).toStarSubalgebra, Z.1 ∈ B →
      e * (stepHom P Q Z).1 = (stepHom P Q Z).1 * e)
    (hcomp : ∀ Z : (matCross I P).toStarSubalgebra,
      ∃ Y ∈ vonNeumannGenerate {T | ∃ W : (matCross I P).toStarSubalgebra,
        W.1 ∈ B ∧ T = (stepHom P Q W).1}, e * (stepHom P Q Z).1 * e = Y * e)
    (hcov : ∃ (m : ℕ) (w : Fin m → HMC (I × P) Q →L[ℂ] HMC (I × P) Q),
      (∀ j, w j ∈ stepImg (I := I) P Q) ∧ ∑ j, w j * e * star (w j) = 1) :
    ∃ (K : Type) (iN : NormedAddCommGroup K) (iI : letI := iN; InnerProductSpace ℂ K)
      (iC : letI := iN; CompleteSpace K),
      letI := iN; letI := iI; letI := iC
      ∃ (M₀ M₁ : VonNeumannAlgebra K)
        (Φ : (matCross I P).toStarSubalgebra ≃⋆ₐ[ℂ] M₀.toStarSubalgebra)
        (Ψ : (matCross (I × P) Q).toStarSubalgebra ≃⋆ₐ[ℂ] M₁.toStarSubalgebra) (Ω : K),
        M₀ ≤ M₁ ∧ IsStandardBasicConstruction B (matCross I P) M₀ M₁ Φ Ω lam ∧
        ∀ Z, (Ψ (stepHom P Q Z)).1 = (Φ Z).1 := by
  let Q₀ := stepImg (I := I) P Q
  let Q₁ := matCross (I × P) Q
  have hle01 : Q₀ ≤ Q₁ := stepImg_le P Q
  let Qprev := vonNeumannGenerate {T | ∃ W : (matCross I P).toStarSubalgebra,
    W.1 ∈ B ∧ T = (stepHom P Q W).1}
  have hprev : Qprev ≤ Q₀ := vonNeumannGenerate_mono fun _ ⟨W, _, hT⟩ => ⟨W, hT.symm⟩
  obtain ⟨E, hE⟩ := stepHom_equiv (I := I) P Q
  have hcm' : ∀ Y ∈ Qprev, e * Y = Y * e := fun Y hY =>
    (VonNeumannAlgebra.mem_commutant_iff.mp (mem_comm_of_gen rfl e (by
      rintro _ ⟨W, hW, rfl⟩
      refine ⟨hcm W hW, ?_⟩
      have hs := hcm (star W) (B.star_mem' hW)
      rwa [map_star] at hs)) Y hY).symm
  obtain ⟨K, iN, iI, iC, M₀, M₁, Φ, Ψ, Ω, hM₀₁, hbc, hcompΦ, _⟩ :=
    markov_extension_basic_construction Qprev Q₀ Q₁ hprev hle01
      (matCross_isII1Factor (I × P) Q) (mcTrace (I × P) Q) hlam e heM hesa heid hgen
      (fun X hX => by
        obtain ⟨Z, hZ⟩ := E.surjective ⟨X, hX⟩
        have hXZ : X = (stepHom P Q Z).1 := (congrArg Subtype.val hZ).symm.trans (hE Z)
        have h1 : (⟨X * e, Q₁.mul_mem (hle01 hX) heM⟩ : Q₁.toStarSubalgebra) =
            ⟨(stepHom P Q Z).1 * e, Q₁.mul_mem (stepHom P Q Z).2 heM⟩ :=
          Subtype.ext (congrArg (· * e) hXZ)
        rw [h1, hmk Z, ← stepHom_trace P Q]
        exact congrArg (((lam⁻¹ : ℝ) : ℂ) * ·)
          (congrArg (mcTrace (I × P) Q).toFun (Subtype.ext hXZ.symm)))
      hcm'
      (fun X hX => by
        obtain ⟨Z, hZ⟩ := E.surjective ⟨X, hX⟩
        have hXZ : X = (stepHom P Q Z).1 := (congrArg Subtype.val hZ).symm.trans (hE Z)
        subst hXZ; exact hcomp Z)
      hcov
  let _ := iN; let _ := iI; let _ := iC
  have hiff : ∀ Z : (matCross I P).toStarSubalgebra, Z.1 ∈ B ↔ (E Z).1 ∈ Qprev := fun Z =>
    ⟨fun h => subset_vonNeumannGenerate _ ⟨Z, h, hE Z⟩, fun h => by
      have hs := starAlgEquiv_map_subVNA hB E (restrictTrace hle01 (mcTrace (I × P) Q))
      have h' : (E Z).1 ∈ (vonNeumannGenerate
          {y | ∃ x : (matCross I P).toStarSubalgebra, x.1 ∈ B ∧ y = (E x).1} : Set _) :=
        vonNeumannGenerate_mono
          (by rintro _ ⟨W, hW, hT⟩; exact ⟨W, hW, hT.trans (hE W).symm⟩) h
      rw [hs.2] at h'; obtain ⟨x, hx, he⟩ := h'
      exact (show Z = x from E.injective
        (Subtype.ext (show (E Z).1 = (E x).1 from he))) ▸ hx⟩
  exact ⟨K, iN, iI, iC, M₀, M₁, E.trans Φ, Ψ, Ω, hM₀₁,
    isStandardBasicConstruction_pullback hB E hiff hbc, fun Z =>
      (congrArg (fun W => (Ψ W).1) (Subtype.ext (hE Z).symm)).trans (hcompΦ (E Z))⟩

private def bhPk {G : Type} [Group G] (P₀ P₁ : Subgroup G) (k : ℕ) : Subgroup G :=
  if Even k then P₀ else P₁

private instance bhPkFintype {G : Type} [Group G] [Fintype G] (P₀ P₁ : Subgroup G)
    [DecidablePred (· ∈ P₀)] [DecidablePred (· ∈ P₁)] (k : ℕ) : Fintype (bhPk P₀ P₁ k) := by
  unfold bhPk; split_ifs <;> infer_instance

private def bhIdx {G : Type} [Group G] (P₀ P₁ : Subgroup G) : ℕ → Type
  | 0 => Unit
  | k + 1 => bhIdx P₀ P₁ k × ↥(bhPk P₀ P₁ k)

private instance bhIdxFintype {G : Type} [Group G] [Fintype G] (P₀ P₁ : Subgroup G)
    [DecidablePred (· ∈ P₀)] [DecidablePred (· ∈ P₁)] : ∀ k, Fintype (bhIdx P₀ P₁ k)
  | 0 => show Fintype Unit from inferInstance
  | k + 1 => by letI := bhIdxFintype P₀ P₁ k; exact instFintypeProd _ _

private instance bhIdxDecEq {G : Type} [Group G] [DecidableEq G] (P₀ P₁ : Subgroup G) :
    ∀ k, DecidableEq (bhIdx P₀ P₁ k)
  | 0 => show DecidableEq Unit from inferInstance
  | k + 1 => by letI := bhIdxDecEq P₀ P₁ k; exact instDecidableEqProd

private instance bhIdxNonempty {G : Type} [Group G] (P₀ P₁ : Subgroup G) :
    ∀ k, Nonempty (bhIdx P₀ P₁ k)
  | 0 => ⟨()⟩
  | k + 1 => ⟨⟨(bhIdxNonempty P₀ P₁ k).some, 1⟩⟩

private def bhG {G : Type} [Group G] (P₀ P₁ : Subgroup G) : ∀ k, bhIdx P₀ P₁ k → G
  | 0, _ => 1
  | k + 1, iq => iq.2.1 * bhG P₀ P₁ k iq.1

private theorem starAlgHom_sum_val {E₁ E₂ α : Type}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {R₁ : VonNeumannAlgebra E₁} {R₂ : VonNeumannAlgebra E₂}
    (φ : R₁.toStarSubalgebra →⋆ₐ[ℂ] R₂.toStarSubalgebra) (s : Finset α)
    (f : α → E₁ →L[ℂ] E₁) (hf : ∀ a, f a ∈ R₁) (hsum : ∑ a ∈ s, f a ∈ R₁) :
    (φ ⟨∑ a ∈ s, f a, hsum⟩).1 = ∑ a ∈ s, (φ ⟨f a, hf a⟩).1 := by
  have he : (⟨∑ a ∈ s, f a, hsum⟩ : R₁.toStarSubalgebra) = ∑ a ∈ s, ⟨f a, hf a⟩ :=
    Subtype.ext (AddSubmonoidClass.coe_finsetSum (fun a => (⟨f a,
      hf a⟩ : R₁.toStarSubalgebra)) s).symm
  rw [he, map_sum, AddSubmonoidClass.coe_finsetSum]

private noncomputable def bhBase {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (P₀ P₁ : Subgroup G) [DecidablePred (· ∈ P₀)] [DecidablePred (· ∈ P₁)] (k : ℕ) :
    VonNeumannAlgebra (HMC (bhIdx P₀ P₁ k) (bhPk P₀ P₁ k)) :=
  vonNeumannGenerate {T | ∃ y ∈ fixVNA P₁,
    T = ∑ i : bhIdx P₀ P₁ k, mcDiag i i (autG (bhG P₀ P₁ k i) y)}

private theorem bhBase_le {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (P₀ P₁ : Subgroup G) [DecidablePred (· ∈ P₀)] [DecidablePred (· ∈ P₁)] (k : ℕ) :
    bhBase P₀ P₁ k ≤ matCross (bhIdx P₀ P₁ k) (bhPk P₀ P₁ k) :=
  vonNeumannGenerate_le_iff.mpr fun _ ⟨_, hy, he⟩ => he ▸
    (matCross _ _).toStarSubalgebra.sum_mem fun i _ => subset_vonNeumannGenerate _
      (Or.inl ⟨i, i, _, autG_mem_grpVNA _ ((mem_fixVNA_iff P₁ _).mp hy).1, rfl⟩)

private noncomputable def diagStarSubalg {G I : Type} [Group G] [Fintype G] [DecidableEq G]
    [Fintype I] [DecidableEq I] [Nonempty I] (P : Subgroup G) [Fintype P]
    (g : I → G) (S : VonNeumannAlgebra (HG G)) :
    StarSubalgebra ℂ (HMC I P →L[ℂ] HMC I P) where
  carrier := {T | ∃ y ∈ S, T = ∑ i : I, mcDiag i i (autG (g i) y)}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a * b, S.mul_mem ha hb, ?_⟩
    simp_rw [Finset.sum_mul, Finset.mul_sum, (mc_alg (I := I) (P := P)).1, autG_props.2.2.1]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_eq_single i
      (fun j _ hj => ite_eq_right hj.symm)
      fun hm => absurd (Finset.mem_univ _) hm).trans (ite_eq_left rfl)
  one_mem' := ⟨1, S.one_mem,
    by simp_rw [autG_props.2.2.2.2, (mc_alg (I := I) (P := P)).2.2.2.2.2.2]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, S.add_mem ha hb, by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by
        simp [mcDiag, autG, mul_add, add_mul, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨0, S.zero_mem, by simp [mcDiag, autG]⟩
  algebraMap_mem' z := ⟨algebraMap ℂ _ z, S.toStarSubalgebra.algebraMap_mem z, by
    simp_rw [Algebra.algebraMap_eq_smul_one]
    rw [← (mc_alg (I := I) (P := P)).2.2.2.2.2.2, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => by
      simp [mcDiag, autG, ((uAct_props (G := G)).2.2.1 _).1, Finset.smul_sum]⟩
  star_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨star a, S.star_mem' ha, by
      simp [star_sum, (mc_alg (I := I) (P := P)).2.1, autG_props.2.2.2.1]⟩

private theorem diagBase_step {G I : Type} [Group G] [Fintype G] [DecidableEq G]
    [Fintype I] [DecidableEq I] [Nonempty I] (P Q : Subgroup G) [Fintype P] [Fintype Q]
    (g : I → G) (S : VonNeumannAlgebra (HG G)) (hS : S ≤ grpVNA G) :
    let B0 : VonNeumannAlgebra (HMC I P) :=
      vonNeumannGenerate {T | ∃ y ∈ S, T = ∑ i : I, mcDiag i i (autG (g i) y)}
    let B1 : VonNeumannAlgebra (HMC (I × P) Q) :=
      vonNeumannGenerate {T | ∃ y ∈ S, T = ∑ iq : I × P, mcDiag iq iq (autG (iq.2.1 * g iq.1) y)}
    vonNeumannGenerate {T | ∃ Z : (matCross I P).toStarSubalgebra,
      Z.1 ∈ B0 ∧ T = (stepHom P Q Z).1} = B1 := by
  intro B0 B1
  have hmem : ∀ y ∈ S, (∑ i : I, mcDiag (P := P) i i (autG (g i) y)) ∈ matCross I P := fun y hy =>
    (matCross I P).toStarSubalgebra.sum_mem fun i _ => subset_vonNeumannGenerate _
      (Or.inl ⟨i, i, _, autG_mem_grpVNA _ (hS hy), rfl⟩)
  have hle0 : B0 ≤ matCross I P := vonNeumannGenerate_le_iff.mpr fun _ ⟨y, hy, he⟩ =>
    he ▸ hmem y hy
  have hle1 : B1 ≤ matCross (I × P) Q := vonNeumannGenerate_le_iff.mpr fun _ ⟨y, hy, he⟩ =>
    he ▸ (matCross (I × P) Q).toStarSubalgebra.sum_mem fun iq _ => subset_vonNeumannGenerate _
      (Or.inl ⟨iq, iq, _, autG_mem_grpVNA _ (hS hy), rfl⟩)
  have hmap : ∀ y (hy : y ∈ S), (stepHom P Q ⟨_, hmem y hy⟩).1 =
      ∑ iq : I × P, mcDiag (P := Q) iq iq (autG (iq.2.1 * g iq.1) y) := fun y hy => by
    have hlin : ∀ i : I, (stepHom P Q ⟨mcDiag i i (autG (g i) y), subset_vonNeumannGenerate _
        (Or.inl ⟨i, i, _, autG_mem_grpVNA _ (hS hy), rfl⟩)⟩).1 =
        ∑ q : P, mcDiag (i, q) (i, q) (autG (q.1 * g i) y) := fun i => by
      have hb := stepHom_basis (I := I) P Q i i (autG (g i) y) (autG_mem_grpVNA _ (hS hy)) 1
      have h1 : mcDiag (P := P) i i (autG (g i) y) * mcGrp 1 = mcDiag i i (autG (g i) y) := by
        rw [(mc_alg (G := G) (I := I) (P := P)).2.2.2.2.1, mul_one]
      exact (congrArg (fun W => (stepHom (I := I) P Q W).1) (Subtype.ext h1.symm)).trans
        (hb.trans (Finset.sum_congr rfl fun q _ => by rw [mul_one, autG_props.2.1]))
    rw [starAlgHom_sum_val (stepHom (I := I) P Q) Finset.univ _ (fun i =>
      subset_vonNeumannGenerate _ (Or.inl ⟨i, i, _, autG_mem_grpVNA _ (hS hy), rfl⟩)) (hmem y hy)]
    exact (Finset.sum_congr rfl fun i _ => hlin i).trans
      (Fintype.sum_prod_type
        (fun iq : I × P => mcDiag (P := Q) iq iq (autG (iq.2.1 * g iq.1) y))).symm
  refine le_antisymm (vonNeumannGenerate_le_iff.mpr ?_)
    (vonNeumannGenerate_le_iff.mpr fun _ ⟨y, hy, he⟩ => he ▸ subset_vonNeumannGenerate _
      ⟨⟨_, hmem y hy⟩, subset_vonNeumannGenerate _ ⟨y, hy, rfl⟩, (hmap y hy).symm⟩)
  rintro _ ⟨Z, hZ, rfl⟩
  obtain ⟨E, hE⟩ := stepHom_equiv (I := I) P Q
  have hB1s : B1 ≤ stepImg (I := I) P Q := vonNeumannGenerate_le_iff.mpr fun _ ⟨y, hy, he⟩ =>
    he ▸ (hmap y hy) ▸ subset_vonNeumannGenerate _ ⟨⟨_, hmem y hy⟩, rfl⟩
  rw [← hE Z]
  exact vna_mem_sub_of_trace_iso hle0 hB1s (mcTrace I P)
    (restrictTrace (stepImg_le (I := I) P Q) (mcTrace (I × P) Q)) E
    (fun W => (congrArg (mcTrace (I × P) Q).toFun (Subtype.ext (hE W))).trans
      (stepHom_trace P Q W)) (diagStarSubalg P g S)
    ⟨fun _ hw => subset_vonNeumannGenerate _ hw, le_rfl⟩
    (diagStarSubalg P g S : Set _) (Submodule.span_eq (diagStarSubalg P g S).toSubmodule).symm
    (by rintro _ ⟨y, hy, rfl⟩ hg
        rw [show (E ⟨_, hg⟩).1 = (stepHom P Q ⟨_, hmem y hy⟩).1 from hE _, hmap y hy]
        exact subset_vonNeumannGenerate _ ⟨y, hy, rfl⟩) Z hZ

private theorem bhBase_step {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (P₀ P₁ : Subgroup G) [DecidablePred (· ∈ P₀)] [DecidablePred (· ∈ P₁)] (k : ℕ) :
    vonNeumannGenerate {T | ∃ Z : (matCross (bhIdx P₀ P₁ k) (bhPk P₀ P₁ k)).toStarSubalgebra,
      Z.1 ∈ bhBase P₀ P₁ k ∧ T = (stepHom (bhPk P₀ P₁ k) (bhPk P₀ P₁ (k + 1)) Z).1} =
    bhBase P₀ P₁ (k + 1) :=
  diagBase_step (bhPk P₀ P₁ k) (bhPk P₀ P₁ (k + 1)) (bhG P₀ P₁ k) (fixVNA P₁)
    fun _ hy => ((mem_fixVNA_iff P₁ _).mp hy).1

private theorem bhBase_zero_not_finDim {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (P₀ P₁ : Subgroup G) [DecidablePred (· ∈ P₀)] [DecidablePred (· ∈ P₁)] :
    ¬ FiniteDimensional ℂ (bhBase P₀ P₁ 0).toStarSubalgebra := by
  classical
  let τ (m : ℕ) : Gam G :=
    ⟨Equiv.prodCongr (Equiv.swap (2 * m) (2 * m + 1)) (Equiv.refl G),
     ((({2 * m, 2 * m + 1} : Finset ℕ) ×ˢ (Finset.univ : Finset G)).finite_toSet).subset
       fun ⟨k, g⟩ hp => by
         simp only [Finset.coe_product, Finset.coe_insert, Finset.coe_singleton, Finset.coe_univ,
           Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, and_true]
         by_contra h; rw [not_or] at h
         exact hp (Prod.ext (Equiv.swap_apply_of_ne_of_ne h.1 h.2) rfl)⟩
  have hfix : ∀ m, lReg (τ m) ∈ fixVNA P₁ := fun m => (mem_fixVNA_iff P₁ _).mpr
    ⟨subset_vonNeumannGenerate _ ⟨τ m, rfl⟩, fun h _ => by
      rw [(uAct_props (G := G)).2.2.2.2.1]; congr 1; refine Subtype.ext (Equiv.ext fun ⟨k, g⟩ =>
        Prod.ext rfl (mul_inv_cancel_left h g))⟩
  have hne : ∀ m₁ m₂, m₁ ≠ m₂ → τ m₁ ≠ τ m₂ := fun m₁ m₂ h e => by
    have h1 := congrArg (fun σ : Gam G => (σ.1 (2 * m₁, 1)).1) e
    change Equiv.swap (2 * m₁) (2 * m₁ + 1) (2 * m₁) =
      Equiv.swap (2 * m₂) (2 * m₂ + 1) (2 * m₁) at h1
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at h1; omega
  let f (m : ℕ) : (bhBase P₀ P₁ 0).toStarSubalgebra :=
    ⟨∑ i : bhIdx P₀ P₁ 0, mcDiag i i (autG (bhG P₀ P₁ 0 i) (lReg (τ m))),
     subset_vonNeumannGenerate _ ⟨lReg (τ m), hfix m, rfl⟩⟩
  have hli : LinearIndependent ℂ f := linearIndependent_iff'.mpr fun s c hsc m hm => by
    let P0 := bhPk P₀ P₁ 0
    let I0 := bhIdx P₀ P₁ 0
    let ev : (HMC I0 P0 →L[ℂ] HMC I0 P0) →ₗ[ℂ] ℂ :=
      { toFun := fun T => (mcProj (I := I0) (P := P0) () 1
          (T (mcEmb (I := I0) (P := P0) () 1 (d1G G)))) (τ m)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hsc' : ∑ k ∈ s, c k • (f k).1 = 0 := by
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero] using
        congrArg Subtype.val hsc
    have hev : ∑ k ∈ s, c k * ev (f k).1 = 0 := by
      simpa only [map_sum, map_smul, map_zero, smul_eq_mul] using congrArg ev hsc'
    have hval : ∀ k, ev (f k).1 = if k = m then 1 else 0 := fun k => by
      change (mcProj (I := Unit) (P := bhPk P₀ P₁ 0) () 1
        ((∑ i : Unit, mcDiag i i (autG (1 : G) (lReg (τ k)))) (mcEmb () 1 (d1G G)))) (τ m) = _
      rw [Fintype.sum_unique, autG_props.1]
      have h1 : mcProj (P := bhPk P₀ P₁ 0) () 1
          (mcDiag () () (lReg (τ k)) (mcEmb () 1 (d1G G))) = lReg (τ k) (d1G G) := by
        simpa [mcSlice, autG_props.1, (mc_alg (I := Unit) (P := bhPk P₀ P₁ 0)).2.2.2.2.1] using
          congrArg (· (d1G G))
            ((mcSlice_eval (I := Unit) (P := bhPk P₀ P₁ 0)).1 () () (lReg (τ k)) 1 () () 1)
      rw [h1, d1G, lpS1_eq, lReg, lpShift_single, show Equiv.mulLeft (τ k) 1 = τ k from mul_one _,
        lp.single_apply, Pi.single_apply]
      by_cases hkm : k = m
      · subst hkm; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right hkm, ite_eq_right (hne k m hkm).symm]
    simp_rw [hval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq' s m, ite_eq_left hm] at hev
    exact hev
  exact fun _ =>
    let n := Module.finrank ℂ (bhBase P₀ P₁ 0).toStarSubalgebra + 1
    have hle := (hli.comp (fun j : Fin n => j.1) Fin.val_injective).fintype_card_le_finrank
    by rw [Fintype.card_fin] at hle; omega

private theorem two_elem_chars {G : Type} [Group G] [DecidableEq G]
    (P : Subgroup G) [Fintype P]
    (hP : P = ⊥ ∨ ∃ s : G, s ≠ 1 ∧ s * s = 1 ∧ ∀ g, g ∈ P ↔ g = 1 ∨ g = s) :
    ∃ χ : P → P → ℂ, (∀ a s₁ s₂, χ a s₁ * star (χ a s₂) = χ a (s₁ * s₂⁻¹)) ∧
      ∀ s : P, ∑ a : P, χ a s = if s = 1 then (Fintype.card P : ℂ) else 0 := by
  classical
  rcases hP with rfl | ⟨s, hs1, hs2, hmem⟩
  · refine ⟨fun _ _ => 1, by simp, fun x => ?_⟩
    rw [show x = 1 from Subtype.ext x.2]; simp
  · let sP : P := ⟨s, (hmem s).mpr (Or.inr rfl)⟩
    have hsP : (1 : P) ≠ sP := fun e => hs1 (congrArg Subtype.val e).symm
    have huniv : (Finset.univ : Finset P) = {1, sP} := by
      ext y; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact ((hmem y.1).mp y.2).imp Subtype.ext Subtype.ext
    have hcard : Fintype.card P = 2 := by rw [← Finset.card_univ, huniv, Finset.card_pair hsP]
    let χ : P → P → ℂ := fun a x => if a = 1 ∨ x = 1 then 1 else -1
    refine ⟨χ, fun a s₁ s₂ => ?_, fun x => ?_⟩
    · have hs₂i : s₂⁻¹ = s₂ := inv_eq_of_mul_eq_one_right (by
        rcases (hmem s₂.1).mp s₂.2 with h | h <;> exact Subtype.ext (by
            change s₂.1 * s₂.1 = 1; simp [h, hs2]))
      rw [hs₂i]; by_cases ha : a = 1
      · simp [χ, ha]
      · have h2 : ∀ y : P, y = 1 ∨ y = sP := fun y =>
          ((hmem y.1).mp y.2).imp Subtype.ext Subtype.ext
        rcases h2 s₁ with rfl | rfl <;> rcases h2 s₂ with rfl | rfl <;>
          simp [χ, ha, hsP.symm, show sP * sP = 1 from Subtype.ext hs2]
    · rw [huniv, Finset.sum_pair hsP, hcard]
      by_cases hx : x = 1
      · simp [χ, hx]; norm_num
      · simp [χ, hx, hsP.symm]

private theorem vna_smul_mem {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E]
    (M : VonNeumannAlgebra E) (c : ℂ) {x : E →L[ℂ] E} (hx : x ∈ M) : c • x ∈ M :=
  (Algebra.smul_def c x).symm ▸ M.mul_mem (M.algebraMap_mem c) hx

private theorem mcTrace_stepHom_mul {G I : Type} [Group G] [Fintype G] [DecidableEq G]
    [Fintype I] [DecidableEq I] [Nonempty I] (P Q : Subgroup G) [Fintype P] [Fintype Q]
    (Z : (matCross I P).toStarSubalgebra) (e : HMC (I × P) Q →L[ℂ] HMC (I × P) Q)
    (heM : e ∈ matCross (I × P) Q) {lam : ℝ}
    (hPQ : ((Fintype.card P * Fintype.card Q : ℕ) : ℝ) = lam)
    (hsl : ∀ a : I, ∀ q : P, mcSlice ((stepHom P Q Z).1 * e) (a, q) (a, q) 1 =
      if q = 1 then (Fintype.card Q : ℂ)⁻¹ • mcSlice Z.1 a a 1 else 0) :
    (mcTrace (I × P) Q).toFun ⟨(stepHom P Q Z).1 * e,
      (matCross (I × P) Q).mul_mem (stepHom P Q Z).2 heM⟩ =
    ((lam⁻¹ : ℝ) : ℂ) * (mcTrace I P).toFun Z := by
  let W : (matCross (I × P) Q).toStarSubalgebra :=
    ⟨(stepHom P Q Z).1 * e, (matCross (I × P) Q).mul_mem (stepHom P Q Z).2 heM⟩
  let f (aq : I × P) : ℂ :=
    (grpTrace G).toFun ⟨mcSlice W.1 aq aq 1, (matCross_decomp W.2).1 _ _ _⟩
  let g (a : I) : ℂ := (grpTrace G).toFun ⟨mcSlice Z.1 a a 1, (matCross_decomp Z.2).1 a a 1⟩
  have hrow : ∀ a : I, ∑ q : P, f (a, q) = (Fintype.card Q : ℂ)⁻¹ * g a := fun a => by
    rw [Finset.sum_eq_single 1]
    · have h1 : (⟨mcSlice W.1 (a, 1) (a, 1) 1, (matCross_decomp W.2).1 _ _ _⟩ :
          (grpVNA G).toStarSubalgebra) = ⟨(Fintype.card Q : ℂ)⁻¹ • mcSlice Z.1 a a 1,
            vna_smul_mem (grpVNA G) _ ((matCross_decomp Z.2).1 a a 1)⟩ :=
        Subtype.ext ((hsl a 1).trans (ite_eq_left rfl))
      exact (congrArg (grpTrace G).toFun h1).trans
        ((grpTrace G).toFun.map_smul (Fintype.card Q : ℂ)⁻¹
          ⟨mcSlice Z.1 a a 1, (matCross_decomp Z.2).1 a a 1⟩)
    · intro q _ hq
      have h0 : (⟨mcSlice W.1 (a, q) (a, q) 1, (matCross_decomp W.2).1 _ _ _⟩ :
          (grpVNA G).toStarSubalgebra) = 0 := Subtype.ext ((hsl a q).trans (ite_eq_right hq))
      exact (congrArg (grpTrace G).toFun h0).trans (grpTrace G).toFun.map_zero
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsp : ∑ aq : I × P, f aq = (Fintype.card Q : ℂ)⁻¹ * ∑ a : I, g a := by
    rw [Fintype.sum_prod_type f]; simp_rw [hrow, ← Finset.mul_sum]
  refine (mcTrace_eq_slice (I := I × P) Q W).trans ?_
  change (Fintype.card (I × P) : ℂ)⁻¹ * ∑ aq, f aq = _
  rw [hsp, mcTrace_eq_slice (I := I) P Z]; change _ = _ * (_ * ∑ a, g a)
  rw [Fintype.card_prod, ← hPQ]; push_cast; simp only [mul_inv]; ring

private theorem bh_step0_gc {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (P₀ P₁ : Subgroup G) [Fintype P₀] [Fintype P₁]
    (hP₁kind : P₁ = ⊥ ∨ ∃ s : G, s ≠ 1 ∧ s * s = 1 ∧ ∀ g, g ∈ P₁ ↔ g = 1 ∨ g = s)
    (e : HMC (Unit × P₀) P₁ →L[ℂ] HMC (Unit × P₀) P₁)
    (he : e = (Fintype.card P₁ : ℂ)⁻¹ • ∑ t : P₁, mcDiag ((), 1) ((), 1) 1 * mcGrp t)
    (heM : e ∈ matCross (Unit × P₀) P₁) :
    matCross (Unit × P₀) P₁ = vonNeumannGenerate ((stepImg (I := Unit) P₀ P₁ : Set _) ∪ {e}) ∧
    ∃ (m : ℕ) (w : Fin m → HMC (Unit × P₀) P₁ →L[ℂ] _),
      (∀ j, w j ∈ stepImg (I := Unit) P₀ P₁) ∧ ∑ j, w j * e * star (w j) = 1 := by
  let Q₀ := stepImg (I := Unit) P₀ P₁
  let Q₁ := matCross (Unit × P₀) P₁
  let G₀ := vonNeumannGenerate ((Q₀ : Set _) ∪ {e})
  have hQ₀ : ∀ x ∈ grpVNA G, ∀ p : P₀,
      ∑ q : P₀, mcDiag (I := Unit × P₀) (P := P₁) ((), q) ((), q * p) (autG q.1 x) ∈ Q₀ :=
    fun x hx p => stepHom_basis P₀ P₁ () () x hx p ▸ subset_vonNeumannGenerate _ ⟨_, rfl⟩
  let up (p : P₀) : HMC (Unit × P₀) P₁ →L[ℂ] _ := ∑ q : P₀, mcDiag ((), q) ((), q * p) 1
  have hupQ : ∀ p, up p ∈ Q₀ := fun p => by
    simpa [up, autG_props.2.2.2.2] using hQ₀ 1 (grpVNA G).one_mem p
  have heij_of : mcDiag (I := Unit × P₀) (P := P₁) ((), 1) ((), 1) 1 ∈ G₀ →
      ∀ p₁ p₂ : P₀, mcDiag (I := Unit × P₀) (P := P₁) ((), p₁) ((), p₂) 1 ∈ G₀ :=
    fun he11 p₁ p₂ => by
      have hm := G₀.mul_mem (G₀.mul_mem
        (subset_vonNeumannGenerate _ (Or.inl (hupQ p₁⁻¹))) he11)
        (subset_vonNeumannGenerate _ (Or.inl (hupQ p₂)))
      have huL : up p₁⁻¹ * mcDiag ((), 1) ((), 1) 1 = mcDiag ((), p₁) ((), 1) 1 := by
        dsimp [up]; simp_rw [Finset.sum_mul, mc_alg.1, mul_one]
        rw [Finset.sum_eq_single p₁]
        · simp
        · intro q _ hq; exact ite_eq_right fun e' => hq (eq_of_mul_inv_eq_one (Prod.mk.inj e').2)
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have heq : up p₁⁻¹ * mcDiag ((), 1) ((), 1) 1 * up p₂ = mcDiag ((), p₁) ((), p₂) 1 := by
        rw [huL]; dsimp [up]; simp_rw [Finset.mul_sum, mc_alg.1, mul_one]
        rw [Finset.sum_eq_single 1]
        · simp
        · intro r _ hr; exact ite_eq_right (by simp [hr.symm])
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rwa [heq] at hm
  have he11_gen : mcDiag (I := Unit × P₀) (P := P₁) ((), 1) ((), 1) 1 ∈ G₀ →
      (∀ t : P₁, mcDiag (I := Unit × P₀) (P := P₁) ((), 1) ((), 1) 1 * mcGrp t ∈ G₀) →
      Q₁ = G₀ := fun he11 het => le_antisymm
    (vonNeumannGenerate_le_iff.mpr fun _ hT => by
      have heij := heij_of he11
      rcases hT with ⟨⟨⟨⟩, p₁⟩, ⟨⟨⟩, p₂⟩, x, hx, rfl⟩ | ⟨t, rfl⟩
      · have hm := G₀.mul_mem (G₀.mul_mem (heij p₁ 1)
          (subset_vonNeumannGenerate _ (Or.inl (hQ₀ x hx 1)))) (heij 1 p₂)
        have h1 : mcDiag (I := Unit × P₀) (P := P₁) ((), p₁) ((), 1) 1 *
            (∑ q : P₀, mcDiag ((), q) ((), q * 1) (autG q.1 x)) = mcDiag ((), p₁) ((), 1) x := by
          simp_rw [Finset.mul_sum, mc_alg.1, one_mul]
          rw [Finset.sum_eq_single 1]
          · simp [autG_props.1]
          · intro q _ hq; exact ite_eq_right (by simp [hq.symm])
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rwa [h1, mc_alg.1, ite_eq_left rfl, mul_one] at hm
      · have h1 : ∀ p : P₀, mcDiag (I := Unit × P₀) (P := P₁) ((), p) ((), 1) 1 *
            (mcDiag ((), 1) ((), 1) 1 * mcGrp t) * mcDiag ((), 1) ((), p) 1 =
            mcDiag ((), p) ((), p) 1 * mcGrp t := fun p => by
          rw [← mul_assoc (mcDiag _ _ 1) (mcDiag _ _ 1), mc_alg.1, ite_eq_left rfl, mul_one,
            mul_assoc, mc_alg.2.2.2.2.2.1, autG_props.2.2.2.2, ← mul_assoc, mc_alg.1,
            ite_eq_left rfl, mul_one]
        have hsum1 : (∑ p : P₀, mcDiag (I := Unit × P₀) (P := P₁) ((), p) ((), p) 1) = 1 := by
          rw [← (mc_alg (G := G) (I := Unit × P₀) (P := P₁)).2.2.2.2.2.2,
            Fintype.sum_prod_type fun iq : Unit × P₀ =>
              mcDiag (I := Unit × P₀) (P := P₁) iq iq 1,
            Fintype.sum_unique fun u : Unit => ∑ p : P₀, mcDiag (P := P₁) (u, p) (u, p) 1]
        have hgt : mcGrp (I := Unit × P₀) t = ∑ p : P₀,
            mcDiag ((), p) ((), 1) 1 * (mcDiag ((), 1) ((), 1) 1 * mcGrp t) *
              mcDiag ((), 1) ((), p) 1 := by simp_rw [h1, ← Finset.sum_mul]; rw [hsum1, one_mul]
        rw [hgt]; exact G₀.toStarSubalgebra.sum_mem fun p _ =>
          G₀.mul_mem (G₀.mul_mem (heij p 1) (het t)) (heij 1 p))
    (vonNeumannGenerate_le_iff.mpr fun _ h => h.elim (fun h0 => stepImg_le P₀ P₁ h0) (· ▸ heM))
  have hup_conj : ∀ p : P₀, up p * mcDiag ((), 1) ((), 1) 1 * star (up p) =
      mcDiag ((), p⁻¹) ((), p⁻¹) 1 := fun p => by
    have hL : up p * mcDiag ((), 1) ((), 1) 1 = mcDiag ((), p⁻¹) ((), 1) 1 := by
      dsimp [up]; simp_rw [Finset.sum_mul, mc_alg.1, mul_one]
      rw [Finset.sum_eq_single p⁻¹]
      · simp
      · intro q _ hq; exact ite_eq_right fun e' => hq (eq_inv_of_mul_eq_one_left (Prod.mk.inj e').2)
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hL]; dsimp [up]; simp_rw [star_sum, mc_alg.2.1, star_one, Finset.mul_sum, mc_alg.1, mul_one]
    rw [Finset.sum_eq_single p⁻¹]
    · simp
    · intro r _ hr
      exact ite_eq_right fun e' => hr (eq_inv_of_mul_eq_one_left (Prod.mk.inj e').2.symm)
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rcases hP₁kind with hP₁bot | ⟨s, hs1, hs2, hsmem⟩
  · have hP₁uniq : ∀ t : P₁, t = 1 := fun t => Subtype.ext (Subgroup.mem_bot.mp (hP₁bot ▸ t.2))
    have hc1 : Fintype.card P₁ = 1 := Fintype.card_eq_one_iff.mpr ⟨1, hP₁uniq⟩
    have hee : e = mcDiag ((), 1) ((), 1) 1 := by
      rw [he, hc1, Finset.sum_eq_single 1]
      · simp [mc_alg.2.2.2.2.1]
      · intro t _ ht; exact absurd (hP₁uniq t) ht
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have heG : mcDiag (I := Unit × P₀) (P := P₁) ((), 1) ((), 1) 1 ∈ G₀ :=
      hee ▸ subset_vonNeumannGenerate _ (Or.inr rfl)
    let eqv := Fintype.equivFin P₀
    exact ⟨he11_gen heG fun t => by rw [hP₁uniq t, mc_alg.2.2.2.2.1, mul_one]; exact heG,
      Fintype.card P₀, fun j => up (eqv.symm j), fun _ => hupQ _,
      (Equiv.sum_comp eqv.symm fun p => up p * e * star (up p)).trans (by
        simp_rw [hee, hup_conj]
        rw [show (∑ p : P₀, mcDiag (P := P₁) ((), p⁻¹) ((), p⁻¹) 1) =
            ∑ p : P₀, mcDiag (P := P₁) ((), p) ((), p) 1 from
            Equiv.sum_comp (Equiv.inv P₀) fun p => mcDiag (P := P₁) ((), p) ((), p) 1,
          ← (mc_alg (G := G) (I := Unit × P₀) (P := P₁)).2.2.2.2.2.2,
          Fintype.sum_prod_type fun iq : Unit × P₀ => mcDiag (P := P₁) iq iq 1,
          Fintype.sum_unique fun u : Unit => ∑ p : P₀, mcDiag (P := P₁) (u, p) (u, p) 1])⟩
  · let sP : P₁ := ⟨s, (hsmem s).mpr (Or.inr rfl)⟩
    have hsP1 : sP ≠ 1 := fun h => hs1 (congrArg Subtype.val h)
    have hP₁el : (Finset.univ : Finset P₁) = {1, sP} := by
      ext t; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact ((hsmem t.1).mp t.2).imp Subtype.ext Subtype.ext
    have hc2 : Fintype.card P₁ = 2 := by
      change (Finset.univ : Finset P₁).card = 2
      rw [hP₁el, Finset.card_pair hsP1.symm]
    obtain ⟨v, hvM, hvsa, hv2, hvaut⟩ := exists_anti_unitary hs1 hs2
    let V : HMC (Unit × P₀) P₁ →L[ℂ] _ := ∑ q : P₀, mcDiag ((), q) ((), q) (autG q.1 v)
    have hVQ : V ∈ Q₀ := by simpa [V] using hQ₀ v hvM 1
    have hVsa : star V = V := by
      dsimp [V]; rw [star_sum]; exact Finset.sum_congr rfl fun q _ => by
        rw [mc_alg.2.1, ← autG_props.2.2.2.1, hvsa.star_eq]
    let d11 : HMC (Unit × P₀) P₁ →L[ℂ] _ := mcDiag ((), 1) ((), 1) 1
    have he_two : e = (2 : ℂ)⁻¹ • (d11 + d11 * mcGrp sP) := by
      dsimp [d11]; rw [he, hc2]; push_cast; congr 1
      rw [hP₁el, Finset.sum_pair hsP1.symm, mc_alg.2.2.2.2.1, mul_one]
    have hVeV : e + V * e * star V = d11 := by
      have h1 : V * e * star V = (2 : ℂ)⁻¹ • (d11 - d11 * mcGrp sP) := by
        rw [hVsa, he_two, mul_smul_comm, smul_mul_assoc]; congr 1
        have hVd : V * d11 = mcDiag ((), 1) ((), 1) v := by
          dsimp [V, d11]; simp_rw [Finset.sum_mul, mc_alg.1]
          rw [Finset.sum_eq_single 1]
          · simp [autG_props.1]
          · intro q _ hq; exact ite_eq_right (by simp [hq])
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hdV : mcDiag (I := Unit × P₀) (P := P₁) ((), 1) ((), 1) v * V =
            mcDiag ((), 1) ((), 1) (v * v) := by
          dsimp [V]; simp_rw [Finset.mul_sum, mc_alg.1]
          rw [Finset.sum_eq_single 1]
          · simp [autG_props.1]
          · intro q _ hq; exact ite_eq_right (by simp [hq.symm])
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hsV : mcDiag (I := Unit × P₀) (P := P₁) ((), 1) ((), 1) v * (mcGrp sP * V) =
            -(d11 * mcGrp sP) := by
          dsimp [V]; simp_rw [Finset.mul_sum, mc_alg.2.2.2.2.2.1, ← mul_assoc, mc_alg.1]
          rw [Finset.sum_eq_single 1]
          · simp only [ite_true, Subgroup.coe_one, autG_props.1]
            rw [show (sP : G) = s from rfl, hvaut, mul_neg, hv2]
            rw [show mcDiag (I := Unit × P₀) (P := P₁) ((), 1) ((), 1) (-1) = -d11 by
              simp [d11, mcDiag, autG], neg_mul]
          · intro q _ hq; rw [ite_eq_right (by simp [hq.symm]), zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [mul_add, add_mul, ← mul_assoc V, hVd, hdV, hv2, mul_assoc _ (mcGrp sP), hsV,
          sub_eq_add_neg]
      rw [h1, he_two, ← smul_add, show d11 + d11 * mcGrp sP + (d11 - d11 * mcGrp sP) =
        d11 + d11 by abel, smul_add, ← add_smul, show (2⁻¹ : ℂ) + 2⁻¹ = 1 by norm_num, one_smul]
    have heG : e ∈ G₀ := subset_vonNeumannGenerate _ (Or.inr rfl)
    have hVG : V ∈ G₀ := subset_vonNeumannGenerate _ (Or.inl hVQ)
    have he11 : d11 ∈ G₀ :=
      hVeV ▸ G₀.add_mem heG (G₀.mul_mem (G₀.mul_mem hVG heG) (G₀.star_mem' hVG))
    have hes : d11 * mcGrp sP ∈ G₀ := by
      have h2e : d11 * mcGrp sP = (2 : ℂ) • e - d11 := by
        rw [he_two, smul_smul, show (2 : ℂ) * 2⁻¹ = 1 by norm_num, one_smul, add_sub_cancel_left]
      rw [h2e]; exact G₀.sub_mem (vna_smul_mem G₀ _ heG) he11
    let eqv := Fintype.equivFin (P₀ × Bool)
    refine ⟨he11_gen he11 (fun t => by
        rcases (hsmem t.1).mp t.2 with ht | ht
        · rw [show t = 1 from Subtype.ext ht, mc_alg.2.2.2.2.1, mul_one]; exact he11
        · rw [show t = sP from Subtype.ext ht]; exact hes),
      Fintype.card (P₀ × Bool),
      fun j => up (eqv.symm j).1 * if (eqv.symm j).2 then V else 1,
      fun _ => Q₀.mul_mem (hupQ _) (by split_ifs <;> [exact hVQ; exact Q₀.one_mem]), ?_⟩
    rw [eqv.symm.sum_comp fun pb : P₀ × Bool =>
      (up pb.1 * if pb.2 then V else 1) * e * star (up pb.1 * if pb.2 then V else 1),
      Fintype.sum_prod_type fun pb : P₀ × Bool =>
        (up pb.1 * if pb.2 then V else 1) * e * star (up pb.1 * if pb.2 then V else 1)]
    have hrow : ∀ p : P₀, ∑ b : Bool, (up p * if b then V else 1) * e *
        star (up p * if b then V else 1) = mcDiag ((), p⁻¹) ((), p⁻¹) 1 := fun p => by
      have h1 : (up p * V) * e * star (up p * V) + (up p * 1) * e * star (up p * 1) =
          up p * (e + V * e * star V) * star (up p) := by
        simp only [mul_one, star_mul, mul_add, add_mul, mul_assoc]; exact add_comm _ _
      rw [Fintype.sum_bool]; simp only [ite_true, Bool.false_eq_true, ite_false]
      rw [h1, hVeV, hup_conj]
    simp_rw [hrow]
    rw [show (∑ p : P₀, mcDiag (P := P₁) ((), p⁻¹) ((), p⁻¹) 1) =
        ∑ p : P₀, mcDiag (P := P₁) ((), p) ((), p) 1 from
        Equiv.sum_comp (Equiv.inv P₀) fun p => mcDiag (P := P₁) ((), p) ((), p) 1]
    rw [← (mc_alg (G := G) (I := Unit × P₀) (P := P₁)).2.2.2.2.2.2,
      Fintype.sum_prod_type fun iq : Unit × P₀ => mcDiag (P := P₁) iq iq 1,
      Fintype.sum_unique fun u : Unit => ∑ p : P₀, mcDiag (P := P₁) (u, p) (u, p) 1]

private theorem bh_step0_comp {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (P₀ P₁ : Subgroup G) [Fintype P₀] [Fintype P₁] {B₀ : VonNeumannAlgebra (HMC Unit P₀)}
    (hQprev : vonNeumannGenerate {T | ∃ W : (matCross Unit P₀).toStarSubalgebra,
        W.1 ∈ B₀ ∧ T = (stepHom P₀ P₁ W).1} =
      vonNeumannGenerate {T | ∃ y ∈ fixVNA P₁,
        T = ∑ iq : Unit × P₀, mcDiag (P := P₁) iq iq (autG (iq.2.1 * 1) y)}) :
    let e : HMC (Unit × P₀) P₁ →L[ℂ] _ :=
      (Fintype.card P₁ : ℂ)⁻¹ • ∑ t : P₁, mcDiag ((), 1) ((), 1) 1 * mcGrp t
    ∀ Z : (matCross Unit P₀).toStarSubalgebra, ∃ Y ∈ vonNeumannGenerate
      {T | ∃ W : (matCross Unit P₀).toStarSubalgebra,
        W.1 ∈ B₀ ∧ T = (stepHom P₀ P₁ W).1},
      e * (stepHom P₀ P₁ Z).1 * e = Y * e := by
  intro e
  let Qprev := vonNeumannGenerate {T | ∃ W : (matCross Unit P₀).toStarSubalgebra,
    W.1 ∈ B₀ ∧ T = (stepHom P₀ P₁ W).1}
  have hcomp : ∀ Z : (matCross Unit P₀).toStarSubalgebra,
      ∃ Y ∈ vonNeumannGenerate {T | ∃ W : (matCross Unit P₀).toStarSubalgebra,
        W.1 ∈ B₀ ∧ T = (stepHom P₀ P₁ W).1},
      e * (stepHom P₀ P₁ Z).1 * e = Y * e := fun Z => by
    let x0 := mcSlice Z.1 () () 1
    have hx0 : x0 ∈ grpVNA G := (matCross_decomp Z.2).1 () () 1
    let y : HG G →L[ℂ] HG G := (Fintype.card P₁ : ℂ)⁻¹ • ∑ s : P₁, autG s.1 x0
    have hy : y ∈ fixVNA P₁ := (mem_fixVNA_iff P₁ y).mpr
      ⟨vna_smul_mem (grpVNA G) _ ((grpVNA G).toStarSubalgebra.sum_mem
        fun _ _ => autG_mem_grpVNA _ hx0), fun h hh => by
        have has : autG h y = (Fintype.card P₁ : ℂ)⁻¹ • ∑ s : P₁, autG h (autG s.1 x0) := by
          dsimp only [y, autG]; simp only [mul_smul_comm, smul_mul_assoc, Finset.mul_sum,
            Finset.sum_mul]
        rw [has]; exact congrArg ((Fintype.card P₁ : ℂ)⁻¹ • ·)
          ((Finset.sum_congr rfl fun s _ => (autG_props.2.1 h s.1 x0).symm).trans
            (Equiv.sum_comp (Equiv.mulLeft (⟨h, hh⟩ : P₁)) fun s : P₁ => autG s.1 x0))⟩
    refine ⟨∑ iq : Unit × P₀, mcDiag (P := P₁) iq iq (autG (iq.2.1 * 1) y),
      hQprev.symm ▸ subset_vonNeumannGenerate _ ⟨y, hy, rfl⟩, ?_⟩
    have hrhs : (∑ iq : Unit × P₀, mcDiag (P := P₁) iq iq (autG (iq.2.1 * 1) y)) * e =
        (Fintype.card P₁ : ℂ)⁻¹ • ∑ t : P₁, mcDiag ((), 1) ((), 1) y * mcGrp t := by
      dsimp [e]; rw [mul_smul_comm]; congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single ((), 1)]
      · rw [← mul_assoc, mc_alg.1, ite_eq_left rfl, Subgroup.coe_one, mul_one, mul_one,
          autG_props.1]
      · intro iq _ hiq; rw [← mul_assoc, mc_alg.1, ite_eq_right hiq, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hsh : (stepHom P₀ P₁ Z).1 =
        ∑ p : P₀, ∑ q : P₀, mcDiag ((), q) ((), q * p) (autG q.1 (mcSlice Z.1 () () p)) := by
      change ∑ i : Unit, ∑ j : Unit, _ = _
      rw [Fintype.sum_unique fun i : Unit => ∑ j : Unit, ∑ p : P₀, ∑ q : P₀,
          mcDiag (P := P₁) (i, q) (j, q * p) (autG q.1 (mcSlice Z.1 i j p)),
        Fintype.sum_unique fun j : Unit => ∑ p : P₀, ∑ q : P₀,
          mcDiag (P := P₁) ((), q) (j, q * p) (autG q.1 (mcSlice Z.1 () j p))]
    rw [hrhs, hsh]; dsimp [e]
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    have hterm : ∀ (t₁ : P₁) (p q : P₀) (t₂ : P₁),
        mcDiag (I := Unit × P₀) (P := P₁) ((), 1) ((), 1) 1 * mcGrp t₁ *
          mcDiag ((), q) ((), q * p) (autG q.1 (mcSlice Z.1 () () p)) *
          (mcDiag ((), 1) ((), 1) 1 * mcGrp t₂) =
        if p = 1 ∧ q = 1 then mcDiag ((), 1) ((), 1) (autG t₁.1 x0) * mcGrp (t₁ * t₂) else 0 :=
      fun t₁ p q t₂ => by
        rw [mul_assoc _ (mcGrp t₁), mc_alg.2.2.2.2.2.1, ← mul_assoc _ _ (mcGrp t₁), mc_alg.1]
        by_cases hq : q = 1
        · subst hq; rw [ite_eq_left rfl, one_mul, Subgroup.coe_one, autG_props.1,
            mul_assoc _ (mcGrp t₁), ← mul_assoc (mcGrp t₁), mc_alg.2.2.2.2.2.1,
            autG_props.2.2.2.2, ← mul_assoc, ← mul_assoc, mc_alg.1]
          by_cases hp : p = 1
          · subst hp
            rw [ite_eq_left rfl, mul_one, one_mul, ite_eq_left ⟨rfl, rfl⟩, mul_assoc, mc_alg.2.2.1]
          · rw [ite_eq_right fun e' => hp (Prod.mk.inj e').2, ite_eq_right fun h => hp h.1,
              zero_mul, zero_mul]
        · rw [ite_eq_right fun e' => hq (Prod.mk.inj e').2.symm, ite_eq_right fun h => hq h.2,
            zero_mul,
            zero_mul]
    have hcoll : ∑ t₁ : P₁, ∑ p : P₀, ∑ q : P₀, ∑ t₂ : P₁,
        (if p = 1 ∧ q = 1 then mcDiag (I := Unit × P₀) (P := P₁) ((), 1) ((), 1) (autG t₁.1 x0) *
          mcGrp (t₁ * t₂) else 0) =
        ∑ t : P₁, ∑ t₁ : P₁, mcDiag ((), 1) ((), 1) (autG t₁.1 x0) * mcGrp t := by
      refine (Finset.sum_congr rfl fun t₁ _ => ?_).trans Finset.sum_comm
      rw [Finset.sum_eq_single 1, Finset.sum_eq_single 1]
      · exact (Finset.sum_congr rfl fun _ _ => ite_eq_left ⟨rfl, rfl⟩).trans
          (Equiv.sum_comp (Equiv.mulLeft t₁) fun t =>
            mcDiag (P := P₁) ((), 1) ((), 1) (autG t₁.1 x0) * mcGrp t)
      · intro q _ hq; simp [hq]
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro p _ hp; simp [hp]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have ht' : ∑ t₁ : P₁, ∑ t₂ : P₁, ∑ p : P₀, ∑ q : P₀,
        mcDiag (I := Unit × P₀) (P := P₁) ((), 1) ((), 1) 1 * mcGrp t₁ *
          mcDiag ((), q) ((), q * p) (autG q.1 (mcSlice Z.1 () () p)) *
          (mcDiag ((), 1) ((), 1) 1 * mcGrp t₂) =
        ∑ t : P₁, ∑ t₁ : P₁, mcDiag ((), 1) ((), 1) (autG t₁.1 x0) * mcGrp t :=
      (Finset.sum_congr rfl fun t₁ _ => Finset.sum_comm.trans
        (Finset.sum_congr rfl fun p _ => Finset.sum_comm.trans
          (Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun t₂ _ =>
            hterm t₁ p q t₂))).trans hcoll
    simp_rw [Finset.sum_mul]; rw [ht']; simp_rw [y, show ∀ t : P₁,
      mcDiag (I := Unit × P₀) (P := P₁) ((), 1) ((), 1)
        ((Fintype.card P₁ : ℂ)⁻¹ • ∑ s : P₁, autG s.1 x0) * mcGrp t =
      (Fintype.card P₁ : ℂ)⁻¹ • ∑ s : P₁, mcDiag ((), 1) ((), 1) (autG s.1 x0) * mcGrp t
      from fun _ => by
        simp only [mcDiag, autG, clm_sum_comp, clm_comp_sum, ContinuousLinearMap.comp_smul,
          ContinuousLinearMap.smul_comp, mul_smul_comm, smul_mul_assoc, Finset.mul_sum,
            Finset.sum_mul, Finset.smul_sum]
        exact Finset.sum_comm, Finset.smul_sum, smul_smul]
  exact hcomp

private theorem bh_step0_mk {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (P₀ P₁ : Subgroup G) [Fintype P₀] [Fintype P₁] :
    let lam : ℝ := ((Fintype.card P₀ * Fintype.card P₁ : ℕ) : ℝ)
    let e : HMC (Unit × P₀) P₁ →L[ℂ] _ :=
      (Fintype.card P₁ : ℂ)⁻¹ • ∑ t : P₁, mcDiag ((), 1) ((), 1) 1 * mcGrp t
    ∀ heM : e ∈ matCross (Unit × P₀) P₁, ∀ Z : (matCross Unit P₀).toStarSubalgebra,
      (mcTrace (Unit × P₀) P₁).toFun ⟨(stepHom P₀ P₁ Z).1 * e,
        (matCross (Unit × P₀) P₁).mul_mem (stepHom P₀ P₁ Z).2 heM⟩ =
      ((lam⁻¹ : ℝ) : ℂ) * (mcTrace Unit P₀).toFun Z := by
  intro lam e heM
  let Q₁ := matCross (Unit × P₀) P₁
  have hmk : ∀ Z : (matCross Unit P₀).toStarSubalgebra,
      (mcTrace (Unit × P₀) P₁).toFun ⟨(stepHom P₀ P₁ Z).1 * e,
        Q₁.mul_mem (stepHom P₀ P₁ Z).2 heM⟩ =
      ((lam⁻¹ : ℝ) : ℂ) * (mcTrace Unit P₀).toFun Z := fun Z =>
    mcTrace_stepHom_mul P₀ P₁ Z e heM rfl fun a q => by
      have he_sl : ∀ v : Unit × P₀, mcSlice e v (a, q) 1 =
          if v = ((), 1) ∧ q = 1 then (Fintype.card P₁ : ℂ)⁻¹ • 1 else 0 := fun v => by
        dsimp only [e]; rw [mcSlice_smul, mcSlice_sum]
        have h1 : ∀ t : P₁, mcSlice (mcDiag (I := Unit × P₀) (P := P₁) ((), 1) ((), 1) 1 *
            mcGrp t) v (a, q) 1 = if v = ((), 1) ∧ (a, q) = ((), 1) ∧ (1 : P₁) = t then 1 else 0 :=
          fun t => (mcSlice_eval (G := G) (I := Unit × P₀) (P := P₁)).1 _ _ 1 t v (a, q) 1
        simp_rw [h1]; rw [Finset.sum_eq_single 1]
        · cases a; by_cases h : v = ((), 1) ∧ q = 1 <;> simp [h]
        · intro t _ ht; exact ite_eq_right fun h => ht h.2.2.symm
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [mcSlice_mul (stepHom P₀ P₁ Z).2 heM]
      refine (Finset.sum_congr rfl fun v _ => (Finset.sum_eq_single 1
        (fun r _ hr => by rw [mcSlice_stepHom, ite_eq_right hr, zero_mul])
        fun hm => absurd (Finset.mem_univ _) hm).trans (by
          rw [mcSlice_stepHom, ite_eq_left rfl, inv_one, one_mul, Subgroup.coe_one, autG_props.1,
            he_sl v])).trans ?_
      rw [Finset.sum_eq_single ((), 1)]
      · cases a; by_cases hq : q = 1 <;> simp [hq, autG_props.1]
      · intro v _ hv; simp [hv]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  exact hmk

private theorem bh_step0_cm {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (P₀ P₁ : Subgroup G) [Fintype P₀] [Fintype P₁] {B₀ : VonNeumannAlgebra (HMC Unit P₀)}
    (hQprev : vonNeumannGenerate {T | ∃ W : (matCross Unit P₀).toStarSubalgebra,
        W.1 ∈ B₀ ∧ T = (stepHom P₀ P₁ W).1} =
      vonNeumannGenerate {T | ∃ y ∈ fixVNA P₁,
        T = ∑ iq : Unit × P₀, mcDiag (P := P₁) iq iq (autG (iq.2.1 * 1) y)}) :
    let e : HMC (Unit × P₀) P₁ →L[ℂ] _ :=
      (Fintype.card P₁ : ℂ)⁻¹ • ∑ t : P₁, mcDiag ((), 1) ((), 1) 1 * mcGrp t
    ∀ Z : (matCross Unit P₀).toStarSubalgebra, Z.1 ∈ B₀ →
      e * (stepHom P₀ P₁ Z).1 = (stepHom P₀ P₁ Z).1 * e := by
  intro e
  have hcmB : ∀ y ∈ fixVNA P₁,
      e * (∑ iq : Unit × P₀, mcDiag (P := P₁) iq iq (autG (iq.2.1 * 1) y)) =
      (∑ iq : Unit × P₀, mcDiag (P := P₁) iq iq (autG (iq.2.1 * 1) y)) * e := fun y hy => by
    dsimp [e]; rw [smul_mul_assoc, mul_smul_comm]; congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [eq_comm, Finset.sum_comm, eq_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single ((), 1), Finset.sum_eq_single ((), 1)]
    · rw [mul_assoc, mc_alg.2.2.2.2.2.1, ← mul_assoc, mc_alg.1, ite_eq_left rfl, one_mul,
        ← mul_assoc, mc_alg.1, ite_eq_left rfl, Subgroup.coe_one, mul_one, mul_one, autG_props.1,
        ((mem_fixVNA_iff P₁ y).mp hy).2 t.1 t.2]
    · intro iq _ hiq; rw [← mul_assoc, mc_alg.1, ite_eq_right hiq, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro iq _ hiq
      rw [mul_assoc, mc_alg.2.2.2.2.2.1, ← mul_assoc, mc_alg.1, ite_eq_right hiq.symm, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hcm : ∀ Z : (matCross Unit P₀).toStarSubalgebra, Z.1 ∈ B₀ →
      e * (stepHom P₀ P₁ Z).1 = (stepHom P₀ P₁ Z).1 * e := fun Z hZ =>
    (VonNeumannAlgebra.mem_commutant_iff.mp (mem_comm_of_gen hQprev e (by
      rintro _ ⟨y, hy, rfl⟩; refine ⟨hcmB y hy, ?_⟩
      simpa [star_sum, mc_alg.2.1, autG_props.2.2.2.1] using
        hcmB (star y) ((fixVNA P₁).star_mem' hy)))
      _ (subset_vonNeumannGenerate _ ⟨Z, hZ, rfl⟩)).symm
  exact hcm

private theorem bh_step0 {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (P₀ P₁ : Subgroup G) [Fintype P₀] [i1 : Fintype P₁]
    (Q : Subgroup G) [iQ : Fintype Q] (hQ : Q = P₁)
    (hP₁kind : P₁ = ⊥ ∨ ∃ s : G, s ≠ 1 ∧ s * s = 1 ∧ ∀ g, g ∈ P₁ ↔ g = 1 ∨ g = s) :
    let lam : ℝ := ((Fintype.card P₀ * Fintype.card P₁ : ℕ) : ℝ)
    ∃ (K : Type) (iN : NormedAddCommGroup K) (iI : letI := iN; InnerProductSpace ℂ K)
      (iC : letI := iN; CompleteSpace K),
      letI := iN; letI := iI; letI := iC
      ∃ (M₀ M₁ : VonNeumannAlgebra K)
        (Φ : (matCross Unit P₀).toStarSubalgebra ≃⋆ₐ[ℂ] M₀.toStarSubalgebra)
        (Ψ : (matCross (Unit × P₀) Q).toStarSubalgebra ≃⋆ₐ[ℂ] M₁.toStarSubalgebra)
        (Ω : K),
        M₀ ≤ M₁ ∧ IsStandardBasicConstruction
          (vonNeumannGenerate {T | ∃ y ∈ fixVNA P₁,
            T = ∑ i : Unit, mcDiag (P := P₀) i i (autG (1 : G) y)})
          (matCross Unit P₀) M₀ M₁ Φ Ω lam ∧
        ∀ Z, (Ψ (stepHom P₀ Q Z)).1 = (Φ Z).1 := by
  cases hQ; cases Subsingleton.elim iQ i1; intro lam
  have hlam : 0 < lam := Nat.cast_pos.mpr (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  let Q₀ := stepImg (I := Unit) P₀ P₁
  let Q₁ := matCross (Unit × P₀) P₁
  let e : HMC (Unit × P₀) P₁ →L[ℂ] _ :=
    (Fintype.card P₁ : ℂ)⁻¹ • ∑ t : P₁, mcDiag ((), 1) ((), 1) 1 * mcGrp t
  have heM : e ∈ Q₁ := vna_smul_mem Q₁ _ (Q₁.toStarSubalgebra.sum_mem fun t _ =>
    Q₁.mul_mem (subset_vonNeumannGenerate _ (Or.inl ⟨_, _, 1, (grpVNA G).one_mem, rfl⟩))
      (subset_vonNeumannGenerate _ (Or.inr ⟨t, rfl⟩)))
  have hesa : IsSelfAdjoint e := by
    dsimp [e]; rw [IsSelfAdjoint, star_smul,
      show star ((Fintype.card P₁ : ℂ)⁻¹) = (Fintype.card P₁ : ℂ)⁻¹ by simp, star_sum]
    congr 1; exact (Equiv.sum_comp (Equiv.inv P₁) fun t : P₁ =>
      star (mcDiag (I := Unit × P₀) (P := P₁) ((), 1) ((), 1) 1 * mcGrp t)).symm.trans
      (Finset.sum_congr rfl fun t _ => by
        rw [show (Equiv.inv P₁) t = t⁻¹ from rfl, star_mul, mc_alg.2.2.2.1, inv_inv, mc_alg.2.1,
          star_one, mc_alg.2.2.2.2.2.1, autG_props.2.2.2.2])
  have heid : e * e = e := by
    dsimp [e]; rw [smul_mul_smul_comm, Finset.sum_mul]
    have hs : ∑ t₁ : P₁, (mcDiag (I := Unit × P₀) (P := P₁) ((), 1) ((), 1) 1 * mcGrp t₁) *
        ∑ t₂ : P₁, mcDiag ((), 1) ((), 1) 1 * mcGrp t₂ =
        (Fintype.card P₁ : ℂ) • ∑ t : P₁, mcDiag ((), 1) ((), 1) 1 * mcGrp t := by
      simp_rw [Finset.mul_sum, mul_assoc, ← mul_assoc (mcGrp _), mc_alg.2.2.2.2.2.1,
        autG_props.2.2.2.2, mul_assoc (mcDiag _ _ 1), mc_alg.2.2.1, ← mul_assoc, mc_alg.1]
      refine (Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => by
        rw [ite_eq_left trivial, mul_one]).trans ?_
      have h1 : ∀ t₁ : P₁, ∑ t₂ : P₁, mcDiag (I := Unit × P₀) (P := P₁) ((), 1) ((), 1) 1 *
          mcGrp (t₁ * t₂) = ∑ t : P₁, mcDiag ((), 1) ((), 1) 1 * mcGrp t := fun t₁ =>
        Equiv.sum_comp (Equiv.mulLeft t₁)
          fun t => mcDiag (I := Unit × P₀) (P := P₁) ((), 1) ((), 1) 1 * mcGrp t
      simp_rw [h1, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hs, smul_smul, mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      mul_one]
  have hmk := bh_step0_mk P₀ P₁ heM
  let B₀ : VonNeumannAlgebra (HMC Unit P₀) := vonNeumannGenerate
    {T | ∃ y ∈ fixVNA P₁, T = ∑ i : Unit, mcDiag (P := P₀) i i (autG (1 : G) y)}
  have hB₀ : B₀ ≤ matCross Unit P₀ := vonNeumannGenerate_le_iff.mpr fun _ ⟨_, hy, hT⟩ =>
    hT ▸ (matCross Unit P₀).toStarSubalgebra.sum_mem fun _ _ => subset_vonNeumannGenerate _
      (Or.inl ⟨_, _, _, autG_mem_grpVNA _ ((mem_fixVNA_iff P₁ _).mp hy).1, rfl⟩)
  have hQprev : vonNeumannGenerate {T | ∃ W : (matCross Unit P₀).toStarSubalgebra,
      W.1 ∈ B₀ ∧ T = (stepHom P₀ P₁ W).1} =
      vonNeumannGenerate {T | ∃ y ∈ fixVNA P₁,
        T = ∑ iq : Unit × P₀, mcDiag (P := P₁) iq iq (autG (iq.2.1 * 1) y)} :=
    diagBase_step P₀ P₁ (fun _ : Unit => (1 : G)) (fixVNA P₁)
      fun _ h => ((mem_fixVNA_iff P₁ _).mp h).1
  have hcm := bh_step0_cm P₀ P₁ hQprev
  have hcomp := bh_step0_comp P₀ P₁ hQprev
  have hgc := bh_step0_gc P₀ P₁ hP₁kind e rfl heM
  exact step_markov_bc P₀ P₁ B₀ hB₀ (lam := lam) hlam e heM hesa heid
    hgc.1 hmk hcm hcomp hgc.2

private theorem bh_stepSucc_cov {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (I₀ : Type) [Fintype I₀] [DecidableEq I₀] [Nonempty I₀]
    (R P : Subgroup G) [Fintype R] [Fintype P]
    (χ : R → R → ℂ) (hχm : ∀ a s₁ s₂, χ a s₁ * star (χ a s₂) = χ a (s₁ * s₂⁻¹))
    (hχs : ∀ s : R, ∑ a : R, χ a s = if s = 1 then (Fintype.card R : ℂ) else 0) :
    let e : HMC ((I₀ × R) × P) R →L[ℂ] _ := (Fintype.card R : ℂ)⁻¹ •
      ∑ i₀ : I₀, ∑ s₁ : R, ∑ s₂ : R, mcDiag ((i₀, s₁), 1) ((i₀, s₂), 1) 1 * mcGrp (s₁ * s₂⁻¹)
    ∃ (m : ℕ) (w : Fin m → HMC ((I₀ × R) × P) R →L[ℂ] _),
      (∀ j, w j ∈ stepImg (I := I₀ × R) P R) ∧ ∑ j, w j * e * star (w j) = 1 := by
  intro e
  let Q₀ := stepImg (I := I₀ × R) P R
  let up (p : P) : HMC ((I₀ × R) × P) R →L[ℂ] _ :=
    ∑ a : I₀ × R, ∑ q : P, mcDiag (a, q) (a, q * p) 1
  let da (c : R) : HMC ((I₀ × R) × P) R →L[ℂ] _ :=
    ∑ a : I₀ × R, χ c a.2 • ∑ q : P, mcDiag (a, q) (a, q) 1
  have hrowQ : ∀ a : I₀ × R, ∀ p : P,
      (∑ q : P, mcDiag (P := R) (a, q) (a, q * p) 1) ∈ Q₀ := fun a p => by
    have hb := stepHom_basis (I := I₀ × R) P R a a 1 (grpVNA G).one_mem p
    simp only [autG_props.2.2.2.2] at hb
    exact hb ▸ subset_vonNeumannGenerate _ ⟨_, rfl⟩
  have hupQ : ∀ p, up p ∈ Q₀ := fun p => Q₀.toStarSubalgebra.sum_mem fun a _ => hrowQ a p
  have hdaQ : ∀ c, da c ∈ Q₀ := fun c => Q₀.toStarSubalgebra.sum_mem fun a _ =>
    vna_smul_mem Q₀ _ (by simpa only [mul_one] using hrowQ a 1)
  have hsum_d : ∑ c : R, da c * e * star (da c) =
      ∑ a : I₀ × R, mcDiag (a, 1) (a, 1) 1 := by
    have h1 : ∀ c : R, da c * e * star (da c) = (Fintype.card R : ℂ)⁻¹ •
        ∑ i₀ : I₀, ∑ s₁ : R, ∑ s₂ : R, χ c (s₁ * s₂⁻¹) •
          (mcDiag ((i₀, s₁), 1) ((i₀, s₂), 1) 1 * mcGrp (s₁ * s₂⁻¹)) := fun c => by
      dsimp [e]; rw [mul_smul_comm, smul_mul_assoc]; congr 1
      have hdL : ∀ i₀ s₁ s₂, da c * mcDiag ((i₀, s₁), 1) ((i₀, s₂), 1) 1 =
          χ c s₁ • mcDiag ((i₀, s₁), 1) ((i₀, s₂), 1) 1 := fun i₀ s₁ s₂ => by
        dsimp [da]; simp_rw [Finset.sum_mul, smul_mul_assoc, Finset.sum_mul, mc_alg.1, mul_one]
        rw [Finset.sum_eq_single (i₀, s₁)]
        · congr 1; rw [Finset.sum_eq_single 1]
          · simp
          · intro q _ hq; simp [hq]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro a _ ha; rw [Finset.sum_eq_zero fun _ _ => ite_eq_right (by simp [ha]), smul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hdR : ∀ i₀ s₁ s₂ (r : R),
          mcDiag ((i₀, s₁), 1) ((i₀, s₂), 1) 1 * mcGrp r * star (da c) =
          star (χ c s₂) • (mcDiag ((i₀, s₁), 1) ((i₀, s₂), 1) 1 * mcGrp r) :=
        fun i₀ s₁ s₂ r => by
          dsimp [da]; simp_rw [star_sum, star_smul, star_sum, mc_alg.2.1, star_one, Finset.mul_sum,
            mul_smul_comm, Finset.mul_sum, mul_assoc, mc_alg.2.2.2.2.2.1, autG_props.2.2.2.2,
            ← mul_assoc, mc_alg.1]
          rw [Finset.sum_eq_single (i₀, s₂)]
          · congr 1; rw [Finset.sum_eq_single 1]
            · simp
            · intro q _ hq; rw [ite_eq_right (by simp [hq.symm]), zero_mul]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro a _ ha
            rw [Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right (by simp [ha.symm]), zero_mul],
              smul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun s₁ _ =>
        Finset.sum_congr rfl fun s₂ _ => by
          rw [← mul_assoc (da c), hdL, smul_mul_assoc, smul_mul_assoc, hdR, smul_smul, hχm]
    simp_rw [h1, ← Finset.smul_sum]
    have hsw : ∑ c : R, ∑ i₀ : I₀, ∑ s₁ : R, ∑ s₂ : R, χ c (s₁ * s₂⁻¹) •
        (mcDiag (I := (I₀ × R) × P) (P := R) ((i₀, s₁), 1) ((i₀, s₂), 1) 1 * mcGrp (s₁ * s₂⁻¹)) =
        (Fintype.card R : ℂ) • ∑ a : I₀ × R, mcDiag (a, 1) (a, 1) 1 := by
      rw [Finset.sum_comm, Fintype.sum_prod_type fun a : I₀ × R =>
        mcDiag (I := (I₀ × R) × P) (P := R) (a, 1) (a, 1) 1, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i₀ _ => ?_
      rw [Finset.sum_comm, Finset.smul_sum]; refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul, hχs]
      rw [Finset.sum_eq_single s₁]
      · simp [mc_alg.2.2.2.2.1]
      · intro s₂ _ hs; rw [ite_eq_right fun e' => hs (eq_of_mul_inv_eq_one e').symm, zero_smul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsw, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
  have htot : ∑ p : P, ∑ c : R, (up p * da c) * e * star (up p * da c) = 1 := by
    have h1 : ∀ p : P, ∑ c : R, (up p * da c) * e * star (up p * da c) =
        ∑ a : I₀ × R, mcDiag (a, p⁻¹) (a, p⁻¹) 1 := fun p => by
      have hf : ∑ c : R, (up p * da c) * e * star (up p * da c) =
          up p * (∑ c : R, da c * e * star (da c)) * star (up p) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, star_mul, mul_assoc]
      rw [hf, hsum_d, Finset.mul_sum]; simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      have huL : up p * mcDiag (a, 1) (a, 1) 1 = mcDiag (a, p⁻¹) (a, 1) 1 := by
        dsimp [up]; simp_rw [Finset.sum_mul, mc_alg.1, mul_one]
        rw [Finset.sum_eq_single a, Finset.sum_eq_single p⁻¹]
        · simp
        · intro q _ hq
          exact ite_eq_right fun e' => hq (eq_inv_of_mul_eq_one_left (Prod.mk.inj e').2)
        · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro b _ hb; exact Finset.sum_eq_zero fun _ _ => ite_eq_right (by simp [hb])
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [huL]; dsimp [up]
      simp_rw [star_sum, mc_alg.2.1, star_one, Finset.mul_sum, mc_alg.1, mul_one]
      rw [Finset.sum_eq_single a, Finset.sum_eq_single p⁻¹]
      · simp
      · intro q _ hq
        exact ite_eq_right fun e' => hq (eq_inv_of_mul_eq_one_left (Prod.mk.inj e').2.symm)
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro b _ hb; exact Finset.sum_eq_zero fun _ _ => ite_eq_right (by simp [hb.symm])
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [h1]; rw [Finset.sum_comm,
      ← (mc_alg (G := G) (I := (I₀ × R) × P) (P := R)).2.2.2.2.2.2,
      Fintype.sum_prod_type fun aq : (I₀ × R) × P =>
        mcDiag (I := (I₀ × R) × P) (P := R) aq aq 1]
    exact Finset.sum_congr rfl fun a _ => Equiv.sum_comp (Equiv.inv P)
      fun q => mcDiag (P := R) (a, q) (a, q) 1
  let eqv := Fintype.equivFin (P × R)
  exact ⟨Fintype.card (P × R), fun j => up (eqv.symm j).1 * da (eqv.symm j).2,
    fun j => Q₀.mul_mem (hupQ _) (hdaQ _),
    (Equiv.sum_comp eqv.symm fun pc : P × R =>
      (up pc.1 * da pc.2) * e * star (up pc.1 * da pc.2)).trans
      ((Fintype.sum_prod_type _).trans htot)⟩

private theorem bh_stepSucc_gen {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (I₀ : Type) [Fintype I₀] [DecidableEq I₀] [Nonempty I₀]
    (R P : Subgroup G) [Fintype R] [Fintype P]
    (e : HMC ((I₀ × R) × P) R →L[ℂ] HMC ((I₀ × R) × P) R)
    (he : e = (Fintype.card R : ℂ)⁻¹ •
      ∑ i₀ : I₀, ∑ s₁ : R, ∑ s₂ : R, mcDiag ((i₀, s₁), 1) ((i₀, s₂), 1) 1 * mcGrp (s₁ * s₂⁻¹))
    (heM : e ∈ matCross ((I₀ × R) × P) R) :
    matCross ((I₀ × R) × P) R = vonNeumannGenerate ((stepImg (I := I₀ × R) P R : Set _) ∪ {e}) := by
  let G₁ := vonNeumannGenerate ((stepImg (I := I₀ × R) P R : Set _) ∪ {e})
  have hQ₀ : ∀ a b, ∀ x ∈ grpVNA G, ∀ p : P,
      ∑ q : P, mcDiag (I := (I₀ × R) × P) (P := R) (a, q) (b, q * p) (autG q.1 x) ∈ G₁ :=
    fun a b x hx p => subset_vonNeumannGenerate _ (Or.inl
      (stepHom_basis P R a b x hx p ▸ subset_vonNeumannGenerate _ ⟨_, rfl⟩))
  have hd : ∀ a : I₀ × R, ∑ q : P, mcDiag (I := (I₀ × R) × P) (P := R) (a, q) (a, q) 1 ∈ G₁ :=
    fun a => by simpa [autG_props.2.2.2.2] using hQ₀ a a 1 (grpVNA G).one_mem 1
  have hu : ∀ p : P, ∑ a : I₀ × R, ∑ q : P,
      mcDiag (I := (I₀ × R) × P) (P := R) (a, q) (a, q * p) 1 ∈ G₁ :=
    fun p => G₁.toStarSubalgebra.sum_mem fun a _ => by
      simpa [autG_props.2.2.2.2] using hQ₀ a a 1 (grpVNA G).one_mem p
  have hcut : ∀ i₀ s₁ s₂,
      mcDiag (I := (I₀ × R) × P) (P := R) ((i₀, s₁), 1) ((i₀, s₂), 1) 1 *
        mcGrp (s₁ * s₂⁻¹) ∈ G₁ := fun i₀ s₁ s₂ => by
    have hm := vna_smul_mem G₁ (Fintype.card R : ℂ) (G₁.mul_mem (G₁.mul_mem (hd (i₀, s₁))
      (subset_vonNeumannGenerate _ (Or.inr rfl))) (hd (i₀, s₂)))
    have heq : (Fintype.card R : ℂ) •
        ((∑ q : P, mcDiag (I := (I₀ × R) × P) (P := R) ((i₀, s₁), q) ((i₀, s₁), q) 1) * e *
         (∑ q : P, mcDiag ((i₀, s₂), q) ((i₀, s₂), q) 1)) =
        mcDiag ((i₀, s₁), 1) ((i₀, s₂), 1) 1 * mcGrp (s₁ * s₂⁻¹) := by
      rw [he, mul_smul_comm, smul_mul_assoc, smul_smul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
      have hL : (∑ q : P, mcDiag (I := (I₀ × R) × P) (P := R) ((i₀, s₁), q) ((i₀, s₁), q) 1) *
          (∑ j₀ : I₀, ∑ t₁ : R, ∑ t₂ : R, mcDiag ((j₀, t₁), 1) ((j₀, t₂), 1) 1 * mcGrp (t₁ *
            t₂⁻¹)) =
          ∑ t₂ : R, mcDiag ((i₀, s₁), 1) ((i₀, t₂), 1) 1 * mcGrp (s₁ * t₂⁻¹) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc, mc_alg.1, mul_one]
        rw [Finset.sum_eq_single (1 : P), Finset.sum_eq_single i₀, Finset.sum_eq_single s₁]
        · simp only [ite_true]
        · intro t₁ _ ht; exact Finset.sum_eq_zero fun _ _ => by
            rw [ite_eq_right fun e' => ht (Prod.mk.inj (Prod.mk.inj e').1).2.symm, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro j₀ _ hj; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            rw [ite_eq_right fun e' => hj (Prod.mk.inj (Prod.mk.inj e').1).1.symm, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro q _ hq; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by
              rw [ite_eq_right fun e' => hq (Prod.mk.inj e').2, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hL]; simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc, mc_alg.2.2.2.2.2.1,
        autG_props.2.2.2.2, ← mul_assoc, mc_alg.1, mul_one]
      rw [Finset.sum_eq_single s₂, Finset.sum_eq_single (1 : P)]
      · simp only [ite_true]
      · intro r _ hr; rw [ite_eq_right fun e' => hr (Prod.mk.inj e').2.symm, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro t₂ _ ht; exact Finset.sum_eq_zero fun _ _ => by
          rw [ite_eq_right fun e' => ht (Prod.mk.inj (Prod.mk.inj e').1).2, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rwa [heq] at hm
  have he11 : ∀ a : I₀ × R, mcDiag (I := (I₀ × R) × P) (P := R) (a, 1) (a, 1) 1 ∈ G₁ :=
    fun ⟨i₀, s⟩ => by simpa [mc_alg.2.2.2.2.1] using hcut i₀ s s
  have heab : ∀ w₁ w₂ : (I₀ × R) × P, mcDiag (I := (I₀ × R) × P) (P := R) w₁ w₂ 1 ∈ G₁ :=
    fun ⟨a, p₁⟩ ⟨b, p₂⟩ => by
      have hm := G₁.mul_mem (G₁.mul_mem (G₁.mul_mem (hu p₁⁻¹) (he11 a))
        (hQ₀ a b 1 (grpVNA G).one_mem 1)) (G₁.mul_mem (he11 b) (hu p₂))
      have hL : (∑ c : I₀ × R, ∑ q : P, mcDiag (I := (I₀ × R) × P) (P := R) (c, q) (c, q *
        p₁⁻¹) 1) *
          mcDiag (a, 1) (a, 1) 1 = mcDiag (a, p₁) (a, 1) 1 := by
        simp_rw [Finset.sum_mul, mc_alg.1, mul_one]
        rw [Finset.sum_eq_single a, Finset.sum_eq_single p₁]
        · simp
        · intro q _ hq; exact ite_eq_right fun e' => hq (eq_of_mul_inv_eq_one (Prod.mk.inj e').2)
        · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro c _ hc; exact Finset.sum_eq_zero fun _ _ => ite_eq_right (by simp [hc])
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hM : mcDiag (I := (I₀ × R) × P) (P := R) (a, p₁) (a, 1) 1 *
          (∑ q : P, mcDiag (a, q) (b, q * 1) (autG q.1 1)) = mcDiag (a, p₁) (b, 1) 1 := by
        simp_rw [Finset.mul_sum, mc_alg.1, autG_props.2.2.2.2, mul_one]
        rw [Finset.sum_eq_single 1]
        · simp
        · intro q _ hq; exact ite_eq_right (by simp [hq.symm])
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hR : mcDiag (I := (I₀ × R) × P) (P := R) (b, 1) (b, 1) 1 *
          (∑ c : I₀ × R, ∑ q : P, mcDiag (c, q) (c, q * p₂) 1) = mcDiag (b, 1) (b, p₂) 1 := by
        simp_rw [Finset.mul_sum, mc_alg.1, mul_one]
        rw [Finset.sum_eq_single b, Finset.sum_eq_single 1]
        · simp
        · intro q _ hq; exact ite_eq_right (by simp [hq.symm])
        · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro c _ hc; exact Finset.sum_eq_zero fun _ _ => ite_eq_right (by simp [hc.symm])
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rwa [hL, hM, hR, mc_alg.1, ite_eq_left rfl, mul_one] at hm
  refine le_antisymm (vonNeumannGenerate_le_iff.mpr fun _ hT => ?_)
    (vonNeumannGenerate_le_iff.mpr fun _ h => h.elim (fun h0 => stepImg_le P R h0) (· ▸ heM))
  rcases hT with ⟨w₁, w₂, x, hx, rfl⟩ | ⟨r, rfl⟩
  · have hm := G₁.mul_mem (G₁.mul_mem (heab w₁ (w₁.1, 1)) (hQ₀ w₁.1 w₂.1 x hx 1))
      (heab (w₂.1, 1) w₂)
    have h1 : mcDiag (I := (I₀ × R) × P) (P := R) w₁ (w₁.1, 1) 1 *
        (∑ q : P, mcDiag (w₁.1, q) (w₂.1, q * 1) (autG q.1 x)) = mcDiag w₁ (w₂.1, 1) x := by
      simp_rw [Finset.mul_sum, mc_alg.1, one_mul]
      rw [Finset.sum_eq_single 1]
      · simp [autG_props.1]
      · intro q _ hq; exact ite_eq_right (by simp [hq.symm])
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rwa [h1, mc_alg.1, ite_eq_left rfl, mul_one] at hm
  · let i₀ : I₀ := Classical.arbitrary I₀
    have h1 : ∀ w : (I₀ × R) × P,
        mcDiag (I := (I₀ × R) × P) (P := R) w ((i₀, r), 1) 1 *
          (mcDiag ((i₀, r), 1) ((i₀, 1), 1) 1 * mcGrp (r * 1⁻¹)) *
          mcDiag ((i₀, 1), 1) w 1 = mcDiag w w 1 * mcGrp r := fun w => by
      simp only [inv_one, mul_one, ← mul_assoc, mc_alg.1, ite_true]
      rw [mul_assoc, mc_alg.2.2.2.2.2.1, autG_props.2.2.2.2, ← mul_assoc, mc_alg.1,
        ite_eq_left rfl, mul_one]
    have hgr : mcGrp (I := (I₀ × R) × P) r = ∑ w : (I₀ × R) × P,
        mcDiag w ((i₀, r), 1) 1 * (mcDiag ((i₀, r), 1) ((i₀, 1), 1) 1 * mcGrp (r * 1⁻¹)) *
          mcDiag ((i₀, 1), 1) w 1 := by simp_rw [h1, ← Finset.sum_mul, mc_alg.2.2.2.2.2.2, one_mul]
    rw [hgr]; exact G₁.toStarSubalgebra.sum_mem fun w _ =>
      G₁.mul_mem (G₁.mul_mem (heab w _) (hcut i₀ r 1)) (heab _ w)

private theorem bh_step2 {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {I₀ : Type} [Fintype I₀] [DecidableEq I₀] [Nonempty I₀]
    (R P : Subgroup G) [Fintype R] [Fintype P] (W : (matCross I₀ R).toStarSubalgebra) :
    (stepHom P R (stepHom R P W)).1 = ∑ i : I₀, ∑ j : I₀, ∑ r : R, ∑ s : R, ∑ q : P,
      mcDiag ((i, s), q) ((j, s * r), q) (autG (q.1 * s.1) (mcSlice W.1 i j r)) := by
  let g (t : (I₀ × I₀) × (R × R)) := mcDiag (P := P) (t.1.1, t.2.2) (t.1.2, t.2.2 * t.2.1)
    (autG t.2.2.1 (mcSlice W.1 t.1.1 t.1.2 t.2.1))
  let h (t : (I₀ × I₀) × (R × R)) : HMC ((I₀ × R) × P) R →L[ℂ] _ := ∑ q : P,
    mcDiag ((t.1.1, t.2.2), q) ((t.1.2, t.2.2 * t.2.1), q)
      (autG (q.1 * t.2.2.1) (mcSlice W.1 t.1.1 t.1.2 t.2.1))
  have hg : ∀ t, g t ∈ matCross (I₀ × R) P := fun t => subset_vonNeumannGenerate _
    (Or.inl ⟨_, _, _, autG_mem_grpVNA _ ((matCross_decomp W.2).1 _ _ _), rfl⟩)
  have hlin : ∀ t, (stepHom (I := I₀ × R) P R ⟨g t, hg t⟩).1 = h t := fun t => by
    have hb := stepHom_basis (I := I₀ × R) P R (t.1.1, t.2.2) (t.1.2, t.2.2 * t.2.1)
      (autG t.2.2.1 (mcSlice W.1 t.1.1 t.1.2 t.2.1))
      (autG_mem_grpVNA _ ((matCross_decomp W.2).1 _ _ _)) 1
    have h1 : g t * mcGrp 1 = g t := by
      rw [(mc_alg (G := G) (I := I₀ × R) (P := P)).2.2.2.2.1, mul_one]
    exact (congrArg (fun X => (stepHom P R X).1) (Subtype.ext h1.symm)).trans
      (hb.trans (Finset.sum_congr rfl fun q _ => by rw [mul_one, autG_props.2.1]))
  have hsum : stepHom R P W = ⟨∑ t, g t, (matCross (I₀ × R) P).toStarSubalgebra.sum_mem
      fun t _ => hg t⟩ := Subtype.ext (by
    change ∑ i, ∑ j, ∑ r, ∑ s, g ((i, j), (r, s)) = ∑ t, g t
    rw [Fintype.sum_prod_type g]
    simp_rw [Fintype.sum_prod_type fun ij : I₀ × I₀ => ∑ rs : R × R, g (ij, rs),
      Fintype.sum_prod_type fun rs : R × R => g (_, rs)])
  rw [hsum, starAlgHom_sum_val (stepHom (I := I₀ × R) P R) Finset.univ g hg]
  simp_rw [hlin]
  change ∑ t, h t = ∑ i, ∑ j, ∑ r, ∑ s, h ((i, j), (r, s))
  rw [Fintype.sum_prod_type h]
  simp_rw [Fintype.sum_prod_type fun ij : I₀ × I₀ => ∑ rs : R × R, h (ij, rs),
    Fintype.sum_prod_type fun rs : R × R => h (_, rs)]

private theorem bh_stepSucc_row_mul {G : Type} [Group G] [Finite G] [DecidableEq G]
    (I₀ : Type) [Fintype I₀] [DecidableEq I₀] [Nonempty I₀]
    (R P : Subgroup G) [Fintype R] [Fintype P]
    (i j : I₀) (r : R) (x : HG G →L[ℂ] HG G) :
    let E : HMC ((I₀ × R) × P) R →L[ℂ] _ :=
      ∑ i₀ : I₀, ∑ s₁ : R, ∑ s₂ : R, mcDiag ((i₀, s₁), 1) ((i₀, s₂), 1) 1 * mcGrp (s₁ * s₂⁻¹)
    let D : HMC ((I₀ × R) × P) R →L[ℂ] _ :=
      ∑ s : R, ∑ q : P, mcDiag ((i, s), q) ((j, s * r), q) (autG (q.1 * s.1) x)
    E * D = ∑ s₁ : R, ∑ s₂ : R, mcDiag ((i, s₁), 1) ((j, s₂ * r), 1) (autG s₁.1 x) * mcGrp (s₁ *
      s₂⁻¹) ∧
    D * E = ∑ s₁ : R, ∑ s₂ : R, mcDiag ((i, s₁), 1) ((j, s₂ * r), 1) (autG s₁.1 x) * mcGrp (s₁ *
      s₂⁻¹) := by
  cases nonempty_fintype G
  refine ⟨?_, ?_⟩
  · simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc,
      mc_alg.2.2.2.2.2.1, ← mul_assoc, mc_alg.1]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
      rw [Finset.sum_eq_single s₂, Finset.sum_eq_single (1 : P)]
      · rw [ite_eq_left rfl, one_mul, Subgroup.coe_one, one_mul, ← autG_props.2.1, Subgroup.coe_mul,
          Subgroup.coe_inv, mul_assoc, inv_mul_cancel, mul_one]
      · intro q _ hq; rw [ite_eq_right fun e' => hq (Prod.mk.inj e').2.symm, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro s _ hs; exact Finset.sum_eq_zero fun _ _ => by
          rw [ite_eq_right fun e' => hs (Prod.mk.inj (Prod.mk.inj e').1).2.symm, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i₀ _ hi; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          rw [ite_eq_right fun e' => hi (Prod.mk.inj (Prod.mk.inj e').1).1, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp_rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc, mc_alg.1, mul_one]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.sum_eq_single (1 : P), Finset.sum_eq_single j, Finset.sum_eq_single (s₁ * r)]
    · simp only [ite_true, Subgroup.coe_one, one_mul]
      have hgp : ∀ s₂ : R, s₁ * r * ((Equiv.mulRight r) s₂)⁻¹ = s₁ * s₂⁻¹ := fun s₂ => by
        change s₁ * r * (s₂ * r)⁻¹ = s₁ * s₂⁻¹; rw [mul_inv_rev, mul_assoc s₁, mul_inv_cancel_left]
      exact (Equiv.sum_comp (Equiv.mulRight r) fun s₂ : R =>
        mcDiag (P := R) ((i, s₁), 1) ((j, s₂), 1) (autG s₁.1 x) * mcGrp (s₁ * r * s₂⁻¹)).symm.trans
        (Finset.sum_congr rfl fun s₂ _ => by rw [hgp s₂]; rfl)
    · intro t _ ht; exact Finset.sum_eq_zero fun _ _ => by
        rw [ite_eq_right fun e' => ht (Prod.mk.inj (Prod.mk.inj e').1).2.symm, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i₀ _ hi; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        rw [ite_eq_right fun e' => hi (Prod.mk.inj (Prod.mk.inj e').1).1.symm, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro q _ hq; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right fun e' => hq (Prod.mk.inj e').2, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem bh_stepSucc_cm {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (I₀ : Type) [Fintype I₀] [DecidableEq I₀] [Nonempty I₀]
    (R P : Subgroup G) [Fintype R] [Fintype P] :
    let e : HMC ((I₀ × R) × P) R →L[ℂ] _ := (Fintype.card R : ℂ)⁻¹ •
      ∑ i₀ : I₀, ∑ s₁ : R, ∑ s₂ : R, mcDiag ((i₀, s₁), 1) ((i₀, s₂), 1) 1 * mcGrp (s₁ * s₂⁻¹)
    ∀ Z : (matCross (I₀ × R) P).toStarSubalgebra, Z.1 ∈ stepImg (I := I₀) R P →
      e * (stepHom P R Z).1 = (stepHom P R Z).1 * e := by
  intro e Z hZ
  obtain ⟨E₀, hE₀⟩ := stepHom_equiv (I := I₀) R P
  obtain ⟨W, hW⟩ := E₀.surjective ⟨Z.1, hZ⟩
  rw [show Z = stepHom R P W from Subtype.ext ((congrArg Subtype.val hW).symm.trans (hE₀ W)),
    bh_step2 R P W]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun r _ => ?_
  have hrm := bh_stepSucc_row_mul I₀ R P i j r (mcSlice W.1 i j r)
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  dsimp only [e]; rw [smul_mul_assoc, mul_smul_comm, hrm.1, hrm.2]

private theorem bh_stepSucc_bas {G : Type} [Group G] [Finite G] [DecidableEq G]
    (I₀ : Type) [Fintype I₀] [DecidableEq I₀] [Nonempty I₀]
    (R P : Subgroup G) [Fintype R] [Fintype P] :
    let E : HMC ((I₀ × R) × P) R →L[ℂ] _ :=
      ∑ i₀ : I₀, ∑ s₁ : R, ∑ s₂ : R, mcDiag ((i₀, s₁), 1) ((i₀, s₂), 1) 1 * mcGrp (s₁ * s₂⁻¹)
    ∀ (a b : I₀ × R) (p : P) (x : HG G →L[ℂ] HG G),
      E * (∑ q : P, mcDiag (a, q) (b, q * p) (autG q.1 x)) * E =
      if p = 1 then ∑ s₁ : R, ∑ s₂ : R, mcDiag ((a.1, s₁), 1) ((b.1, s₂ * (a.2⁻¹ * b.2)), 1)
        (autG s₁.1 (autG a.2⁻¹.1 x)) * mcGrp (s₁ * s₂⁻¹) else 0 := by
  cases nonempty_fintype G
  intro E
  have hbas : ∀ (a b : I₀ × R) (p : P) (x : HG G →L[ℂ] HG G),
      E * (∑ q : P, mcDiag (a, q) (b, q * p) (autG q.1 x)) * E =
      if p = 1 then ∑ s₁ : R, ∑ s₂ : R, mcDiag ((a.1, s₁), 1) ((b.1, s₂ * (a.2⁻¹ * b.2)), 1)
        (autG s₁.1 (autG a.2⁻¹.1 x)) * mcGrp (s₁ * s₂⁻¹) else 0 := by
    rintro ⟨i, r₁⟩ ⟨j, r₂⟩ p x
    have hL : E * (∑ q : P, mcDiag ((i, r₁), q) ((j, r₂), q * p) (autG q.1 x)) =
        ∑ s₁ : R, mcDiag ((i, s₁), 1) ((j, r₂), p) (autG (s₁ * r₁⁻¹).1 x) * mcGrp (s₁ * r₁⁻¹) := by
      dsimp only [E]
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc,
        mc_alg.2.2.2.2.2.1, ← mul_assoc, mc_alg.1]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun s₁ _ => ?_
        rw [Finset.sum_eq_single r₁, Finset.sum_eq_single (1 : P)]
        · rw [ite_eq_left rfl, one_mul, Subgroup.coe_one, autG_props.1, one_mul]
        · intro q _ hq; rw [ite_eq_right fun e' => hq (Prod.mk.inj e').2.symm, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro s₂ _ hs; exact Finset.sum_eq_zero fun _ _ => by
            rw [ite_eq_right fun e' => hs (Prod.mk.inj (Prod.mk.inj e').1).2, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro i₀ _ hi; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by
            rw [ite_eq_right fun e' => hi (Prod.mk.inj (Prod.mk.inj e').1).1, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hL]; dsimp only [E]
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc, ← mul_assoc (mcGrp _),
      mc_alg.2.2.2.2.2.1, autG_props.2.2.2.2, mul_assoc, mc_alg.2.2.1, ← mul_assoc, mc_alg.1]
    by_cases hp : p = 1
    · subst hp; rw [ite_eq_left rfl]; refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [Finset.sum_eq_single j, Finset.sum_eq_single r₂]
      · have hgp : ∀ s₂ : R, s₁ * r₁⁻¹ * (r₂ * ((Equiv.mulRight (r₁⁻¹ * r₂)) s₂)⁻¹) =
            s₁ * s₂⁻¹ := fun s₂ => by
          change s₁ * r₁⁻¹ * (r₂ * (s₂ * (r₁⁻¹ * r₂))⁻¹) = s₁ * s₂⁻¹; group
        exact (Finset.sum_congr rfl fun t₂ _ => by
          rw [ite_eq_left rfl, mul_one, Subgroup.coe_mul, Subgroup.coe_inv, ← autG_props.2.1,
            mul_assoc (s₁ * r₁⁻¹)]).trans
          ((Equiv.sum_comp (Equiv.mulRight (r₁⁻¹ * r₂)) fun t₂ : R =>
            mcDiag (P := R) ((i, s₁), 1) ((j, t₂), 1) (autG s₁.1 (autG r₁.1⁻¹ x)) *
              mcGrp (s₁ * r₁⁻¹ * (r₂ * t₂⁻¹))).symm.trans
            (Finset.sum_congr rfl fun s₂ _ => by
              rw [hgp s₂]; have hm : (Equiv.mulRight (r₁⁻¹ * r₂)) s₂ = s₂ * (r₁⁻¹ * r₂) := rfl
              rw [hm, ← mul_assoc s₂]; rfl))
      · intro t₁ _ ht; exact Finset.sum_eq_zero fun _ _ => by
          rw [ite_eq_right fun e' => ht (Prod.mk.inj (Prod.mk.inj e').1).2.symm, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro j₀ _ hj; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          rw [ite_eq_right fun e' => hj (Prod.mk.inj (Prod.mk.inj e').1).1.symm, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right hp]; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          rw [ite_eq_right fun e' => hp (Prod.mk.inj e').2, zero_mul]
  exact hbas

private theorem bh_stepSucc_comp {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (I₀ : Type) [Fintype I₀] [DecidableEq I₀] [Nonempty I₀]
    (R P : Subgroup G) [Fintype R] [Fintype P] :
    let e : HMC ((I₀ × R) × P) R →L[ℂ] _ := (Fintype.card R : ℂ)⁻¹ •
      ∑ i₀ : I₀, ∑ s₁ : R, ∑ s₂ : R, mcDiag ((i₀, s₁), 1) ((i₀, s₂), 1) 1 * mcGrp (s₁ * s₂⁻¹)
    ∀ Z : (matCross (I₀ × R) P).toStarSubalgebra, ∃ Y ∈ vonNeumannGenerate
      {T | ∃ W : (matCross (I₀ × R) P).toStarSubalgebra,
        W.1 ∈ stepImg (I := I₀) R P ∧ T = (stepHom P R W).1},
      e * (stepHom P R Z).1 * e = Y * e := by
  intro e Z
  let E : HMC ((I₀ × R) × P) R →L[ℂ] _ :=
    ∑ i₀ : I₀, ∑ s₁ : R, ∑ s₂ : R, mcDiag ((i₀, s₁), 1) ((i₀, s₂), 1) 1 * mcGrp (s₁ * s₂⁻¹)
  have hbas := bh_stepSucc_bas I₀ R P
  let wb (a b : I₀ × R) : (matCross I₀ R).toStarSubalgebra :=
    ⟨mcDiag a.1 b.1 (autG a.2⁻¹.1 (mcSlice Z.1 a b 1)) * mcGrp (a.2⁻¹ * b.2),
      (matCross I₀ R).mul_mem (subset_vonNeumannGenerate _
        (Or.inl ⟨_, _, _, autG_mem_grpVNA _ ((matCross_decomp Z.2).1 a b 1), rfl⟩))
        (subset_vonNeumannGenerate _ (Or.inr ⟨_, rfl⟩))⟩
  let W : (matCross I₀ R).toStarSubalgebra := (Fintype.card R : ℂ)⁻¹ • ∑ a, ∑ b, wb a b
  have hwb : ∀ a b : I₀ × R, (stepHom P R (stepHom R P (wb a b))).1 * E =
      ∑ s₁ : R, ∑ s₂ : R, mcDiag ((a.1, s₁), 1) ((b.1, s₂ * (a.2⁻¹ * b.2)), 1)
        (autG s₁.1 (autG a.2⁻¹.1 (mcSlice Z.1 a b 1))) * mcGrp (s₁ * s₂⁻¹) := fun a b => by
    have hz : ∀ (u v : (I₀ × R) × P) (g : G),
        mcDiag (P := R) u v (autG g 0) = 0 := fun _ _ _ => by simp [mcDiag, autG]
    have hst : (stepHom P R (stepHom R P (wb a b))).1 = ∑ s : R, ∑ q : P,
        mcDiag ((a.1, s), q) ((b.1, s * (a.2⁻¹ * b.2)), q)
          (autG (q.1 * s.1) (autG a.2⁻¹.1 (mcSlice Z.1 a b 1))) := by
      rw [bh_step2 R P (wb a b)]; dsimp only [wb]; simp_rw [mcSlice_eval.1]
      rw [Finset.sum_eq_single a.1, Finset.sum_eq_single b.1, Finset.sum_eq_single (a.2⁻¹ * b.2)]
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          rw [ite_eq_left ⟨rfl, rfl, rfl⟩]
      · intro r _ hr; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          rw [ite_eq_right fun h => hr h.2.2, hz]
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro j _ hj; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right fun h => hj h.2.1, hz]
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro i _ hi; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            rw [ite_eq_right fun h => hi h.1, hz]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hst]
    exact (bh_stepSucc_row_mul I₀ R P a.1 b.1 (a.2⁻¹ * b.2) (autG a.2⁻¹.1 (mcSlice Z.1 a b 1))).2
  refine ⟨(stepHom P R (stepHom R P W)).1,
    subset_vonNeumannGenerate _ ⟨stepHom R P W, subset_vonNeumannGenerate _ ⟨W, rfl⟩, rfl⟩, ?_⟩
  have hsh : (stepHom P R Z).1 = ∑ a : I₀ × R, ∑ b : I₀ × R, ∑ p : P, ∑ q : P,
      mcDiag (a, q) (b, q * p) (autG q.1 (mcSlice Z.1 a b p)) := rfl
  have heE : e = (Fintype.card R : ℂ)⁻¹ • E := rfl
  have hW : (stepHom P R (stepHom R P W)).1 = (Fintype.card R : ℂ)⁻¹ •
      ∑ a : I₀ × R, ∑ b : I₀ × R, (stepHom P R (stepHom R P (wb a b))).1 := by
    dsimp only [W]; simp only [map_smul, map_sum, SetLike.val_smul, AddSubmonoidClass.coe_finsetSum]
  rw [hsh, heE, hW, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, smul_smul]; congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hwb a b, Finset.sum_eq_single (1 : P)]
  · simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; exact (hbas a b 1 _).trans (ite_eq_left rfl)
  · intro p _ hp; simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    exact (hbas a b p _).trans (ite_eq_right hp)
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem bh_stepSucc_proj {G : Type} [Group G] [DecidableEq G]
    (I₀ : Type) [Fintype I₀] [DecidableEq I₀] [Nonempty I₀]
    (R P : Subgroup G) [Fintype R] [Fintype P]
    (e : HMC ((I₀ × R) × P) R →L[ℂ] HMC ((I₀ × R) × P) R)
    (he_def : e = (Fintype.card R : ℂ)⁻¹ •
      ∑ i₀ : I₀, ∑ s₁ : R, ∑ s₂ : R, mcDiag ((i₀, s₁), 1) ((i₀, s₂), 1) 1 * mcGrp (s₁ * s₂⁻¹)) :
    e ∈ matCross ((I₀ × R) × P) R ∧ IsSelfAdjoint e ∧ e * e = e := by
  let Q₁ := matCross ((I₀ × R) × P) R
  have heM : e ∈ Q₁ := he_def ▸ vna_smul_mem Q₁ _ (Q₁.toStarSubalgebra.sum_mem fun _ _ =>
    Q₁.toStarSubalgebra.sum_mem fun _ _ => Q₁.toStarSubalgebra.sum_mem fun _ _ =>
      Q₁.mul_mem (subset_vonNeumannGenerate _ (Or.inl ⟨_, _, 1, (grpVNA G).one_mem, rfl⟩))
        (subset_vonNeumannGenerate _ (Or.inr ⟨_, rfl⟩)))
  have hesa : IsSelfAdjoint e := by
    rw [he_def, IsSelfAdjoint, star_smul,
      show star ((Fintype.card R : ℂ)⁻¹) = (Fintype.card R : ℂ)⁻¹ by simp, star_sum]
    congr 1; refine Finset.sum_congr rfl fun _ _ => ?_
    simp_rw [star_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [star_mul, mc_alg.2.2.2.1, mc_alg.2.1, star_one, mc_alg.2.2.2.2.2.1,
        autG_props.2.2.2.2, mul_inv_rev, inv_inv]
  have heid : e * e = e := by
    rw [he_def, smul_mul_smul_comm]
    have hs : (∑ i₀ : I₀, ∑ s₁ : R, ∑ s₂ : R,
        mcDiag (I := (I₀ × R) × P) (P := R) ((i₀, s₁), 1) ((i₀, s₂), 1) 1 * mcGrp (s₁ * s₂⁻¹)) *
        (∑ j₀ : I₀, ∑ t₁ : R, ∑ t₂ : R,
          mcDiag ((j₀, t₁), 1) ((j₀, t₂), 1) 1 * mcGrp (t₁ * t₂⁻¹)) =
        (Fintype.card R : ℂ) • ∑ i₀ : I₀, ∑ s₁ : R, ∑ t₂ : R,
          mcDiag ((i₀, s₁), 1) ((i₀, t₂), 1) 1 * mcGrp (s₁ * t₂⁻¹) := by
      rw [Finset.smul_sum]; simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₀ _ => ?_
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [Finset.smul_sum]
      have hmid : ∀ s₂ : R, ∑ j₀ : I₀, ∑ t₁ : R, ∑ t₂ : R,
          mcDiag (I := (I₀ × R) × P) (P := R) ((i₀, s₁), 1) ((i₀, s₂), 1) 1 * mcGrp (s₁ * s₂⁻¹) *
            (mcDiag ((j₀, t₁), 1) ((j₀, t₂), 1) 1 * mcGrp (t₁ * t₂⁻¹)) =
          ∑ t₂ : R, mcDiag ((i₀, s₁), 1) ((i₀, t₂), 1) 1 * mcGrp (s₁ * t₂⁻¹) := fun s₂ => by
        rw [Finset.sum_eq_single i₀, Finset.sum_eq_single s₂]
        · refine Finset.sum_congr rfl fun _ _ => ?_
          simp only [mul_assoc, ← mul_assoc (mcGrp _), mc_alg.2.2.2.2.2.1, autG_props.2.2.2.2]
          rw [mc_alg.2.2.1, ← mul_assoc, mc_alg.1, ite_eq_left rfl, mul_one, mul_assoc s₁,
            inv_mul_cancel_left]
        · intro t₁ _ ht; exact Finset.sum_eq_zero fun _ _ => by
            simp only [mul_assoc, ← mul_assoc (mcGrp _), mc_alg.2.2.2.2.2.1]
            rw [← mul_assoc, mc_alg.1, ite_eq_right (by simp [ht.symm]), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro j₀ _ hj; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp only [mul_assoc, ← mul_assoc (mcGrp _), mc_alg.2.2.2.2.2.1]
            rw [← mul_assoc, mc_alg.1, ite_eq_right (by simp [hj.symm]), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hmid]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hs, smul_smul, mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      mul_one]
  exact ⟨heM, hesa, heid⟩

private theorem bh_stepSucc_markov {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (I₀ : Type) [Fintype I₀] [DecidableEq I₀] [Nonempty I₀]
    (R P : Subgroup G) [Fintype R] [Fintype P]
    (e : HMC ((I₀ × R) × P) R →L[ℂ] HMC ((I₀ × R) × P) R)
    (he_def : e = (Fintype.card R : ℂ)⁻¹ •
      ∑ i₀ : I₀, ∑ s₁ : R, ∑ s₂ : R, mcDiag ((i₀, s₁), 1) ((i₀, s₂), 1) 1 * mcGrp (s₁ * s₂⁻¹))
    (heM : e ∈ matCross ((I₀ × R) × P) R)
    {lam : ℝ} (hPR : ((Fintype.card P * Fintype.card R : ℕ) : ℝ) = lam) :
    ∀ Z : (matCross (I₀ × R) P).toStarSubalgebra,
      (mcTrace ((I₀ × R) × P) R).toFun ⟨(stepHom P R Z).1 * e,
        (matCross ((I₀ × R) × P) R).mul_mem (stepHom P R Z).2 heM⟩ =
      ((lam⁻¹ : ℝ) : ℂ) * (mcTrace (I₀ × R) P).toFun Z := fun Z =>
  mcTrace_stepHom_mul P R Z e heM hPR fun a q => by
    let w : (I₀ × R) × P := (a, q)
    have he_sl : ∀ v : (I₀ × R) × P, mcSlice e v w 1 =
        if v = w ∧ q = 1 then (Fintype.card R : ℂ)⁻¹ • 1 else 0 := fun v => by
      rw [he_def, mcSlice_smul]; simp_rw [mcSlice_sum]
      have hev := (mcSlice_eval (G := G) (I := (I₀ × R) × P) (P := R)).1
      simp_rw [hev]
      rw [Finset.sum_eq_single a.1, Finset.sum_eq_single a.2, Finset.sum_eq_single a.2]
      · rw [mul_inv_cancel]; rcases a with ⟨i, s⟩
        by_cases h : v = ((i, s), q) ∧ q = 1
        · rcases h with ⟨rfl, rfl⟩; simp [w]
        · rw [ite_eq_right h, ite_eq_right (by
              intro c; exact h ⟨c.1.trans c.2.1.symm, (Prod.mk.inj c.2.1).2⟩),
            smul_zero]
      · intro s₂ _ hs; exact ite_eq_right fun c => hs (Prod.mk.inj (Prod.mk.inj c.2.1).1).2.symm
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro s₁ _ hs; exact Finset.sum_eq_zero fun s₂ _ => ite_eq_right fun c =>
          hs ((eq_of_mul_inv_eq_one c.2.2.symm).trans (Prod.mk.inj (Prod.mk.inj c.2.1).1).2.symm)
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro i _ hi; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          ite_eq_right fun c => hi (Prod.mk.inj (Prod.mk.inj c.2.1).1).1.symm
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [mcSlice_mul (stepHom P R Z).2 heM]
    refine (Finset.sum_congr rfl fun v _ => (Finset.sum_eq_single 1
      (fun r _ hr => by rw [mcSlice_stepHom, ite_eq_right hr, zero_mul])
      fun hm => absurd (Finset.mem_univ _) hm).trans (by
        rw [mcSlice_stepHom, ite_eq_left rfl, inv_one, one_mul, Subgroup.coe_one, autG_props.1,
          he_sl v])).trans ?_
    rw [Finset.sum_eq_single w]
    · by_cases hq : q = 1
      · dsimp only [w]; rw [ite_eq_left ⟨rfl, hq⟩, ite_eq_left hq, hq, inv_mul_cancel,
          Subgroup.coe_one, autG_props.1, mul_smul_comm, mul_one]
      · rw [ite_eq_right (fun h => hq h.2), ite_eq_right hq, mul_zero]
    · intro v _ hv; rw [ite_eq_right (fun h => hv h.1), mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem bh_stepSucc {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (I₀ : Type) [Fintype I₀] [DecidableEq I₀] [Nonempty I₀]
    (R P Q : Subgroup G) [iR : Fintype R] [Fintype P] [iQ : Fintype Q] (hQR : Q = R)
    (χ : R → R → ℂ) (hχm : ∀ a s₁ s₂, χ a s₁ * star (χ a s₂) = χ a (s₁ * s₂⁻¹))
    (hχs : ∀ s : R, ∑ a : R, χ a s = if s = 1 then (Fintype.card R : ℂ) else 0)
    {lam : ℝ} (hlam : 0 < lam) (hPR : ((Fintype.card P * Fintype.card R : ℕ) : ℝ) = lam) :
    ∃ (K : Type) (iN : NormedAddCommGroup K) (iI : letI := iN; InnerProductSpace ℂ K)
      (iC : letI := iN; CompleteSpace K),
      letI := iN; letI := iI; letI := iC
      ∃ (M₀ M₁ : VonNeumannAlgebra K)
        (Φ : (matCross (I₀ × R) P).toStarSubalgebra ≃⋆ₐ[ℂ] M₀.toStarSubalgebra)
        (Ψ : (matCross ((I₀ × R) × P) Q).toStarSubalgebra ≃⋆ₐ[ℂ] M₁.toStarSubalgebra) (Ω : K),
        M₀ ≤ M₁ ∧ IsStandardBasicConstruction (stepImg (I := I₀) R P)
          (matCross (I₀ × R) P) M₀ M₁ Φ Ω lam ∧
        ∀ Z, (Ψ (stepHom P Q Z)).1 = (Φ Z).1 := by
  cases hQR; cases Subsingleton.elim iQ iR
  let e : HMC ((I₀ × R) × P) R →L[ℂ] _ := (Fintype.card R : ℂ)⁻¹ •
    ∑ i₀ : I₀, ∑ s₁ : R, ∑ s₂ : R, mcDiag ((i₀, s₁), 1) ((i₀, s₂), 1) 1 * mcGrp (s₁ * s₂⁻¹)
  obtain ⟨heM, hesa, heid⟩ := bh_stepSucc_proj I₀ R P e rfl
  have hmk := bh_stepSucc_markov I₀ R P e rfl heM hPR
  exact step_markov_bc P R (stepImg (I := I₀) R P) (stepImg_le R P) hlam e heM hesa heid
    (bh_stepSucc_gen I₀ R P e rfl heM) hmk (bh_stepSucc_cm I₀ R P)
    (bh_stepSucc_comp I₀ R P) (bh_stepSucc_cov I₀ R P χ hχm hχs)

private theorem relComm_centerDim_iso
    {E K' : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
    {B A : VonNeumannAlgebra E} {Q : VonNeumannAlgebra K'}
    (hA : B ≤ A) (Θ : A.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra)
    (S : Set (K' →L[ℂ] K')) (hS : S = {w | ∃ Y : A.toStarSubalgebra, Y.1 ∈ B ∧ w = (Θ Y).1}) :
    Module.finrank ℂ (Subalgebra.center ℂ
      (Q.toStarSubalgebra ⊓ StarSubalgebra.centralizer ℂ S).toSubalgebra) =
    Module.finrank ℂ (Subalgebra.center ℂ
      (vnaInter A B.commutant).toStarSubalgebra.toSubalgebra) := by
  have hcm : ∀ Y : A.toStarSubalgebra,
      Y.1 ∈ B.commutant ↔ (Θ Y).1 ∈ StarSubalgebra.centralizer ℂ S := fun Y => by
    rw [VonNeumannAlgebra.mem_commutant_iff, StarSubalgebra.mem_centralizer_iff, hS]
    refine ⟨fun h _ ⟨U, hU, hw⟩ => hw ▸ ⟨by
        change (Θ U).1 * (Θ Y).1 = (Θ Y).1 * (Θ U).1
        exact congrArg Subtype.val ((map_mul Θ U Y).symm.trans
          ((congrArg Θ (Subtype.ext (h U.1 hU))).trans (map_mul Θ Y U))), by
        change star (Θ U).1 * (Θ Y).1 = (Θ Y).1 * star (Θ U).1
        exact congrArg Subtype.val (((congrArg (· * Θ Y) (map_star Θ U).symm).trans
          (map_mul Θ (star U) Y).symm).trans
          ((congrArg Θ (Subtype.ext (h (star U.1) (B.star_mem' hU)))).trans
            ((map_mul Θ Y (star U)).trans (congrArg (Θ Y * ·) (map_star Θ U)))))⟩,
      fun h u hu => congrArg Subtype.val (Θ.injective (Subtype.ext
        (by change (Θ (⟨u, hA hu⟩ * Y)).1 = (Θ (Y * ⟨u, hA hu⟩)).1
            rw [map_mul, map_mul]; exact (h _ ⟨⟨u, hA hu⟩, hu, rfl⟩).1)))⟩
  let eA : (vnaInter A B.commutant).toStarSubalgebra ≃ₐ[ℂ]
      ↥(Q.toStarSubalgebra ⊓ StarSubalgebra.centralizer ℂ S) :=
    { toFun := fun a => ⟨(Θ ⟨a.1, a.2.1⟩).1, (Θ _).2, (hcm _).mp a.2.2⟩
      invFun := fun b =>
        let y := Θ.symm ⟨b.1, b.2.1⟩
        ⟨y.1, y.2, (hcm y).mpr (by rw [Θ.apply_symm_apply]; exact b.2.2)⟩
      left_inv := fun a => Subtype.ext
        (show (Θ.symm (Θ ⟨a.1, a.2.1⟩)).1 = a.1 from
          congrArg Subtype.val (Θ.symm_apply_apply ⟨a.1, a.2.1⟩))
      right_inv := fun b => Subtype.ext
        (show (Θ (Θ.symm ⟨b.1, b.2.1⟩)).1 = b.1 from
          congrArg Subtype.val (Θ.apply_symm_apply ⟨b.1, b.2.1⟩))
      map_mul' := fun a b => Subtype.ext (by
        change (Θ (⟨a.1, a.2.1⟩ * ⟨b.1, b.2.1⟩)).1 = _; rw [map_mul]; rfl)
      map_add' := fun a b => Subtype.ext (by
        change (Θ (⟨a.1, a.2.1⟩ + ⟨b.1, b.2.1⟩)).1 = _; rw [map_add]; rfl)
      commutes' := fun z => Subtype.ext (by
        change (Θ (algebraMap ℂ _ z)).1 = algebraMap ℂ _ z
        rw [AlgHomClass.commutes Θ z, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one]; rfl) }
  exact LinearEquiv.finrank_eq
    { toFun := fun b => ⟨eA.symm b.1, Subalgebra.mem_center_iff.mpr fun a => by
        have := congrArg eA.symm ((Subalgebra.mem_center_iff.mp b.2) (eA a))
        rwa [map_mul, map_mul, eA.symm_apply_apply] at this⟩
      invFun := fun a => ⟨eA a.1, Subalgebra.mem_center_iff.mpr fun b => by
        have := congrArg eA ((Subalgebra.mem_center_iff.mp a.2) (eA.symm b))
        rwa [map_mul, map_mul, eA.apply_symm_apply] at this⟩
      left_inv := fun b => Subtype.ext (eA.apply_symm_apply b.1)
      right_inv := fun a => Subtype.ext (eA.symm_apply_apply a.1)
      map_add' := fun a b => Subtype.ext (map_add eA.symm a.1 b.1)
      map_smul' := fun z a => Subtype.ext (map_smul eA.symm z a.1) }

private theorem push_subVNA_eq {E₀ E₁ K : Type}
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [CompleteSpace E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {B₀ R₀ : VonNeumannAlgebra E₀} {B₁ R₁ : VonNeumannAlgebra E₁}
    {M₀ M₁ : VonNeumannAlgebra K} (hB₁ : B₁ ≤ R₁)
    (τ₁ : NormalFaithfulTracialState R₁)
    (φ : R₀.toStarSubalgebra →⋆ₐ[ℂ] R₁.toStarSubalgebra)
    (Φ : R₀.toStarSubalgebra ≃⋆ₐ[ℂ] M₀.toStarSubalgebra)
    (Ψ : R₁.toStarSubalgebra ≃⋆ₐ[ℂ] M₁.toStarSubalgebra)
    (hstep : vonNeumannGenerate {T | ∃ Z : R₀.toStarSubalgebra, Z.1 ∈ B₀ ∧ T = (φ Z).1} = B₁)
    (hck : ∀ Z, (Ψ (φ Z)).1 = (Φ Z).1) :
    (vonNeumannGenerate {w | ∃ Z : R₀.toStarSubalgebra, Z.1 ∈ B₀ ∧ w = (Φ Z).1} : Set _) =
    {w | ∃ Y : R₁.toStarSubalgebra, Y.1 ∈ B₁ ∧ w = (Ψ Y).1} := by
  have hs1 := starAlgEquiv_map_subVNA hB₁ Ψ (starAlgEquivPullbackTrace Ψ.symm τ₁)
  rw [← hs1.2]; congr 1
  have hl : vonNeumannGenerate {w | ∃ Z : R₀.toStarSubalgebra, Z.1 ∈ B₀ ∧ w = (Φ Z).1} =
      vonNeumannGenerate {w | ∃ Z : R₀.toStarSubalgebra, Z.1 ∈ B₀ ∧ w = (Ψ (φ Z)).1} := by
    congr 1; ext w; simp_rw [hck]
  rw [hl]; refine le_antisymm
    (vonNeumannGenerate_le_iff.mpr fun _ ⟨Z, hZ, hw⟩ => hw ▸ subset_vonNeumannGenerate _
      ⟨φ Z, hstep ▸ subset_vonNeumannGenerate _ ⟨Z, hZ, rfl⟩, rfl⟩)
    (vonNeumannGenerate_le_iff.mpr fun _ ⟨Y, hY, hw⟩ => ?_)
  subst hw
  let Gimg := vonNeumannGenerate {w | ∃ Z : R₀.toStarSubalgebra, Z.1 ∈ B₀ ∧ w = (Ψ (φ Z)).1}
  have hGle : Gimg ≤ M₁ := vonNeumannGenerate_le_iff.mpr fun _ ⟨_, _, h⟩ => h ▸ (Ψ _).2
  have hsG := starAlgEquiv_map_subVNA hGle Ψ.symm τ₁
  have hsub : B₁ ≤ vonNeumannGenerate
      {T | ∃ W : M₁.toStarSubalgebra, W.1 ∈ Gimg ∧ T = (Ψ.symm W).1} := by
    rw [← hstep]; exact vonNeumannGenerate_le_iff.mpr fun _ ⟨Z, hZ, hT⟩ => hT ▸
      subset_vonNeumannGenerate _ ⟨Ψ (φ Z), subset_vonNeumannGenerate _ ⟨Z, hZ, rfl⟩,
        congrArg Subtype.val (Ψ.symm_apply_apply (φ Z)).symm⟩
  have hm : Y.1 ∈ (vonNeumannGenerate
      {T | ∃ W : M₁.toStarSubalgebra, W.1 ∈ Gimg ∧ T = (Ψ.symm W).1} : Set _) := hsub hY
  rw [hsG.2] at hm; obtain ⟨W, hW, he⟩ := hm
  rwa [show Ψ Y = W from Ψ.symm.injective (by
    change Ψ.symm (Ψ Y) = Ψ.symm W; rw [Ψ.symm_apply_apply]; exact Subtype.ext he)]

private theorem push_subVNA_step {E₀ E₁ K₀ K₁ : Type}
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [CompleteSpace E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    {B₀ R₀ : VonNeumannAlgebra E₀} {B₁ R₁ : VonNeumannAlgebra E₁}
    {M₀ : VonNeumannAlgebra K₀} {N₀ N₁ : VonNeumannAlgebra K₁}
    (hB₀ : B₀ ≤ R₀) (hB₁ : B₁ ≤ R₁) (τ₀ : NormalFaithfulTracialState R₀)
    (τ₁ : NormalFaithfulTracialState R₁)
    (φ : R₀.toStarSubalgebra →⋆ₐ[ℂ] R₁.toStarSubalgebra)
    (Ψ₀ : R₀.toStarSubalgebra ≃⋆ₐ[ℂ] M₀.toStarSubalgebra)
    (Φ₁ : R₀.toStarSubalgebra ≃⋆ₐ[ℂ] N₀.toStarSubalgebra)
    (Ψ₁ : R₁.toStarSubalgebra ≃⋆ₐ[ℂ] N₁.toStarSubalgebra)
    (hstep : vonNeumannGenerate {T | ∃ Z : R₀.toStarSubalgebra, Z.1 ∈ B₀ ∧ T = (φ Z).1} = B₁)
    (hck : ∀ Z, (Ψ₁ (φ Z)).1 = (Φ₁ Z).1) :
    {y | ∃ W : M₀.toStarSubalgebra,
      W.1 ∈ {w | ∃ Y : R₀.toStarSubalgebra, Y.1 ∈ B₀ ∧ w = (Ψ₀ Y).1} ∧
      y = ((Ψ₀.symm.trans Φ₁) W).1} =
    {w | ∃ Y : R₁.toStarSubalgebra, Y.1 ∈ B₁ ∧ w = (Ψ₁ Y).1} := by
  have he : {y | ∃ W : M₀.toStarSubalgebra,
      W.1 ∈ {w | ∃ Y : R₀.toStarSubalgebra, Y.1 ∈ B₀ ∧ w = (Ψ₀ Y).1} ∧
      y = ((Ψ₀.symm.trans Φ₁) W).1} =
      {w | ∃ Z : R₀.toStarSubalgebra, Z.1 ∈ B₀ ∧ w = (Φ₁ Z).1} := by
    ext y; exact ⟨fun ⟨W, ⟨Z, hZ, hW⟩, hy⟩ => ⟨Z, hZ, hy.trans (by
        have h : Ψ₀.symm W = Z := Ψ₀.injective (by
          change Ψ₀ (Ψ₀.symm W) = Ψ₀ Z; rw [Ψ₀.apply_symm_apply]; exact Subtype.ext hW)
        change (Φ₁ (Ψ₀.symm W)).1 = _; rw [h])⟩,
      fun ⟨Z, hZ, hy⟩ => ⟨Ψ₀ Z, ⟨Z, hZ, rfl⟩, hy.trans (by
        change _ = (Φ₁ (Ψ₀.symm (Ψ₀ Z))).1; rw [Ψ₀.symm_apply_apply])⟩⟩
  rw [he, ← (starAlgEquiv_map_subVNA hB₀ Φ₁ (starAlgEquivPullbackTrace Φ₁.symm τ₀)).2]
  exact push_subVNA_eq hB₁ τ₁ φ Φ₁ Ψ₁ hstep hck

private theorem bh_all_steps {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (P₀ P₁ : Subgroup G) [DecidablePred (· ∈ P₀)] [DecidablePred (· ∈ P₁)]
    (hP₁kind : P₁ = ⊥ ∨ ∃ s : G, s ≠ 1 ∧ s * s = 1 ∧ ∀ g, g ∈ P₁ ↔ g = 1 ∨ g = s)
    (hχ₀ : (P₀ = ⊥ ∨ ∃ t : G, t ≠ 1 ∧ t * t = 1 ∧ ∀ g, g ∈ P₀ ↔ g = 1 ∨ g = t) ∨
      ∃ χ : P₀ → P₀ → ℂ, (∀ a s₁ s₂, χ a s₁ * star (χ a s₂) = χ a (s₁ * s₂⁻¹)) ∧
        ∀ s : P₀, ∑ a : P₀, χ a s = if s = 1 then (Fintype.card P₀ : ℂ) else 0) (k : ℕ) :
    let lam : ℝ := ((Fintype.card P₀ * Fintype.card P₁ : ℕ) : ℝ)
    ∃ (K : Type) (iN : NormedAddCommGroup K) (iI : letI := iN; InnerProductSpace ℂ K)
      (iC : letI := iN; CompleteSpace K),
      letI := iN; letI := iI; letI := iC
      ∃ (M₀ M₁ : VonNeumannAlgebra K)
        (Φ : (matCross (bhIdx P₀ P₁ k) (bhPk P₀ P₁ k)).toStarSubalgebra ≃⋆ₐ[ℂ] M₀.toStarSubalgebra)
        (Ψ : (matCross (bhIdx P₀ P₁ (k + 1)) (bhPk P₀ P₁ (k + 1))).toStarSubalgebra ≃⋆ₐ[ℂ]
          M₁.toStarSubalgebra) (Ω : K),
        M₀ ≤ M₁ ∧
        (∀ Z, (Ψ (stepHom (bhPk P₀ P₁ k) (bhPk P₀ P₁ (k + 1)) Z)).1 = (Φ Z).1) ∧
        match k with
        | 0 => IsStandardBasicConstruction (bhBase P₀ P₁ 0)
            (matCross (bhIdx P₀ P₁ 0) (bhPk P₀ P₁ 0)) M₀ M₁ Φ Ω lam
        | j + 1 => IsStandardBasicConstruction
            (stepImg (I := bhIdx P₀ P₁ j) (bhPk P₀ P₁ j) (bhPk P₀ P₁ (j + 1)))
            (matCross (bhIdx P₀ P₁ (j + 1)) (bhPk P₀ P₁ (j + 1))) M₀ M₁ Φ Ω lam := by
  intro lam
  cases k with
  | zero =>
    have hst := @bh_step0 G _ _ _ (bhPk P₀ P₁ 0) P₁ (bhPkFintype P₀ P₁ 0) _
      (bhPk P₀ P₁ 1) (bhPkFintype P₀ P₁ 1)
      (ite_eq_right (by simp : ¬Even 1)) hP₁kind
    rcases hst with ⟨K, iN, iI, iC, M₀, M₁, Φ, Ψ, Ω, h1, h2, h3⟩
    exact ⟨K, iN, iI, iC, M₀, M₁, Φ, Ψ, Ω, h1, h3, h2⟩
  | succ j =>
    have hlam : 0 < lam := Nat.cast_pos.mpr (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
    have hPk2 : bhPk P₀ P₁ (j + 2) = bhPk P₀ P₁ j := by dsimp [bhPk]; simp [Nat.even_add]
    have hce : ∀ (A B : Subgroup G) (iA : Fintype A) (iB : Fintype B), A = B →
        @Fintype.card A iA = @Fintype.card B iB := fun A B iA iB h =>
      @Fintype.card_congr A B iA iB (Equiv.subtypeEquivRight fun g => by rw [h])
    have hPR : ((Fintype.card (bhPk P₀ P₁ (j + 1)) *
        Fintype.card (bhPk P₀ P₁ j) : ℕ) : ℝ) = lam := congrArg (Nat.cast : ℕ → ℝ) (by
      by_cases hj : Even j
      · have hj1 : ¬Even (j + 1) := by rw [Nat.even_add_one, not_not]; exact hj
        exact (congrArg₂ (· * ·) (hce _ P₁ _ _ (ite_eq_right hj1))
          (hce _ P₀ _ _ (ite_eq_left hj))).trans (Nat.mul_comm _ _)
      · have hj1 : Even (j + 1) := by rw [Nat.even_add_one]; exact hj
        exact congrArg₂ (· * ·) (hce _ P₀ _ _ (ite_eq_left hj1)) (hce _ P₁ _ _ (ite_eq_right hj)))
    have hχ : ∃ χ : bhPk P₀ P₁ j → bhPk P₀ P₁ j → ℂ,
        (∀ a s₁ s₂, χ a s₁ * star (χ a s₂) = χ a (s₁ * s₂⁻¹)) ∧
        ∀ s, ∑ a : bhPk P₀ P₁ j, χ a s = if s = 1 then (Fintype.card (bhPk P₀ P₁ j) : ℂ) else 0 :=
          by
      by_cases hj : Even j
      · obtain ⟨χ, hm, hs⟩ := hχ₀.elim (two_elem_chars P₀) id
        let eq : bhPk P₀ P₁ j ≃* P₀ := MulEquiv.subgroupCongr (ite_eq_left hj)
        exact ⟨fun a s => χ (eq a) (eq s),
          fun a s₁ s₂ => (hm _ _ _).trans (by dsimp; rw [map_mul, map_inv]),
          fun s => (eq.toEquiv.sum_comp fun a => χ a (eq s)).trans
            ((hs (eq s)).trans (by simp [Fintype.card_congr eq.toEquiv]))⟩
      · obtain ⟨χ, hm, hs⟩ := two_elem_chars P₁ hP₁kind
        let eq : bhPk P₀ P₁ j ≃* P₁ := MulEquiv.subgroupCongr (ite_eq_right hj)
        exact ⟨fun a s => χ (eq a) (eq s),
          fun a s₁ s₂ => (hm _ _ _).trans (by dsimp; rw [map_mul, map_inv]),
          fun s => (eq.toEquiv.sum_comp fun a => χ a (eq s)).trans
            ((hs (eq s)).trans (by simp [Fintype.card_congr eq.toEquiv]))⟩
    obtain ⟨χ, hχm, hχs⟩ := hχ
    have hst := @bh_stepSucc G _ _ _ (bhIdx P₀ P₁ j) (bhIdxFintype P₀ P₁ j)
      (bhIdxDecEq P₀ P₁ j) (bhIdxNonempty P₀ P₁ j)
      (bhPk P₀ P₁ j) (bhPk P₀ P₁ (j + 1)) (bhPk P₀ P₁ (j + 2))
      (bhPkFintype P₀ P₁ j) (bhPkFintype P₀ P₁ (j + 1)) (bhPkFintype P₀ P₁ (j + 2))
      hPk2 χ hχm hχs lam hlam hPR
    rcases hst with ⟨K, iN, iI, iC, M₀, M₁, Φ, Ψ, Ω, h1, h2, h3⟩
    exact ⟨K, iN, iI, iC, M₀, M₁, Φ, Ψ, Ω, h1, h3, h2⟩

private theorem step_bc_trans {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (P Q : Subgroup G) [Fintype P] [Fintype Q]
    {K₀ K₁ : Type} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    {M₀₀ M₀₁ : VonNeumannAlgebra K₀} {M₁₀ M₁₁ : VonNeumannAlgebra K₁}
    (h01 : M₀₀ ≤ M₀₁)
    (Φ₀ : (matCross I P).toStarSubalgebra ≃⋆ₐ[ℂ] M₀₀.toStarSubalgebra)
    (Ψ₀ : (matCross (I × P) Q).toStarSubalgebra ≃⋆ₐ[ℂ] M₀₁.toStarSubalgebra)
    (Φ₁ : (matCross (I × P) Q).toStarSubalgebra ≃⋆ₐ[ℂ] M₁₀.toStarSubalgebra)
    {Ω : K₁} {lam : ℝ} (hc : ∀ Z, (Ψ₀ (stepHom P Q Z)).1 = (Φ₀ Z).1)
    (hbc : IsStandardBasicConstruction (stepImg (I := I) P Q) (matCross (I × P) Q) M₁₀ M₁₁ Φ₁ Ω lam)
      :
    IsStandardBasicConstruction M₀₀ M₀₁ M₁₀ M₁₁ (Ψ₀.symm.trans Φ₁) Ω lam := by
  obtain ⟨E, hE⟩ := stepHom_equiv (I := I) P Q
  refine isStandardBasicConstruction_pullback h01 Ψ₀.symm (fun W => ⟨fun hW => ?_, fun hS =>
    ?_⟩) hbc
  · obtain ⟨Z, hZ⟩ := Φ₀.surjective ⟨W.1, hW⟩
    have hW' : Ψ₀.symm W = stepHom P Q Z := Ψ₀.injective (by
      change Ψ₀ (Ψ₀.symm W) = _
      rw [StarAlgEquiv.apply_symm_apply]
      exact Subtype.ext ((congrArg Subtype.val hZ).symm.trans (hc Z).symm))
    rw [hW']; exact subset_vonNeumannGenerate _ ⟨Z, rfl⟩
  · obtain ⟨Z, hZ⟩ := E.surjective ⟨_, hS⟩
    have hW' : W.1 = (Ψ₀ (stepHom P Q Z)).1 :=
      (congrArg Subtype.val (StarAlgEquiv.apply_symm_apply Ψ₀ W)).symm.trans
        (congrArg (fun X => (Ψ₀ X).1) (Subtype.ext ((congrArg Subtype.val hZ).symm.trans (hE Z))))
    rw [hW', hc Z]; exact (Φ₀ Z).2

private theorem bisch_haagerup_tower {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (P₀ P₁ : Subgroup G) [DecidablePred (· ∈ P₀)] [DecidablePred (· ∈ P₁)]
    (hP₀ab : ∀ p q : P₀, p * q = q * p) (hP₁ab : ∀ p q : P₁, p * q = q * p)
    (hP₁kind : P₁ = ⊥ ∨ ∃ s : G, s ≠ 1 ∧ s * s = 1 ∧ ∀ g, g ∈ P₁ ↔ g = 1 ∨ g = s)
    (hχ₀ : (P₀ = ⊥ ∨ ∃ t : G, t ≠ 1 ∧ t * t = 1 ∧ ∀ g, g ∈ P₀ ↔ g = 1 ∨ g = t) ∨
      ∃ χ : P₀ → P₀ → ℂ, (∀ a s₁ s₂, χ a s₁ * star (χ a s₂) = χ a (s₁ * s₂⁻¹)) ∧
        ∀ s : P₀, ∑ a : P₀, χ a s = if s = 1 then (Fintype.card P₀ : ℂ) else 0)
    (hint : ∀ p : P₀, p.1 ∈ P₁ → p = 1) :
    ∃ (H : Type) (iN : NormedAddCommGroup H) (iI : letI := iN; InnerProductSpace ℂ H)
      (iC : letI := iN; CompleteSpace H),
      letI := iN; letI := iI; letI := iC
      ∃ (N M : VonNeumannAlgebra H)
        (T : JonesTower N M ((Fintype.card P₀ * Fintype.card P₁ : ℕ) : ℝ)),
        IsIrreducibleSubfactor N M ∧
        ∀ k : ℕ, ∃ (s : Setoid (bhIdx P₀ P₁ k)),
          (∀ i j, s.r i j ↔ ∃ p : ↥(if Even k then P₀ else P₁),
            (bhG P₀ P₁ k i)⁻¹ * p.1 * bhG P₀ P₁ k j ∈ P₁) ∧
          T.centerDim (k + 1) = @Fintype.card
            {qp : Quotient s × ↥(if Even k then P₀ else P₁) //
              ∀ i, @Quotient.mk' _ s i = qp.1 → (bhG P₀ P₁ k i)⁻¹ * qp.2.1 * bhG P₀ P₁ k i ∈ P₁}
            (Classical.choice (by classical exact ⟨inferInstance⟩)) := by
  let lam : ℝ := ((Fintype.card P₀ * Fintype.card P₁ : ℕ) : ℝ)
  have hlam : 0 < lam := Nat.cast_pos.mpr (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  have hPk_or : ∀ k, bhPk P₀ P₁ k = P₀ ∨ bhPk P₀ P₁ k = P₁ := fun k => by
    dsimp [bhPk]; split_ifs; exacts [Or.inl rfl, Or.inr rfl]
  have hPkab : ∀ k (p q : bhPk P₀ P₁ k), p * q = q * p := fun k p q => by
    rcases hPk_or k with h | h
    · exact Subtype.ext (show p.1 * q.1 = q.1 * p.1 from congrArg Subtype.val
        (hP₀ab ⟨p.1, (SetLike.ext_iff.mp h _).mp p.2⟩ ⟨q.1, (SetLike.ext_iff.mp h _).mp q.2⟩))
    · exact Subtype.ext (show p.1 * q.1 = q.1 * p.1 from congrArg Subtype.val
        (hP₁ab ⟨p.1, (SetLike.ext_iff.mp h _).mp p.2⟩ ⟨q.1, (SetLike.ext_iff.mp h _).mp q.2⟩))
  choose K iN iI iC M₀ M₁ Φk Ψk Ωk h01k hck hbck using bh_all_steps P₀ P₁ hP₁kind hχ₀
  have htrans : ∀ k,
      let _ := iN k; let _ := iI k; let _ := iC k
      let _ := iN (k + 1); let _ := iI (k + 1); let _ := iC (k + 1)
      IsStandardBasicConstruction (M₀ k) (M₁ k) (M₀ (k + 1)) (M₁ (k + 1))
        ((Ψk k).symm.trans (Φk (k + 1))) (Ωk (k + 1)) lam := fun k => by
    let _ := iN k; let _ := iI k; let _ := iC k
    let _ := iN (k + 1); let _ := iI (k + 1); let _ := iC (k + 1)
    exact step_bc_trans (bhPk P₀ P₁ k) (bhPk P₀ P₁ (k + 1)) (h01k k) (Φk k) (Ψk k) (Φk (k + 1))
      (hck k) (hbck (k + 1))
  let T : JonesTower (bhBase P₀ P₁ 0) (matCross (bhIdx P₀ P₁ 0) (bhPk P₀ P₁ 0)) lam :=
    { space := fun k => match k with | 0 => HMC (bhIdx P₀ P₁ 0) (bhPk P₀ P₁ 0) | j + 1 => K j
      instNormed := fun k => match k with | 0 => inferInstance | j + 1 => iN j
      instInner := fun k => match k with | 0 => inferInstance | j + 1 => iI j
      instComplete := fun k => match k with | 0 => inferInstance | j + 1 => iC j
      alg := fun k => match k with | 0 => matCross (bhIdx P₀ P₁ 0) (bhPk P₀ P₁ 0) | j + 1 => M₁ j
      subAlg := fun k => match k with | 0 => bhBase P₀ P₁ 0 | j + 1 => M₀ j
      baseIso := { RingEquiv.refl _ with map_smul' := fun _ _ => rfl, map_star' := fun _ => rfl }
      baseIso_mem_iff := fun _ => Iff.rfl
      stepIso := fun k => match k with | 0 => Φk 0 | j + 1 => (Ψk j).symm.trans (Φk (j + 1))
      cyclicVec := Ωk
      step_basic := fun k => match k with | 0 => hbck 0 | j + 1 => htrans j }
  have hMII : IsII1Factor (matCross (bhIdx P₀ P₁ 0) (bhPk P₀ P₁ 0)) := matCross_isII1Factor Unit P₀
  have hrc0 := matCross_relComm_centerDim (I := Unit) P₁ P₀ hP₀ab (bhG P₀ P₁ 0)
  have hirr_comm : ∀ Z ∈ matCross (bhIdx P₀ P₁ 0) (bhPk P₀ P₁ 0), Z ∈ (bhBase P₀ P₁ 0).commutant →
      ∃ c : ℂ, Z = c • 1 := fun Z hZ hZc =>
    hrc0.1 Fintype.card_unique (fun p hp => hint p (by simpa [bhG] using hp)) Z ⟨hZ, hZc⟩
  have hNII : IsII1Factor (bhBase P₀ P₁ 0) :=
    ⟨⟨hMII.1.1, fun Z hZ hZc => hirr_comm Z (bhBase_le P₀ P₁ 0 hZ) hZc⟩,
      bhBase_zero_not_finDim P₀ P₁,
      ⟨restrictTrace (bhBase_le P₀ P₁ 0) (mcTrace Unit P₀)⟩⟩
  have hirr : IsIrreducibleSubfactor (bhBase P₀ P₁ 0) (matCross (bhIdx P₀ P₁ 0) (bhPk P₀ P₁ 0)) :=
    ⟨hNII, hMII, bhBase_le P₀ P₁ 0, hirr_comm⟩
  have hbase_img : ∀ j,
      let _ := iN j; let _ := iI j; let _ := iC j
      T.baseImage (j + 1) =
      {w | ∃ Y : (matCross (bhIdx P₀ P₁ (j + 1)) (bhPk P₀ P₁ (j + 1))).toStarSubalgebra,
        Y.1 ∈ bhBase P₀ P₁ (j + 1) ∧ w = (Ψk j Y).1} := by
    intro j; induction j with
    | zero =>
      let _ := iN 0; let _ := iI 0; let _ := iC 0
      exact push_subVNA_eq (bhBase_le P₀ P₁ 1) (mcTrace _ _)
        (stepHom (bhPk P₀ P₁ 0) (bhPk P₀ P₁ 1)) (Φk 0) (Ψk 0) (bhBase_step P₀ P₁ 0) (hck 0)
        |> ((starAlgEquiv_map_subVNA (bhBase_le P₀ P₁ 0) (Φk 0)
            (starAlgEquivPullbackTrace (Φk 0).symm (mcTrace _ _))).2.symm.trans ·)
    | succ m ih =>
      let _ := iN m; let _ := iI m; let _ := iC m
      let _ := iN (m + 1); let _ := iI (m + 1); let _ := iC (m + 1)
      change {y | ∃ x, x.1 ∈ T.baseImage (m + 1) ∧ y = (((Ψk m).symm.trans (Φk (m + 1))) x).1} = _
      rw [ih]
      exact push_subVNA_step (bhBase_le P₀ P₁ (m + 1)) (bhBase_le P₀ P₁ (m + 2))
        (mcTrace _ _) (mcTrace _ _) (stepHom (bhPk P₀ P₁ (m + 1)) (bhPk P₀ P₁ (m + 2)))
        (Ψk m) (Φk (m + 1)) (Ψk (m + 1)) (bhBase_step P₀ P₁ (m + 1)) (hck (m + 1))
  refine ⟨HMC (bhIdx P₀ P₁ 0) (bhPk P₀ P₁ 0), inferInstance, inferInstance, inferInstance,
    bhBase P₀ P₁ 0, matCross (bhIdx P₀ P₁ 0) (bhPk P₀ P₁ 0), T, hirr, fun k => ?_⟩
  obtain ⟨_, s, hsr, hcd⟩ :=
    matCross_relComm_centerDim (I := bhIdx P₀ P₁ k) P₁ (bhPk P₀ P₁ k) (hPkab k) (bhG P₀ P₁ k)
  refine ⟨s, hsr, ?_⟩
  cases k with
  | zero =>
    refine (relComm_centerDim_iso (bhBase_le P₀ P₁ 0)
      { RingEquiv.refl _ with map_smul' := fun _ _ => rfl, map_star' := fun _ => rfl }
      (T.baseImage 0) ?_).trans
      (hcd.trans (congrArg (@Fintype.card _) (Subsingleton.elim _ _)))
    have hb0 : ∀ (A B : VonNeumannAlgebra (HMC (bhIdx P₀ P₁ 0) (bhPk P₀ P₁ 0))) (h : B ≤ A),
        {w | w ∈ B} = {w | ∃ Y : A.toStarSubalgebra, Y.1 ∈ B ∧ w = Y.1} := fun A B h =>
      Set.ext fun w => ⟨fun hw => ⟨⟨w, h hw⟩, hw, rfl⟩, fun ⟨_, hY, hw⟩ => hw.symm ▸ hY⟩
    exact hb0 _ _ (bhBase_le P₀ P₁ 0)
  | succ j =>
    let _ := iN j; let _ := iI j; let _ := iC j
    exact (relComm_centerDim_iso (bhBase_le P₀ P₁ (j + 1)) (Ψk j)
      (T.baseImage (j + 1)) (hbase_img j)).trans
      (hcd.trans (congrArg (@Fintype.card _) (Subsingleton.elim _ _)))

private theorem fintype_card_irrel {α : Type} (i₁ i₂ : Fintype α) :
    @Fintype.card α i₁ = @Fintype.card α i₂ :=
  @Fintype.card_congr α α i₁ i₂ (Equiv.refl α)

private theorem one_mem_depth_one : (1 : ℝ) ∈ IrreducibleDepthIndexSet 1 := by
  classical
  obtain ⟨H, iN, iI, iC, N, M, T, hirr, hcd⟩ :=
    bisch_haagerup_tower (G := Unit) ⊥ ⊥ (fun _ _ => rfl) (fun _ _ => rfl)
      (Or.inl rfl) (Or.inl (Or.inl rfl)) (fun _ _ => Subsingleton.elim _ _)
  let _ := iN; let _ := iI; let _ := iC
  have hb1 : ∀ i : Fintype (⊥ : Subgroup Unit), @Fintype.card _ i = 1 := fun i =>
    (@Fintype.card_eq_one_iff _ i).mpr ⟨1, fun x => Subtype.ext x.2⟩
  have hj := hasJonesIndex_of_jonesTower hirr.1 hirr.2.1 hirr.2.2.1 T
  rw [hb1, mul_one, Nat.cast_one] at hj
  have hz2 : T.centerDim 2 = 1 := by
    obtain ⟨s, _, h⟩ := hcd 1
    refine h.trans ((fintype_card_irrel _ inferInstance).trans ?_)
    refine Fintype.card_eq_one_iff.mpr ⟨⟨(@Quotient.mk' _ s ((), 1), 1), fun _ _ => rfl⟩, ?_⟩
    rintro ⟨⟨q, p⟩, _⟩
    have hq : q = @Quotient.mk' _ s ((), 1) := Quotient.inductionOn' q fun ⟨⟨⟩, r⟩ =>
      congrArg (@Quotient.mk' _ s) (Prod.ext rfl (Subtype.ext r.2))
    exact Subtype.ext (Prod.ext hq (Subtype.ext p.2))
  have hz0 := (tower_bratteli_package hirr.1.1 hirr.2.1.1 hirr.2.2.1 T).2.1
  exact ⟨H, iN, iI, iC, N, M, hirr, hj,
    le_rfl, hirr.1, hirr.2.1, hirr.2.2.1, _, T,
    by change T.centerDim 0 = T.centerDim 2; rw [hz0, hz2], fun _ hk1 hlt => by omega⟩

private theorem cyclic_top_chars (d : ℕ) [NeZero d]
    [Fintype (⊤ : Subgroup (Multiplicative (ZMod d)))] :
    ∃ χ : (⊤ : Subgroup (Multiplicative (ZMod d))) → (⊤ : Subgroup (Multiplicative (ZMod d))) → ℂ,
      (∀ a s₁ s₂, χ a s₁ * star (χ a s₂) = χ a (s₁ * s₂⁻¹)) ∧
      ∀ s, ∑ a, χ a s =
        if s = 1 then (Fintype.card (⊤ : Subgroup (Multiplicative (ZMod d))) : ℂ) else 0 := by
  let G := Multiplicative (ZMod d)
  let P : Subgroup G := ⊤
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  let ζ (k : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ))
  have hζadd : ∀ k₁ k₂ : ℤ, ζ (k₁ + k₂) = ζ k₁ * ζ k₂ := fun k₁ k₂ => by
    dsimp [ζ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hζper : ∀ k q : ℤ, ζ (k + q * (d : ℤ)) = ζ k := fun k q => by
    rw [hζadd, show ζ (q * (d : ℤ)) = 1 by
      dsimp [ζ]; push_cast
      rw [show 2 * ↑Real.pi * Complex.I * (↑q * ↑d) / (d : ℂ) =
        (q : ℂ) * (2 * ↑Real.pi * Complex.I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I q, mul_one]
  have hζz : ∀ x y : ZMod d, x = y → ζ (x.val : ℤ) = ζ (y.val : ℤ) := fun x y h => by rw [h]
  have hζcast : ∀ k : ℤ, ζ (((k : ZMod d).val : ℤ)) = ζ k := fun k => by
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (((k : ZMod d).val : ℤ) - k) d).mp
      (by push_cast; rw [ZMod.natCast_zmod_val, sub_self])
    rw [show ((k : ZMod d).val : ℤ) = k + q * (d : ℤ) by linarith, hζper]
  have hζconj : ∀ k : ℤ, star (ζ k) = ζ (-k) := fun k => by
    dsimp [ζ]; change (starRingEnd ℂ) _ = _; rw [← Complex.exp_conj]; congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      map_intCast, map_natCast]; push_cast; ring
  let valP (x : P) : ZMod d := Multiplicative.toAdd x.1
  let χ (a s : P) : ℂ := ζ ((valP a).val * (valP s).val : ℤ)
  have hcard : Fintype.card P = d :=
    (Fintype.card_congr ⟨fun x => valP x, fun z => ⟨Multiplicative.ofAdd z, trivial⟩,
      fun _ => rfl, fun _ => rfl⟩).trans (ZMod.card d)
  refine ⟨χ, fun a s₁ s₂ => ?_, fun s => ?_⟩
  · change ζ _ * star (ζ _) = ζ _; rw [hζconj, ← hζadd]
    have hm : valP (s₁ * s₂⁻¹) = valP s₁ - valP s₂ := (sub_eq_add_neg _ _).symm
    rw [← hζcast ((valP a).val * (valP (s₁ * s₂⁻¹)).val), ← hζcast (_ + _)]
    refine hζz _ _ ?_; push_cast; simp only [ZMod.natCast_zmod_val, hm]; ring
  · let heqv : P ≃ Fin d :=
      ⟨fun a => ⟨(valP a).val, (valP a).val_lt⟩,
       fun j => ⟨Multiplicative.ofAdd (j.1 : ZMod d), trivial⟩,
       fun a => Subtype.ext (by
         change Multiplicative.ofAdd (((valP a).val : ℕ) : ZMod d) = a.1
         rw [ZMod.natCast_zmod_val]; rfl),
       fun j => Fin.ext (ZMod.val_natCast_of_lt j.2)⟩
    rw [hcard, ← heqv.symm.sum_comp (fun a => χ a s)]
    by_cases hs : s = 1
    · subst hs; rw [ite_eq_left rfl]
      have h0 : ∀ j : Fin d, χ (heqv.symm j) 1 = 1 := fun j => by
        dsimp [χ, valP]; simp [ζ]
      simp [h0]
    · rw [ite_eq_right hs]
      let w : ℂ := ζ (valP s).val
      have hpow : ∀ j : Fin d, χ (heqv.symm j) s = w ^ j.1 := fun j => by
        have hv : valP (heqv.symm j) = (j.1 : ZMod d) := rfl
        dsimp only [χ]; rw [hv]
        rw [ZMod.val_natCast_of_lt j.2]; dsimp [w, ζ]; rw [← Complex.exp_nat_mul]; congr 1
        push_cast; ring
      have hw1 : w ≠ 1 := fun hw => hs (Subtype.ext (by
        have hlt : (valP s).val < d := (valP s).val_lt
        have hpos : 0 < (valP s).val := Nat.pos_of_ne_zero fun h0 => hs (Subtype.ext (by
          have : valP s = 0 := by rw [← ZMod.natCast_zmod_val (valP s), h0]; simp
          exact this))
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hw
        have h2pi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero) Complex.I_ne_zero
        have heq : (((valP s).val : ℤ) : ℂ) = (n * (d : ℤ) : ℂ) := by
          have h1 : (2 * ↑Real.pi * Complex.I) * (((valP s).val : ℂ) / (d : ℂ)) =
              (2 * ↑Real.pi * Complex.I) * (n : ℂ) := by
            linear_combination hn
          have h2 := mul_left_cancel₀ h2pi h1
          rw [div_eq_iff hd0] at h2; exact_mod_cast h2
        have hiz : ((valP s).val : ℤ) = n * (d : ℤ) := by exact_mod_cast heq
        rcases (show n ≤ 0 ∨ 1 ≤ n by omega) with hn0 | hn1
        · have : n * (d : ℤ) ≤ 0 * (d : ℤ) := Int.mul_le_mul_of_nonneg_right hn0 (by omega)
          omega
        · have : 1 * (d : ℤ) ≤ n * (d : ℤ) := Int.mul_le_mul_of_nonneg_right hn1 (by omega)
          omega))
      have hwd : w ^ d = 1 := by
        dsimp [w, ζ]; rw [← Complex.exp_nat_mul]
        rw [show (d : ℂ) * (2 * ↑Real.pi * Complex.I * ↑((valP s).val : ℤ) / ↑d) =
          (((valP s).val : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; field_simp]
        exact Complex.exp_nat_mul_two_pi_mul_I _
      simp_rw [hpow]; rw [Fin.sum_univ_eq_sum_range (fun m => w ^ m) d, geom_sum_eq hw1, hwd,
        sub_self, zero_div]

private theorem nat_mem_depth_two (d : ℕ) (hd : 2 ≤ d) : (d : ℝ) ∈ IrreducibleDepthIndexSet 2 := by
  classical
  have : NeZero d := ⟨by omega⟩
  let G := Multiplicative (ZMod d)
  obtain ⟨H, iN, iI, iC, N, M, T, hirr, hcd⟩ :=
    bisch_haagerup_tower (G := G) ⊤ ⊥ mul_comm mul_comm (Or.inl rfl)
      (Or.inr (cyclic_top_chars d)) (fun _ hp => Subtype.ext (Subgroup.mem_bot.mp hp))
  let _ := iN; let _ := iI; let _ := iC
  have hj := hasJonesIndex_of_jonesTower hirr.1 hirr.2.1 hirr.2.2.1 T
  have hb1 : ∀ i : Fintype (⊥ : Subgroup G), @Fintype.card _ i = 1 := fun i =>
    (@Fintype.card_eq_one_iff _ i).mpr ⟨1, fun x => Subtype.ext x.2⟩
  have ht1 : ∀ i : Fintype (⊤ : Subgroup G), @Fintype.card _ i = d := fun i =>
    (@Fintype.card_congr _ G i _ (Equiv.Set.univ G)).trans
      ((Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card d))
  rw [ht1, hb1, mul_one] at hj
  have hz1 : T.centerDim 1 = 1 := by
    obtain ⟨s, _, h⟩ := hcd 0
    refine h.trans ((fintype_card_irrel _ inferInstance).trans ?_)
    refine Fintype.card_eq_one_iff.mpr
      ⟨⟨(@Quotient.mk' _ s (), 1), fun _ _ => by simp⟩, fun ⟨⟨q, p⟩, hqp⟩ => ?_⟩
    have hq : @Quotient.mk' _ s () = q := Quotient.inductionOn' q fun ⟨⟩ => rfl
    exact Subtype.ext (Prod.ext hq.symm (Subtype.ext (by simpa [bhG] using hqp () hq)))
  have hz2 : T.centerDim 2 = d := by
    obtain ⟨s, hsr, h⟩ := hcd 1
    refine h.trans ((fintype_card_irrel _ inferInstance).trans ?_)
    have heq : ∀ a b : Unit × (⊤ : Subgroup G), s.r a b ↔ a = b := fun a b => by
      rw [hsr a b]; simp only [Subgroup.mem_bot, bhG, mul_one]
      exact ⟨fun ⟨p, hp⟩ => by
          have hp1 : p.1 = 1 := (SetLike.ext_iff.mp (ite_eq_right Nat.not_even_one :
            (if Even 1 then (⊤ : Subgroup G) else ⊥) = ⊥) p.1).mp p.2
          rw [hp1, mul_one, inv_mul_eq_one] at hp; exact Prod.ext rfl (Subtype.ext hp),
        fun he => ⟨1, by subst he; simp⟩⟩
    refine (Fintype.card_congr
      { toFun := fun qp => Quotient.liftOn' qp.1.1 (fun a => a.2.1)
          fun a b hab => congrArg (fun x => x.2.1) ((heq a b).mp hab)
        invFun := fun g : G => ⟨(@Quotient.mk' _ s ((), ⟨g, trivial⟩), 1), fun _ _ => by simp⟩
        left_inv := fun ⟨⟨q, p⟩, _⟩ => by
          have hq : @Quotient.mk' _ s ((), ⟨Quotient.liftOn' q (fun a => a.2.1)
            (fun a b hab => congrArg (fun x => x.2.1) ((heq a b).mp hab)), trivial⟩) = q :=
            Quotient.inductionOn' q fun ⟨⟨⟩, ⟨_, _⟩⟩ => rfl
          have hp1 : p.1 = 1 := (SetLike.ext_iff.mp (ite_eq_right Nat.not_even_one :
            (if Even 1 then (⊤ : Subgroup G) else ⊥) = ⊥) p.1).mp p.2
          exact Subtype.ext (Prod.ext hq (Subtype.ext hp1.symm))
        right_inv := fun _ => rfl }).trans
      ((Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card d))
  have hz3 : T.centerDim 3 = 1 := by
    obtain ⟨s, hsr, h⟩ := hcd 2
    refine h.trans ((fintype_card_irrel _ inferInstance).trans ?_)
    have he2 : Even 2 := ⟨1, rfl⟩
    have hall : ∀ a b : bhIdx (G := G) ⊤ ⊥ 2, @Quotient.mk' _ s a = @Quotient.mk' _ s b :=
      fun a b => Quotient.eq''.mpr ((hsr a b).mpr
        ⟨⟨bhG ⊤ ⊥ 2 a * (bhG ⊤ ⊥ 2 b)⁻¹, by rw [ite_eq_left he2]; trivial⟩,
          by rw [Subgroup.mem_bot, inv_mul_cancel_left, inv_mul_cancel]⟩)
    let a₀ : bhIdx (G := G) ⊤ ⊥ 2 := (((), 1), 1)
    refine Fintype.card_eq_one_iff.mpr ⟨⟨(@Quotient.mk' _ s a₀, 1), fun _ _ => by simp⟩, ?_⟩
    rintro ⟨⟨q, p⟩, hqp⟩
    have hq : @Quotient.mk' _ s a₀ = q := Quotient.inductionOn' q fun a => hall a₀ a
    exact Subtype.ext (Prod.ext hq.symm (Subtype.ext (by
      have := hqp a₀ hq; rw [Subgroup.mem_bot, mul_comm _ (bhG _ _ _ a₀), ← mul_assoc,
        mul_inv_cancel, one_mul] at this; exact this)))
  have hz0 := (tower_bratteli_package hirr.1.1 hirr.2.1.1 hirr.2.2.1 T).2.1
  refine ⟨H, iN, iI, iC, N, M, hirr,
    hj,
    by omega, hirr.1, hirr.2.1, hirr.2.2.1, _, T,
    by change T.centerDim 1 = T.centerDim 3; rw [hz1, hz3], fun k hk hlt he => ?_⟩
  obtain rfl : k = 1 := by omega
  change T.centerDim 0 = T.centerDim 2 at he; omega

private noncomputable def Dih (n : ℕ) : Type := ZMod n × Bool

private noncomputable instance dihFintype (n : ℕ) [NeZero n] : Fintype (Dih n) :=
  inferInstanceAs (Fintype (ZMod n × Bool))

private noncomputable instance dihDecEq (n : ℕ) : DecidableEq (Dih n) :=
  inferInstanceAs (DecidableEq (ZMod n × Bool))

private noncomputable instance dihGroup (n : ℕ) : Group (Dih n) where
  one := (0, false)
  mul x y := (if x.2 then x.1 - y.1 else x.1 + y.1, xor x.2 y.2)
  inv x := (if x.2 then x.1 else -x.1, x.2)
  mul_assoc a b c := by
    rcases a with ⟨a, _ | _⟩ <;> rcases b with ⟨b, _ | _⟩ <;> rcases c with ⟨c, _ | _⟩
    · exact Prod.ext (add_assoc a b c) rfl
    · exact Prod.ext (add_assoc a b c) rfl
    · exact Prod.ext (add_sub_assoc a b c) rfl
    · exact Prod.ext (add_sub_assoc a b c) rfl
    · exact Prod.ext (show a - b - c = a - (b + c) by ring) rfl
    · exact Prod.ext (show a - b - c = a - (b + c) by ring) rfl
    · exact Prod.ext (show a - b + c = a - (b - c) by ring) rfl
    · exact Prod.ext (show a - b + c = a - (b - c) by ring) rfl
  one_mul a := by rcases a with ⟨a, _ | _⟩ <;> exact Prod.ext (zero_add a) rfl
  mul_one a := by
    rcases a with ⟨a, _ | _⟩
    · exact Prod.ext (add_zero a) rfl
    · exact Prod.ext (sub_zero a) rfl
  inv_mul_cancel a := by
    rcases a with ⟨a, _ | _⟩
    · exact Prod.ext (neg_add_cancel a) rfl
    · exact Prod.ext (sub_self a) rfl

private theorem dih_u_card {n : ℕ} [NeZero n] (k : ℕ) (Uk : Finset (ZMod n)) (lo : ℤ)
    (hUk : ∀ a : ZMod n, a ∈ Uk ↔ ∃ j : ℤ, a = (j : ZMod n) ∧ lo ≤ j ∧ j < lo + (k + 2 : ℕ)) :
    Uk.card = min (k + 2) n := by
  have : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hUcard : Uk.card = min (k + 2) n := by
    let f : Fin (min (k + 2) n) → ZMod n := fun d => ((lo + d.1 : ℤ) : ZMod n)
    have hinj : Function.Injective f := fun d₁ d₂ h => Fin.ext (by
      have h0 : (((d₁.1 : ℤ) - d₂.1 : ℤ) : ZMod n) = 0 := by
        dsimp [f] at h; push_cast at h ⊢; linear_combination h
      obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp h0
      have hd1n : (d₁.1 : ℤ) < n := by have := d₁.2; omega
      have hd2n : (d₂.1 : ℤ) < n := by have := d₂.2; omega
      have hq0 : q = 0 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : (n : ℤ) * q ≤ n * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          linarith
        · have h1 : (n : ℤ) * 1 ≤ n * q := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          linarith
      subst hq0; simp only [mul_zero] at hq; omega)
    have himg : Finset.univ.image f = Uk := by
      ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, hUk, f]
      refine ⟨fun ⟨d, hd⟩ => ⟨lo + d.1, hd.symm, by omega, by have := d.2; omega⟩,
        fun ⟨j, hj, h1, h2⟩ => ?_⟩
      let d : ℕ := ((j - lo) % (n : ℤ)).toNat
      have h0 := Int.emod_nonneg (j - lo) (show (n : ℤ) ≠ 0 by omega)
      have hlt : d < min (k + 2) n := by
        have := Int.emod_lt_of_pos (j - lo) (show (0 : ℤ) < n by omega)
        by_cases hjn : j - lo < n
        · dsimp only [d]; rw [Int.emod_eq_of_lt (by omega) hjn]; omega
        · omega
      refine ⟨⟨d, hlt⟩, ?_⟩
      have hmod : (((lo + d : ℤ) - j : ℤ) : ZMod n) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        refine ⟨-((j - lo) / (n : ℤ)), ?_⟩
        have hd' : (d : ℤ) = (j - lo) % (n : ℤ) := Int.toNat_of_nonneg h0
        have := Int.mul_ediv_add_emod (j - lo) n; linarith
      rw [hj]; push_cast at hmod ⊢; linear_combination hmod
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  exact hUcard

private theorem dih_fix_card {n : ℕ} [NeZero n] (hn : 2 ≤ n) (k : ℕ) (Uk : Finset (ZMod n))
    (hUcard : Uk.card = min (k + 2) n)
    (hUk : ∀ a : ZMod n, a ∈ Uk ↔
      ∃ j : ℤ, a = (j : ZMod n) ∧ -(((k + 1) / 2 : ℕ) : ℤ) ≤ j ∧
        j < -(((k + 1) / 2 : ℕ) : ℤ) + (k + 2 : ℕ)) :
    let σ : ZMod n → ZMod n := fun a => if Even k then 1 - a else -a
    (Uk.filter fun a => σ a = a).card = (if Even k then 0 else 1) +
      if n ≤ k + 2 ∧ (Even k ↔ ¬Even n) then 1 else 0 := by
  intro σ
  let Fk : Finset (ZMod n) := Uk.filter fun a => σ a = a
  let lo : ℤ := -(((k + 1) / 2 : ℕ) : ℤ)
  have hFcard : Fk.card = (if Even k then 0 else 1) +
      if n ≤ k + 2 ∧ (Even k ↔ ¬Even n) then 1 else 0 := by
    have hUall : n ≤ k + 2 → ∀ a : ZMod n, a ∈ Uk := fun hnk a => by
      have := Finset.eq_univ_of_card Uk (by rw [hUcard, min_eq_right hnk, ZMod.card])
      rw [this]; exact Finset.mem_univ a
    have hfix : ∀ a : ZMod n, σ a = a ↔
        if Even k then a.val * 2 = n + 1 else a.val * 2 = 0 ∨ a.val * 2 = n := fun a => by
      have hlt := a.val_lt; dsimp [σ]; by_cases hk : Even k
      · simp only [ite_eq_left hk]
        have h1 : (1 - a = a) ↔ ((a.val * 2 : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
          push_cast; rw [ZMod.natCast_zmod_val]
          exact ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
        have h1lt : 1 < n := by omega
        rw [h1, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt h1lt]
        refine ⟨fun hm => ?_, fun he => by
            rw [he, add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt h1lt]⟩
        have hd : n * (a.val * 2 / n) + a.val * 2 % n = a.val * 2 := Nat.div_add_mod _ _
        have hqlt : a.val * 2 / n < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
        generalize a.val * 2 / n = q at hd hqlt; rw [hm] at hd
        rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
        · rw [mul_zero, zero_add] at hd; omega
        · rw [mul_one] at hd; omega
      · simp only [ite_eq_right hk]
        have h1 : (-a = a) ↔ ((a.val * 2 : ℕ) : ZMod n) = 0 := by
          push_cast; rw [ZMod.natCast_zmod_val]
          exact ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
        rw [h1, ZMod.natCast_eq_zero_iff]
        refine ⟨fun ⟨q, hq⟩ => ?_, fun h => h.elim (fun e => ⟨0, by omega⟩) (fun e => ⟨1,
          by omega⟩)⟩
        rcases (show q = 0 ∨ q = 1 ∨ 2 ≤ q by omega) with rfl | rfl | hq2
        · exact Or.inl (by simpa using hq)
        · exact Or.inr (by simpa using hq)
        · exfalso; have : n * 2 ≤ n * q := Nat.mul_le_mul_left n hq2; omega
    by_cases hk : Even k
    · by_cases hne : Even n
      · simp only [hk, hne, not_true_eq_false, iff_false, and_false, ite_true,
          ite_false, add_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro a ha; have hf := (hfix a).mp (Finset.mem_filter.mp ha).2
        rw [ite_eq_left hk] at hf; obtain ⟨r, rfl⟩ := hne; omega
      · obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hne
        simp only [hk, hne, not_false_eq_true, and_true, ite_true, zero_add]
        let a₀ : ZMod (2 * r + 1) := ((r + 1 : ℕ) : ZMod (2 * r + 1))
        have ha₀v : a₀.val = r + 1 := ZMod.val_natCast_of_lt (by omega)
        have huniq : ∀ a : ZMod (2 * r + 1), σ a = a ↔ a = a₀ := fun a => by
          rw [hfix, ite_eq_left hk]; have := a.val_lt
          exact ⟨fun _ => by rw [← ZMod.natCast_zmod_val a, show a.val = r + 1 by omega],
                 fun h => by subst h; rw [ha₀v]; omega⟩
        by_cases hnk : 2 * r + 1 ≤ k + 2
        · rw [ite_eq_left hnk, show Fk = {a₀} by
            ext a; simp [Fk, huniq, hUall hnk a], Finset.card_singleton]
        · rw [ite_eq_right hnk, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro a ha; have he := (huniq a).mp (Finset.mem_filter.mp ha).2; subst he
          obtain ⟨j, hj, h1, h2⟩ := (hUk a₀).mp (Finset.mem_filter.mp ha).1
          obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (j - (r + 1 : ℕ)) (2 * r + 1)).mp
            (by dsimp [a₀] at hj; push_cast at hj ⊢; linear_combination -hj)
          obtain ⟨m, rfl⟩ := hk
          have d1 : (m + m + 1) / 2 = m := by omega
          rw [d1] at h1 h2
          rcases (show q ≤ -1 ∨ 1 ≤ q ∨ q = 0 by omega) with hq1 | hq1 | rfl
          · have : ((2 * r + 1 : ℕ) : ℤ) * q ≤ (2 * r + 1 : ℕ) * (-1) :=
              Int.mul_le_mul_of_nonneg_left hq1 (by omega)
            push_cast at this hq h2; omega
          · have : ((2 * r + 1 : ℕ) : ℤ) * 1 ≤ (2 * r + 1 : ℕ) * q :=
              Int.mul_le_mul_of_nonneg_left hq1 (by omega)
            push_cast at this hq h2; omega
          · push_cast at hq h2; omega
    · have h0U : (0 : ZMod n) ∈ Fk := Finset.mem_filter.mpr
        ⟨(hUk 0).mpr ⟨0, by simp, by dsimp [lo]; omega, by dsimp [lo]; omega⟩,
         by dsimp [σ]; rw [ite_eq_right hk, neg_zero]⟩
      by_cases hne : Even n
      · obtain ⟨r, hr⟩ := hne; rw [show r + r = 2 * r by omega] at hr; subst hr
        have hne' : Even (2 * r) := ⟨r, by omega⟩
        simp only [hk, hne', not_true_eq_false, iff_self, and_true, ite_false]
        let a₁ : ZMod (2 * r) := ((r : ℕ) : ZMod (2 * r))
        have ha₁v : a₁.val = r := ZMod.val_natCast_of_lt (by omega)
        have h01 : (0 : ZMod (2 * r)) ≠ a₁ := fun e => by
          have := congrArg ZMod.val e; rw [ZMod.val_zero, ha₁v] at this; omega
        have huniq : ∀ a : ZMod (2 * r), σ a = a ↔ a = 0 ∨ a = a₁ := fun a => by
          rw [hfix, ite_eq_right hk]; have := a.val_lt
          refine ⟨fun _ => ?_, fun h => h.elim (fun e => by subst e; simp)
            (fun e => by subst e; rw [ha₁v]; right; omega)⟩
          by_cases h0 : a.val = 0
          · exact Or.inl (by rw [← ZMod.natCast_zmod_val a, h0]; simp)
          · exact Or.inr (by rw [← ZMod.natCast_zmod_val a, show a.val = r by omega])
        by_cases hnk : 2 * r ≤ k + 2
        · rw [ite_eq_left hnk, show Fk = {0, a₁} by
            ext a; simp [Fk, huniq, hUall hnk a], Finset.card_pair h01]
        · rw [ite_eq_right hnk, add_zero, show Fk = {0} by
            ext a; simp only [Fk, Finset.mem_filter, Finset.mem_singleton, huniq]
            refine ⟨fun ⟨haU, h⟩ => h.resolve_right fun he => ?_,
              fun e => by subst e; exact ⟨(Finset.mem_filter.mp h0U).1, Or.inl rfl⟩⟩
            subst he; obtain ⟨j, hj, h1, h2⟩ := (hUk a₁).mp haU
            obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (j - r) (2 * r)).mp
              (by dsimp [a₁] at hj; push_cast; linear_combination -hj)
            obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hk
            have d1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
            rw [d1] at h1 h2
            rcases (show q ≤ -1 ∨ 1 ≤ q ∨ q = 0 by omega) with hq1 | hq1 | rfl
            · have : ((2 * r : ℕ) : ℤ) * q ≤ (2 * r : ℕ) * (-1) :=
                Int.mul_le_mul_of_nonneg_left hq1 (by omega)
              push_cast at this hq h1 h2; omega
            · have : ((2 * r : ℕ) : ℤ) * 1 ≤ (2 * r : ℕ) * q :=
                Int.mul_le_mul_of_nonneg_left hq1 (by omega)
              push_cast at this hq h1 h2; omega
            · push_cast at hq h1 h2; omega, Finset.card_singleton]
      · simp only [hk, hne, not_false_eq_true, false_iff, not_true_eq_false, and_false,
          ite_false, add_zero]
        obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hne
        have hFk0 : Fk = {0} := Finset.ext fun a => ⟨fun ha => Finset.mem_singleton.mpr (by
            have hf := (hfix a).mp (Finset.mem_filter.mp ha).2; rw [ite_eq_right hk] at hf
            have hav : a.val = 0 := by have := a.val_lt; omega
            rw [← ZMod.natCast_zmod_val a, hav, Nat.cast_zero]),
          fun ha => Finset.mem_singleton.mp ha ▸ h0U⟩
        rw [hFk0, Finset.card_singleton]
  exact hFcard

private theorem four_mem_depth (n : ℕ) (hn : 2 ≤ n) : (4 : ℝ) ∈ IrreducibleDepthIndexSet n := by
  classical
  have : NeZero n := ⟨by omega⟩
  let s : Dih n := (0, true); let t : Dih n := (1, true)
  have h10 : (1 : ZMod n) ≠ 0 := fun e => by
    have := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using e)
    exact absurd (Nat.le_of_dvd one_pos this) (by omega)
  have hs1 : s ≠ 1 := fun e => by injection e with _ h; cases h
  have ht1 : t ≠ 1 := fun e => by injection e with _ h; cases h
  have hs2 : s * s = 1 := Prod.ext (by change (0 : ZMod n) - 0 = 0; ring) rfl
  have ht2 : t * t = 1 := Prod.ext (by change (1 : ZMod n) - 1 = 0; ring) rfl
  let mkInv (g : Dih n) (hg2 : g * g = 1) : Subgroup (Dih n) :=
    { carrier := {1, g}
      mul_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp [hg2]
      one_mem' := Or.inl rfl
      inv_mem' := by
        rintro _ (rfl | rfl)
        · simp
        · rw [inv_eq_of_mul_eq_one_right hg2]; exact Or.inr rfl }
  let P₀ := mkInv t ht2; let P₁ := mkInv s hs2
  have hab : ∀ (g : Dih n) (hg2 : g * g = 1) (p q : mkInv g hg2), p * q = q * p :=
    fun g hg2 p q => by
      apply Subtype.ext; change p.1 * q.1 = q.1 * p.1
      rcases p.2 with h1 | h1 <;> rcases q.2 with h2 | h2 <;>
        rw [h1, h2] <;> simp only [one_mul, mul_one]
  have hcard2 : ∀ (g : Dih n) (hg1 : g ≠ 1) (hg2 : g * g = 1) (i : Fintype (mkInv g hg2)),
      @Fintype.card _ i = 2 := fun g hg1 hg2 i => by
    let _ := i; change (Finset.univ : Finset (mkInv g hg2)).card = 2
    have hu : (Finset.univ : Finset (mkInv g hg2)) = {1, ⟨g, Or.inr rfl⟩} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact x.2.imp Subtype.ext Subtype.ext
    rw [hu, Finset.card_pair fun e => hg1 (congrArg Subtype.val e).symm]
  have hP₁fst : ∀ x : Dih n, x ∈ P₁ ↔ x.1 = 0 := fun ⟨a, b⟩ => by
    change (a, b) = (0, false) ∨ (a, b) = (0, true) ↔ a = 0
    cases b <;> simp [Prod.ext_iff]
  obtain ⟨H, iN, iI, iC, N, M, T, hirr, hcd⟩ :=
    bisch_haagerup_tower P₀ P₁ (hab t ht2) (hab s hs2)
      (Or.inr ⟨s, hs1, hs2, fun _ => Iff.rfl⟩)
      (Or.inl (Or.inr ⟨t, ht1, ht2, fun _ => Iff.rfl⟩))
      (fun p hp => by
        rcases p.2 with h | h
        · exact Subtype.ext h
        · exfalso; rw [h, hP₁fst] at hp; exact h10 hp)
  let _ := iN; let _ := iI; let _ := iC
  have h4 : ((Fintype.card P₀ * Fintype.card P₁ : ℕ) : ℝ) = 4 := by
    rw [hcard2 t ht1 ht2 _, hcard2 s hs1 hs2 _]; norm_num
  have hrange : ∀ k (x : Dih n), (∃ i, bhG P₀ P₁ k i = x) ↔
      ∃ j : ℤ, x.1 = (j : ZMod n) ∧
        if Even k then (if x.2 then 1 - ((k / 2 : ℕ) : ℤ) ≤ j ∧ j ≤ (k / 2 : ℕ)
                        else -((k / 2 : ℕ) : ℤ) ≤ j ∧ j ≤ if k = 0 then 0 else (k / 2 : ℕ) - 1)
        else (if x.2 then 1 - ((k / 2 : ℕ) : ℤ) ≤ j ∧ j ≤ (k / 2 : ℕ) + 1
              else -((k / 2 : ℕ) : ℤ) ≤ j ∧ j ≤ (k / 2 : ℕ)) := by
    intro k; induction k with
    | zero =>
      rintro ⟨a, _ | _⟩
      · refine ⟨fun ⟨_, h⟩ => ⟨0, by injection h with ha; exact ha.symm.trans Int.cast_zero.symm,
            by simp [Even.zero]⟩,
          fun ⟨j, ha, hj⟩ => ⟨(), ?_⟩⟩
        simp only [Even.zero, ite_true, Bool.false_eq_true, ite_false, Nat.zero_div,
          Nat.cast_zero, neg_zero] at hj
        obtain rfl : j = 0 := by omega
        exact Prod.ext (ha.trans Int.cast_zero).symm rfl
      · refine ⟨fun h => ?_, fun ⟨j, _, hj⟩ => ?_⟩
        · rcases h with ⟨_, h⟩; exact Bool.noConfusion (congrArg Prod.snd h)
        · simp only [Even.zero, ite_true, Nat.zero_div, Nat.cast_zero, sub_zero] at hj; omega
    | succ k ih =>
      intro ⟨a, b⟩
      have hstep : (∃ iq : bhIdx P₀ P₁ (k + 1), bhG P₀ P₁ (k + 1) iq = (a, b)) ↔
          (∃ i, bhG P₀ P₁ k i = (a, b)) ∨
          ∃ i, bhG P₀ P₁ k i = (if Even k then 1 - a else -a, !b) := by
        refine ⟨fun ⟨⟨i, q⟩, h⟩ => ?_,
          fun h => h.elim (fun ⟨i, hi⟩ => ⟨(i, 1), by
              change (1 : Dih n) * bhG P₀ P₁ k i = _; rw [one_mul, hi]⟩) fun ⟨i, hi⟩ => ?_⟩
        · dsimp [bhG] at h; by_cases hk : Even k
          · have hq : q.1 = 1 ∨ q.1 = t := by
              exact (SetLike.ext_iff.mp (ite_eq_left hk : bhPk P₀ P₁ k = P₀) q.1).mp q.2
            rcases hq with h1 | ht'
            · rw [h1, one_mul] at h; exact Or.inl ⟨i, h⟩
            · rw [ht'] at h; rw [ite_eq_left hk]; refine Or.inr ⟨i, ?_⟩
              have := congrArg (t * ·) h; rw [← mul_assoc, ht2, one_mul] at this
              exact this.trans (by cases b <;> rfl)
          · have hq : q.1 = 1 ∨ q.1 = s := by
              exact (SetLike.ext_iff.mp (ite_eq_right hk : bhPk P₀ P₁ k = P₁) q.1).mp q.2
            rcases hq with h1 | hs'
            · rw [h1, one_mul] at h; exact Or.inl ⟨i, h⟩
            · rw [hs'] at h; rw [ite_eq_right hk]; refine Or.inr ⟨i, ?_⟩
              have := congrArg (s * ·) h; rw [← mul_assoc, hs2, one_mul] at this
              exact this.trans
                (by cases b <;> exact Prod.ext (by change (0 : ZMod n) - a = -a; ring) rfl)
        · by_cases hk : Even k
          · rw [ite_eq_left hk] at hi
            refine ⟨(i, ⟨t, show t ∈ bhPk P₀ P₁ k by
                dsimp [bhPk]; rw [ite_eq_left hk]; exact Or.inr rfl⟩), ?_⟩
            dsimp [bhG]; rw [hi]
            cases b <;> exact Prod.ext (by change (1 : ZMod n) - (1 - a) = a; ring) rfl
          · rw [ite_eq_right hk] at hi
            refine ⟨(i, ⟨s, show s ∈ bhPk P₀ P₁ k by
                dsimp [bhPk]; rw [ite_eq_right hk]; exact Or.inr rfl⟩), ?_⟩
            dsimp [bhG]; rw [hi]
            cases b <;> exact Prod.ext (by change (0 : ZMod n) - -a = a; ring) rfl
      refine hstep.trans ((or_congr (ih (a, b)) (ih _)).trans ?_)
      by_cases hk : Even k
      · obtain ⟨m, rfl⟩ := hk
        have hke : Even (m + m) := ⟨m, rfl⟩
        have hko : ¬Even (m + m + 1) := by simp [Nat.even_add_one, hke]
        have hd1 : (m + m) / 2 = m := by omega
        have hd2 : (m + m + 1) / 2 = m := by omega
        simp only [hke, hko, ite_true, ite_false, hd1, hd2]
        cases b
        · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
          refine ⟨fun h => h.elim (fun ⟨j, hj, h1, h2⟩ => ⟨j, hj, h1, by split_ifs at h2 <;> omega⟩)
            fun ⟨j, hj, _, _⟩ => ⟨1 - j, by push_cast; linear_combination -hj, by omega, by omega⟩,
            fun ⟨j, hj, h1, h2⟩ => ?_⟩
          by_cases hm0 : m = 0
          · subst hm0; exact Or.inl ⟨j, hj, by omega, by simp; omega⟩
          · by_cases hjm : j = m
            · exact Or.inr ⟨1 - j, by push_cast; linear_combination -hj, by omega, by omega⟩
            · exact Or.inl ⟨j, hj, h1, by rw [ite_eq_right (by omega)]; omega⟩
        · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
          refine ⟨fun h => h.elim (fun ⟨j, hj, h1, _⟩ => ⟨j, hj, h1, by omega⟩)
            fun ⟨j, hj, _, h2⟩ => ⟨1 - j, by push_cast; linear_combination -hj,
              by split_ifs at h2 <;> omega, by omega⟩,
            fun ⟨j, hj, h1, _⟩ => ?_⟩
          by_cases hjm : j = (m : ℤ) + 1
          · exact Or.inr ⟨1 - j, by push_cast; linear_combination -hj, by omega,
              by split_ifs <;> omega⟩
          · exact Or.inl ⟨j, hj, h1, by omega⟩
      · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hk
        have hke : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
        have hd1 : (2 * m + 1) / 2 = m := by omega
        have hd2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
        have hne0 : 2 * m + 1 + 1 ≠ 0 := by omega
        simp only [hk, hke, ite_true, ite_false, hd1, hd2, hne0]
        cases b
        · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, Nat.cast_add,
            Nat.cast_one]
          refine ⟨fun h => h.elim (fun ⟨j, hj, _, _⟩ => ⟨j, hj, by omega, by omega⟩)
            fun ⟨j, hj, _, _⟩ => ⟨-j, by push_cast; linear_combination -hj, by omega, by omega⟩,
            fun ⟨j, hj, _, _⟩ => ?_⟩
          by_cases hjm : j = -((m : ℤ) + 1)
          · exact Or.inr ⟨-j, by push_cast; linear_combination -hj, by omega, by omega⟩
          · exact Or.inl ⟨j, hj, by omega, by omega⟩
        · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, Nat.cast_add,
            Nat.cast_one]
          refine ⟨fun h => h.elim (fun ⟨j, hj, _, _⟩ => ⟨j, hj, by omega, by omega⟩)
            fun ⟨j, hj, _, _⟩ => ⟨-j, by push_cast; linear_combination -hj, by omega, by omega⟩,
            fun ⟨j, hj, _, _⟩ => ?_⟩
          by_cases hjm : j = -(m : ℤ)
          · exact Or.inr ⟨-j, by push_cast; linear_combination -hj, by omega, by omega⟩
          · exact Or.inl ⟨j, hj, by omega, by omega⟩
  have h2cd : ∀ k, 2 * T.centerDim (k + 1) = min (k + 2) n +
      3 * ((if Even k then 0 else 1) + if n ≤ k + 2 ∧ (Even k ↔ ¬Even n) then 1 else 0) := by
    intro k; obtain ⟨sr, hsr, h⟩ := hcd k; rw [h]
    let σ : ZMod n → ZMod n := fun a => if Even k then 1 - a else -a
    have hσ2 : ∀ a, σ (σ a) = a := fun a => by dsimp [σ]; split_ifs <;> ring
    have hinv_H : ∀ x y : Dih n, x⁻¹ * y ∈ P₁ ↔ x.1 = y.1 := fun ⟨a, c⟩ ⟨b, _⟩ => by
      rw [hP₁fst]; cases c
      · change -a + b = 0 ↔ a = b; rw [neg_add_eq_zero]
      · change a - b = 0 ↔ a = b; rw [sub_eq_zero]
    let g0 : Dih n := if Even k then t else s
    let gP : ↥(if Even k then P₀ else P₁) := ⟨g0, by dsimp [g0]; split_ifs <;> exact Or.inr rfl⟩
    have hgP1 : gP ≠ 1 := fun e => by
      have := congrArg Subtype.val e; dsimp [gP, g0] at this
      split_ifs at this <;> [exact ht1 this; exact hs1 this]
    have hg0_fst : ∀ x : Dih n, (g0 * x).1 = σ x.1 := fun ⟨a, _⟩ => by
      dsimp [g0, σ]; split_ifs <;> [exact rfl; (change (0 : ZMod n) - a = -a; ring)]
    have hrel_iff : ∀ i j, sr.r i j ↔
        (bhG P₀ P₁ k i).1 = (bhG P₀ P₁ k j).1 ∨ (bhG P₀ P₁ k i).1 = σ (bhG P₀ P₁ k j).1 :=
      fun i j => by
        rw [hsr]; refine ⟨fun ⟨p, hp⟩ => ?_, fun h => h.elim
          (fun e => ⟨1, by rw [Subgroup.coe_one, mul_one, hinv_H]; exact e⟩)
          (fun e => ⟨gP, by rw [mul_assoc, hinv_H, hg0_fst]; exact e⟩)⟩
        rw [mul_assoc, hinv_H] at hp
        have hp2 : p.1 = 1 ∨ p.1 = g0 := by
          have := p.2; dsimp [g0]; split_ifs at this ⊢ <;> exact this
        rcases hp2 with h1 | hg
        · rw [h1, one_mul] at hp; exact Or.inl hp
        · rw [hg, hg0_fst] at hp; exact Or.inr hp
    have hstab_iff : ∀ i (p : ↥(if Even k then P₀ else P₁)),
        (bhG P₀ P₁ k i)⁻¹ * p.1 * bhG P₀ P₁ k i ∈ P₁ ↔
        p = 1 ∨ σ (bhG P₀ P₁ k i).1 = (bhG P₀ P₁ k i).1 := fun i p => by
      rw [mul_assoc, hinv_H]
      have hp2 : p = 1 ∨ p = gP := by
        have := p.2; dsimp [gP, g0]; split_ifs at this ⊢ <;> exact this.imp Subtype.ext Subtype.ext
      rcases hp2 with rfl | rfl
      · simp
      · simp only [hgP1, false_or]; rw [hg0_fst, eq_comm]
    let Uk : Finset (ZMod n) := Finset.univ.filter fun a =>
      ∃ i : bhIdx P₀ P₁ k, a = (bhG P₀ P₁ k i).1 ∨ a = σ (bhG P₀ P₁ k i).1
    let Fk : Finset (ZMod n) := Uk.filter fun a => σ a = a
    have hcount : 2 * @Fintype.card
        {qp : Quotient sr × ↥(if Even k then P₀ else P₁) //
          ∀ i, @Quotient.mk' _ sr i = qp.1 → (bhG P₀ P₁ k i)⁻¹ * qp.2.1 * bhG P₀ P₁ k i ∈ P₁}
        (Classical.choice (by classical exact ⟨inferInstance⟩)) = Uk.card + 3 * Fk.card := by
      refine (congrArg (fun c => 2 * c)
        (fintype_card_irrel _ inferInstance)).trans ?_
      let Idx := {qp : Quotient sr × ↥(if Even k then P₀ else P₁) //
        ∀ i, @Quotient.mk' _ sr i = qp.1 → (bhG P₀ P₁ k i)⁻¹ * qp.2.1 * bhG P₀ P₁ k i ∈ P₁}
      have hcard_sum : Fintype.card (↥(Uk \ Fk) ⊕ ↥Fk × Fin 4) = 2 * Fintype.card Idx := by
        have hmk : ∀ a : ZMod n, a ∈ Uk → ∃ i, a = (bhG P₀ P₁ k i).1 ∨ a = σ (bhG P₀ P₁ k i).1 :=
          fun a ha => (Finset.mem_filter.mp ha).2
        let qOf (a : ZMod n) (ha : a ∈ Uk) : Quotient sr := @Quotient.mk' _ sr (hmk a ha).choose
        have hqOf_eq : ∀ a b ha hb, qOf a ha = qOf b hb ↔ a = b ∨ a = σ b := fun a b ha hb => by
          have hf : ∀ c hc, (bhG P₀ P₁ k (hmk c hc).choose).1 = c ∨
              (bhG P₀ P₁ k (hmk c hc).choose).1 = σ c := fun c hc =>
            ((hmk c hc).choose_spec).imp Eq.symm fun e => (hσ2 _).symm.trans (congrArg σ e).symm
          change @Quotient.mk' _ sr _ = @Quotient.mk' _ sr _ ↔ _
          rw [Quotient.eq', hrel_iff _ _]
          have hsym : ∀ u v, σ u = v ↔ u = σ v := fun u v =>
            ⟨fun e => by rw [← e, hσ2], fun e => by rw [e, hσ2]⟩
          rcases hf a ha with ea | ea
          · rcases hf b hb with eb | eb
            · rw [ea, eb]
            · rw [ea, eb, hσ2, or_comm]
          · rcases hf b hb with eb | eb
            · rw [ea, eb, hsym a b, hsym a (σ b), hσ2, or_comm]
            · rw [ea, eb, hσ2, hsym a (σ b), hsym a b, hσ2]
        let toIdx : ↥(Uk \ Fk) ⊕ ↥Fk × Fin 4 → Idx
          | Sum.inl a => ⟨(qOf a.1 (Finset.mem_sdiff.mp a.2).1, 1),
              fun i _ => (hstab_iff i 1).mpr (Or.inl rfl)⟩
          | Sum.inr ⟨a, r⟩ => ⟨(qOf a.1 (Finset.mem_filter.mp a.2).1, if r.1 < 2 then 1 else gP),
              fun i hi => (hstab_iff i _).mpr (Or.inr (by
                have haU := (Finset.mem_filter.mp a.2).1
                have hiU : (bhG P₀ P₁ k i).1 ∈ Uk := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, i, Or.inl rfl⟩
                have hq : qOf (bhG P₀ P₁ k i).1 hiU = qOf a.1 haU :=
                  (Quotient.eq''.mpr ((hrel_iff _ i).mpr
                    (((hmk _ hiU).choose_spec).imp Eq.symm fun e =>
                      (hσ2 _).symm.trans (congrArg σ e.symm)))).trans hi
                have hfa : σ a.1 = a.1 := (Finset.mem_filter.mp a.2).2
                rcases (hqOf_eq _ _ hiU haU).mp hq with e | e <;> rw [e] <;> simp [hfa]))⟩
        rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
          (f := toIdx) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        have hfib : ∀ qp : Idx, (Finset.univ.filter fun x => toIdx x = qp).card = 2 := fun qp => by
          obtain ⟨i, hi⟩ := Quotient.exists_rep qp.1.1
          let a := (bhG P₀ P₁ k i).1
          have haU : a ∈ Uk := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Or.inl rfl⟩
          have hqa : qOf a haU = qp.1.1 := (Quotient.eq''.mpr ((hrel_iff _ i).mpr
            (((hmk a haU).choose_spec).imp Eq.symm fun e => (hσ2 _).symm.trans (congrArg σ
              e.symm)))).trans hi
          by_cases hfa : σ a = a
          · have haF : a ∈ Fk := Finset.mem_filter.mpr ⟨haU, hfa⟩
            have hp2 : qp.1.2 = 1 ∨ qp.1.2 = gP := by
              have := qp.1.2.2; dsimp [gP, g0]; split_ifs at this ⊢ <;>
                exact this.imp Subtype.ext Subtype.ext
            let r₁ : Fin 4 := if qp.1.2 = 1 then 0 else 2
            let r₂ : Fin 4 := if qp.1.2 = 1 then 1 else 3
            have hr12 : (Sum.inr (⟨a, haF⟩, r₁) : ↥(Uk \ Fk) ⊕ ↥Fk × Fin 4) ≠
                Sum.inr (⟨a, haF⟩, r₂) := fun e => by
              have h1 : r₁.1 = r₂.1 := congrArg (fun x => x.1) (congrArg Prod.snd (Sum.inr.inj e))
              by_cases hc : qp.1.2 = 1 <;> simp [r₁, r₂, hc] at h1
            rw [show (Finset.univ.filter fun x => toIdx x = qp) =
              {Sum.inr (⟨a, haF⟩, r₁), Sum.inr (⟨a, haF⟩, r₂)} by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton]
                rcases x with ⟨b, hb⟩ | ⟨⟨b, hb⟩, r⟩
                · simp only [toIdx, reduceCtorEq, or_self, iff_false]
                  intro he
                  have hq : qOf b (Finset.mem_sdiff.mp hb).1 = qp.1.1 := congrArg (fun z =>
                    z.1.1) he
                  have := (hqOf_eq b a (Finset.mem_sdiff.mp hb).1 haU).mp (hq.trans hqa.symm)
                  rw [hfa, or_self] at this; subst this
                  exact (Finset.mem_sdiff.mp hb).2 haF
                · dsimp only [toIdx]; rw [Subtype.ext_iff]; dsimp only; rw [Prod.mk.injEq]
                  simp only [Sum.inr.injEq, Prod.mk.injEq, Subtype.ext_iff]
                  rw [← hqa, hqOf_eq b a (Finset.mem_filter.mp hb).1 haU, hfa, or_self]
                  rw [← and_or_left]; refine and_congr_right fun _ => ?_
                  have hne1 : gP ≠ 1 := hgP1
                  rcases hp2 with hp | hp
                  · simp only [r₁, r₂, hp, ite_true]
                    fin_cases r <;> [simp; simp; exact iff_of_false (by simpa using hne1) (by
                        simp [Fin.ext_iff]); exact iff_of_false (by simpa using hne1) (by
                            simp [Fin.ext_iff])]
                  · simp only [r₁, r₂, hp, hne1, ite_false]
                    fin_cases r <;> [exact iff_of_false (fun e => hne1 (Subtype.ext e.symm)) (by
                        simp [Fin.ext_iff]); exact iff_of_false (fun e =>
                          hne1 (Subtype.ext e.symm)) (by simp [Fin.ext_iff]); simp; simp],
              Finset.card_pair hr12]
          · have hσU : σ a ∈ Uk := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Or.inr rfl⟩
            have haS : a ∈ Uk \ Fk :=
              Finset.mem_sdiff.mpr ⟨haU, fun h => hfa (Finset.mem_filter.mp h).2⟩
            have hσS : σ a ∈ Uk \ Fk := Finset.mem_sdiff.mpr ⟨hσU,
              fun h => hfa (by have := (Finset.mem_filter.mp h).2; rwa [hσ2, eq_comm] at this)⟩
            have hp1 : qp.1.2 = 1 := ((hstab_iff i qp.1.2).mp (qp.2 i hi)).resolve_right hfa
            rw [show (Finset.univ.filter fun x => toIdx x = qp) =
              {Sum.inl ⟨a, haS⟩, Sum.inl ⟨σ a, hσS⟩} by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton]
                rcases x with ⟨b, hb⟩ | ⟨⟨b, hb⟩, _⟩
                · dsimp only [toIdx]; rw [Subtype.ext_iff]; dsimp only; rw [Prod.mk.injEq, hp1]
                  simp only [and_true, Sum.inl.injEq, Subtype.ext_iff]
                  rw [← hqa, hqOf_eq b a (Finset.mem_sdiff.mp hb).1 haU]
                · simp only [toIdx, reduceCtorEq, or_self, iff_false]
                  intro he
                  have hq : qOf b (Finset.mem_filter.mp hb).1 = qp.1.1 := congrArg (fun z =>
                    z.1.1) he
                  rcases (hqOf_eq b a (Finset.mem_filter.mp hb).1 haU).mp (hq.trans hqa.symm) with
                    rfl | rfl
                  · exact hfa (Finset.mem_filter.mp hb).2
                  · have := (Finset.mem_filter.mp hb).2; rw [hσ2] at this; exact hfa this.symm,
              Finset.card_pair (by simp [Ne.symm hfa])]
        simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
        Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.filter_subset _ Uk)] at hcard_sum
      have hle : Fk.card ≤ Uk.card := Finset.card_le_card (Finset.filter_subset _ Uk)
      generalize Fintype.card Idx = c at hcard_sum ⊢
      have hs : Uk.card - Fk.card + Fk.card * 4 = 2 * c := hcard_sum
      omega
    rw [hcount]
    let lo : ℤ := -(((k + 1) / 2 : ℕ) : ℤ)
    have hUk : ∀ a : ZMod n, a ∈ Uk ↔ ∃ j : ℤ, a = (j : ZMod n) ∧ lo ≤ j ∧ j < lo + (k + 2 : ℕ) :=
      by
      intro a; simp only [Uk, Finset.mem_filter, Finset.mem_univ, true_and]
      have hfst : ∀ c : ZMod n, (∃ i, c = (bhG P₀ P₁ k i).1) ↔
          ∃ b : Bool, ∃ i, bhG P₀ P₁ k i = (c, b) := fun c =>
        ⟨fun ⟨i, hc⟩ => ⟨(bhG P₀ P₁ k i).2, i, Prod.ext hc.symm rfl⟩,
         fun ⟨_, i, hi⟩ => ⟨i, (congrArg Prod.fst hi).symm⟩⟩
      have h1 : ∀ c : ZMod n, (∃ i, c = (bhG P₀ P₁ k i).1) ↔
          ∃ j : ℤ, c = (j : ZMod n) ∧ -((k / 2 : ℕ) : ℤ) ≤ j ∧
            j ≤ (k / 2 : ℕ) + if Even k then 0 else 1 := fun c => by
        refine (hfst c).trans ((exists_congr fun b => hrange k (c, b)).trans
          ⟨fun ⟨b, j, hj, hb⟩ => ⟨j, hj, ?_⟩, fun ⟨j, hj, _, _⟩ => ?_⟩)
        · cases b <;> split_ifs at hb ⊢ <;> omega
        · by_cases hk : Even k
          · obtain ⟨m, rfl⟩ := hk
            have hd : (m + m) / 2 = m := by omega
            by_cases hpos : 1 ≤ j
            · refine ⟨true, j, hj, ?_⟩
              rw [ite_eq_left ⟨m, rfl⟩, hd]; simp only [ite_true]
              rw [hd, ite_eq_left ⟨m, rfl⟩] at *; omega
            · refine ⟨false, j, hj, ?_⟩
              rw [ite_eq_left ⟨m, rfl⟩, hd]; simp only [Bool.false_eq_true, ite_false]
              split_ifs <;> omega
          · by_cases hhi : j = (k / 2 : ℕ) + 1
            · exact ⟨true, j, hj, by rw [ite_eq_right hk]; dsimp; omega⟩
            · exact ⟨false, j, hj, by rw [ite_eq_right hk]; dsimp; omega⟩
      have h2 : (∃ i, a = (bhG P₀ P₁ k i).1 ∨ a = σ (bhG P₀ P₁ k i).1) ↔
          (∃ i, a = (bhG P₀ P₁ k i).1) ∨ (∃ i, σ a = (bhG P₀ P₁ k i).1) :=
        ⟨fun ⟨i, h⟩ => h.imp (fun e => ⟨i, e⟩) (fun e => ⟨i, by rw [e, hσ2]⟩),
         fun h => h.elim (fun ⟨i, e⟩ => ⟨i, Or.inl e⟩)
           (fun ⟨i, e⟩ => ⟨i, Or.inr (by rw [← e, hσ2])⟩)⟩
      rw [h2, h1 a, h1 (σ a)]; dsimp only [lo, σ]
      by_cases hk : Even k
      · obtain ⟨m, rfl⟩ := hk
        have he : Even (m + m) := ⟨m, rfl⟩
        have d1 : (m + m) / 2 = m := by omega
        have d2 : (m + m + 1) / 2 = m := by omega
        have h1' : ((m + m) / 2 : ℕ) = m := d1
        have h2' : ((m + m + 1) / 2 : ℕ) = m := d2
        rw [h1', h2']; simp only [he, ite_true, add_zero]
        refine ⟨fun h => h.elim (fun ⟨j, hj, a1, _⟩ => ⟨j, hj, a1, by omega⟩)
          fun ⟨j, hj, _, _⟩ =>
            ⟨1 - j, by push_cast; linear_combination -hj, by omega, by omega⟩,
          fun ⟨j, hj, a1, a2⟩ => ?_⟩
        by_cases hjm : j = (m : ℤ) + 1
        · exact Or.inr ⟨1 - j, by push_cast; linear_combination -hj, by omega, by omega⟩
        · exact Or.inl ⟨j, hj, a1, by omega⟩
      · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hk
        have d1 : (2 * m + 1) / 2 = m := by omega
        have d2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
        rw [d1, d2]; simp only [hk, ite_false]
        refine ⟨fun h => h.elim
          (fun ⟨j, hj, _, _⟩ => ⟨j, hj, by push_cast; omega, by push_cast; omega⟩)
          fun ⟨j, hj, _, _⟩ =>
            ⟨-j, by push_cast; linear_combination -hj, by push_cast; omega, by push_cast; omega⟩,
          fun ⟨j, hj, a1, a2⟩ => ?_⟩
        by_cases hjm : j = -((m : ℤ) + 1)
        · exact Or.inr ⟨-j, by push_cast; linear_combination -hj, by omega, by omega⟩
        · exact Or.inl ⟨j, hj, by push_cast at a1; omega, by push_cast at a2; omega⟩
    have hUcard : Uk.card = min (k + 2) n := dih_u_card k Uk lo hUk
    rw [hUcard, dih_fix_card hn k Uk hUcard hUk]
  have heq_iff : ∀ j, 1 ≤ j → (T.centerDim (j - 1) = T.centerDim (j + 1) ↔ n ≤ j) := fun j hj => by
    cases j with
    | zero => omega
    | succ j' =>
      cases j' with
      | zero =>
        simp only [show ¬(n ≤ 1) by omega, iff_false]
        have h2 := h2cd 1; simp only [Nat.not_even_one, ite_false] at h2
        have hz0 : T.centerDim 0 = 1 := (tower_bratteli_package hirr.1.1 hirr.2.1.1 hirr.2.2.1
          T).2.1
        change T.centerDim 0 ≠ T.centerDim 2; rw [hz0]
        intro he; rw [← he] at h2; split_ifs at h2 <;> omega
      | succ k =>
        have h1 := h2cd k; have h2 := h2cd (k + 2)
        have hpar : Even (k + 2) ↔ Even k := by simp [Nat.even_add]
        simp only [hpar] at h2
        change 2 * T.centerDim (k + 3) = _ at h2
        change T.centerDim (k + 1) = T.centerDim (k + 3) ↔ n ≤ k + 2
        by_cases hp1 : Even k <;> by_cases hp2 : Even n <;>
          simp only [hp1, hp2, not_true_eq_false, not_false_eq_true, iff_self, iff_false,
            false_iff, and_true, and_false, ite_true, ite_false] at h1 h2
        · omega
        · split_ifs at h1 h2 <;> omega
        · split_ifs at h1 h2 <;> omega
        · omega
  exact ⟨H, iN, iI, iC, N, M, hirr,
    by have hj := hasJonesIndex_of_jonesTower hirr.1 hirr.2.1 hirr.2.2.1 T; rwa [h4] at hj,
    by omega, hirr.1, hirr.2.1, hirr.2.2.1, _, T,
    (heq_iff n (by omega)).mpr le_rfl, fun j hj hlt he => not_le_of_gt hlt ((heq_iff j hj).mp he)⟩

/-- Exact characterization of irreducible depth-`1` indices: `I_1 = {1}`. -/
theorem irreducibleDepthIndexSet_one : IrreducibleDepthIndexSet 1 = {1} :=
  Set.Subset.antisymm (fun _ => subset_one_of_depth_one) (Set.singleton_subset_iff.mpr
    one_mem_depth_one)

/-- Exact characterization of irreducible depth-`2` indices: `I_2 = {d : N | d >= 2}`. -/
theorem irreducibleDepthIndexSet_two :
    IrreducibleDepthIndexSet 2 = {x : ℝ | ∃ d : ℕ, 2 ≤ d ∧ x = (d : ℝ)} :=
  Set.Subset.antisymm (fun _ => subset_nat_ge_two_of_depth_two) fun _ ⟨d, hd, hx⟩ =>
    hx ▸ nat_mem_depth_two d hd

/-- Exact characterization of cumulative irreducible depth-`<= 2` indices:
`I_{<= 2} = {d : N | d >= 1}`. -/
theorem irreducibleAtMostDepthIndexSet_two :
    IrreducibleAtMostDepthIndexSet 2 = {x : ℝ | ∃ d : ℕ, 1 ≤ d ∧ x = (d : ℝ)} := by
  ext x; simp only [IrreducibleAtMostDepthIndexSet, Set.mem_ofPred]
  refine ⟨fun ⟨k, hk1, hk2, hx⟩ => ?_, fun ⟨d, hd, hx⟩ => ?_⟩
  · rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · rw [irreducibleDepthIndexSet_one, Set.mem_singleton_iff] at hx
      exact ⟨1, le_rfl, by simp [hx]⟩
    · rw [irreducibleDepthIndexSet_two] at hx
      obtain ⟨d, hd, rfl⟩ := hx; exact ⟨d, by omega, rfl⟩
  · subst hx; by_cases hd1 : d = 1
    · subst hd1; exact ⟨1, le_rfl, by omega, by simp [irreducibleDepthIndexSet_one]⟩
    · exact ⟨2, by omega, le_rfl, by rw [irreducibleDepthIndexSet_two]; exact ⟨d, by omega, rfl⟩⟩

private theorem nat_set_gapInf {S : Set ℝ} {m₀ : ℕ}
    (hS : S = {x : ℝ | ∃ d : ℕ, m₀ ≤ d ∧ x = (d : ℝ)}) :
    sInf {d : ℝ | ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ d = |a - b|} = 1 := by
  have hm : ∀ k : ℕ, ((m₀ + k : ℕ) : ℝ) ∈ S := fun k => hS ▸ ⟨m₀ + k, by omega, rfl⟩
  have hmem : (1 : ℝ) ∈ {d : ℝ | ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ d = |a - b|} :=
    ⟨((m₀ + 1 : ℕ) : ℝ), hm 1, ((m₀ + 0 : ℕ) : ℝ), hm 0,
      by push_cast; linarith, by push_cast; norm_num⟩
  refine le_antisymm (csInf_le ⟨0, fun _ ⟨_, _, _, _, _, h⟩ => h.symm ▸ abs_nonneg _⟩ hmem)
    (le_csInf ⟨1, hmem⟩ fun _ ⟨a, ha, b, hb, hne, h⟩ => ?_)
  subst h; rw [hS] at ha hb
  obtain ⟨da, _, rfl⟩ := ha; obtain ⟨db, _, rfl⟩ := hb
  rcases lt_or_gt_of_ne (fun e : da = db => hne (by rw [e])) with hlt | hgt
  · rw [abs_of_neg (by exact_mod_cast sub_neg.mpr (Nat.cast_lt (α := ℝ).mpr hlt))]
    have : (da : ℝ) + 1 ≤ db := by exact_mod_cast hlt
    linarith
  · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt (α := ℝ).mpr hgt))]
    have : (db : ℝ) + 1 ≤ da := by exact_mod_cast hgt
    linarith

/-- Exact minimum gap at depth `2`: `epsilon_2 = 1`. -/
theorem indexGapInf_two : indexGapInf 2 = 1 :=
  nat_set_gapInf irreducibleDepthIndexSet_two

/-- Exact cumulative minimum gap at depth `<= 2`: `epsilon_{<= 2} = 1`. -/
theorem cumulativeIndexGapInf_two : cumulativeIndexGapInf 2 = 1 :=
  nat_set_gapInf irreducibleAtMostDepthIndexSet_two

/-- For every `n >= 2` and every `m >= 1`, `4 * m` is an irreducible depth-`n` Jones index. -/
theorem four_mul_mem_irreducibleDepthIndexSet {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) :
    (4 * (m : ℝ)) ∈ IrreducibleDepthIndexSet n := by
  by_cases hm1 : m = 1
  · subst hm1; simpa using four_mem_depth n hn
  · have := irreducibleDepthIndexSet_mul_subset_max n 2 (four_mem_depth n hn)
      (nat_mem_depth_two m (by omega))
    rwa [max_eq_left hn] at this

/-- For every `n >= 2`, `I_n` is infinite. -/
theorem irreducibleDepthIndexSet_infinite {n : ℕ} (hn : 2 ≤ n) :
    (IrreducibleDepthIndexSet n).Infinite :=
  Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => (4 : ℝ) * ((k + 1 : ℕ) : ℝ))
    (fun a b h => by push_cast at h; exact_mod_cast (by linarith : (a : ℝ) = b))
    (fun k => four_mul_mem_irreducibleDepthIndexSet hn (Nat.succ_pos k))

end Mathoverflow308367
