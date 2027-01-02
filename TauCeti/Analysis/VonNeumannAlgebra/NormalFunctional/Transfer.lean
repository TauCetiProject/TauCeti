/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.NormalFunctional.Domination
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Contraction
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities

/-!
# Strong convergence detected by normal vector functionals

For a norm bounded net in a concrete von Neumann algebra, strong convergence in one
representation implies convergence on every vector in a second representation whose
vector functional is normal, provided the first representation has enough normal
vector functionals to detect nonzero positive operators. Neither representation
needs to preserve the unit.

## References

The maximality and remainder argument adapts
`VonNeumannAlgebra.IsNormalFunctional.exists_le_mul_re_on_Icc` in
`NormalFunctional.Domination` and its proof model in J. Peterson, *Notes on von Neumann
Algebras* (2013), Lemma 4.2.1 and Proposition 4.2.2, pp. 59–60.
-/

public section

open Filter Topology Set
open scoped InnerProductSpace ComplexOrder
open ContinuousLinearMap (toPointwiseConvergenceCLM)

universe u

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}
  {K L : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {φ : M.toStarSubalgebra →ₗ[ℂ] ℂ}
  {π : M.toStarSubalgebra →⋆ₙₐ[ℂ] (K →L[ℂ] K)} {η : K}

/-- A vector with normal vector functional sees monotone strong convergence
even if its representation has not yet been shown to be normal. -/
theorem IsNormalFunctional.tendsto_apply_of_monotone
    (hφ : M.IsNormalFunctional φ) (hη : ∀ a, φ a = ⟪η, π a η⟫_ℂ)
    {ι : Type*} [Preorder ι]
    {x : ι → M.toStarSubalgebra} {y : M.toStarSubalgebra}
    (hm : Monotone x)
    (hl : Tendsto (fun i ↦ toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (x i : H →L[ℂ] H))
      atTop (𝓝 (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (y : H →L[ℂ] H)))) :
    Tendsto (fun i ↦ π (x i) η) atTop (𝓝 (π y η)) := by
  obtain h | h := eq_or_ne atTop (⊥ : Filter ι)
  · rw [h]
    exact tendsto_bot
  obtain ⟨h₁, h₂⟩ := atTop_neBot_iff.mp ⟨h⟩
  have hy := ContinuousLinearMap.isLUB_of_tendsto_pointwise ((Subtype.val_monotone _).comp hm)
    (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hl)
  -- The directed range lives in the universe in which normality is stated.
  have hlim : Tendsto (fun i ↦ φ (x i)) atTop (𝓝 (φ y)) := by
    let := hm.directed_le.directedOn_range.isDirectedOrder
    let : Nonempty (range x) := (range_nonempty x).to_subtype
    let f : range x → H →L[ℂ] H := fun i ↦ i.val.val
    have hf : Monotone f := (Subtype.val_monotone _).comp (Subtype.val_monotone _)
    have hr : range f = range (fun i ↦ (x i : H →L[ℂ] H)) := by
      simp only [f, ← Function.comp_def, range_comp, Subtype.range_coe]
    have hs : IsLUB (range f) (y : H →L[ℂ] H) := hr.symm ▸ hy
    have ht := ContinuousLinearMap.tendsto_toPointwiseConvergenceCLM_ciSup hf hs.bddAbove
    rw [(hf.directed_le.isLUB_ciSup hs.bddAbove).unique hs] at ht
    exact (hφ.tendsto (x := Subtype.val) (y := y) hf ht).comp
      (hm.rangeFactorization.tendsto_atTop_atTop fun b ↦ b.property.imp fun _ ha ↦ ha.ge)
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hbound : ∀ᶠ i in atTop, ‖π (x i) η - π y η‖ ^ 2 ≤
      ‖π y - π (x j)‖ * ((φ y).re - (φ (x i)).re) := by
    filter_upwards [eventually_ge_atTop j] with i hi
    have hdiff : 0 ≤ π y - π (x i) :=
      sub_nonneg.mpr (OrderHomClass.mono π (Subtype.coe_le_coe.mp (hy.1 (mem_range_self i))))
    have hle := sub_le_sub_left (OrderHomClass.mono π (hm hi)) (π y)
    rw [norm_sub_rev, ← sub_apply, ← Complex.sub_re, ← map_sub φ, hη, map_sub]
    simpa only [RCLike.re_to_complex, inner_re_symm] using
      ContinuousLinearMap.norm_apply_sq_le_of_nonneg_of_le hdiff hle η
  have hzero : Tendsto (fun i ↦ ‖π y - π (x j)‖ * ((φ y).re - (φ (x i)).re)) atTop
      (𝓝 0) := by
    simpa only [RCLike.re_to_complex, sub_self, mul_zero] using
      (hlim.re.const_sub (φ y).re).const_mul ‖π y - π (x j)‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (squeeze_zero' (.of_forall fun i ↦ sq_nonneg _) hbound hzero).sqrt

variable {ρ : M.toStarSubalgebra →⋆ₙₐ[ℂ] (L →L[ℂ] L)}
  {α : Type*} {l : Filter α} {x : α → M.toStarSubalgebra}

private theorem exists_maximal_effect
    (hφ : M.IsNormalFunctional φ) (hη : ∀ a, φ a = ⟪η, π a η⟫_ℂ)
    (hx : ∀ i, ‖x i‖ ≤ 1) :
    ∃ a, Maximal (fun a : M.toStarSubalgebra =>
      a ∈ Icc 0 1 ∧ Tendsto (fun i ↦ π (x i) (π a η)) l (𝓝 0)) a := by
  let P (a : M.toStarSubalgebra) := Tendsto (fun i ↦ π (x i) (π a η)) l (𝓝 0)
  let s := {a | a ∈ Icc 0 1 ∧ P a}
  have hmem : (0 : M.toStarSubalgebra) ∈ s := by simp [s, P, zero_le_one, tendsto_const_nhds]
  refine exists_maximal_of_monotone_stronglyClosed ⟨0, hmem⟩ ⟨1, fun _ h ↦ h.1.2⟩ ?_
  intro ι _ _ _ f y hf hm ht
  have hy : IsLUB (range f) y := by
    refine IsLUB.of_image (f := (Subtype.val : M.toStarSubalgebra → H →L[ℂ] H))
      (fun {_ _} ↦ Subtype.coe_le_coe) ?_
    rw [← range_comp]
    exact ContinuousLinearMap.isLUB_of_tendsto_pointwise
      ((Subtype.val_monotone _).comp hm) (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp ht)
  obtain ⟨j⟩ := ‹Nonempty ι›
  refine ⟨⟨(hf j).1.1.trans (hy.1 (mem_range_self j)), hy.2 ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (hf i).1.2
  have heq : (∃ C, ∀ i, ‖π (x i)‖ ≤ C) ↔ Equicontinuous (fun i z ↦ π (x i) z) :=
    (NormedSpace.equicontinuous_tfae (π ∘ x)).out 6 2
  have hequi := heq.mp ⟨1, fun i ↦ (NonUnitalStarAlgHom.norm_apply_le π _).trans (hx i)⟩
  exact (hequi.isClosed_setOfPred_tendsto (l := l) (f := fun _ ↦ (0 : K)) continuous_const)
    |>.mem_of_tendsto (hφ.tendsto_apply_of_monotone hη hm ht)
      (.of_forall fun i ↦ (hf i).2)

private theorem tendsto_apply_of_contraction
    (hφ : M.IsNormalFunctional φ) (hη : ∀ a, φ a = ⟪η, π a η⟫_ℂ)
    (hρ : ∀ t : M.toStarSubalgebra, 0 < t →
      ∃ (ψ : M.toStarSubalgebra →ₗ[ℂ] ℂ) (ξ : L), M.IsNormalFunctional ψ ∧
        (∀ a, ψ a = ⟪ξ, ρ a ξ⟫_ℂ) ∧ 0 < (ψ t).re)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hl : ∀ ξ, Tendsto (fun i ↦ ρ (x i) ξ) l (𝓝 0)) :
    Tendsto (fun i ↦ π (x i) η) l (𝓝 0) := by
  let P (a : M.toStarSubalgebra) := Tendsto (fun i ↦ π (x i) (π a η)) l (𝓝 0)
  obtain ⟨a, ⟨ha, ha'⟩, hmax⟩ := exists_maximal_effect hφ hη (l := l) hx
  by_cases he : a = 1
  · simpa only [P, he, ← mul_apply_eq_comp, ← map_mul, mul_one] using ha'
  obtain ⟨ψ, ξ, hψ, hξ, ht⟩ := hρ (1 - a) (sub_pos.mpr (lt_of_le_of_ne ha.2 he))
  obtain ⟨b, hb, hba, r, _, hdom⟩ := hφ.exists_le_mul_re_on_Icc hψ
    (sub_nonneg.mpr ha.2) ht
  have hb₁ : b ≤ 1 := hba.trans (sub_le_self _ ha.1)
  have hb' : P b := by
    have hsq (i : α) : ‖π (x i) (π b η)‖ ^ 2 ≤ r * ‖ρ (x i) (ρ b ξ)‖ ^ 2 := by
      rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul,
        TauCeti.norm_sq_apply_eq_re_inner_star_mul, TauCeti.norm_sq_apply_eq_re_inner_star_mul,
        ← hη, ← hξ]
      apply hdom
      refine ⟨star_mul_self_nonneg _, ?_⟩
      rw [star_mul, ← mul_assoc, mul_assoc (star b), (IsSelfAdjoint.of_nonneg hb.le).star_eq]
      refine CStarAlgebra.mul_mul_le_of_nonneg_of_norm_le_one hb.le
        ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hb.le).2 hb₁)
        (IsSelfAdjoint.star_mul_self _) ?_
      rw [CStarRing.norm_star_mul_self]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hx i)).trans (hx i)
    have hzero : Tendsto (fun i ↦ r * ‖ρ (x i) (ρ b ξ)‖ ^ 2) l (𝓝 0) := by
      simpa using (((hl (ρ b ξ)).norm.pow 2).const_mul r)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (squeeze_zero (fun i ↦ sq_nonneg _) hsq hzero).sqrt
  have hab : a + b ∈ Icc 0 1 ∧ P (a + b) := by
    refine ⟨⟨add_nonneg ha.1 hb.le, le_sub_iff_add_le'.mp hba⟩, ?_⟩
    simpa [P] using ha'.add hb'
  exact ((lt_add_of_pos_right a hb).not_ge (hmax hab (le_add_of_nonneg_right hb.le))).elim

/-- Transfer strong convergence on bounded sets between two representations of a von
Neumann algebra. Only the vector functional of the target vector needs to be normal.
The normal vector functionals of the source must detect nonzero positive elements. -/
theorem IsNormalFunctional.tendsto_apply_of_bounded
    (hφ : M.IsNormalFunctional φ) (hη : ∀ a, φ a = ⟪η, π a η⟫_ℂ)
    (hρ : ∀ t : M.toStarSubalgebra, 0 < t →
      ∃ (ψ : M.toStarSubalgebra →ₗ[ℂ] ℂ) (ξ : L), M.IsNormalFunctional ψ ∧
        (∀ a, ψ a = ⟪ξ, ρ a ξ⟫_ℂ) ∧ 0 < (ψ t).re)
    {C : ℝ} {y : M.toStarSubalgebra}
    (hx : ∀ᶠ i in l, ‖x i‖ ≤ C) (hl : ∀ ξ, Tendsto (fun i ↦ ρ (x i) ξ) l (𝓝 (ρ y ξ))) :
    Tendsto (fun i ↦ π (x i) η) l (𝓝 (π y η)) := by
  obtain ⟨r, hr⟩ := exists_gt (max 0 (C + ‖y‖))
  obtain ⟨hr₀, hr₁⟩ := max_lt_iff.mp hr
  let z (i : α) := (r : ℂ)⁻¹ • (x i - y)
  have hz : ∀ᶠ i in l, ‖z i‖ ≤ 1 := by
    filter_upwards [hx] with i hi
    dsimp only [z]
    rw [norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hr₀.le, inv_mul_le_iff₀ hr₀, mul_one]
    exact (norm_sub_le _ _).trans ((add_le_add_left hi _).trans hr₁.le)
  have hz' (ξ : L) : Tendsto (fun i ↦ ρ (z i) ξ) l (𝓝 0) := by
    simpa [z] using ((hl ξ).sub_const (ρ y ξ)).const_smul (r : ℂ)⁻¹
  let s := {i | ‖z i‖ ≤ 1}
  have ht : Tendsto (fun i ↦ π (z i) η) l (𝓝 0) := by
    refine (tendsto_comap'_iff (i := (Subtype.val : s → α))
      (by rw [Subtype.range_coe]; exact hz)).mp ?_
    exact tendsto_apply_of_contraction hφ hη hρ (x := z ∘ Subtype.val)
      (fun i ↦ i.property) (fun ξ ↦ (hz' ξ).comp tendsto_comap)
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr₀.ne'
  simpa [z, smul_inv_smul₀ hr'] using (ht.const_smul (r : ℂ)).add_const (π y η)

end VonNeumannAlgebra
