/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Perimeter.Basic
public import TauCeti.Analysis.Distribution.TestFunction.Pullback
import TauCeti.MeasureTheory.Function.Jacobian.Alternating

/-!
# Smooth deformations of set currents

An injective smooth change of variables with constant Jacobian sign pushes the set current to
the signed current of the image set. Boundary naturality transports local perimeter finiteness.
Two sets that agree outside a closed set give a difference current supported in that closed set.

Adapted from Riccardo Brasca's [ColdingMinicozziTheory set-current deformation formalization](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/2d05acdf3f642e2aa54e39dde1ed7c5d79ede90b/ForTauCeti/Analysis/Distribution/Rectifiable/PerimeterDeformation.lean),
with the change-of-variables hypotheses localized to the source set.

## References

* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, §17.1.
-/

public section

noncomputable section

open ContinuousLinearMap Distribution InnerProductSpace MeasureTheory Module Set TestFunction
  TopologicalSpace
open scoped Distributions ENNReal

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  (o : Orientation ℝ E (Fin (k + 1))) {Ω Ω' : Opens E} {A B : Set E}

local notation "𝒞[" Ω "," j "]" => 𝓓(Ω, E [⋀^Fin j]→L[ℝ] ℝ) →L[ℝ] ℝ

section Pullback

variable {Φ : E → E} (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω)
  (hΦp : ∀ K : Set E, IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ Φ ⁻¹' K))
  (hinj : InjOn Φ (A ∩ (Ω : Set E))) (himage : Φ '' (A ∩ (Ω : Set E)) = B ∩ (Ω' : Set E))
  (ε : ℤˣ) (hDet : ∀ x ∈ A ∩ (Ω : Set E),
    (fderiv ℝ Φ x).det = ε * |(fderiv ℝ Φ x).det|)
  (hA : MeasurableSet A) (hB : MeasurableSet B)

include hinj himage hDet in
/-- The pushforward of the top-dimensional set current by an injective smooth map with
constant Jacobian sign `ε` is `ε` times the top-dimensional current of the image set. -/
theorem massRestrict_integrationCurrent_comp_pullbackCLM :
    (massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ∘L
      TestFunction.pullbackCLM Φ hΦ hΦp : 𝒞[Ω',k + 1]) =
      (ε : ℝ) • massRestrict (o.integrationCurrent Ω') (hB.preimage measurable_subtypeVal) := by
  let b := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
  have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation _ _
  ext ω : 1
  rw [ContinuousLinearMap.comp_apply, smul_apply,
    o.massRestrict_integrationCurrent_apply hA b hb,
    o.massRestrict_integrationCurrent_apply hB b hb]
  have hAO : MeasurableSet (A ∩ (Ω : Set E)) := hA.inter Ω.isOpen.measurableSet
  have hcov := integral_image_signed_apply_basis_eq_integral_pullback (μ := volume) b.toBasis
    hAO
    (fun x hx ↦ ((hΦ.differentiableOn (by simp) x hx.2).differentiableAt
      (Ω.isOpen.mem_nhds hx.2)).hasFDerivAt.hasFDerivWithinAt)
    hinj (fun _ ↦ 1) (fun _ ↦ ε)
    (fun x hx ↦ by
      simp only [Units.val_one, Int.cast_one, one_mul]
      rw [← ContinuousLinearMap.det, mul_comm]
      exact hDet x hx) (ω : E → E [⋀^Fin (k + 1)]→L[ℝ] ℝ)
  simp only [Units.val_one, Int.cast_one, one_mul, OrthonormalBasis.coe_toBasis, himage] at hcov
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := A ∩ (Ω : Set E)) hA inter_subset_left
      (fun x hx ↦ by simp [TestFunction.pullbackCLM_apply_of_notMem _
        (fun h ↦ hx.2 ⟨hx.1, h⟩)]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := B ∩ (Ω' : Set E)) hB
      inter_subset_left
      (fun y hy ↦ by simp [ω.zero_on_compl (fun h ↦ hy.2 ⟨hy.1, h⟩)]),
    smul_eq_mul, ← integral_const_mul, hcov]
  exact setIntegral_congr_fun hAO fun x hx ↦ by
    rw [TestFunction.pullbackCLM_apply_of_mem ω hx.2]

include hinj himage hDet in
/-- The pushforward of the oriented boundary is the boundary of the image set current,
multiplied by the constant Jacobian sign `ε`. -/
theorem massRestrict_integrationCurrent_comp_extDerivCLM_comp_pullbackCLM :
    ((massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ∘L
      (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) ∘L
        TestFunction.pullbackCLM Φ hΦ hΦp : 𝒞[Ω',k]) =
      (ε : ℝ) • (massRestrict (o.integrationCurrent Ω') (hB.preimage measurable_subtypeVal) ∘L
        extDerivCLM) := by
  rw [← ContinuousLinearMap.comp_pullbackCLM_comp_extDerivCLM,
    o.massRestrict_integrationCurrent_comp_pullbackCLM hΦ hΦp hinj himage ε hDet hA hB,
    smul_comp]

end Pullback

omit [Fact (finrank ℝ E = k + 1)] in
/-- The image has locally finite perimeter if the original set does, under a smooth
change of variables whose Jacobian determinant is everywhere nonnegative or everywhere
nonpositive on the source set. -/
theorem _root_.TauCeti.locallyFinitePerimeter_image
    {Φ : E → E} (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω)
    (hΦp : ∀ K : Set E, IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ Φ ⁻¹' K))
    (hinj : InjOn Φ (A ∩ (Ω : Set E))) (himage : Φ '' (A ∩ (Ω : Set E)) = B ∩ (Ω' : Set E))
    (hDet : (∀ x ∈ A ∩ (Ω : Set E), 0 ≤ (fderiv ℝ Φ x).det) ∨
      (∀ x ∈ A ∩ (Ω : Set E), (fderiv ℝ Φ x).det ≤ 0))
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ TauCeti.perimeter volume U A ≠ ∞) :
    ∀ K, IsCompact K → K ⊆ Ω' →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ TauCeti.perimeter volume U B ≠ ∞ := by
  by_cases hzero : finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hzero
    exact fun _ _ hK ↦ ⟨Ω', hK, by simp⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hzero
  have : Fact (finrank ℝ E = d + 1) := ⟨hd⟩
  let o := ((stdOrthonormalBasis ℝ E).reindex (finCongr hd)).toBasis.orientation
  apply (hasLocallyFiniteMass_massRestrict_integrationCurrent_comp_extDerivCLM_iff o hB).1
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, ∀ x ∈ A ∩ (Ω : Set E),
      (fderiv ℝ Φ x).det = ε * |(fderiv ℝ Φ x).det| := by
    rcases hDet with hDet | hDet
    · exact ⟨1, fun x hx ↦ by simp [abs_of_nonneg (hDet x hx)]⟩
    · exact ⟨-1, fun x hx ↦ by simp [abs_of_nonpos (hDet x hx)]⟩
  have hT := (hasLocallyFiniteMass_massRestrict_integrationCurrent_comp_extDerivCLM_iff o hA).2 hfin
  have hpush := hT.comp_pullbackCLM (Φ := Φ) (hΦ := hΦ) (hΦp := hΦp)
  rw [← ContinuousLinearMap.coe_comp,
    o.massRestrict_integrationCurrent_comp_extDerivCLM_comp_pullbackCLM
    hΦ hΦp hinj himage ε hε hA hB, FunLike.coe_smul] at hpush
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using hpush
  · simpa using hpush.neg

/-- If two sets agree in the domain outside a closed set, the difference of their set currents
is supported in that closed set. -/
theorem dsupport_sub_massRestrict_integrationCurrent_subset (hA : MeasurableSet A)
    (hB : MeasurableSet B) {K : Set E} (hK : IsClosed K)
    (hAB : ∀ x ∈ (Ω : Set E) \ K, x ∈ B ↔ x ∈ A) :
    dsupport ((massRestrict (o.integrationCurrent Ω) (hB.preimage measurable_subtypeVal) -
      massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal)) :
        𝒞[Ω,k + 1]) ⊆ K := by
  let T : 𝒞[Ω,k + 1] :=
    massRestrict (o.integrationCurrent Ω) (hB.preimage measurable_subtypeVal) -
      massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal)
  have hv : IsVanishingOn T Kᶜ := by
    intro ω hω
    let b := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
    have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation _ _
    dsimp only [T]
    rw [sub_apply, o.massRestrict_integrationCurrent_apply hB b hb,
      o.massRestrict_integrationCurrent_apply hA b hb, ← integral_indicator hB,
      ← integral_indicator hA, sub_eq_zero]
    apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hxs : x ∈ tsupport ω
    · have hxab := hAB x ⟨ω.tsupport_subset hxs, hω hxs⟩
      by_cases hx : x ∈ A
      · simp [hxab.mpr hx, hx]
      · have hxB : x ∉ B := fun h ↦ hx (hxab.mp h)
        simp [hxB, hx]
    · have h0 : ω x = 0 := image_eq_zero_of_notMem_tsupport hxs
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB, h0]
  exact (hv.disjoint_dsupport hK.isOpen_compl).symm.subset_compl_right.trans_eq (compl_compl K)

end Orientation
