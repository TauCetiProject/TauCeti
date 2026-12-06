/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Perimeter
public import TauCeti.Analysis.Distribution.TestFunction.Pullback
import TauCeti.MeasureTheory.Function.Jacobian.Alternating

/-!
# Smooth deformations of set currents

An orientation-preserving injective smooth change of variables pushes the set current to the
current of the image set. Boundary naturality transports local perimeter finiteness. Two sets
that agree outside a closed set give a difference current supported in that closed set.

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

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem setIntegral_inter_eq_setIntegral_of_eq_zero {μ : Measure E}
    {s u : Set E} {f : E → ℝ} (hu : MeasurableSet u) (hf : ∀ x ∉ u, f x = 0) :
    (∫ x in s ∩ u, f x ∂μ) = ∫ x in s, f x ∂μ := by
  have h := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ.restrict s) hf
  rwa [Measure.restrict_restrict hu, inter_comm] at h

section Pullback

variable {Φ : E → E} (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω)
  (hΦp : ∀ K : Set E, IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ Φ ⁻¹' K))
  (hinj : InjOn Φ (A ∩ (Ω : Set E))) (himage : Φ '' (A ∩ (Ω : Set E)) = B ∩ (Ω' : Set E))
  (hDet : ∀ x ∈ A ∩ (Ω : Set E), 0 ≤ (fderiv ℝ Φ x).det)
  (hA : MeasurableSet A) (hB : MeasurableSet B)

include hinj himage hDet in
/-- The pushforward of the top-dimensional set current by an injective smooth map with
nonnegative Jacobian determinant is the top-dimensional current of the image set. -/
theorem massRestrict_integrationCurrent_comp_pullbackCLM :
    (massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ∘L
      TestFunction.pullbackCLM Φ hΦ hΦp : 𝒞[Ω',k + 1]) =
      massRestrict (o.integrationCurrent Ω') (hB.preimage measurable_subtypeVal) := by
  let b := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
  have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation _ _
  ext ω : 1
  rw [ContinuousLinearMap.comp_apply, o.massRestrict_integrationCurrent_apply hA b hb,
    o.massRestrict_integrationCurrent_apply hB b hb]
  have hAO : MeasurableSet (A ∩ (Ω : Set E)) := hA.inter Ω.isOpen.measurableSet
  have hcov := integral_image_signed_apply_basis_eq_integral_pullback (μ := volume) b.toBasis
    hAO
    (fun x hx ↦ ((hΦ.differentiableOn (by simp) x hx.2).differentiableAt
      (Ω.isOpen.mem_nhds hx.2)).hasFDerivAt.hasFDerivWithinAt)
    hinj (fun _ ↦ 1) (fun _ ↦ 1)
    (fun x hx ↦ by
      simp only [Units.val_one, Int.cast_one, one_mul, mul_one]
      rw [← ContinuousLinearMap.det]
      exact (abs_of_nonneg (hDet x hx)).symm) (ω : E → E [⋀^Fin (k + 1)]→L[ℝ] ℝ)
  simp only [Units.val_one, Int.cast_one, one_mul, OrthonormalBasis.coe_toBasis, himage] at hcov
  rw [← setIntegral_inter_eq_setIntegral_of_eq_zero (s := A) Ω.isOpen.measurableSet
      (fun x hx ↦ by simp [TestFunction.pullbackCLM_apply_of_notMem _ hx]),
    ← setIntegral_inter_eq_setIntegral_of_eq_zero (s := B) Ω'.isOpen.measurableSet
      (fun y hy ↦ by simp [ω.zero_on_compl hy]), hcov]
  exact setIntegral_congr_fun hAO fun x hx ↦ by
    rw [TestFunction.pullbackCLM_apply_of_mem ω hx.2]

include hinj himage hDet in
/-- The oriented boundary of the image set current is the pushforward of the original
boundary. -/
theorem boundary_massRestrict_integrationCurrent_comp_pullbackCLM :
    ((massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ∘L
      (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) ∘L
        TestFunction.pullbackCLM Φ hΦ hΦp : 𝒞[Ω',k]) =
      massRestrict (o.integrationCurrent Ω') (hB.preimage measurable_subtypeVal) ∘L
        extDerivCLM := by
  rw [← ContinuousLinearMap.comp_pullbackCLM_comp_extDerivCLM,
    o.massRestrict_integrationCurrent_comp_pullbackCLM hΦ hΦp hinj himage hDet hA hB]

end Pullback

omit [Fact (finrank ℝ E = k + 1)] in
/-- The image has locally finite perimeter if the original set does, under a smooth
orientation-preserving change of variables. -/
theorem _root_.TauCeti.locallyFinitePerimeter_of_image
    {Φ : E → E} (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω)
    (hΦp : ∀ K : Set E, IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ Φ ⁻¹' K))
    (hinj : InjOn Φ (A ∩ (Ω : Set E))) (himage : Φ '' (A ∩ (Ω : Set E)) = B ∩ (Ω' : Set E))
    (hDet : ∀ x ∈ A ∩ (Ω : Set E), 0 ≤ (fderiv ℝ Φ x).det)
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
  rw [← o.boundary_massRestrict_integrationCurrent_comp_pullbackCLM
    hΦ hΦp hinj himage hDet hA hB]
  have hT := (hasLocallyFiniteMass_massRestrict_integrationCurrent_comp_extDerivCLM_iff o hA).2 hfin
  exact hT.comp_pullbackCLM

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
