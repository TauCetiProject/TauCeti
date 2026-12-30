/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.VariableComass.Measure.Basic
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.Measure.Smul

/-!
# Comparison of mass measures for varying comasses

Bounds comparing the comass with the reference norm on a set give the corresponding bounds on
the restricted mass measures.
-/

public noncomputable section

open MeasureTheory Set TestFunction TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Topology

namespace Distribution

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {Ω : Opens E} {n : ℕ∞} [MeasurableSpace E] [BorelSpace E]

local notation "Test" => 𝓓^{n}(Ω, F)

private theorem restrict_massMeasureOfLinearEquivField_le_smul_of_isOpen
    (T : Test →L[ℝ] ℝ) (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    {U : Set E} (hU : IsOpen U) {c : ℝ≥0} (hc : 0 < c)
    (hcomp : ∀ x ∈ U ∩ (Ω : Set E), ∀ v, ‖v‖ ≤ (c : ℝ) * ‖B x v‖) :
    (massMeasureOfLinearEquivField B hB' T).restrict (Subtype.val ⁻¹' U) ≤
      c • (massMeasure T).restrict (Subtype.val ⁻¹' U) := by
  by_cases hT : HasLocallyFiniteMass T
  swap
  · have hT' : ¬ HasLocallyFiniteMass (mapLinearEquivField B hB' T) :=
      mt (hasLocallyFiniteMass_mapLinearEquivField_iff B hB' T).1 hT
    simp [massMeasureOfLinearEquivField_def, massMeasure_of_not_hasLocallyFiniteMass hT,
      massMeasure_of_not_hasLocallyFiniteMass hT']
  rw [← Measure.restrict_smul]
  refine Measure.OuterRegular.restrict_le_restrict_of_isOpen
    (hU.preimage continuous_subtypeVal) fun V hV hVU ↦ ?_
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hV
  have heq : Subtype.val ⁻¹' (O ∩ U) = (Subtype.val ⁻¹' O : Set Ω) :=
    preimage_inter.trans (inter_eq_left.mpr hVU)
  rw [← heq, smul_apply, ENNReal.smul_def, smul_eq_mul,
    massMeasureOfLinearEquivField_preimage_coe hT B hB' (hO.inter hU),
    massMeasure_preimage_coe hT (hO.inter hU), ← localMassWithComass_normSeminorm]
  exact localMassWithComass_le_mul hc T fun x hx v ↦ by simpa using hcomp x ⟨hx.1.2, hx.2⟩ v

/-- A bound of the reference norm by the comass on a set gives the same upper bound for
the restricted comass mass measure in terms of the reference mass measure. -/
theorem restrict_massMeasureOfLinearEquivField_le_smul
    (T : Test →L[ℝ] ℝ) (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    {A : Set Ω} {c : ℝ≥0}
    (hcomp : ∀ x ∈ A, ∀ v, ‖v‖ ≤ (c : ℝ) * ‖B x v‖) :
    (massMeasureOfLinearEquivField B hB' T).restrict A ≤ c • (massMeasure T).restrict A := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ c) with hc | hc
  · subst c
    by_cases hA : A = ∅
    · simp [hA]
    obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hA
    have hz (v : F) : v = 0 := norm_le_zero_iff.mp (by simpa using hcomp x hx v)
    have hT0 : T = 0 := by
      ext φ
      have hφ : φ = 0 := by ext y; simpa using hz (φ y)
      simp [hφ]
    subst T
    simp [massMeasureOfLinearEquivField_def]
  refine Measure.le_smul_of_forall_lt_le_smul hc fun d hcd ↦ ?_
  let O : Set Ω := {x | ‖(B x).symm.toContinuousLinearMap‖ < (d : ℝ)}
  have hO : IsOpen O :=
    isOpen_lt (continuousOn_iff_continuous_domRestrict.1 hB'.continuousOn.norm) continuous_const
  let V : Set Ω := Subtype.val ⁻¹' (Subtype.val '' O)
  have hAO : A ⊆ V := by
    intro x hx
    have hd' : (c : ℝ) < d := by exact_mod_cast hcd
    refine ⟨x, ((B x).symm.toContinuousLinearMap.opNorm_le_bound c.coe_nonneg
      (fun v ↦ ?_)).trans_lt hd', rfl⟩
    simpa using hcomp x hx ((B x).symm v)
  have h : (massMeasureOfLinearEquivField B hB' T).restrict V ≤ d • (massMeasure T).restrict V :=
    restrict_massMeasureOfLinearEquivField_le_smul_of_isOpen T B hB'
      (Ω.isOpen.isOpenMap_subtypeVal _ hO) (c := d) (hc.trans hcd) (by
      rintro _ ⟨⟨x, hx, rfl⟩, _⟩ v
      simpa using (B x).symm.toContinuousLinearMap.le_of_opNorm_le hx.le (B x v))
  have hh := Measure.restrict_mono (subset_rfl (a := A)) h
  rwa [Measure.restrict_smul, Measure.restrict_restrict_of_subset hAO,
    Measure.restrict_restrict_of_subset hAO] at hh

/-- A bound of the comass by the reference norm on a set gives an upper bound for the
restricted reference mass measure in terms of the comass mass measure. -/
theorem restrict_massMeasure_le_smul_massMeasureOfLinearEquivField
    (T : Test →L[ℝ] ℝ) (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    {A : Set Ω} {c : ℝ≥0}
    (hcomp : ∀ x ∈ A, ∀ v, ‖B x v‖ ≤ (c : ℝ) * ‖v‖) :
    (massMeasure T).restrict A ≤ c • (massMeasureOfLinearEquivField B hB' T).restrict A := by
  let : CompleteSpace F :=
    (completeSpace_congr (e := (B 0).toEquiv) (B 0).isUniformEmbedding).2 inferInstance
  have hB : ContDiffOn ℝ n (fun x ↦ (B x).symm.symm.toContinuousLinearMap) Ω := by
    simpa only [ContinuousLinearEquiv.symm_symm] using
      TauCeti.contDiffOn_toContinuousLinearMap_of_contDiffOn_symm B hB'
  have h := restrict_massMeasureOfLinearEquivField_le_smul
    (mapLinearEquivField B hB' T) (fun x ↦ (B x).symm)
    hB (A := A) (c := c) (by
      intro x hx v
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hcomp x hx ((B x).symm v))
  rw [massMeasureOfLinearEquivField_def (fun x ↦ (B x).symm) hB (mapLinearEquivField B hB' T),
    mapLinearEquivField_symm_mapLinearEquivField B hB hB' T] at h
  rwa [massMeasureOfLinearEquivField_def]

end Distribution
