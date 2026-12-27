/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.VariableComass.Basic
public import TauCeti.Analysis.Distribution.Mass.Measure

/-!
# Mass measure for a smooth comass field

If a pointwise comass is obtained from the reference norm by a smooth linear isomorphism
on the values of the tests, precomposition by its inverse turns ordinary unit tests into
unit tests for the comass. The transformed distribution has the same regional masses as
the original distribution in that comass. When the distribution has locally finite mass,
the ordinary mass measure of its transport agrees with the comass regional mass on open sets.

Adapted from Riccardo Brasca's `VariableComassMeasure.lean` in ColdingMinicozziTheory
at commit `ba6f65bfe13f`:
https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/ba6f65bfe13f
-/

public section
noncomputable section

open ContinuousLinearMap InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal NNReal

namespace Distribution

open TestFunction

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {Ω : Opens E} {n : ℕ∞}

local notation "Test" => 𝓓^{n}(Ω, F)

variable [MeasurableSpace E] [BorelSpace E]

/-- The mass measure of `T` for the varying comass `v ↦ ‖B x v‖` at `x`, that is
`fun x ↦ (B x : F →L[ℝ] G).comass`. It is defined as the ordinary mass measure
`massMeasure (mapLinearEquivField B hB' T)` of the transported distribution on `G`-valued
tests. When `T` has locally finite mass, it agrees on open sets with the comass local mass
`localMassWithComass`: see `Distribution.massMeasureOfLinearEquivField_preimage_coe`. -/
def massMeasureOfLinearEquivField (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] ℝ) : Measure Ω :=
  massMeasure (mapLinearEquivField B hB' T)

/-- The comass mass measure is the mass measure of the transported distribution. -/
theorem massMeasureOfLinearEquivField_def (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] ℝ) :
    massMeasureOfLinearEquivField B hB' T = massMeasure (mapLinearEquivField B hB' T) := (rfl)

/-- The comass mass measure of the zero distribution is zero. -/
@[simp] theorem massMeasureOfLinearEquivField_zero (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω) :
    massMeasureOfLinearEquivField B hB' (0 : Test →L[ℝ] ℝ) = 0 := by
  simp [massMeasureOfLinearEquivField_def]

/-- Real scalar multiplication scales the comass mass measure by the norm of the scalar. -/
@[simp] theorem massMeasureOfLinearEquivField_smul (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (a : ℝ) (T : Test →L[ℝ] ℝ) :
    massMeasureOfLinearEquivField B hB' (a • T) =
      ‖a‖ₑ • massMeasureOfLinearEquivField B hB' T := by
  rw [massMeasureOfLinearEquivField_def, map_smul, massMeasure_smul,
    massMeasureOfLinearEquivField_def]

/-- Negating a distribution preserves its comass mass measure. -/
@[simp] theorem massMeasureOfLinearEquivField_neg (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] ℝ) :
    massMeasureOfLinearEquivField B hB' (-T) = massMeasureOfLinearEquivField B hB' T := by
  rw [massMeasureOfLinearEquivField_def, map_neg, massMeasure_neg,
    massMeasureOfLinearEquivField_def]

/-- Comass mass measures are regular. -/
instance (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] ℝ) : (massMeasureOfLinearEquivField B hB' T).Regular := by
  rw [massMeasureOfLinearEquivField_def]
  infer_instance

/-- Comass mass measures are σ-finite. -/
instance (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] ℝ) : SigmaFinite (massMeasureOfLinearEquivField B hB' T) := by
  rw [massMeasureOfLinearEquivField_def]
  infer_instance

/-- On open comparison regions the comass mass measure equals the local dual mass. -/
theorem massMeasureOfLinearEquivField_preimage_coe [CompleteSpace G] {T : Test →L[ℝ] ℝ}
    (hT : HasLocallyFiniteMass T)
    (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    {U : Set E} (hU : IsOpen U) :
    massMeasureOfLinearEquivField B hB' T (Subtype.val ⁻¹' U) =
      localMassWithComass (fun x ↦ (B x : F →L[ℝ] G).comass) T U := by
  rw [massMeasureOfLinearEquivField_def,
    massMeasure_preimage_coe (hT.mapLinearEquivField B hB') hU,
    localMass_mapLinearEquivField B hB']

/-- An outer regular measure is the comass mass measure if it agrees with the comass local
masses on open regions. -/
theorem eq_massMeasureOfLinearEquivField_of_preimage_coe [CompleteSpace G]
    {T : Test →L[ℝ] ℝ} (hT : HasLocallyFiniteMass T) (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (ν : Measure Ω) [ν.OuterRegular]
    (h : ∀ U : Set E, IsOpen U → ν (Subtype.val ⁻¹' U) =
      localMassWithComass (fun x ↦ (B x : F →L[ℝ] G).comass) T U) :
    ν = massMeasureOfLinearEquivField B hB' T := by
  refine eq_massMeasure_of_preimage_coe (hT.mapLinearEquivField B hB') ν fun U hU ↦ ?_
  rw [h U hU, localMass_mapLinearEquivField B hB']

/-- The comass mass measure depends only on the induced comass on the domain of the tests. -/
theorem massMeasureOfLinearEquivField_congr [CompleteSpace G]
    {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']
    (B : E → F ≃L[ℝ] G) (C : E → F ≃L[ℝ] G')
    (hB : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (hC : ContDiffOn ℝ n (fun x ↦ (C x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] ℝ) (h : ∀ x ∈ (Ω : Set E), ∀ v, ‖B x v‖ = ‖C x v‖) :
    massMeasureOfLinearEquivField B hB T = massMeasureOfLinearEquivField C hC T := by
  let e := (B 0).symm.trans (C 0)
  let : CompleteSpace G' :=
    (completeSpace_congr (e := e.toEquiv) e.isUniformEmbedding).1 inferInstance
  by_cases hT : HasLocallyFiniteMass T
  · refine Measure.OuterRegular.ext_isOpen fun U hU ↦ ?_
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
    have hpre : (Subtype.val ⁻¹' W : Set Ω) = Subtype.val ⁻¹' (W ∩ (Ω : Set E)) := by
      ext x
      simp
    rw [hpre, massMeasureOfLinearEquivField_preimage_coe hT B hB (hW.inter Ω.isOpen),
      massMeasureOfLinearEquivField_preimage_coe hT C hC (hW.inter Ω.isOpen)]
    exact le_antisymm
      (localMassWithComass_antitone_comass fun x hx v ↦ by simpa using (h x hx.2 v).ge)
      (localMassWithComass_antitone_comass fun x hx v ↦ by simpa using (h x hx.2 v).le)
  · rw [massMeasureOfLinearEquivField_def, massMeasureOfLinearEquivField_def,
      massMeasure_of_not_hasLocallyFiniteMass
        (mt (hasLocallyFiniteMass_mapLinearEquivField_iff B hB T).1 hT),
      massMeasure_of_not_hasLocallyFiniteMass
        (mt (hasLocallyFiniteMass_mapLinearEquivField_iff C hC T).1 hT)]

end Distribution
