/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.VariableComass.Basic
public import TauCeti.Analysis.Distribution.Mass.Measure
public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Mass measure for a smooth comass field

If a pointwise comass is obtained from the reference norm by a smooth linear isomorphism
on the values of the tests, precomposition by its inverse turns ordinary unit tests into
unit tests for the comass. The transformed distribution has the same regional masses as
the original distribution in that comass. When the distribution has locally finite mass,
the ordinary mass measure of its transport agrees with the comass regional mass on open sets.
-/

public section
noncomputable section

open ContinuousLinearMap InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal NNReal

namespace Distribution

open TestFunction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens E} {n : ℕ∞}

local notation "Test" => 𝓓^{n}(Ω, F)

/-- The comass obtained by transporting the reference norm through a linear equivalence. -/
def comassOfContinuousLinearEquiv (B : F ≃L[ℝ] F) : Seminorm ℝ F :=
  (normSeminorm ℝ F).comp B.toLinearEquiv.toLinearMap

@[simp] theorem comassOfContinuousLinearEquiv_apply (B : F ≃L[ℝ] F) (v : F) :
    comassOfContinuousLinearEquiv B v = ‖B v‖ := (rfl)

/-- Precompose a distribution with the inverse of the pointwise linear equivalence defining
the comass. -/
def transportComass (B : E → F ≃L[ℝ] F)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] ℝ) : Test →L[ℝ] ℝ :=
  T ∘L applyFieldCLM (fun x ↦ (B x).symm.toContinuousLinearMap) hB'

/-- Evaluation of the transported distribution on a test function. -/
@[simp] theorem transportComass_apply (B : E → F ≃L[ℝ] F)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] ℝ) (φ : Test) :
    transportComass B hB' T φ =
      T (applyFieldCLM (fun x ↦ (B x).symm.toContinuousLinearMap) hB' φ) := (rfl)

/-- Transporting the zero distribution gives the zero distribution. -/
@[simp] theorem transportComass_zero (B : E → F ≃L[ℝ] F)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω) :
    transportComass B hB' (0 : Test →L[ℝ] ℝ) = 0 := by
  ext φ
  simp

/-- The transported distribution's local mass in the reference norm agrees with the original
distribution's local mass in the linear field's comass. -/
theorem localMass_transportComass [CompleteSpace F] (B : E → F ≃L[ℝ] F)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] ℝ) (U : Set E) :
    localMass (transportComass B hB' T) U =
      localMassWithComass (comassOfContinuousLinearEquiv ∘ B) T U := by
  let L := applyFieldCLM (fun x ↦ (B x).toContinuousLinearMap)
    (TauCeti.contDiffOn_of_comp_eq_id hB'
      (by intro x _; ext v; simp) (by intro x _; ext v; simp))
  let M := applyFieldCLM (fun x ↦ (B x).symm.toContinuousLinearMap) hB'
  have hM (φ : Test) : tsupport (M φ) ⊆ tsupport φ := tsupport_applyFieldCLM_subset _ _ _
  have hL (φ : Test) : tsupport (L φ) ⊆ tsupport φ := tsupport_applyFieldCLM_subset _ _ _
  have hLM (φ : Test) :
      applyFieldCLM (fun x ↦ (B x).symm.toContinuousLinearMap) hB' (L φ) = φ := by
    ext x
    simp [L]
  apply le_antisymm
  · refine localMass_le_iff.2 fun φ hφ hn ↦ ?_
    rw [transportComass_apply]
    exact enorm_le_localMassWithComass ((hM φ).trans hφ) fun x _ ↦ by
      simpa [M] using hn x
  · refine localMassWithComass_le_iff.2 fun φ hφ hn ↦ ?_
    have hLφ (x : E) : ‖L φ x‖ ≤ 1 := by
      by_cases hx : x ∈ U
      · simpa [L] using hn x hx
      · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hφ ((hL φ) h))), norm_zero]
        exact zero_le_one
    have h := enorm_le_localMass (f := transportComass B hB' T) ((hL φ).trans hφ) hLφ
    rw [transportComass_apply] at h
    simpa only [hLM] using h

/-- A uniform operator-norm bound on the inverse comass transformation gives a uniform
upper bound on the local mass by the reference mass. -/
theorem exists_localMassWithComass_le_mul_localMass
    (B : E → F ≃L[ℝ] F) {U : Set E}
    (hB' : ∃ C : ℝ, ∀ x ∈ U, ‖(B x).symm.toContinuousLinearMap‖ ≤ C) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ T : Test →L[ℝ] ℝ,
      localMassWithComass (comassOfContinuousLinearEquiv ∘ B) T U ≤ (c : ℝ≥0∞) * localMass T U := by
  obtain ⟨C, hC⟩ := hB'
  let c : ℝ≥0 := C.toNNReal + 1
  have hc : 0 < c := by positivity
  have hcomp (x : E) (hx : x ∈ U) (v : F) : ‖v‖ ≤ (c : ℝ) * ‖B x v‖ := by
    calc
      ‖v‖ = ‖(B x).symm (B x v)‖ := by rw [ContinuousLinearEquiv.symm_apply_apply]
      _ ≤ ‖(B x).symm.toContinuousLinearMap‖ * ‖B x v‖ :=
        (B x).symm.toContinuousLinearMap.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right ((hC x hx).trans (by
        dsimp only [c]
        push_cast
        exact (Real.le_coe_toNNReal C).trans (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _)
  refine ⟨c, hc, fun T ↦ ?_⟩
  rw [← localMassWithComass_normSeminorm]
  exact localMassWithComass_le_mul hc T hcomp

/-- Transport through a smooth, pointwise invertible linear field preserves locally finite mass. -/
theorem HasLocallyFiniteMass.transportComass [CompleteSpace F]
    {T : Test →L[ℝ] ℝ} (hT : HasLocallyFiniteMass T) (B : E → F ≃L[ℝ] F)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω) :
    HasLocallyFiniteMass (transportComass B hB' T) := by
  rw [hasLocallyFiniteMass_iff_localMass_ne_top] at hT ⊢
  intro K hK hKΩ
  obtain ⟨c, -, hcomp⟩ := exists_localMassWithComass_le_mul_localMass (Ω := Ω) (n := n) B
    (hK.exists_bound_of_continuousOn (hB'.continuousOn.mono hKΩ))
  rw [localMass_transportComass B hB']
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (hT K hK hKΩ)) (hcomp T)

/-- The transformation by an invertible field preserves and reflects locally finite mass. -/
theorem hasLocallyFiniteMass_transportComass_iff [CompleteSpace F]
    (B : E → F ≃L[ℝ] F)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] ℝ) :
    HasLocallyFiniteMass (transportComass B hB' T) ↔ HasLocallyFiniteMass T := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.transportComass B hB'⟩
  let C (x : E) := (B x).symm
  have hC' : ContDiffOn ℝ n (fun x ↦ (C x).symm.toContinuousLinearMap) Ω :=
    TauCeti.contDiffOn_of_comp_eq_id hB'
      (by intro x _; ext v; simp [C]) (by intro x _; ext v; simp [C])
  have heq : transportComass C hC' (transportComass B hB' T) = T := by
    ext φ
    simp only [transportComass_apply]
    congr 1
    ext x
    simp [C]
  rw [← heq]
  exact h.transportComass C hC'

variable [MeasurableSpace E] [BorelSpace E]

/-- The mass measure induced by a smooth field of comass isomorphisms. -/
def massMeasureWithComass (B : E → F ≃L[ℝ] F)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] ℝ) : Measure Ω :=
  massMeasure (transportComass B hB' T)

/-- The comass mass measure is the mass measure of the transported distribution. -/
theorem massMeasureWithComass_def (B : E → F ≃L[ℝ] F)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] ℝ) :
    massMeasureWithComass B hB' T = massMeasure (transportComass B hB' T) := (rfl)

/-- Comass mass measures are finite on compact sets. -/
instance (B : E → F ≃L[ℝ] F)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] ℝ) : IsFiniteMeasureOnCompacts (massMeasureWithComass B hB' T) := by
  rw [massMeasureWithComass_def]
  infer_instance

/-- Comass mass measures are outer regular. -/
instance (B : E → F ≃L[ℝ] F)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] ℝ) : (massMeasureWithComass B hB' T).OuterRegular := by
  rw [massMeasureWithComass_def]
  infer_instance

/-- On open comparison regions the comass mass measure equals the local dual mass. -/
theorem massMeasureWithComass_preimage_coe [CompleteSpace F] {T : Test →L[ℝ] ℝ}
    (hT : HasLocallyFiniteMass T)
    (B : E → F ≃L[ℝ] F)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    {U : Set E} (hU : IsOpen U) :
    massMeasureWithComass B hB' T (Subtype.val ⁻¹' U) =
      localMassWithComass (comassOfContinuousLinearEquiv ∘ B) T U := by
  rw [massMeasureWithComass_def, massMeasure_preimage_coe (hT.transportComass B hB') hU,
    localMass_transportComass B hB']

end Distribution
