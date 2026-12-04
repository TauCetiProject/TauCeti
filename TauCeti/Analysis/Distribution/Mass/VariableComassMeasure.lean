/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.VariableComass
public import TauCeti.Analysis.Distribution.Mass.Measure
public import Mathlib.Analysis.Distribution.TestFunction
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Distribution.TestFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Mass measure for a smooth comass field

If a pointwise comass is obtained from the reference norm by a smooth linear isomorphism
on the values of the tests, precomposition by its inverse turns ordinary unit tests into
unit tests for the comass. The transformed distribution has the same regional masses as
the original distribution in that comass. Its ordinary mass measure therefore gives a
locally finite Borel measure with the desired regional masses.
-/

public section
noncomputable section

open ContinuousLinearMap InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal NNReal

namespace TestFunction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens E} {n : ℕ∞}

local notation "Test" => 𝓓^{n}(Ω, F)

private theorem exists_applyFieldCLM_on_compact [FiniteDimensional ℝ E] (A : E → F →L[ℝ] F)
    (hA : ContDiffOn ℝ n A Ω) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ L : Test →L[ℝ] Test, ∀ φ : Test, tsupport φ ⊆ K → ∀ x, L φ x = A x (φ x) := by
  obtain ⟨G, hG, -, -, -, hEq⟩ := hA.exists_contDiff_eventuallyEq_on_isCompact hK Ω.isOpen hKΩ
  refine ⟨bilinLeftCLM (ContinuousLinearMap.apply ℝ F) hG, fun φ hφ x ↦ ?_⟩
  rw [bilinLeftCLM_apply]
  change G x (φ x) = A x (φ x)
  by_cases hx : x ∈ K
  · rw [(hEq x hx).eq_of_nhds]
  · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hφ h)), map_zero, map_zero]

private theorem exists_applyFieldCLM_of_finiteDimensional [FiniteDimensional ℝ E]
    (A : E → F →L[ℝ] F) (hA : ContDiffOn ℝ n A Ω) :
    ∃ L : Test →L[ℝ] Test, ∀ (φ : Test) (x : E), L φ x = A x (φ x) := by
  let P (φ : Test) := exists_applyFieldCLM_on_compact A hA φ.hasCompactSupport φ.tsupport_subset
  let Q (K : Compacts E) (hK : (K : Set E) ⊆ Ω) :=
    exists_applyFieldCLM_on_compact A hA K.isCompact hK
  refine ⟨TestFunction.limitCLM ℝ (fun φ ↦ (P φ).choose φ)
    (fun K hK ↦ (Q K hK).choose ∘L ofSupportedInCLM ℝ hK) ?_, ?_⟩
  · intro K hK φ
    ext x
    have hφ : tsupport (ofSupportedIn hK φ : E → F) ⊆ K := φ.tsupport_subset
    exact ((P (ofSupportedIn hK φ)).choose_spec _ subset_rfl x).trans
      ((Q K hK).choose_spec _ hφ x).symm
  · intro φ x
    rw [TestFunction.limitCLM_apply]
    exact (P φ).choose_spec φ subset_rfl x

private theorem exists_applyFieldCLM (A : E → F →L[ℝ] F) (hA : ContDiffOn ℝ n A Ω) :
    ∃ L : Test →L[ℝ] Test, ∀ (φ : Test) (x : E), L φ x = A x (φ x) := by
  by_cases hE : FiniteDimensional ℝ E
  · exact exists_applyFieldCLM_of_finiteDimensional A hA
  · refine ⟨0, fun φ x ↦ ?_⟩
    rw [TestFunction.eq_zero_of_not_finiteDimensional φ hE]
    simp

/-- Pointwise application of a field of linear maps smooth on the domain of the tests. -/
def applyFieldCLM (A : E → F →L[ℝ] F) (hA : ContDiffOn ℝ n A Ω) : Test →L[ℝ] Test :=
  (exists_applyFieldCLM A hA).choose

@[simp] theorem applyFieldCLM_apply (A : E → F →L[ℝ] F) (hA : ContDiffOn ℝ n A Ω)
    (φ : Test) (x : E) : applyFieldCLM A hA φ x = A x (φ x) :=
  (exists_applyFieldCLM A hA).choose_spec φ x

/-- Pointwise application of a linear field preserves the support condition on tests. -/
theorem tsupport_applyFieldCLM_subset (A : E → F →L[ℝ] F) (hA : ContDiffOn ℝ n A Ω)
    (φ : Test) : tsupport (applyFieldCLM A hA φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hx'
  apply hx
  rw [applyFieldCLM_apply, image_eq_zero_of_notMem_tsupport hx', map_zero]

end TestFunction

namespace Distribution

open TestFunction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens E} {n : ℕ∞}

local notation "Test" => 𝓓^{n}(Ω, F)

/-- The comass obtained by transporting the reference norm through a linear equivalence. -/
@[expose] def comassOfLinearEquiv (B : F ≃L[ℝ] F) : Seminorm ℝ F :=
  (normSeminorm ℝ F).comp B.toLinearEquiv.toLinearMap

@[simp] theorem comassOfLinearEquiv_apply (B : F ≃L[ℝ] F) (v : F) :
    comassOfLinearEquiv B v = ‖B v‖ := rfl

/-- Precompose a distribution with the inverse of the pointwise linear equivalence defining
the comass. -/
@[expose] def transportComass (B : E → F ≃L[ℝ] F)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] ℝ) : Test →L[ℝ] ℝ :=
  T ∘L applyFieldCLM (fun x ↦ (B x).symm.toContinuousLinearMap) hB'

/-- Smoothness of the inverse field implies smoothness of a field of linear equivalences. -/
theorem contDiffOn_forward_of_inverse [CompleteSpace F] (B : E → F ≃L[ℝ] F)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω) :
    ContDiffOn ℝ n (fun x ↦ (B x).toContinuousLinearMap) Ω := by
  intro x hx
  simpa only [Function.comp_def, inverse_equiv, ContinuousLinearEquiv.symm_symm] using
    (contDiffAt_map_inverse (n := n) (B x).symm).comp_contDiffWithinAt x (hB' x hx)

/-- The transported distribution's local mass in the reference norm agrees with the original
distribution's local mass in the linear field's comass. -/
theorem localMass_transportComass [CompleteSpace F] (B : E → F ≃L[ℝ] F)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] ℝ) (U : Set E) :
    localMass (transportComass B hB' T) U = localMassWithComass (comassOfLinearEquiv ∘ B) T U := by
  let L := applyFieldCLM (fun x ↦ (B x).toContinuousLinearMap) (contDiffOn_forward_of_inverse B hB')
  let M := applyFieldCLM (fun x ↦ (B x).symm.toContinuousLinearMap) hB'
  have hM (φ : Test) : tsupport (M φ) ⊆ tsupport φ := tsupport_applyFieldCLM_subset _ _ _
  have hL (φ : Test) : tsupport (L φ) ⊆ tsupport φ := tsupport_applyFieldCLM_subset _ _ _
  have hLM (φ : Test) : M (L φ) = φ := by
    ext x
    simp [L, M]
  apply le_antisymm
  · refine localMass_le_iff.2 fun φ hφ hn ↦ ?_
    change ‖T (M φ)‖ₑ ≤ _
    exact enorm_le_localMassWithComass ((hM φ).trans hφ) fun x _ ↦ by
      simpa [M] using hn x
  · refine localMassWithComass_le_iff.2 fun φ hφ hn ↦ ?_
    have hLφ (x : E) : ‖L φ x‖ ≤ 1 := by
      by_cases hx : x ∈ U
      · simpa [L] using hn x hx
      · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hφ ((hL φ) h))), norm_zero]
        exact zero_le_one
    have h := enorm_le_localMass (f := transportComass B hB' T) ((hL φ).trans hφ) hLφ
    change ‖T (M (L φ))‖ₑ ≤ _ at h
    simpa only [hLM] using h

/-- A uniform operator-norm bound on the inverse comass transformation gives a uniform
upper bound on the local mass by the reference mass. -/
theorem exists_localMassWithComass_le_mul_localMass
    (B : E → F ≃L[ℝ] F) {U : Set E}
    (hB' : ∃ C : ℝ, ∀ x ∈ U, ‖(B x).symm.toContinuousLinearMap‖ ≤ C) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ T : Test →L[ℝ] ℝ,
      localMassWithComass (comassOfLinearEquiv ∘ B) T U ≤ (c : ℝ≥0∞) * localMass T U := by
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
    contDiffOn_forward_of_inverse B hB'
  have heq : transportComass C hC' (transportComass B hB' T) = T := by
    ext φ
    change T (applyFieldCLM _ hB' (applyFieldCLM _ hC' φ)) = T φ
    congr 1
    ext x
    simp [C]
  rw [← heq]
  exact h.transportComass C hC'

variable [MeasurableSpace E] [BorelSpace E]

/-- The mass measure induced by a smooth field of comass isomorphisms. -/
@[expose] def massMeasureWithComass (B : E → F ≃L[ℝ] F)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] ℝ) : Measure Ω :=
  massMeasure (transportComass B hB' T)

/-- On open comparison regions the comass mass measure equals the local dual mass. -/
theorem massMeasureWithComass_preimage_coe [CompleteSpace F] {T : Test →L[ℝ] ℝ}
    (hT : HasLocallyFiniteMass T)
    (B : E → F ≃L[ℝ] F)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    {U : Set E} (hU : IsOpen U) :
    massMeasureWithComass B hB' T (Subtype.val ⁻¹' U) =
      localMassWithComass (comassOfLinearEquiv ∘ B) T U := by
  rw [massMeasureWithComass, massMeasure_preimage_coe (hT.transportComass B hB') hU,
    localMass_transportComass B hB']

end Distribution
