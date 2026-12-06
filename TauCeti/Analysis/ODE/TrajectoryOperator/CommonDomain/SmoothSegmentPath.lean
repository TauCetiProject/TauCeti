/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.Fredholm
public import TauCeti.MeasureTheory.Function.Lp.Linfty.SmoothSegmentPath
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Bounds
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Fredholm property and index along smooth segment paths

Let `ι : D →L[ℝ] H` be a compact operator from a normed space into a real Hilbert space, and let
`B₀, B₁ : D →L[ℝ] H` be invertible `ι`-symmetric operators (`⟪B x, ι y⟫ = ⟪ι x, B y⟫`) whose
difference `B₁ - B₀` is bounded through `ι`. Then the trajectory operator along
`TauCeti.smoothSegmentPathLp B₀ B₁` is Fredholm
(`TauCeti.WeakDerivStep.isFredholm_familyDomainTrajectoryOperator_smoothSegmentPathLp`), every
general family with limits `B₀` and `B₁` has the same index as the smooth segment model (in
`TauCeti.WeakDerivStep`:
`index_familyDomainTrajectoryOperator_eq_index_familyDomainTrajectoryOperator_smoothSegmentPathLp`
), and the model index is additive under endpoint concatenation
(`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_smoothSegmentPathLp_eq_add`).

## Main results

* `TauCeti.WeakDerivStep.isFredholm_familyDomainTrajectoryOperator_smoothSegmentPathLp`: the
  trajectory operator along `TauCeti.smoothSegmentPathLp B₀ B₁` is Fredholm.
* `TauCeti.WeakDerivStep` theorem
`index_familyDomainTrajectoryOperator_eq_index_familyDomainTrajectoryOperator_smoothSegmentPathLp`
  : every family with limits `B₀` and `B₁` has the same index as the smooth segment path.
* `TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_smoothSegmentPathLp_eq_add`:
  catenation for the index of `TauCeti.smoothSegmentPathLp`.
-/

public section

noncomputable section

namespace TauCeti.WeakDerivStep

open Filter _root_.MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {ι : D →L[ℝ] H}

/-- The trajectory operator along `TauCeti.smoothSegmentPathLp B₀ B₁` is Fredholm when `B₀` and
`B₁` are invertible, `ι`-symmetric, and `B₁ - B₀` is bounded through `ι`. -/
theorem isFredholm_familyDomainTrajectoryOperator_smoothSegmentPathLp
    [CompleteSpace H] (hι : IsCompactOperator ι) {B₀ B₁ : D →L[ℝ] H}
    (hSymm₀ : ∀ x y : D, ⟪B₀ x, ι y⟫_ℝ = ⟪ι x, B₀ y⟫_ℝ) (hB₀ : B₀.IsInvertible)
    (hSymm₁ : ∀ x y : D, ⟪B₁ x, ι y⟫_ℝ = ⟪ι x, B₁ y⟫_ℝ) (hB₁ : B₁.IsInvertible)
    (hbdd : ∃ c, ∀ x, ‖(B₁ - B₀) x‖ ≤ c * ‖ι x‖) :
    (familyDomainTrajectoryOperator (p := 2) ι
      (smoothSegmentPathLp (μ := μ₀) B₀ B₁)).IsFredholm := by
  let := ContinuousLinearMap.completeSpace_of_isInvertible hB₀
  exact isFredholm_familyDomainTrajectoryOperator hι hSymm₀ hB₀ hSymm₁ hB₁
    (coeFn_smoothSegmentPathLp B₀ B₁) (eventuallyEq_smoothSegmentPath_atBot B₀ B₁).tendsto
    (eventuallyEq_smoothSegmentPath_atTop B₀ B₁).tendsto
    (TauCeti.exists_ae_norm_smoothSegmentPath_sub_apply_le hbdd)

/-- A family `AL` with invertible `ι`-symmetric limits `B₀` and `B₁` whose difference `B₁ - B₀`
is bounded through `ι` has the same index as `TauCeti.smoothSegmentPathLp B₀ B₁`. -/
theorem
    index_familyDomainTrajectoryOperator_eq_index_familyDomainTrajectoryOperator_smoothSegmentPathLp
    [CompleteSpace H] (hι : IsCompactOperator ι) {B₀ B₁ : D →L[ℝ] H}
    (hSymm₀ : ∀ x y : D, ⟪B₀ x, ι y⟫_ℝ = ⟪ι x, B₀ y⟫_ℝ) (hB₀ : B₀.IsInvertible)
    (hSymm₁ : ∀ x y : D, ⟪B₁ x, ι y⟫_ℝ = ⟪ι x, B₁ y⟫_ℝ) (hB₁ : B₁.IsInvertible)
    {A : ℝ → D →L[ℝ] H} {AL : Lp (D →L[ℝ] H) ∞ μ₀} (hAL : AL =ᵐ[μ₀] A)
    (hbot : Tendsto A atBot (𝓝 B₀)) (htop : Tendsto A atTop (𝓝 B₁))
    (hc : ∀ T, ∃ c, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - B₁) x‖ ≤ c * ‖ι x‖)
    (hbdd : ∃ c, ∀ x, ‖(B₁ - B₀) x‖ ≤ c * ‖ι x‖) :
    (familyDomainTrajectoryOperator (p := 2) ι AL).index =
      (familyDomainTrajectoryOperator (p := 2) ι (smoothSegmentPathLp (μ := μ₀) B₀ B₁)).index := by
  let := ContinuousLinearMap.completeSpace_of_isInvertible hB₀
  exact index_familyDomainTrajectoryOperator_eq hι hSymm₀ hB₀ hSymm₁ hB₁ hAL hbot htop hc
    (coeFn_smoothSegmentPathLp B₀ B₁) (eventuallyEq_smoothSegmentPath_atBot B₀ B₁).tendsto
    (eventuallyEq_smoothSegmentPath_atTop B₀ B₁).tendsto
    (TauCeti.exists_ae_norm_smoothSegmentPath_sub_apply_le hbdd)

/-- Catenation for the index of `TauCeti.smoothSegmentPathLp`. -/
theorem index_familyDomainTrajectoryOperator_smoothSegmentPathLp_eq_add
    [CompleteSpace H] (hι : IsCompactOperator ι) {B₁ B₂ B₃ : D →L[ℝ] H}
    (hSymm₁ : ∀ x y : D, ⟪B₁ x, ι y⟫_ℝ = ⟪ι x, B₁ y⟫_ℝ) (hB₁ : B₁.IsInvertible)
    (hSymm₂ : ∀ x y : D, ⟪B₂ x, ι y⟫_ℝ = ⟪ι x, B₂ y⟫_ℝ) (hB₂ : B₂.IsInvertible)
    (hSymm₃ : ∀ x y : D, ⟪B₃ x, ι y⟫_ℝ = ⟪ι x, B₃ y⟫_ℝ) (hB₃ : B₃.IsInvertible)
    (h₁₂ : ∃ c, ∀ x, ‖(B₂ - B₁) x‖ ≤ c * ‖ι x‖)
    (h₂₃ : ∃ c, ∀ x, ‖(B₃ - B₂) x‖ ≤ c * ‖ι x‖) :
    (familyDomainTrajectoryOperator (p := 2) ι (smoothSegmentPathLp (μ := μ₀) B₁ B₃)).index =
      (familyDomainTrajectoryOperator (p := 2) ι (smoothSegmentPathLp (μ := μ₀) B₁ B₂)).index +
        (familyDomainTrajectoryOperator (p := 2) ι
          (smoothSegmentPathLp (μ := μ₀) B₂ B₃)).index := by
  let := ContinuousLinearMap.completeSpace_of_isInvertible hB₁
  have h₁₂' : ∃ c, ∀ x, ‖(B₁ - B₂) x‖ ≤ c * ‖ι x‖ :=
    h₁₂.imp fun _ hc x ↦ by simpa only [sub_apply, norm_sub_rev] using hc x
  have h₁₃ : ∃ c, ∀ x, ‖(B₃ - B₁) x‖ ≤ c * ‖ι x‖ :=
    TauCeti.exists_norm_sub_apply_le_of_exists_norm_sub_apply_le h₂₃ h₁₂'
  have h₂₃' : ∃ c, ∀ x, ‖(B₂ - B₃) x‖ ≤ c * ‖ι x‖ :=
    h₂₃.imp fun _ hc x ↦ by simpa only [sub_apply, norm_sub_rev] using hc x
  exact index_familyDomainTrajectoryOperator_eq_add hι hSymm₁ hB₁ hSymm₂ hB₂ hSymm₃ hB₃ h₂₃'
    (coeFn_smoothSegmentPathLp B₁ B₂) (eventuallyEq_smoothSegmentPath_atBot B₁ B₂).tendsto
    (eventuallyEq_smoothSegmentPath_atTop B₁ B₂).tendsto
    (TauCeti.exists_ae_norm_smoothSegmentPath_sub_apply_le h₁₂)
    (coeFn_smoothSegmentPathLp B₂ B₃) (eventuallyEq_smoothSegmentPath_atBot B₂ B₃).tendsto
    (eventuallyEq_smoothSegmentPath_atTop B₂ B₃).tendsto
    (TauCeti.exists_ae_norm_smoothSegmentPath_sub_apply_le h₂₃)
    (coeFn_smoothSegmentPathLp B₁ B₃) (eventuallyEq_smoothSegmentPath_atBot B₁ B₃).tendsto
    (eventuallyEq_smoothSegmentPath_atTop B₁ B₃).tendsto
    (TauCeti.exists_ae_norm_smoothSegmentPath_sub_apply_le h₁₃)

end TauCeti.WeakDerivStep
