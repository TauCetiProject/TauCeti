/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.BoundedContinuousFunction
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Scalar measures as functionals on functions vanishing at infinity

Integration against a finite scalar measure defines a bounded linear functional on `C₀`.
Its norm is at most the total variation. This construction needs neither compactness of the
underlying space nor regularity of the measure, and lets weak-* compactness in the dual of
`C₀` be applied to families of scalar measures.

The functional restricts `MeasureTheory.VectorMeasure.integralBoundedContinuousFunction`
to functions vanishing at infinity.
-/

public noncomputable section

open ContinuousLinearMap Set
open scoped ZeroAtInfty BoundedContinuousFunction

namespace MeasureTheory.VectorMeasure

variable {X 𝕜 : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [RCLike 𝕜]

/-- Integration against a scalar measure as a bounded functional on `C₀`. -/
def integralZeroAtInfty (μ : VectorMeasure X 𝕜) : StrongDual 𝕜 C₀(X, 𝕜) :=
  μ.integralBoundedContinuousFunction.comp
    (ZeroAtInftyContinuousMap.toBCFₗᵢ 𝕜).toContinuousLinearMap

@[simp]
theorem integralZeroAtInfty_apply (μ : VectorMeasure X 𝕜) (f : C₀(X, 𝕜)) :
    μ.integralZeroAtInfty f = ∫ᵛ x, f x ∂[mul ℝ 𝕜; μ] := by
  simp [integralZeroAtInfty]

/-- Integration on `C₀` has norm at most the total variation of the measure. -/
theorem norm_integralZeroAtInfty_le (μ : VectorMeasure X 𝕜) :
    ‖μ.integralZeroAtInfty‖ ≤ μ.variation.real univ := by
  unfold integralZeroAtInfty
  exact (μ.integralBoundedContinuousFunction.opNorm_comp_le
    (ZeroAtInftyContinuousMap.toBCFₗᵢ 𝕜).toContinuousLinearMap).trans
      ((mul_le_of_le_one_right (norm_nonneg μ.integralBoundedContinuousFunction)
        (ZeroAtInftyContinuousMap.toBCFₗᵢ 𝕜 (α := X) (β := 𝕜)).norm_toContinuousLinearMap_le).trans
          μ.norm_integralBoundedContinuousFunction_le)

@[simp]
theorem integralZeroAtInfty_zero : (0 : VectorMeasure X 𝕜).integralZeroAtInfty = 0 := by
  simp [integralZeroAtInfty]

@[simp]
theorem integralZeroAtInfty_add (μ ν : VectorMeasure X 𝕜) :
    (μ + ν).integralZeroAtInfty = μ.integralZeroAtInfty + ν.integralZeroAtInfty := by
  simp [integralZeroAtInfty, add_comp]

@[simp]
theorem integralZeroAtInfty_smul (c : 𝕜) (μ : VectorMeasure X 𝕜) :
    (c • μ).integralZeroAtInfty = c • μ.integralZeroAtInfty := by
  simp [integralZeroAtInfty]

/-- A Dirac measure acts on `C₀` by weighted evaluation. -/
theorem integralZeroAtInfty_dirac_apply (x : X) (c : 𝕜) (f : C₀(X, 𝕜)) :
    (dirac x c).integralZeroAtInfty f = f x * c := by
  simpa [integralZeroAtInfty] using
    integralBoundedContinuousFunction_dirac_apply x c f.toBCF

end MeasureTheory.VectorMeasure
