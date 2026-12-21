/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Scalar measures as functionals on bounded continuous functions

Integration against a finite scalar measure is a bounded linear functional on bounded
continuous functions, with norm at most its total variation. Restricting this functional to
continuous functions on a compact space or to functions vanishing at infinity gives the
integration functionals used in scalar Riesz representation and weak-* measure limits.

This construction generalizes `MeasureTheory.VectorMeasure.integralContinuousMap` from
compact spaces to arbitrary spaces with measurable open sets.
-/

public noncomputable section

open ContinuousLinearMap Set
open scoped BoundedContinuousFunction

namespace MeasureTheory.VectorMeasure

variable {X 𝕜 : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [RCLike 𝕜]

/-- Integration against a scalar measure as a bounded functional on bounded continuous functions. -/
def integralBoundedContinuousFunction (μ : VectorMeasure X 𝕜) : StrongDual 𝕜 (X →ᵇ 𝕜) := by
  borelize 𝕜
  exact LinearMap.mkContinuous
    { toFun f := ∫ᵛ x, f x ∂[mul ℝ 𝕜; μ]
      map_add' f g := by
        simpa using integral_add (f.integrable μ.variation)
          (g.integrable μ.variation)
      map_smul' c f := by simpa using integral_const_mul μ c f }
    (μ.variation.real univ) fun f ↦ by
      refine (norm_integral_le_of_norm_le_const
        (.of_forall fun x ↦ f.norm_coe_le_norm x)).trans ?_
      rw [mul_comm _ ‖f‖]
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg f) (opNorm_mul_le ℝ 𝕜)

@[simp]
theorem integralBoundedContinuousFunction_apply (μ : VectorMeasure X 𝕜) (f : X →ᵇ 𝕜) :
    μ.integralBoundedContinuousFunction f = ∫ᵛ x, f x ∂[mul ℝ 𝕜; μ] :=
  (rfl)

/-- Integration on bounded continuous functions has norm at most the total variation. -/
theorem norm_integralBoundedContinuousFunction_le (μ : VectorMeasure X 𝕜) :
    ‖μ.integralBoundedContinuousFunction‖ ≤ μ.variation.real univ :=
  LinearMap.mkContinuous_norm_le _ measureReal_nonneg _

@[simp]
theorem integralBoundedContinuousFunction_zero :
    (0 : VectorMeasure X 𝕜).integralBoundedContinuousFunction = 0 := by
  ext f
  simp

@[simp]
theorem integralBoundedContinuousFunction_add (μ ν : VectorMeasure X 𝕜) :
    (μ + ν).integralBoundedContinuousFunction =
      μ.integralBoundedContinuousFunction + ν.integralBoundedContinuousFunction := by
  borelize 𝕜
  ext f
  simpa using integral_add_vectorMeasure (f.integrable μ.variation)
    (f.integrable ν.variation)

@[simp]
theorem integralBoundedContinuousFunction_smul (c : 𝕜) (μ : VectorMeasure X 𝕜) :
    (c • μ).integralBoundedContinuousFunction = c • μ.integralBoundedContinuousFunction := by
  ext f
  simp

/-- A Dirac measure acts on bounded continuous functions by weighted evaluation. -/
theorem integralBoundedContinuousFunction_dirac_apply (x : X) (c : 𝕜) (f : X →ᵇ 𝕜) :
    (dirac x c).integralBoundedContinuousFunction f = f x * c := by
  simpa only [integralBoundedContinuousFunction_apply, mul_apply'] using
    (integral_dirac' (B := mul ℝ 𝕜) (f := (f : X → 𝕜)) f.continuous.stronglyMeasurable
      (a := x) (v := c))

end MeasureTheory.VectorMeasure
