/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Scalar measures as functionals on functions vanishing at infinity

Integration against a finite scalar measure defines a bounded linear functional on `C₀`.
Its norm is at most the total variation. This construction needs neither compactness of the
underlying space nor regularity of the measure, and lets weak-* compactness in the dual of
`C₀` be applied to families of scalar measures.

The construction follows `MeasureTheory.VectorMeasure.integralContinuousMap`, which treats
continuous functions on compact spaces.
-/

public noncomputable section

open ContinuousLinearMap Set
open scoped ZeroAtInfty

namespace MeasureTheory.VectorMeasure

variable {X 𝕜 : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [RCLike 𝕜]

/-- Integration against a scalar measure as a bounded functional on `C₀`. -/
def integralZeroAtInfty (μ : VectorMeasure X 𝕜) : StrongDual 𝕜 C₀(X, 𝕜) := by
  borelize 𝕜
  exact LinearMap.mkContinuous
    { toFun f := ∫ᵛ x, f x ∂[mul ℝ 𝕜; μ]
      map_add' f g := by
        simpa using integral_add (f.toBCF.integrable μ.variation)
          (g.toBCF.integrable μ.variation)
      map_smul' c f := by simpa using integral_const_mul μ c f }
    (μ.variation.real univ) fun f ↦ by
      refine (norm_integral_le_of_norm_le_const
        (.of_forall fun x ↦ f.toBCF.norm_coe_le_norm x)).trans ?_
      rw [mul_comm _ ‖f‖]
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg f) (opNorm_mul_le ℝ 𝕜)

@[simp]
theorem integralZeroAtInfty_apply (μ : VectorMeasure X 𝕜) (f : C₀(X, 𝕜)) :
    μ.integralZeroAtInfty f = ∫ᵛ x, f x ∂[mul ℝ 𝕜; μ] :=
  (rfl)

/-- Integration on `C₀` has norm at most the total variation of the measure. -/
theorem norm_integralZeroAtInfty_le (μ : VectorMeasure X 𝕜) :
    ‖μ.integralZeroAtInfty‖ ≤ μ.variation.real univ :=
  LinearMap.mkContinuous_norm_le _ measureReal_nonneg _

@[simp]
theorem integralZeroAtInfty_zero : (0 : VectorMeasure X 𝕜).integralZeroAtInfty = 0 := by
  ext f
  simp

@[simp]
theorem integralZeroAtInfty_add (μ ν : VectorMeasure X 𝕜) :
    (μ + ν).integralZeroAtInfty = μ.integralZeroAtInfty + ν.integralZeroAtInfty := by
  borelize 𝕜
  ext f
  simpa using integral_add_vectorMeasure (f.toBCF.integrable μ.variation)
    (f.toBCF.integrable ν.variation)

@[simp]
theorem integralZeroAtInfty_smul (c : 𝕜) (μ : VectorMeasure X 𝕜) :
    (c • μ).integralZeroAtInfty = c • μ.integralZeroAtInfty := by
  ext f
  simp

/-- A Dirac measure acts on `C₀` by weighted evaluation. -/
theorem integralZeroAtInfty_dirac_apply (x : X) (c : 𝕜) (f : C₀(X, 𝕜)) :
    (dirac x c).integralZeroAtInfty f = f x * c := by
  simpa only [integralZeroAtInfty_apply, mul_apply'] using
    (integral_dirac' (B := mul ℝ 𝕜) (f := (f : X → 𝕜)) f.continuous.stronglyMeasurable
      (a := x) (v := c))

end MeasureTheory.VectorMeasure
