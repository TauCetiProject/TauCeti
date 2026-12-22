/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Mean distance to a finite measure

For a finite measure with a finite first moment on a seminormed additive commutative group,
`TauCeti.integral_norm_sub_le` bounds the mean distance to a point by the first moment plus
the mass times the norm of the point. If the identity is almost everywhere strongly measurable,
`TauCeti.integrable_norm_sub` gives integrability of the distance to a point,
`TauCeti.lipschitzWith_integral_norm_sub` shows that the mean distance is Lipschitz with constant
the total mass, and `TauCeti.continuous_integral_norm_sub` gives continuity.

The first-moment estimate is adapted from B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), `CKSD/Geometry/Kernels/EnergyDistance.lean`.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] {μ : Measure E}
  [IsFiniteMeasure μ]

/-- The distance to a point is integrable for a finite measure with a finite first moment
whose identity function is almost everywhere strongly measurable. -/
theorem integrable_norm_sub (hμ : Integrable (fun x ↦ ‖x‖) μ)
    (hμm : AEStronglyMeasurable id μ) (y : E) : Integrable (fun x ↦ ‖y - x‖) μ := by
  have hadd : Integrable (fun x ↦ ‖x‖ + ‖y‖) μ := hμ.add (integrable_const _)
  refine hadd.mono'
    ((by fun_prop : Continuous fun x : E ↦ ‖y - x‖).comp_aestronglyMeasurable hμm)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le y x).trans_eq (add_comm _ _)

/-- The mean distance to `y` is at most the first moment plus the total mass times `‖y‖`. -/
theorem integral_norm_sub_le (hμ : Integrable (fun x ↦ ‖x‖) μ) (y : E) :
    ∫ x, ‖y - x‖ ∂μ ≤ ∫ x, ‖x‖ ∂μ + μ.real Set.univ * ‖y‖ := by
  have hadd : Integrable (fun x ↦ ‖x‖ + ‖y‖) μ := hμ.add (integrable_const _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun x ↦ norm_nonneg (y - x)) hadd
    (ae_of_all _ fun x ↦ (norm_sub_le y x).trans_eq (add_comm _ _))).trans_eq ?_
  rw [integral_add hμ (integrable_const _), integral_const, smul_eq_mul]

/-- The mean distance to a finite measure with a finite first moment is Lipschitz with constant
the total mass. -/
theorem lipschitzWith_integral_norm_sub (hμ : Integrable (fun x ↦ ‖x‖) μ)
    (hμm : AEStronglyMeasurable id μ) :
    LipschitzWith (μ.real Set.univ).toNNReal (fun y ↦ ∫ x, ‖y - x‖ ∂μ) := by
  refine LipschitzWith.of_dist_le_mul fun y y' ↦ ?_
  rw [Real.coe_toNNReal _ measureReal_nonneg, Real.dist_eq]
  calc |∫ x, ‖y - x‖ ∂μ - ∫ x, ‖y' - x‖ ∂μ|
      = |∫ x, (‖y - x‖ - ‖y' - x‖) ∂μ| := by
        rw [integral_sub (integrable_norm_sub hμ hμm y) (integrable_norm_sub hμ hμm y')]
    _ ≤ ∫ x, |‖y - x‖ - ‖y' - x‖| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _, dist y y' ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
          (ae_of_all _ fun x ↦ (abs_norm_sub_norm_le _ _).trans_eq (by
            rw [sub_sub_sub_cancel_right, dist_eq_norm]))
    _ = μ.real Set.univ * dist y y' := by rw [integral_const, smul_eq_mul]

/-- The mean distance to a finite measure with a finite first moment is continuous. -/
theorem continuous_integral_norm_sub (hμ : Integrable (fun x ↦ ‖x‖) μ)
    (hμm : AEStronglyMeasurable id μ) : Continuous fun y ↦ ∫ x, ‖y - x‖ ∂μ :=
  (lipschitzWith_integral_norm_sub hμ hμm).continuous

end TauCeti
