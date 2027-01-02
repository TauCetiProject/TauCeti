/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Mean distance to a finite measure

For a finite measure with a finite first moment on a seminormed additive commutative group,
`TauCeti.integral_norm_sub_le` bounds the mean distance to a point by the first moment plus
the mass times the norm of the point. If the identity is almost everywhere strongly measurable,
`TauCeti.integrable_norm_sub` gives integrability of the distance to a point,
`TauCeti.lipschitzWith_integral_norm_sub` shows that the mean distance is Lipschitz with constant
the total mass, and `TauCeti.continuous_integral_norm_sub` gives continuity.
`LipschitzWith.integrable_of_integrable_norm` shows that every Lipschitz function is integrable for
such a measure, so this holds for the mean distance.

In the other direction, `TauCeti.mul_norm_le_integral_norm_add` bounds the total mass times
the norm of the point by the first moment plus the mean distance, and
`TauCeti.integral_integral_norm_sub_eq_zero_iff` shows that the mean distance of two independent
points vanishes exactly when almost all points are at distance `0` from one point.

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

/-- A Lipschitz function on a seminormed group is integrable for a finite measure with a finite
first moment whose identity function is almost everywhere strongly measurable. -/
theorem _root_.LipschitzWith.integrable_of_integrable_norm {F : Type*} [NormedAddCommGroup F]
    {K : NNReal} {f : E → F} (hf : LipschitzWith K f) (hμ : Integrable (fun x ↦ ‖x‖) μ)
    (hμm : AEStronglyMeasurable id μ) : Integrable f μ := by
  refine ((integrable_const ‖f 0‖).add (hμ.const_mul (K : ℝ))).mono'
    (hf.continuous.comp_aestronglyMeasurable hμm) (ae_of_all _ fun x ↦ ?_)
  refine (norm_le_norm_add_norm_sub' (f x) (f 0)).trans (add_le_add_right ?_ _)
  simpa using hf.norm_sub_le x 0

omit [IsFiniteMeasure μ] in
/-- The total mass times `‖y‖` is at most the first moment plus the mean distance to `y`; for a
measure of infinite mass the left-hand side is `0` by convention. -/
theorem mul_norm_le_integral_norm_add (hμ : Integrable (fun x ↦ ‖x‖) μ)
    (hμm : AEStronglyMeasurable id μ) (y : E) :
    μ.real Set.univ * ‖y‖ ≤ ∫ x, ‖x‖ ∂μ + ∫ x, ‖y - x‖ ∂μ := by
  by_cases hfin : IsFiniteMeasure μ
  · rw [← integral_add hμ (integrable_norm_sub hμ hμm y), ← smul_eq_mul, ← integral_const]
    exact integral_mono (integrable_const _) (hμ.add (integrable_norm_sub hμ hμm y))
      fun x ↦ norm_le_norm_add_norm_sub' y x
  · rw [measureReal_def, not_isFiniteMeasure_iff.1 hfin, ENNReal.toReal_top, zero_mul]
    positivity

/-- The mean distance of two independent points of a finite measure with a finite first moment is
`0` exactly when almost every point is at distance `0` from one point. -/
theorem integral_integral_norm_sub_eq_zero_iff (hμ : Integrable (fun x ↦ ‖x‖) μ)
    (hμm : AEStronglyMeasurable id μ) :
    ∫ x, ∫ x', ‖x - x'‖ ∂μ ∂μ = 0 ↔ ∃ y : E, ∀ᵐ x ∂μ, ‖y - x‖ = 0 := by
  have hinner (y : E) : ∫ x, ‖y - x‖ ∂μ = 0 ↔ ∀ᵐ x ∂μ, ‖y - x‖ = 0 :=
    integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) (integrable_norm_sub hμ hμm y)
  have houter : ∫ x, ∫ x', ‖x - x'‖ ∂μ ∂μ = 0 ↔ ∀ᵐ x ∂μ, ∫ x', ‖x - x'‖ ∂μ = 0 :=
    integral_eq_zero_iff_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      ((lipschitzWith_integral_norm_sub hμ hμm).integrable_of_integrable_norm hμ hμm)
  simp only [houter, hinner]
  refine ⟨fun h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · rcases eq_zero_or_neZero μ with rfl | _
    · exact ⟨0, by simp⟩
    · exact h.exists
  · filter_upwards [hy] with x hx
    filter_upwards [hy] with x' hx'
    refine le_antisymm ?_ (norm_nonneg _)
    linarith [norm_sub_le_norm_sub_add_norm_sub x y x', norm_sub_rev x y]

end TauCeti
