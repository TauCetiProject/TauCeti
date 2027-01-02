/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Algebra.Order.Field.Basic

/-!
# Mixed absolute and relative tolerances

An adaptive integrator for a system with state space `ι → ℝ` compares an error indicator
`Δ : ι → ℝ` with a tolerance in each component. With absolute tolerances `atol i > 0`, relative
tolerances `rtol i ≥ 0` and the two states `u` and `v` of a trial step (for an embedded pair, the
current state and the proposed new state), the scale of component `i` is
`s i = atol i + rtol i * max |u i| |v i|`, and the normalised indicator is the maximum norm
`w = ‖fun i ↦ Δ i / s i‖`. A trial is accepted when `w ≤ 1`.

## Main definitions

* `TauCeti.toleranceScale atol rtol u v i`: the scale `atol i + rtol i * max |u i| |v i|`.
* `TauCeti.scaledError atol rtol u v Δ`: the normalised indicator `‖fun i ↦ Δ i / s i‖`.

## Main results

* `TauCeti.toleranceScale_pos`: each scale is positive.
* `TauCeti.scaledError_le_iff`, `TauCeti.scaledError_le_one_iff`: `w ≤ c` if and only if
  `|Δ i| ≤ c * s i` for every component; in particular `w ≤ 1` if and only if `|Δ i| ≤ s i`.
* `TauCeti.scaledError_zero`, `TauCeti.scaledError_of_isEmpty`: the zero indicator, and the
  case without components, give `w = 0`.
* `TauCeti.scaledError_mul_left`: `w` does not change when `u i`, `v i`, `Δ i` and `atol i` are
  multiplied by the same `λ i > 0` (a change of the unit of component `i`), with `rtol` unchanged.

* `TauCeti.scaledError_le_norm_div_of_le_atol`: if `0 < a`, `a ≤ atol i` and `0 ≤ rtol i`
  for every component, then `w ≤ ‖Δ‖ / a`.
* `TauCeti.scaledError_le_mul_pow_of_norm_le_mul_pow`: under the same tolerance assumptions,
  `‖Δ‖ ≤ C * h ^ r` implies `w ≤ (C / a) * h ^ r`.
* `TauCeti.scaledError_le_one_of_norm_le_atol`: if `a ≤ atol i` and `0 ≤ rtol i` for every
  component, then `‖Δ‖ ≤ a` implies `w ≤ 1`, including the zero-error case `a = 0`.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I*,
  2nd edition, Springer, 1993, Section II.4.
-/

public section

namespace TauCeti

variable {ι : Type*}

/-- The tolerance scale `atol i + rtol i * max |u i| |v i|` of component `i`, for absolute
tolerances `atol`, relative tolerances `rtol` and the two states `u` and `v` of a trial step. -/
def toleranceScale (atol rtol u v : ι → ℝ) (i : ι) : ℝ :=
  atol i + rtol i * max |u i| |v i|

/-- The definition of `toleranceScale`, as an equation. -/
theorem toleranceScale_def (atol rtol u v : ι → ℝ) (i : ι) :
    toleranceScale atol rtol u v i = atol i + rtol i * max |u i| |v i| := (rfl)

/-- A positive absolute tolerance and a nonnegative relative tolerance give a positive scale. -/
theorem toleranceScale_pos {atol rtol : ι → ℝ} (u v : ι → ℝ) {i : ι} (ha : 0 < atol i)
    (hr : 0 ≤ rtol i) : 0 < toleranceScale atol rtol u v i := by
  rw [toleranceScale_def]
  have : 0 ≤ max |u i| |v i| := le_max_of_le_left (abs_nonneg _)
  positivity

/-- Multiplying `atol i`, `u i` and `v i` by `λ i ≥ 0` multiplies the scale of component `i`
by `λ i`. -/
theorem toleranceScale_mul_left (atol rtol u v scale : ι → ℝ) {i : ι} (hs : 0 ≤ scale i) :
    toleranceScale (scale * atol) rtol (scale * u) (scale * v) i =
      scale i * toleranceScale atol rtol u v i := by
  simp only [toleranceScale_def, Pi.mul_apply, abs_mul, abs_of_nonneg hs,
    ← mul_max_of_nonneg _ _ hs]
  ring

variable [Fintype ι]

/-- The normalised indicator `‖fun i ↦ Δ i / s i‖` of an indicator `Δ`, in the maximum norm of
`ι → ℝ`, where `s = toleranceScale atol rtol u v`. -/
noncomputable def scaledError (atol rtol u v Δ : ι → ℝ) : ℝ :=
  ‖fun i ↦ Δ i / toleranceScale atol rtol u v i‖

/-- The definition of `scaledError`, as an equation. -/
theorem scaledError_def (atol rtol u v Δ : ι → ℝ) :
    scaledError atol rtol u v Δ = ‖fun i ↦ Δ i / toleranceScale atol rtol u v i‖ := (rfl)

/-- The normalised indicator is nonnegative. -/
theorem scaledError_nonneg (atol rtol u v Δ : ι → ℝ) : 0 ≤ scaledError atol rtol u v Δ :=
  norm_nonneg _

/-- The zero indicator has normalised indicator zero, for all tolerances and states. -/
@[simp]
theorem scaledError_zero (atol rtol u v : ι → ℝ) : scaledError atol rtol u v 0 = 0 := by
  simp [scaledError_def, ← Pi.zero_def]

/-- Without components, the normalised indicator is zero. -/
@[simp]
theorem scaledError_of_isEmpty [IsEmpty ι] (atol rtol u v Δ : ι → ℝ) :
    scaledError atol rtol u v Δ = 0 := by
  rw [scaledError_def, Subsingleton.elim (fun i ↦ Δ i / toleranceScale atol rtol u v i) 0,
    norm_zero]

/-- For `c ≥ 0` and positive scales, the normalised indicator is at most `c` if and only if
`|Δ i| ≤ c * s i` in every component. -/
theorem scaledError_le_iff (atol rtol u v Δ : ι → ℝ)
    (hs : ∀ i, 0 < toleranceScale atol rtol u v i) {c : ℝ} (hc : 0 ≤ c) :
    scaledError atol rtol u v Δ ≤ c ↔ ∀ i, |Δ i| ≤ c * toleranceScale atol rtol u v i := by
  rw [scaledError_def, pi_norm_le_iff_of_nonneg hc]
  refine forall_congr' fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hs i), div_le_iff₀ (hs i)]

/-- The acceptance test `w ≤ 1` holds if and only if `|Δ i| ≤ s i` in every component. -/
theorem scaledError_le_one_iff (atol rtol u v Δ : ι → ℝ) (ha : ∀ i, 0 < atol i)
    (hr : ∀ i, 0 ≤ rtol i) :
    scaledError atol rtol u v Δ ≤ 1 ↔ ∀ i, |Δ i| ≤ toleranceScale atol rtol u v i := by
  simpa only [one_mul] using
    scaledError_le_iff atol rtol u v Δ (fun i ↦ toleranceScale_pos u v (ha i) (hr i)) zero_le_one

/-- The normalised indicator does not depend on the units of the components: multiplying
`atol i`, `u i`, `v i` and `Δ i` by the same `λ i > 0`, with `rtol` unchanged, leaves it fixed. -/
theorem scaledError_mul_left (atol rtol u v Δ scale : ι → ℝ) (hs : ∀ i, 0 < scale i) :
    scaledError (scale * atol) rtol (scale * u) (scale * v) (scale * Δ) =
      scaledError atol rtol u v Δ := by
  simp only [scaledError_def, toleranceScale_mul_left _ _ _ _ _ (hs _).le, Pi.mul_apply,
    mul_div_mul_left _ _ (hs _).ne']

/-- A strictly positive uniform lower bound for the absolute tolerances bounds the
normalized componentwise indicator by the maximum norm of the error divided by that
lower bound. Nonnegative relative tolerances can only increase the scales. -/
theorem scaledError_le_norm_div_of_le_atol {atol rtol u v Δ : ι → ℝ} {a : ℝ}
    (ha : 0 < a) (hatol : ∀ i, a ≤ atol i) (hrtol : ∀ i, 0 ≤ rtol i) :
    scaledError atol rtol u v Δ ≤ ‖Δ‖ / a := by
  have hs (i : ι) : a ≤ toleranceScale atol rtol u v i := by
    rw [toleranceScale_def]
    exact (hatol i).trans (le_add_of_nonneg_right
      (mul_nonneg (hrtol i) ((abs_nonneg _).trans (le_max_left _ _))))
  refine (scaledError_le_iff atol rtol u v Δ (fun i ↦ ha.trans_le (hs i))
    (div_nonneg (norm_nonneg _) ha.le)).2 fun i ↦ ?_
  calc
    |Δ i| = ‖Δ i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖Δ‖ := norm_le_pi_norm Δ i
    _ = (‖Δ‖ / a) * a := (div_mul_cancel₀ _ ha.ne').symm
    _ ≤ (‖Δ‖ / a) * toleranceScale atol rtol u v i :=
      mul_le_mul_of_nonneg_left (hs i) (div_nonneg (norm_nonneg _) ha.le)

/-- A power bound on the unscaled indicator gives the power bound with constant C / a
needed by `TauCeti.indicatorRun_completion` for the clipped I-controller. -/
theorem scaledError_le_mul_pow_of_norm_le_mul_pow {atol rtol u v Δ : ι → ℝ} {a C h : ℝ}
    {r : ℕ} (ha : 0 < a) (hatol : ∀ i, a ≤ atol i) (hrtol : ∀ i, 0 ≤ rtol i)
    (hΔ : ‖Δ‖ ≤ C * h ^ r) :
    scaledError atol rtol u v Δ ≤ (C / a) * h ^ r := by
  calc
    _ ≤ ‖Δ‖ / a := scaledError_le_norm_div_of_le_atol ha hatol hrtol
    _ ≤ (C * h ^ r) / a := div_le_div_of_nonneg_right hΔ ha.le
    _ = (C / a) * h ^ r := by ring

/-- Every trial whose unscaled indicator is bounded by the common lower bound for the
absolute tolerances passes the mixed absolute/relative acceptance test. -/
theorem scaledError_le_one_of_norm_le_atol {atol rtol u v Δ : ι → ℝ} {a : ℝ}
    (hatol : ∀ i, a ≤ atol i) (hrtol : ∀ i, 0 ≤ rtol i)
    (hΔ : ‖Δ‖ ≤ a) :
    scaledError atol rtol u v Δ ≤ 1 := by
  by_cases ha : 0 < a
  · exact (scaledError_le_norm_div_of_le_atol ha hatol hrtol).trans ((div_le_one ha).2 hΔ)
  · have hzero : Δ = 0 := norm_le_zero_iff.mp (hΔ.trans (le_of_not_gt ha))
    rw [hzero, scaledError_zero]
    exact zero_le_one

end TauCeti
