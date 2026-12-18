/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Count
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The random telegraph process

A particle moves on the line at speed `|c|` and reverses its direction at the switching times of
a renewal sequence. Let `T 0, T 1, …` be the holding times between switches and
`N_t = renewalCountNat T t` the number of switches up to time `t`. With initial sign `σ`, the
velocity of the particle is `V_t = c σ (-1)^(N_t)` (`TauCeti.Probability.telegraphVelocity`) and
its position is `X_t = ∫₀ᵗ V_s ds` (`TauCeti.Probability.telegraphPosition`). Real times are passed
to the count through `Real.toNNReal`, so the velocity at a negative time is the velocity at `0`.
For holding times that are independent and exponential of a common rate, and a sign `±1`, this is
the random telegraph process of Goldstein and Kac; its moments are computed in
`TauCeti.Probability.Process.Telegraph.Moments`.

This file records the pathwise facts. The velocity and the position are the speed times the
sign times those of the unit-speed process with sign `1`; the position vanishes at time `0` and
is Lipschitz in time with constant `|c σ|`; and, for measurable holding times and sign, the
velocity is jointly measurable in time and the sample point and the position at each time is
measurable.

## Main definitions

* `TauCeti.Probability.telegraphVelocity c σ T t ω`: the velocity `c σ (-1)^(N_t)`.
* `TauCeti.Probability.telegraphPosition c σ T t ω`: the position `∫₀ᵗ V_s ds`.

## Main statements

* `TauCeti.Probability.telegraphPosition_eq_mul`: `X_t = c σ X¹_t` for the unit-speed position
  `X¹` with sign `1`.
* `TauCeti.Probability.abs_telegraphPosition_sub_le`: `|X_t - X_s| ≤ |c σ| |t - s|`.
* `TauCeti.Probability.measurable_uncurry_telegraphVelocity`,
  `TauCeti.Probability.measurable_telegraphPosition`: measurability.

## References

* Mark Kac, *A stochastic model related to the telegrapher's equation*, Rocky Mountain J. Math.
  4 (1974), no. 3, 497–510.
* S. Goldstein, *On diffusion by discontinuous movements, and on the telegraph equation*, Quart.
  J. Mech. Appl. Math. 4 (1951), no. 2, 129–156.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped NNReal Interval

namespace TauCeti.Probability

variable {Ω : Type*}

/-- The velocity `c σ (-1)^(N_t)` of the telegraph process with speed `c`, initial sign `σ` and
holding times `T`, where `N_t` is the number of switches up to time `t`. The real time `t` is
passed to the count through `Real.toNNReal`. -/
def telegraphVelocity (c : ℝ) (σ : Ω → ℝ) (T : ℕ → Ω → ℝ≥0) (t : ℝ) (ω : Ω) : ℝ :=
  c * σ ω * (-1) ^ renewalCountNat T t.toNNReal ω

/-- The position `∫₀ᵗ V_s ds` of the telegraph process with speed `c`, initial sign `σ` and
holding times `T`, started at `0`. -/
def telegraphPosition (c : ℝ) (σ : Ω → ℝ) (T : ℕ → Ω → ℝ≥0) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..t, telegraphVelocity c σ T s ω

variable (c : ℝ) (σ : Ω → ℝ) (T : ℕ → Ω → ℝ≥0)

theorem telegraphVelocity_def (t : ℝ) (ω : Ω) :
    telegraphVelocity c σ T t ω = c * σ ω * (-1) ^ renewalCountNat T t.toNNReal ω :=
  (rfl)

theorem telegraphPosition_def (t : ℝ) (ω : Ω) :
    telegraphPosition c σ T t ω = ∫ s in (0 : ℝ)..t, telegraphVelocity c σ T s ω :=
  (rfl)

/-- The velocity is the speed times the sign times the unit-speed velocity with sign `1`. -/
theorem telegraphVelocity_eq_mul (t : ℝ) (ω : Ω) :
    telegraphVelocity c σ T t ω = c * σ ω * telegraphVelocity 1 (fun _ ↦ 1) T t ω := by
  simp [telegraphVelocity_def]

/-- The particle moves at speed `|c σ|`. -/
@[simp]
theorem abs_telegraphVelocity (t : ℝ) (ω : Ω) : |telegraphVelocity c σ T t ω| = |c * σ ω| := by
  simp [telegraphVelocity_def, abs_mul]

/-- Changing the sample space along a map changes the velocity accordingly. -/
@[simp]
theorem telegraphVelocity_comp {Ω' : Type*} (f : Ω' → Ω) (t : ℝ) (ω : Ω') :
    telegraphVelocity c (fun ω ↦ σ (f ω)) (fun n ω ↦ T n (f ω)) t ω =
      telegraphVelocity c σ T t (f ω) := by
  simp [telegraphVelocity_def]

/-- For a fixed sample point the velocity is a measurable function of time: it is a function of
the count, which is monotone in time. -/
theorem measurable_telegraphVelocity_apply (ω : Ω) :
    Measurable fun t ↦ telegraphVelocity c σ T t ω := by
  have hN : Monotone fun t : ℝ ↦ renewalCountNat T t.toNNReal ω :=
    (monotone_renewalCountNat T ω).comp fun _ _ h ↦ Real.toNNReal_le_toNNReal h
  exact (measurable_from_nat (f := fun n ↦ c * σ ω * (-1 : ℝ) ^ n)).comp hN.measurable

/-- For a fixed sample point the velocity is integrable over every bounded interval of time. -/
theorem intervalIntegrable_telegraphVelocity (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ telegraphVelocity c σ T t ω) volume a b := by
  refine (intervalIntegrable_const (c := |c * σ ω|)).mono_fun
    (measurable_telegraphVelocity_apply c σ T ω).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  simp

/-- The position is the speed times the sign times the unit-speed position with sign `1`. -/
theorem telegraphPosition_eq_mul (t : ℝ) (ω : Ω) :
    telegraphPosition c σ T t ω = c * σ ω * telegraphPosition 1 (fun _ ↦ 1) T t ω := by
  simp only [telegraphPosition_def, telegraphVelocity_eq_mul c σ T _ ω,
    intervalIntegral.integral_const_mul]

/-- Changing the sample space along a map changes the position accordingly. -/
@[simp]
theorem telegraphPosition_comp {Ω' : Type*} (f : Ω' → Ω) (t : ℝ) (ω : Ω') :
    telegraphPosition c (fun ω ↦ σ (f ω)) (fun n ω ↦ T n (f ω)) t ω =
      telegraphPosition c σ T t (f ω) := by
  simp [telegraphPosition_def]

@[simp]
theorem telegraphPosition_zero (ω : Ω) : telegraphPosition c σ T 0 ω = 0 := by
  simp [telegraphPosition_def]

/-- The position is Lipschitz in time with constant `|c σ|`. -/
theorem abs_telegraphPosition_sub_le (s t : ℝ) (ω : Ω) :
    |telegraphPosition c σ T t ω - telegraphPosition c σ T s ω| ≤ |c * σ ω| * |t - s| := by
  rw [telegraphPosition_def, telegraphPosition_def, intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_telegraphVelocity c σ T ω 0 t)
    (intervalIntegrable_telegraphVelocity c σ T ω 0 s)]
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun r ↦ telegraphVelocity c σ T r ω) (a := s) (b := t) fun r _ ↦
      (abs_telegraphVelocity c σ T r ω).le

/-- The particle stays within distance `|c σ| |t|` of its starting point. -/
theorem abs_telegraphPosition_le (t : ℝ) (ω : Ω) :
    |telegraphPosition c σ T t ω| ≤ |c * σ ω| * |t| := by
  simpa using abs_telegraphPosition_sub_le c σ T 0 t ω

/-! ### Measurability -/

variable [MeasurableSpace Ω] {c σ T}

/-- For measurable holding times and sign, the velocity is jointly measurable in time and the
sample point. -/
@[fun_prop]
theorem measurable_uncurry_telegraphVelocity (hT : ∀ n, Measurable (T n)) (hσ : Measurable σ) :
    Measurable (Function.uncurry (telegraphVelocity c σ T)) := by
  have hN : Measurable fun p : ℝ × Ω ↦ renewalCountNat T p.1.toNNReal p.2 :=
    (measurable_uncurry_renewalCountNat hT).comp
      (measurable_real_toNNReal.prodMap measurable_id)
  have h : Function.uncurry (telegraphVelocity c σ T) =
      fun p : ℝ × Ω ↦ c * σ p.2 * (-1) ^ renewalCountNat T p.1.toNNReal p.2 :=
    funext fun p ↦ telegraphVelocity_def c σ T p.1 p.2
  rw [h]
  exact (measurable_const.mul (hσ.comp measurable_snd)).mul
    ((measurable_from_nat (f := fun n ↦ (-1 : ℝ) ^ n)).comp hN)

/-- For measurable holding times and sign, the velocity at each time is measurable. -/
@[fun_prop]
theorem measurable_telegraphVelocity (hT : ∀ n, Measurable (T n)) (hσ : Measurable σ) (t : ℝ) :
    Measurable (telegraphVelocity c σ T t) :=
  (measurable_uncurry_telegraphVelocity hT hσ).comp measurable_prodMk_left

/-- For measurable holding times and sign, the position at each time is measurable. -/
@[fun_prop]
theorem measurable_telegraphPosition (hT : ∀ n, Measurable (T n)) (hσ : Measurable σ) (t : ℝ) :
    Measurable (telegraphPosition c σ T t) := by
  have h : telegraphPosition c σ T t = fun ω ↦
      (if (0 : ℝ) ≤ t then (1 : ℝ) else -1) • ∫ s in Ι 0 t, telegraphVelocity c σ T s ω :=
    funext fun ω ↦ intervalIntegral.intervalIntegral_eq_integral_uIoc _ _ _ _
  rw [h]
  have hI : StronglyMeasurable fun ω ↦ ∫ s in Ι 0 t, telegraphVelocity c σ T s ω :=
    (measurable_uncurry_telegraphVelocity hT hσ).stronglyMeasurable.integral_prod_left
  exact (hI.const_smul (if (0 : ℝ) ≤ t then (1 : ℝ) else -1)).measurable

end TauCeti.Probability
