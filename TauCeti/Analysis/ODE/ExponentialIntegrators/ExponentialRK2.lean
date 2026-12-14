/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ExponentialIntegrators.ExponentialEuler
public import TauCeti.Analysis.ODE.RungeKutta.Embedded
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.Taylor.LinearInterpolation

/-!
# A second-order exponential Runge–Kutta method

For the semilinear equation `x' = A(t) x + b(t) F(t, x)` with evolution family `U` and real weight
`b`, the exponential Euler method freezes the nonlinearity at the start of each step. The
second-order method here corrects that step by replacing the frozen nonlinearity with its linear
interpolant in time between the start value `F t u` and the value `F (t + h) v` at the
exponential Euler predictor `v = expEulerStep U b F t u h`:

`expRK2Step U b F t u h =
v + ∫ r in t..t + h, b r • U (t + h) r (((r - t) / h) • (F (t + h) v - F t u))`.

As a one-step method in the sense of `TauCeti.oneStepSeq` and `TauCeti.oneStepDefect`, its
increment function is `expRK2Increment U b F t u h = h⁻¹ • (expRK2Step U b F t u h - u)`.

## Main results

* `TauCeti.ExponentialIntegrators.IsEvolutionFamily.add_smul_expRK2Increment`: for an evolution
  family, `u + h • expRK2Increment U b F t u h` is the step for every `h`, including `h = 0`, so
  `TauCeti.oneStepSeq (expRK2Increment U b F)` is the sequence of steps
  (`TauCeti.ExponentialIntegrators.IsEvolutionFamily.oneStepSeq_expRK2Increment_succ`).
* `TauCeti.ExponentialIntegrators.oneStepSeq_expRK2Increment_one`: for `U t s = 1` and `b = 1`
  the method is Heun's method `TauCeti.ButcherTableau.heun`.
* `TauCeti.ExponentialIntegrators.IsMildSolutionOn.sub_expRK2Step_eq`: along a mild solution
  `x`, the error of one step from an arbitrary state `u` is the propagated initial error plus the
  variation-of-constants integral of the deviation of `F r (x r)` from the linear interpolant
  used by the method.
* `TauCeti.ExponentialIntegrators.IsMildSolutionOn.norm_oneStepDefect_expRK2Increment_le`:
  under a growth bound `(M, ω)` with `ω ≥ 0`, a weight bounded by `B`, a nonlinearity that is
  `L`-Lipschitz in the state at the end of the step, and `g r = F r (x r)` `M₂`-Lipschitz along
  the solution with an `M₃`-Lipschitz derivative, the defect of a step of length `h` is at most
  `B M e^(ωh) h³ (M₃ / 12 + L B M M₂ e^(ωh) / 4)`. The method is thus consistent of order two,
  with constants that depend on the growth bound of `U` and not on the size of its generator.
  The two terms are the linear interpolation error of `g`
  (`TauCeti.norm_sub_sub_div_smul_sub_le_of_lipschitzOnWith`) and the error of the exponential
  Euler predictor
  (`TauCeti.ExponentialIntegrators.IsMildSolutionOn.norm_oneStepDefect_expEulerIncrement_le`).

## References

* M. Hochbruck and A. Ostermann, *Exponential integrators*, Acta Numerica **19** (2010),
  209–286, Example 2.18, the family (2.39) with `c₂ = 1`, for the method with a constant
  generator, and Theorem 2.17 for its second order for an analytic semigroup.
-/

public section

open Set MeasureTheory intervalIntegral
open scoped NNReal

noncomputable section

namespace TauCeti.ExponentialIntegrators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One step of the second-order exponential Runge–Kutta method for the evolution family `U`, the
weight `b` and the nonlinearity `F`, from the state `u` at time `t` with step `h`. With the
exponential Euler predictor `v = expEulerStep U b F t u h`, the step is
`v + ∫ r in t..t + h, b r • U (t + h) r (((r - t) / h) • (F (t + h) v - F t u))`: the
variation-of-constants formula on `[t, t + h]` with the nonlinearity replaced by its linear
interpolant between `F t u` and `F (t + h) v`. -/
def expRK2Step (U : ℝ → ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (F : ℝ → E → E) (t : ℝ) (u : E)
    (h : ℝ) : E :=
  expEulerStep U b F t u h + ∫ r in t..t + h,
    b r • U (t + h) r (((r - t) / h) • (F (t + h) (expEulerStep U b F t u h) - F t u))

/-- The increment function `h⁻¹ • (expRK2Step U b F t u h - u)` of the second-order exponential
Runge–Kutta method, for use with `TauCeti.oneStepSeq` and `TauCeti.oneStepDefect`. -/
def expRK2Increment (U : ℝ → ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (F : ℝ → E → E) (t : ℝ) (u : E)
    (h : ℝ) : E :=
  h⁻¹ • (expRK2Step U b F t u h - u)

variable {U : ℝ → ℝ → E →L[ℝ] E} {b : ℝ → ℝ} {F : ℝ → E → E}

theorem expRK2Step_def (U : ℝ → ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (F : ℝ → E → E) (t : ℝ) (u : E)
    (h : ℝ) :
    expRK2Step U b F t u h = expEulerStep U b F t u h + ∫ r in t..t + h,
      b r • U (t + h) r (((r - t) / h) • (F (t + h) (expEulerStep U b F t u h) - F t u)) :=
  (rfl)

theorem expRK2Increment_def (U : ℝ → ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (F : ℝ → E → E) (t : ℝ)
    (u : E) (h : ℝ) :
    expRK2Increment U b F t u h = h⁻¹ • (expRK2Step U b F t u h - u) :=
  (rfl)

/-- A step of length zero of the second-order exponential Runge–Kutta method leaves the state
unchanged. -/
theorem IsEvolutionFamily.expRK2Step_zero (hU : IsEvolutionFamily U) (t : ℝ) (u : E) :
    expRK2Step U b F t u 0 = u := by
  simp [expRK2Step_def, hU.expEulerStep_zero]

/-- For a nonzero step, `h` times the increment is the change of state over the step. -/
theorem smul_expRK2Increment {h : ℝ} (hh : h ≠ 0) (t : ℝ) (u : E) :
    h • expRK2Increment U b F t u h = expRK2Step U b F t u h - u := by
  rw [expRK2Increment_def, smul_inv_smul₀ hh]

/-- For an evolution family, adding `h` times the increment to the state gives the step of the
second-order exponential Runge–Kutta method, for every step `h`, including `h = 0`. -/
theorem IsEvolutionFamily.add_smul_expRK2Increment (hU : IsEvolutionFamily U) (t : ℝ) (u : E)
    (h : ℝ) : u + h • expRK2Increment U b F t u h = expRK2Step U b F t u h := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [zero_smul, add_zero, hU.expRK2Step_zero]
  · rw [smul_expRK2Increment hh, add_sub_cancel]

/-- The one-step sequence of the increment of the second-order exponential Runge–Kutta method is
the sequence of its steps. -/
theorem IsEvolutionFamily.oneStepSeq_expRK2Increment_succ (hU : IsEvolutionFamily U)
    (t₀ : ℝ) (h : ℕ → ℝ) (y₀ : E) (n : ℕ) :
    oneStepSeq (expRK2Increment U b F) t₀ h y₀ (n + 1) =
      expRK2Step U b F (meshNode t₀ h n) (oneStepSeq (expRK2Increment U b F) t₀ h y₀ n)
        (h n) := by
  rw [oneStepSeq_succ, hU.add_smul_expRK2Increment]

/-- For an evolution family, the defect of the second-order exponential Runge–Kutta method along
a curve `x` is the difference between the value of `x` at the end of the step and the step from
`x t`. -/
theorem IsEvolutionFamily.oneStepDefect_expRK2Increment (hU : IsEvolutionFamily U)
    (x : ℝ → E) (t h : ℝ) :
    oneStepDefect (expRK2Increment U b F) x t h = x (t + h) - expRK2Step U b F t (x t) h := by
  rw [oneStepDefect_def, sub_sub, hU.add_smul_expRK2Increment]

/-! ### The trivial family -/

/-- The integral of `r - t` over the step `[t, t + h]` is `h ^ 2 / 2`. -/
private theorem integral_sub_left_endpoint (t h : ℝ) : ∫ r in t..t + h, (r - t) = h ^ 2 / 2 := by
  simpa using integral_mul_sub_add 1 0 t (t + h)

/-- For the family `U t s = 1` and the weight `b = 1`, the step of the second-order exponential
Runge–Kutta method is Heun's step `u + (h / 2) • (F t u + F (t + h) (u + h • F t u))`. -/
@[simp]
theorem expRK2Step_one [CompleteSpace E] (F : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    expRK2Step (fun _ _ ↦ (1 : E →L[ℝ] E)) (fun _ ↦ 1) F t u h =
      u + (h / 2) • (F t u + F (t + h) (u + h • F t u)) := by
  have hint : ∫ r in t..t + h, (r - t) / h = h / 2 := by
    rw [intervalIntegral.integral_div, integral_sub_left_endpoint, div_right_comm, sq,
      mul_self_div_self]
  simp only [expRK2Step_def, expEulerStep_one, one_apply_eq_self, one_smul]
  rw [intervalIntegral.integral_smul_const, hint]
  module

/-- For the family `U t s = 1` and the weight `b = 1`, the increment of the second-order
exponential Runge–Kutta method for a nonzero step is the increment of Heun's method. -/
theorem expRK2Increment_one [CompleteSpace E] (F : ℝ → E → E) (t : ℝ) (u : E) {h : ℝ}
    (hh : h ≠ 0) :
    expRK2Increment (fun _ _ ↦ (1 : E →L[ℝ] E)) (fun _ ↦ 1) F t u h =
      ButcherTableau.heun.increment F t u h := by
  rw [expRK2Increment_def, expRK2Step_one, add_sub_cancel_left, ButcherTableau.heun_increment,
    smul_smul]
  congr 1
  field_simp

/-- For the family `U t s = 1` and the weight `b = 1`, the second-order exponential Runge–Kutta
method is Heun's method: the two one-step sequences coincide on every mesh. -/
theorem oneStepSeq_expRK2Increment_one [CompleteSpace E] (F : ℝ → E → E) (t₀ : ℝ)
    (h : ℕ → ℝ) (y₀ : E) :
    oneStepSeq (expRK2Increment (fun _ _ ↦ (1 : E →L[ℝ] E)) (fun _ ↦ 1) F) t₀ h y₀ =
      oneStepSeq (ButcherTableau.heun.increment F) t₀ h y₀ := by
  funext n
  induction n with
  | zero => rw [oneStepSeq_zero, oneStepSeq_zero]
  | succ n ih =>
    rw [isEvolutionFamily_one.oneStepSeq_expRK2Increment_succ, oneStepSeq_succ, ih,
      expRK2Step_one, ButcherTableau.heun_increment, smul_smul, mul_one_div]

/-! ### The defect along a mild solution -/

namespace IsMildSolutionOn

variable {x : ℝ → E} {a c t h : ℝ}

/-- The variation-of-constants integrand of `u ↦ ((r - t) / h) • u` applied to a fixed vector `w`
is interval integrable on every step `[t, t + h]` inside `[a, c]`. -/
private theorem intervalIntegrable_smul_apply_div_smul (hU : IsEvolutionFamily U)
    (hb : IntervalIntegrable b volume a c) (hat : a ≤ t) (hh : 0 ≤ h) (hc : t + h ≤ c) (w : E) :
    IntervalIntegrable (fun r ↦ b r • U (t + h) r (((r - t) / h) • w)) volume t (t + h) := by
  simpa only [map_smul, smul_smul] using intervalIntegrable_smul_apply_frozen
    (b := fun r ↦ b r * ((r - t) / h)) hU (hb.mul_continuousOn (by fun_prop)) hat hh hc w

/-- **The error of one step.** Along a mild solution `x` on `[a, c]` with an integrable weight,
the error of the second-order exponential Runge–Kutta step from an arbitrary state `u` at time `t`
with step `[t, t + h] ⊆ [a, c]` is the propagated initial error plus the variation-of-constants
integral of the deviation of `F r (x r)` from the linear interpolant between `F t u` and
`F (t + h) v`, where `v = expEulerStep U b F t u h` is the predictor:
`x (t + h) - expRK2Step U b F t u h = U (t + h) t (x t - u) +
∫ r in t..t + h, b r • U (t + h) r (F r (x r) - F t u - ((r - t) / h) • (F (t + h) v - F t u))`.
-/
theorem sub_expRK2Step_eq (hU : IsEvolutionFamily U) (hx : IsMildSolutionOn U b F x a c)
    (hb : IntervalIntegrable b volume a c) (hat : a ≤ t) (hh : 0 ≤ h) (hc : t + h ≤ c) (u : E) :
    x (t + h) - expRK2Step U b F t u h =
      U (t + h) t (x t - u) + ∫ r in t..t + h, b r • U (t + h) r
        (F r (x r) - F t u - ((r - t) / h) • (F (t + h) (expEulerStep U b F t u h) - F t u)) := by
  simp_rw [map_sub (U (t + h) _) (F _ (x _) - F t u), smul_sub (b _)]
  rw [integral_sub (intervalIntegrable_smul_apply_sub hU hx hb hat hh hc u)
      (intervalIntegrable_smul_apply_div_smul hU hb hat hh hc _), ← add_sub_assoc,
    ← hx.sub_expEulerStep_eq hU hb hat hh hc u, expRK2Step_def]
  simp only [map_sub, smul_sub]
  abel

/-- **The defect as an integral.** Along a mild solution `x` on `[a, c]` with an integrable
weight, the defect of the second-order exponential Runge–Kutta method on a step
`[t, t + h] ⊆ [a, c]` is the variation-of-constants integral of the deviation of `F r (x r)` from
the linear interpolant between `F t (x t)` and `F (t + h) v`, where
`v = expEulerStep U b F t (x t) h` is the predictor. -/
theorem oneStepDefect_expRK2Increment_eq_integral (hU : IsEvolutionFamily U)
    (hx : IsMildSolutionOn U b F x a c) (hb : IntervalIntegrable b volume a c) (hat : a ≤ t)
    (hh : 0 ≤ h) (hc : t + h ≤ c) :
    oneStepDefect (expRK2Increment U b F) x t h =
      ∫ r in t..t + h, b r • U (t + h) r (F r (x r) - F t (x t) -
        ((r - t) / h) • (F (t + h) (expEulerStep U b F t (x t) h) - F t (x t))) := by
  rw [hU.oneStepDefect_expRK2Increment, hx.sub_expRK2Step_eq hU hb hat hh hc, sub_self,
    map_zero, zero_add]

/-- The integral of the quadratic `(r - t) (t + h - r)` vanishing at both ends of the step
`[t, t + h]` is `h ^ 3 / 6`. -/
private theorem integral_sub_mul_sub (t h : ℝ) :
    ∫ r in t..t + h, (r - t) * (t + h - r) = h ^ 3 / 6 := by
  have hpoly : ∀ r, (r - t) * (t + h - r) = h * (r - t) - (r - t) ^ 2 := fun r ↦ by ring
  simp_rw [hpoly]
  rw [integral_sub ((by fun_prop : Continuous fun r : ℝ ↦ h * (r - t)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun r : ℝ ↦ (r - t) ^ 2).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_sub_left_endpoint,
    integral_comp_sub_right (fun r ↦ r ^ 2), add_sub_cancel_left, sub_self, integral_pow]
  ring

/-- The integrand of the defect of the second-order exponential Runge–Kutta method, split into
the linear interpolation error of `g r = F r (x r)` and the error of a predictor `v` of
`x (t + h)`, propagated through the `L`-Lipschitz map `F (t + h)`. -/
private theorem norm_sub_sub_div_smul_sub_le {L M₃ : ℝ≥0} {g' : ℝ → E}
    (hF : LipschitzWith L (F (t + h)))
    (hg' : ∀ r ∈ Icc a c, HasDerivWithinAt (fun r ↦ F r (x r)) (g' r) (Icc a c) r)
    (hM₃ : LipschitzOnWith M₃ g' (Icc a c)) (hat : a ≤ t) (hh : 0 ≤ h) (hc : t + h ≤ c)
    (v : E) {r : ℝ} (hr : r ∈ Icc t (t + h)) :
    ‖F r (x r) - F t (x t) - ((r - t) / h) • (F (t + h) v - F t (x t))‖ ≤
      M₃ * (r - t) * (t + h - r) / 2 + (r - t) / h * (L * ‖x (t + h) - v‖) := by
  have hq : 0 ≤ (r - t) / h := div_nonneg (sub_nonneg.2 hr.1) hh
  have hinterp := norm_sub_sub_div_smul_sub_le_of_lipschitzOnWith hg' hM₃ hat
    (sub_nonneg.2 hr.1) (by linarith [hr.2] : r - t ≤ h) hc
  rw [add_sub_cancel] at hinterp
  have heq : F r (x r) - F t (x t) - ((r - t) / h) • (F (t + h) v - F t (x t)) =
      (F r (x r) - F t (x t) - ((r - t) / h) • (F (t + h) (x (t + h)) - F t (x t))) +
        ((r - t) / h) • (F (t + h) (x (t + h)) - F (t + h) v) := by
    module
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add (hinterp.trans_eq (by ring)) ?_)
  rw [norm_smul, Real.norm_of_nonneg hq]
  exact mul_le_mul_of_nonneg_left (hF.norm_sub_le _ _) hq

/-- **The defect bound of the second-order exponential Runge–Kutta method.** Let `U` be an
evolution family with growth bound `(M, ω)`, `ω ≥ 0`, let the weight `b` be integrable with
`|b| ≤ B` on `[a, c]`, and let `x` be a mild solution on `[a, c]` along which `g r = F r (x r)` is
`M₂`-Lipschitz and has a derivative `g' r` within `[a, c]` at every `r ∈ [a, c]`, with `g'`
`M₃`-Lipschitz on `[a, c]`. If `F (t + h)` is `L`-Lipschitz, then on the step
`[t, t + h] ⊆ [a, c]` the defect is at most `B M e^(ωh) h³ (M₃ / 12 + L B M M₂ e^(ωh) / 4)`. -/
theorem norm_oneStepDefect_expRK2Increment_le {M ω B : ℝ} {L M₂ M₃ : ℝ≥0} {g' : ℝ → E}
    (hU : IsEvolutionFamily U) (hgb : HasGrowthBound U M ω) (hω : 0 ≤ ω)
    (hx : IsMildSolutionOn U b F x a c) (hb : IntervalIntegrable b volume a c)
    (hB : ∀ r ∈ Icc a c, |b r| ≤ B) (hF : LipschitzWith L (F (t + h)))
    (hg : LipschitzOnWith M₂ (fun r ↦ F r (x r)) (Icc a c))
    (hg' : ∀ r ∈ Icc a c, HasDerivWithinAt (fun r ↦ F r (x r)) (g' r) (Icc a c) r)
    (hM₃ : LipschitzOnWith M₃ g' (Icc a c)) (hat : a ≤ t) (hh : 0 ≤ h) (hc : t + h ≤ c) :
    ‖oneStepDefect (expRK2Increment U b F) x t h‖ ≤
      B * M * Real.exp (ω * h) * h ^ 3 * (M₃ / 12 + L * B * M * M₂ * Real.exp (ω * h) / 4) := by
  rcases hh.eq_or_lt with rfl | hpos
  · simp [oneStepDefect_zero_right]
  have hth : t ≤ t + h := le_add_of_nonneg_right hh
  have hIcc : Icc t (t + h) ⊆ Icc a c := Icc_subset_Icc hat hc
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB t (hIcc ⟨le_rfl, hth⟩))
  have hM := hgb.nonneg
  set v := expEulerStep U b F t (x t) h
  -- The error of the exponential Euler predictor is its defect.
  have hv : ‖x (t + h) - v‖ ≤ B * M * M₂ * Real.exp (ω * h) * h ^ 2 / 2 := by
    rw [← hU.oneStepDefect_expEulerIncrement]
    exact hx.norm_oneStepDefect_expEulerIncrement_le hU hgb hω hb hB hg hat hh hc
  have hint : ∫ r in t..t + h, (M₃ * (r - t) * (t + h - r) / 2 +
      (r - t) / h * (L * ‖x (t + h) - v‖)) =
        M₃ * h ^ 3 / 12 + L * ‖x (t + h) - v‖ * h / 2 := by
    have hpoly : ∀ r, M₃ * (r - t) * (t + h - r) / 2 + (r - t) / h * (L * ‖x (t + h) - v‖) =
        M₃ / 2 * ((r - t) * (t + h - r)) + L * ‖x (t + h) - v‖ / h * (r - t) :=
      fun r ↦ by ring
    simp_rw [hpoly]
    rw [integral_add ((by fun_prop : Continuous fun r : ℝ ↦
        M₃ / 2 * ((r - t) * (t + h - r))).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun r : ℝ ↦
          L * ‖x (t + h) - v‖ / h * (r - t)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sub_mul_sub, integral_sub_left_endpoint]
    field_simp
    ring
  rw [hx.oneStepDefect_expRK2Increment_eq_integral hU hb hat hh hc]
  refine (hgb.norm_integral_smul_apply_le hω hth le_rfl (fun r hr ↦ hB r (hIcc hr))
    (fun r hr ↦ norm_sub_sub_div_smul_sub_le hF hg' hM₃ hat hh hc v hr)
    ((by fun_prop : Continuous fun r : ℝ ↦ M₃ * (r - t) * (t + h - r) / 2 +
      (r - t) / h * (L * ‖x (t + h) - v‖)).intervalIntegrable _ _)).trans ?_
  rw [hint, add_sub_cancel_left]
  calc B * M * Real.exp (ω * h) * (M₃ * h ^ 3 / 12 + L * ‖x (t + h) - v‖ * h / 2)
      ≤ B * M * Real.exp (ω * h) *
          (M₃ * h ^ 3 / 12 + L * (B * M * M₂ * Real.exp (ω * h) * h ^ 2 / 2) * h / 2) := by
        gcongr
    _ = _ := by ring

end IsMildSolutionOn

end TauCeti.ExponentialIntegrators
