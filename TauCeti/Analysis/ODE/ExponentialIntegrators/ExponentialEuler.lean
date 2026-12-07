/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ExponentialIntegrators.EvolutionFamily
public import TauCeti.Analysis.ODE.RungeKutta.ExplicitEuler
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The exponential Euler method

For the semilinear equation `x' = A(t) x + b(t) F(t, x)` with evolution family `U` and real weight
`b`, the exponential Euler method solves the linear part exactly and freezes the nonlinearity
`F` at the start of each step in the variation-of-constants formula:

`expEulerStep U b F t u h = U (t + h) t u + ∫ r in t..t + h, b r • U (t + h) r (F t u)`.

As a one-step method in the sense of `TauCeti.oneStepSeq` and `TauCeti.oneStepDefect`, its
increment function is `expEulerIncrement U b F t u h = h⁻¹ • (expEulerStep U b F t u h - u)`.

## Main results

* `TauCeti.ExponentialIntegrators.IsEvolutionFamily.add_smul_expEulerIncrement`: for an
  evolution family, `u + h • expEulerIncrement U b F t u h` is the step for every `h`, including
  `h = 0`, so
  `TauCeti.oneStepSeq (expEulerIncrement U b F)` is the sequence of exponential Euler steps
  (`TauCeti.ExponentialIntegrators.IsEvolutionFamily.oneStepSeq_expEulerIncrement_succ`).
* `TauCeti.ExponentialIntegrators.oneStepSeq_expEulerIncrement_one`: for `U t s = 1` and
  `b = 1` the method is the explicit Euler method.
* `TauCeti.ExponentialIntegrators.IsMildSolutionOn.oneStepDefect_expEulerIncrement_eq_integral`:
  along a mild solution `x`, the defect of one step is
  `∫ r in t..t + h, b r • U (t + h) r (F r (x r) - F t (x t))`; in particular it vanishes for a
  constant nonlinearity
  (`TauCeti.ExponentialIntegrators.IsMildSolutionOn.oneStepDefect_expEulerIncrement_const`).
* `TauCeti.ExponentialIntegrators.IsMildSolutionOn.norm_oneStepDefect_expEulerIncrement_le`:
  under a growth bound `(M, ω)` with `ω ≥ 0`, a weight bounded by `B`, and a nonlinearity that is
  `M₂`-Lipschitz in time along the solution, the defect is at most `B M M₂ e^(ωh) h² / 2`. The
  constant depends on the growth bound of `U` and not on the size of its generator, and no
  Lipschitz condition on `F` in the state is needed.

## References

* M. Hochbruck and A. Ostermann, *Exponential integrators*, Acta Numerica **19** (2010),
  209–286, Example 2.12 and equation (2.29) for the method with a constant generator and
  equations (2.31) and (2.32) for its defect as an integral.
-/

public section

open Set MeasureTheory intervalIntegral
open scoped NNReal

noncomputable section

namespace TauCeti.ExponentialIntegrators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One step of the exponential Euler method for the evolution family `U`, the weight `b` and the
nonlinearity `F`, from the state `u` at time `t` with step `h`: the variation-of-constants
formula on `[t, t + h]` with the nonlinearity frozen at `F t u`,
`U (t + h) t u + ∫ r in t..t + h, b r • U (t + h) r (F t u)`. -/
def expEulerStep (U : ℝ → ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (F : ℝ → E → E) (t : ℝ) (u : E)
    (h : ℝ) : E :=
  U (t + h) t u + ∫ r in t..t + h, b r • U (t + h) r (F t u)

/-- The increment function `h⁻¹ • (expEulerStep U b F t u h - u)` of the exponential Euler
method, for use with `TauCeti.oneStepSeq` and `TauCeti.oneStepDefect`. -/
def expEulerIncrement (U : ℝ → ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (F : ℝ → E → E) (t : ℝ) (u : E)
    (h : ℝ) : E :=
  h⁻¹ • (expEulerStep U b F t u h - u)

variable {U : ℝ → ℝ → E →L[ℝ] E} {b : ℝ → ℝ} {F : ℝ → E → E}

theorem expEulerStep_def (U : ℝ → ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (F : ℝ → E → E) (t : ℝ) (u : E)
    (h : ℝ) :
    expEulerStep U b F t u h = U (t + h) t u + ∫ r in t..t + h, b r • U (t + h) r (F t u) :=
  (rfl)

theorem expEulerIncrement_def (U : ℝ → ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (F : ℝ → E → E) (t : ℝ)
    (u : E) (h : ℝ) :
    expEulerIncrement U b F t u h = h⁻¹ • (expEulerStep U b F t u h - u) :=
  (rfl)

/-- A step of length zero of the exponential Euler method leaves the state unchanged. -/
theorem IsEvolutionFamily.expEulerStep_zero (hU : IsEvolutionFamily U) (t : ℝ) (u : E) :
    expEulerStep U b F t u 0 = u := by
  simp [expEulerStep_def, hU.apply_self_apply]

/-- For a nonzero step, `h` times the increment is the change of state over the step. -/
theorem smul_expEulerIncrement {h : ℝ} (hh : h ≠ 0) (t : ℝ) (u : E) :
    h • expEulerIncrement U b F t u h = expEulerStep U b F t u h - u := by
  rw [expEulerIncrement_def, smul_inv_smul₀ hh]

/-- For an evolution family, adding `h` times the increment to the state gives the exponential
Euler step, for every step `h`, including `h = 0`. -/
theorem IsEvolutionFamily.add_smul_expEulerIncrement (hU : IsEvolutionFamily U) (t : ℝ) (u : E)
    (h : ℝ) : u + h • expEulerIncrement U b F t u h = expEulerStep U b F t u h := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [zero_smul, add_zero, hU.expEulerStep_zero]
  · rw [smul_expEulerIncrement hh, add_sub_cancel]

/-- The one-step sequence of the exponential Euler increment is the sequence of exponential Euler
steps. -/
theorem IsEvolutionFamily.oneStepSeq_expEulerIncrement_succ (hU : IsEvolutionFamily U)
    (t₀ : ℝ) (h : ℕ → ℝ) (y₀ : E) (n : ℕ) :
    oneStepSeq (expEulerIncrement U b F) t₀ h y₀ (n + 1) =
      expEulerStep U b F (meshNode t₀ h n) (oneStepSeq (expEulerIncrement U b F) t₀ h y₀ n)
        (h n) := by
  rw [oneStepSeq_succ, hU.add_smul_expEulerIncrement]

/-- For an evolution family, the defect of the exponential Euler method along a curve `x` is the
difference between the value of `x` at the end of the step and the exponential Euler step from
`x t`. -/
theorem IsEvolutionFamily.oneStepDefect_expEulerIncrement (hU : IsEvolutionFamily U)
    (x : ℝ → E) (t h : ℝ) :
    oneStepDefect (expEulerIncrement U b F) x t h = x (t + h) - expEulerStep U b F t (x t) h := by
  rw [oneStepDefect_def, sub_sub, hU.add_smul_expEulerIncrement]

/-! ### The trivial family -/

/-- For the family `U t s = 1` and the weight `b = 1`, the exponential Euler step is the explicit
Euler step `u + h • F t u`. -/
@[simp]
theorem expEulerStep_one [CompleteSpace E] (F : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    expEulerStep (fun _ _ ↦ (1 : E →L[ℝ] E)) (fun _ ↦ 1) F t u h = u + h • F t u := by
  simp [expEulerStep_def, intervalIntegral.integral_const]

/-- For the family `U t s = 1` and the weight `b = 1`, the exponential Euler increment of a
nonzero step is the value `F t u` of the nonlinearity at the start of the step. -/
theorem expEulerIncrement_one [CompleteSpace E] (F : ℝ → E → E) (t : ℝ) (u : E) {h : ℝ}
    (hh : h ≠ 0) : expEulerIncrement (fun _ _ ↦ (1 : E →L[ℝ] E)) (fun _ ↦ 1) F t u h = F t u := by
  rw [expEulerIncrement_def, expEulerStep_one, add_sub_cancel_left, inv_smul_smul₀ hh]

/-- For the family `U t s = 1` and the weight `b = 1`, the exponential Euler method is the
explicit Euler method: the two one-step sequences coincide on every mesh. -/
theorem oneStepSeq_expEulerIncrement_one [CompleteSpace E] (F : ℝ → E → E) (t₀ : ℝ)
    (h : ℕ → ℝ) (y₀ : E) :
    oneStepSeq (expEulerIncrement (fun _ _ ↦ (1 : E →L[ℝ] E)) (fun _ ↦ 1) F) t₀ h y₀ =
      oneStepSeq (explicitEuler.increment F) t₀ h y₀ := by
  funext n
  induction n with
  | zero => rw [oneStepSeq_zero, oneStepSeq_zero]
  | succ n ih =>
    rw [isEvolutionFamily_one.oneStepSeq_expEulerIncrement_succ, oneStepSeq_succ, ih,
      expEulerStep_one, explicitEuler_increment]

/-! ### The defect along a mild solution -/

namespace IsMildSolutionOn

variable {x : ℝ → E} {a c t h : ℝ}

/-- **Exactness for constant forcing.** If the nonlinearity is a constant vector `w`, the
exponential Euler method reproduces every mild solution exactly: its defect vanishes on every
step inside `[a, c]`. -/
theorem oneStepDefect_expEulerIncrement_const {w : E} (hU : IsEvolutionFamily U)
    (hx : IsMildSolutionOn U b (fun _ _ ↦ w) x a c) (hat : a ≤ t) (hh : 0 ≤ h)
    (hc : t + h ≤ c) :
    oneStepDefect (expEulerIncrement U b fun _ _ ↦ w) x t h = 0 := by
  rw [hU.oneStepDefect_expEulerIncrement, expEulerStep_def,
    hx.eq_add_integral hat (le_add_of_nonneg_right hh) hc, sub_self]

/-- **The defect as an integral.** Along a mild solution `x` on `[a, c]` with an integrable
weight, the defect of the exponential Euler method on a step `[t, t + h] ⊆ [a, c]` is the
variation-of-constants integral of the change `F r (x r) - F t (x t)` of the nonlinearity along
the solution since the start of the step. -/
theorem oneStepDefect_expEulerIncrement_eq_integral (hU : IsEvolutionFamily U)
    (hx : IsMildSolutionOn U b F x a c) (hb : IntervalIntegrable b volume a c) (hat : a ≤ t)
    (hh : 0 ≤ h) (hc : t + h ≤ c) :
    oneStepDefect (expEulerIncrement U b F) x t h =
      ∫ r in t..t + h, b r • U (t + h) r (F r (x r) - F t (x t)) := by
  have hth : t ≤ t + h := le_add_of_nonneg_right hh
  have hbt : IntervalIntegrable b volume t (t + h) :=
    hb.mono_set (by
      rw [uIcc_of_le (hat.trans (hth.trans hc)), uIcc_of_le hth]
      exact Icc_subset_Icc hat hc)
  have hfrozen : IntervalIntegrable (fun r ↦ b r • U (t + h) r (F t (x t))) volume t (t + h) :=
    hbt.smul_continuousOn ((hU.continuousOn_right (t + h) (F t (x t))).mono
      (by rw [uIcc_of_le hth]; exact Icc_subset_Iic_self))
  simp_rw [map_sub, smul_sub]
  rw [integral_sub (hx.intervalIntegrable hat hth hc) hfrozen, hU.oneStepDefect_expEulerIncrement,
    expEulerStep_def, hx.eq_add_integral hat hth hc, add_sub_add_left_eq_sub]

/-- **The defect bound of the exponential Euler method.** Let `U` be an evolution family with
growth bound `(M, ω)`, `ω ≥ 0`, let the weight `b` be integrable with `|b| ≤ B` on `[a, c]`, and
let `x` be a mild solution on `[a, c]` along which `r ↦ F r (x r)` is `M₂`-Lipschitz. Then on
every step `[t, t + h] ⊆ [a, c]` the defect is at most `B M M₂ e^(ωh) h² / 2`. -/
theorem norm_oneStepDefect_expEulerIncrement_le {M ω B : ℝ} {M₂ : ℝ≥0}
    (hU : IsEvolutionFamily U) (hgb : HasGrowthBound U M ω) (hω : 0 ≤ ω)
    (hx : IsMildSolutionOn U b F x a c) (hb : IntervalIntegrable b volume a c)
    (hB : ∀ r ∈ Icc a c, |b r| ≤ B) (hg : LipschitzOnWith M₂ (fun r ↦ F r (x r)) (Icc a c))
    (hat : a ≤ t) (hh : 0 ≤ h) (hc : t + h ≤ c) :
    ‖oneStepDefect (expEulerIncrement U b F) x t h‖ ≤
      B * M * M₂ * Real.exp (ω * h) * h ^ 2 / 2 := by
  have hth : t ≤ t + h := le_add_of_nonneg_right hh
  have hIcc : Icc t (t + h) ⊆ Icc a c := Icc_subset_Icc hat hc
  have htac : t ∈ Icc a c := hIcc ⟨le_rfl, hth⟩
  set K := B * M * M₂ * Real.exp (ω * h) with hK
  have hpoint : ∀ r ∈ Ioc t (t + h),
      ‖b r • U (t + h) r (F r (x r) - F t (x t))‖ ≤ K * (r - t) := by
    intro r hr
    have hr' : r ∈ Icc t (t + h) := Ioc_subset_Icc_self hr
    have hbr : |b r| ≤ B := hB r (hIcc hr')
    have hUr : ‖U (t + h) r (F r (x r) - F t (x t))‖ ≤
        M * Real.exp (ω * (t + h - r)) * ‖F r (x r) - F t (x t)‖ :=
      hgb.norm_apply_le hr'.2 _
    have hexp : Real.exp (ω * (t + h - r)) ≤ Real.exp (ω * h) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hr'.1]) hω)
    have hlip : ‖F r (x r) - F t (x t)‖ ≤ M₂ * (r - t) := by
      simpa [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr'.1)] using
        hg.dist_le_mul r (hIcc hr') t htac
    have hM := hgb.nonneg
    calc ‖b r • U (t + h) r (F r (x r) - F t (x t))‖
        = |b r| * ‖U (t + h) r (F r (x r) - F t (x t))‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ B * (M * Real.exp (ω * h) * (M₂ * (r - t))) := by
        gcongr
        · exact (abs_nonneg _).trans hbr
        · exact hUr.trans (by gcongr)
      _ = K * (r - t) := by rw [hK]; ring
  have hint : ∫ r in t..t + h, K * (r - t) = K * (h ^ 2 / 2) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
      (fun r ↦ r), integral_id]
    ring
  rw [hx.oneStepDefect_expEulerIncrement_eq_integral hU hb hat hh hc]
  calc ‖∫ r in t..t + h, b r • U (t + h) r (F r (x r) - F t (x t))‖
      ≤ ∫ r in t..t + h, K * (r - t) :=
        intervalIntegral.norm_integral_le_of_norm_le hth (Filter.Eventually.of_forall hpoint)
          ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)
    _ = B * M * M₂ * Real.exp (ω * h) * h ^ 2 / 2 := by rw [hint, hK]; ring

end IsMildSolutionOn

end TauCeti.ExponentialIntegrators
