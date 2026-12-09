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
* `TauCeti.ExponentialIntegrators.IsMildSolutionOn.sub_expEulerStep_eq`: along a mild solution
  `x`, the error of one step from an arbitrary state `u` is
  `U (t + h) t (x t - u) + ∫ r in t..t + h, b r • U (t + h) r (F r (x r) - F t u)`.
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
* `TauCeti.ExponentialIntegrators.IsMildSolutionOn.norm_sub_oneStepSeq_expEulerIncrement_le`:
  if moreover `F` is `L`-Lipschitz in the state, then on every mesh from `a` with steps at most
  `hmax` the global error at `t_n` is at most
  `M e^((ω + M B L)(t_n - a)) (‖e₀‖ + B M₂ hmax (t_n - a) / 2)`, where `e₀` is the initial error.
  The constant `M` of the growth bound enters as a single factor, not as a power of the number
  of steps, and the bound does not depend on the size of the generator of `U`.

## References

* M. Hochbruck and A. Ostermann, *Exponential integrators*, Acta Numerica **19** (2010),
  209–286, Example 2.12 and equation (2.29) for the method with a constant generator and
  equations (2.31) and (2.32) for its defect as an integral, and Theorem 2.14 for its global
  error for an analytic semigroup with constant steps.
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

/-- The variation-of-constants integrand of a frozen vector `w` is interval integrable on every
step `[t, t + h]` inside `[a, c]`. -/
private theorem intervalIntegrable_smul_apply_frozen (hU : IsEvolutionFamily U)
    (hb : IntervalIntegrable b volume a c) (hat : a ≤ t) (hh : 0 ≤ h) (hc : t + h ≤ c) (w : E) :
    IntervalIntegrable (fun r ↦ b r • U (t + h) r w) volume t (t + h) := by
  have hth : t ≤ t + h := le_add_of_nonneg_right hh
  refine hU.intervalIntegrable_smul_apply_const (hb.mono_set ?_) hth w
  rw [uIcc_of_le (hat.trans (hth.trans hc)), uIcc_of_le hth]
  exact Icc_subset_Icc hat hc

/-- Along a mild solution, the variation-of-constants integrand of the change of the
nonlinearity from a frozen value `F t u` is interval integrable on every step `[t, t + h]` inside
`[a, c]`. -/
private theorem intervalIntegrable_smul_apply_sub (hU : IsEvolutionFamily U)
    (hx : IsMildSolutionOn U b F x a c) (hb : IntervalIntegrable b volume a c) (hat : a ≤ t)
    (hh : 0 ≤ h) (hc : t + h ≤ c) (u : E) :
    IntervalIntegrable (fun r ↦ b r • U (t + h) r (F r (x r) - F t u)) volume t (t + h) := by
  simpa only [map_sub, smul_sub] using
    (hx.intervalIntegrable hat (le_add_of_nonneg_right hh) hc).sub
      (intervalIntegrable_smul_apply_frozen hU hb hat hh hc (F t u))

/-- **The error of one step.** Along a mild solution `x` on `[a, c]` with an integrable weight,
the error of the exponential Euler step from an arbitrary state `u` at time `t` with step
`[t, t + h] ⊆ [a, c]` is the propagated initial error plus the variation-of-constants integral of
the change `F r (x r) - F t u` of the nonlinearity:
`x (t + h) - expEulerStep U b F t u h =
U (t + h) t (x t - u) + ∫ r in t..t + h, b r • U (t + h) r (F r (x r) - F t u)`. -/
theorem sub_expEulerStep_eq (hU : IsEvolutionFamily U) (hx : IsMildSolutionOn U b F x a c)
    (hb : IntervalIntegrable b volume a c) (hat : a ≤ t) (hh : 0 ≤ h) (hc : t + h ≤ c) (u : E) :
    x (t + h) - expEulerStep U b F t u h =
      U (t + h) t (x t - u) + ∫ r in t..t + h, b r • U (t + h) r (F r (x r) - F t u) := by
  have hth : t ≤ t + h := le_add_of_nonneg_right hh
  simp_rw [map_sub, smul_sub]
  rw [integral_sub (hx.intervalIntegrable hat hth hc)
      (intervalIntegrable_smul_apply_frozen hU hb hat hh hc (F t u)), expEulerStep_def,
    hx.eq_add_integral hat hth hc]
  abel

/-- **The defect as an integral.** Along a mild solution `x` on `[a, c]` with an integrable
weight, the defect of the exponential Euler method on a step `[t, t + h] ⊆ [a, c]` is the
variation-of-constants integral of the change `F r (x r) - F t (x t)` of the nonlinearity along
the solution since the start of the step. -/
theorem oneStepDefect_expEulerIncrement_eq_integral (hU : IsEvolutionFamily U)
    (hx : IsMildSolutionOn U b F x a c) (hb : IntervalIntegrable b volume a c) (hat : a ≤ t)
    (hh : 0 ≤ h) (hc : t + h ≤ c) :
    oneStepDefect (expEulerIncrement U b F) x t h =
      ∫ r in t..t + h, b r • U (t + h) r (F r (x r) - F t (x t)) := by
  rw [hU.oneStepDefect_expEulerIncrement, hx.sub_expEulerStep_eq hU hb hat hh hc, sub_self,
    map_zero, zero_add]

/-- The integral of the affine function `r ↦ K (r - s) + D` over `[s, s + d]`. -/
private theorem integral_mul_sub_add (K D s d : ℝ) :
    ∫ r in s..s + d, (K * (r - s) + D) = K * d ^ 2 / 2 + D * d := by
  rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun r : ℝ ↦ K * (r - s)).intervalIntegrable _ _)
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun r ↦ r),
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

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
  have hlip : ∀ r ∈ Icc t (t + h), ‖F r (x r) - F t (x t)‖ ≤ M₂ * (r - t) := fun r hr ↦ by
    simpa [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr.1)] using
      hg.dist_le_mul r (hIcc hr) t (hIcc ⟨le_rfl, hth⟩)
  have hint : ∫ r in t..t + h, M₂ * (r - t) = M₂ * h ^ 2 / 2 := by
    simpa using integral_mul_sub_add M₂ 0 t h
  rw [hx.oneStepDefect_expEulerIncrement_eq_integral hU hb hat hh hc]
  refine (hgb.norm_integral_smul_apply_le hω hth le_rfl (fun r hr ↦ hB r (hIcc hr)) hlip
    ((by fun_prop : Continuous fun r : ℝ ↦ M₂ * (r - t)).intervalIntegrable _ _)).trans_eq ?_
  rw [hint, add_sub_cancel_left]
  ring

/-! ### The global error -/

/-- **The unrolled global error.** Let `Y` follow the exponential Euler steps on the mesh. By the
discrete variation-of-constants formula, the error after `n` steps is at most the propagated
initial error plus the propagated local contributions of the steps: the defect of the step, and
the Lipschitz deviation of the nonlinearity at the numerical state. -/
private theorem norm_sub_le_sum {M ω B : ℝ} {L M₂ : ℝ≥0}
    (hU : IsEvolutionFamily U) (hgb : HasGrowthBound U M ω) (hω : 0 ≤ ω)
    (hx : IsMildSolutionOn U b F x a c) (hb : IntervalIntegrable b volume a c)
    (hB : ∀ r ∈ Icc a c, |b r| ≤ B) (hF : ∀ r ∈ Icc a c, LipschitzWith L (F r))
    (hg : LipschitzOnWith M₂ (fun r ↦ F r (x r)) (Icc a c))
    {h : ℕ → ℝ} {N : ℕ} (hh : ∀ k < N, 0 ≤ h k) (hN : meshNode a h N ≤ c) {Y : ℕ → E}
    (hY : ∀ k < N, Y (k + 1) = expEulerStep U b F (meshNode a h k) (Y k) (h k))
    {n : ℕ} (hn : n ≤ N) :
    ‖x (meshNode a h n) - Y n‖ ≤
      M * Real.exp (ω * (meshNode a h n - a)) * ‖x a - Y 0‖ +
        ∑ k ∈ Finset.range n, B * M * Real.exp (ω * (meshNode a h n - meshNode a h k)) *
          (M₂ * h k ^ 2 / 2 + L * ‖x (meshNode a h k) - Y k‖ * h k) := by
  have := hx.completeSpace
  have hmem : ∀ k ≤ N, meshNode a h k ∈ Icc a c := fun k hk ↦ meshNode_mem_Icc hh hN hk
  rw [hU.eq_apply_add_sum ((monotoneOn_meshNode hh).mono (Iic_subset_Iic.2 hn))
    (fun k ↦ x (meshNode a h k) - Y k), meshNode_zero]
  refine (norm_add_le _ _).trans (add_le_add (hgb.norm_apply_le (hmem n hn).1 _)
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)))
  -- The `k`-th term is the step `[t_k, t_k + h k]`, propagated to `t_n`.
  have hkn : k < n := Finset.mem_range.1 hk
  have hkN : k < N := hkn.trans_le hn
  have hak := (hmem k hkN.le).1
  have hck : meshNode a h k + h k ≤ c := by simpa using (hmem (k + 1) hkN).2
  have htn : meshNode a h k + h k ≤ meshNode a h n := by
    simpa using monotoneOn_meshNode hh (mem_Iic.2 hkN) (mem_Iic.2 hn) hkn
  have hIcc : Icc (meshNode a h k) (meshNode a h k + h k) ⊆ Icc a c := Icc_subset_Icc hak hck
  have hdev : ∀ r ∈ Icc (meshNode a h k) (meshNode a h k + h k),
      ‖F r (x r) - F (meshNode a h k) (Y k)‖ ≤
        M₂ * (r - meshNode a h k) + L * ‖x (meshNode a h k) - Y k‖ := fun r hr ↦ by
    have h₁ : ‖F r (x r) - F (meshNode a h k) (x (meshNode a h k))‖ ≤
        M₂ * (r - meshNode a h k) := by
      simpa [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr.1)] using
        hg.dist_le_mul r (hIcc hr) _ (hmem k hkN.le)
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add h₁ ((hF _ (hmem k hkN.le)).norm_sub_le _ _))
  have hstep := hx.sub_expEulerStep_eq hU hb hak (hh k hkN) hck (Y k)
  rw [← hY k hkN, ← meshNode_succ] at hstep
  have hint := intervalIntegrable_smul_apply_sub hU hx hb hak (hh k hkN) hck (Y k)
  rw [← meshNode_succ] at hint htn
  rw [hstep, add_sub_cancel_left, hU.apply_integral_smul_apply
    (by simpa using hh k hkN) htn hint, meshNode_succ]
  refine (hgb.norm_integral_smul_apply_le hω (le_add_of_nonneg_right (hh k hkN))
    (by simpa using htn) (fun r hr ↦ hB r (hIcc hr)) hdev
    ((by fun_prop : Continuous fun r : ℝ ↦
      M₂ * (r - meshNode a h k) + L * ‖x (meshNode a h k) - Y k‖).intervalIntegrable _ _)).trans_eq
    ?_
  rw [integral_mul_sub_add]

/-- The weighted errors `η k = exp (-ω (t_k - a)) ‖x t_k - Y k‖` of the exponential Euler method
satisfy the summed inequality
`η k ≤ M ‖x a - Y 0‖ + ∑ j < k, (B M M₂ hmax / 2) h j + M B L ∑ j < k, h j η j`. -/
private theorem exp_neg_mul_norm_sub_le {M ω B hmax : ℝ} {L M₂ : ℝ≥0}
    (hU : IsEvolutionFamily U) (hgb : HasGrowthBound U M ω) (hω : 0 ≤ ω)
    (hx : IsMildSolutionOn U b F x a c) (hb : IntervalIntegrable b volume a c)
    (hB : ∀ r ∈ Icc a c, |b r| ≤ B) (hF : ∀ r ∈ Icc a c, LipschitzWith L (F r))
    (hg : LipschitzOnWith M₂ (fun r ↦ F r (x r)) (Icc a c))
    {h : ℕ → ℝ} {N : ℕ} (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax) (hN : meshNode a h N ≤ c)
    {Y : ℕ → E} (hY : ∀ k < N, Y (k + 1) = expEulerStep U b F (meshNode a h k) (Y k) (h k))
    {k : ℕ} (hk : k ≤ N) :
    Real.exp (-(ω * (meshNode a h k - a))) * ‖x (meshNode a h k) - Y k‖ ≤
      M * ‖x a - Y 0‖ + ∑ j ∈ Finset.range k, B * M * M₂ * hmax / 2 * h j +
        M * B * L * ∑ j ∈ Finset.range k,
          h j * (Real.exp (-(ω * (meshNode a h j - a))) * ‖x (meshNode a h j) - Y j‖) := by
  have hh0 : ∀ j < N, 0 ≤ h j := fun j hj ↦ (hh j hj).1
  have hB0 : 0 ≤ B := (abs_nonneg _).trans
    (hB a ⟨le_rfl, (self_le_meshNode hh0 le_rfl).trans hN⟩)
  have hM := hgb.nonneg
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_sum hU hgb hω hx hb hB hF hg hh0 hN hY hk)
    (Real.exp_pos (-(ω * (meshNode a h k - a)))).le).trans ?_
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  gcongr ?_ + ∑ j ∈ Finset.range k, ?_ with j hj
  · rw [show Real.exp (-(ω * (meshNode a h k - a))) *
        (M * Real.exp (ω * (meshNode a h k - a)) * ‖x a - Y 0‖) =
          M * (Real.exp (-(ω * (meshNode a h k - a)) + ω * (meshNode a h k - a)) * ‖x a - Y 0‖) by
        rw [Real.exp_add]; ring, neg_add_cancel, Real.exp_zero, one_mul]
  · have hjN : j < N := (Finset.mem_range.1 hj).trans_le hk
    -- Move the weight `exp (-ω (t_k - a))` onto the `j`-th node.
    have hexp : Real.exp (-(ω * (meshNode a h k - a))) *
        Real.exp (ω * (meshNode a h k - meshNode a h j)) =
          Real.exp (-(ω * (meshNode a h j - a))) := by
      rw [← Real.exp_add]
      ring_nf
    have hexp1 : Real.exp (-(ω * (meshNode a h j - a))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hω
        (sub_nonneg.2 (self_le_meshNode hh0 hjN.le))))
    have hsq : h j ^ 2 ≤ hmax * h j := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hh j hjN).2 (hh0 j hjN)
    calc Real.exp (-(ω * (meshNode a h k - a))) *
          (B * M * Real.exp (ω * (meshNode a h k - meshNode a h j)) *
            (M₂ * h j ^ 2 / 2 + L * ‖x (meshNode a h j) - Y j‖ * h j))
        = B * M * M₂ / 2 * Real.exp (-(ω * (meshNode a h j - a))) * h j ^ 2 +
            M * B * L * (h j * (Real.exp (-(ω * (meshNode a h j - a))) *
              ‖x (meshNode a h j) - Y j‖)) := by
          rw [← hexp]
          ring
      _ ≤ B * M * M₂ / 2 * 1 * (hmax * h j) +
            M * B * L * (h j * (Real.exp (-(ω * (meshNode a h j - a))) *
              ‖x (meshNode a h j) - Y j‖)) := by
          gcongr
      _ = _ := by ring

/-- **The global error of the exponential Euler method.** Let `U` be an evolution family with
growth bound `(M, ω)`, `ω ≥ 0`, let the weight `b` be integrable with `|b| ≤ B` on `[a, c]`, let
`F r` be `L`-Lipschitz for `r ∈ [a, c]`, and let `x` be a mild solution on `[a, c]` along which
`r ↦ F r (x r)` is `M₂`-Lipschitz. On every mesh with first node `a`, steps `0 ≤ h k ≤ hmax` for
`k < N` and last node `t_N ≤ c`, the exponential Euler method started at `y₀` satisfies, for
`n ≤ N`,
`‖x t_n - Y n‖ ≤ M exp ((ω + M B L) (t_n - a)) (‖x a - y₀‖ + B M₂ hmax (t_n - a) / 2)`.
The constants depend on the growth bound of `U` and not on the size of its generator. -/
theorem norm_sub_oneStepSeq_expEulerIncrement_le {M ω B hmax : ℝ} {L M₂ : ℝ≥0}
    (hU : IsEvolutionFamily U) (hgb : HasGrowthBound U M ω) (hω : 0 ≤ ω)
    (hx : IsMildSolutionOn U b F x a c) (hb : IntervalIntegrable b volume a c)
    (hB : ∀ r ∈ Icc a c, |b r| ≤ B) (hF : ∀ r ∈ Icc a c, LipschitzWith L (F r))
    (hg : LipschitzOnWith M₂ (fun r ↦ F r (x r)) (Icc a c))
    {h : ℕ → ℝ} {N : ℕ} (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax) (hN : meshNode a h N ≤ c)
    (y₀ : E) {n : ℕ} (hn : n ≤ N) :
    ‖x (meshNode a h n) - oneStepSeq (expEulerIncrement U b F) a h y₀ n‖ ≤
      M * Real.exp ((ω + M * B * L) * (meshNode a h n - a)) *
        (‖x a - y₀‖ + B * M₂ * hmax * (meshNode a h n - a) / 2) := by
  set Y := oneStepSeq (expEulerIncrement U b F) a h y₀
  have hY : ∀ k < N, Y (k + 1) = expEulerStep U b F (meshNode a h k) (Y k) (h k) :=
    fun k _ ↦ hU.oneStepSeq_expEulerIncrement_succ a h y₀ k
  have hY0 : Y 0 = y₀ := oneStepSeq_zero _ a h y₀
  have hh0 : ∀ k < N, 0 ≤ h k := fun k hk ↦ (hh k hk).1
  have hB0 : 0 ≤ B := (abs_nonneg _).trans
    (hB a ⟨le_rfl, (self_le_meshNode hh0 le_rfl).trans hN⟩)
  have hM := hgb.nonneg
  -- The terms `(B M M₂ hmax / 2) h j` of the defects are nonnegative.
  have hD : ∀ j < N, 0 ≤ B * M * M₂ * hmax / 2 * h j := fun j hj ↦ by
    have : 0 ≤ hmax * h j := mul_nonneg ((hh j hj).1.trans (hh j hj).2) (hh j hj).1
    have : 0 ≤ B * M * M₂ := by positivity
    nlinarith
  -- Discrete Grönwall for the weighted errors `exp (-ω (t_k - a)) ‖x t_k - Y k‖`.
  have hgron := le_mul_exp_of_le_add_mul_sum
    (η := fun k ↦ Real.exp (-(ω * (meshNode a h k - a))) * ‖x (meshNode a h k) - Y k‖)
    (C := M * ‖x a - y₀‖ + ∑ j ∈ Finset.range n, B * M * M₂ * hmax / 2 * h j)
    (add_nonneg (by positivity) (Finset.sum_nonneg fun j hj ↦
      hD j ((Finset.mem_range.1 hj).trans_le hn)))
    (by positivity : 0 ≤ M * B * L) (fun k hk ↦ hh0 k (hk.trans_le hn)) fun k hk ↦ by
      refine (exp_neg_mul_norm_sub_le hU hgb hω hx hb hB hF hg hh hN hY (hk.trans hn)).trans ?_
      rw [hY0]
      exact add_le_add_left (add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.2 hk) fun j hj _ ↦ hD j ((Finset.mem_range.1 hj).trans_le hn))
          _) _
  rw [← Finset.mul_sum, ← meshNode_sub_self a h n] at hgron
  -- Undo the weight.
  have hw := mul_le_mul_of_nonneg_left hgron (Real.exp_pos (ω * (meshNode a h n - a))).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hw
  refine hw.trans_eq ?_
  rw [show (ω + M * B * L) * (meshNode a h n - a) =
    ω * (meshNode a h n - a) + M * B * L * (meshNode a h n - a) by ring, Real.exp_add]
  ring

end IsMildSolutionOn

end TauCeti.ExponentialIntegrators
