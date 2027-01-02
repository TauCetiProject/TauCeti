/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.LpSeminorm.Exp

/-!
# Differentiating the integral of an exponential minus one

For an essentially bounded integrable function `f`, subtracting one makes
`exp (t * f) - 1` integrable even on a space of infinite measure. Its integral is the
cumulant generating function of a Poisson integral. Each positive-order derivative
introduces the corresponding power of `f` as a weight on the exponential.

Mathlib’s `hasDerivAt_integral_of_dominated_loc_of_deriv_le` justifies differentiation
under the integral at each induction step, with a local bound proportional to `|f|`.
-/

public section

open Filter MeasureTheory Real
open scoped Topology

namespace MeasureTheory.Integrable

/-- All positive-order derivatives of the integral of `exp (t * f) - 1` for an essentially
bounded integrable `f`. No finiteness assumption on the underlying measure is needed. -/
theorem iteratedDeriv_integral_exp_mul_sub_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} {C : ℝ} (hf : Integrable f μ) (hC : ∀ᵐ x ∂μ, |f x| ≤ C)
    {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    iteratedDeriv n (fun u ↦ ∫ x, (exp (u * f x) - 1) ∂μ) t =
      ∫ x, f x ^ n * exp (t * f x) ∂μ := by
  -- Subtract the value at f = 0, so the same formula includes order zero.
  let F (k : ℕ) (u : ℝ) (x : X) := f x ^ k * exp (u * f x) - (0 : ℝ) ^ k
  have hm (k : ℕ) (u : ℝ) : AEStronglyMeasurable (F k u) μ :=
    (by fun_prop : Continuous fun y : ℝ ↦ y ^ k * exp (u * y) - (0 : ℝ) ^ k
      ).comp_aestronglyMeasurable hf.1
  have key (k : ℕ) (u : ℝ) : Integrable (F k u) μ ∧
      iteratedDeriv k (fun v ↦ ∫ x, (exp (v * f x) - 1) ∂μ) u = ∫ x, F k u x ∂μ := by
    induction k generalizing u with
    | zero =>
      have hb : ∀ᵐ x ∂μ, |u * f x| ≤ |u| * C :=
        hC.mono fun x hx ↦ by rw [abs_mul]; gcongr
      simpa [F] using (memLp_one_iff_integrable.mp
        ((memLp_one_iff_integrable.mpr (hf.const_mul u)).exp_sub_one hb))
    | succ k ih =>
      have hs : {v : ℝ | |v| < |u| + 1} ∈ 𝓝 u :=
        (continuous_abs.tendsto u).eventually (gt_mem_nhds (by simp))
      have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := F k) (F' := F (k + 1)) hs (.of_forall (hm k)) (ih u).1 (hm _ u)
        (bound := fun x ↦ |f x| * (C ^ k * exp ((|u| + 1) * C))) (by
          filter_upwards [hC] with x hx
          intro v hv
          have hC₀ := (abs_nonneg _).trans hx
          have : |v| ≤ |u| + 1 := le_of_lt hv
          have hle : v * f x ≤ (|u| + 1) * C := by
            refine (le_abs_self _).trans ?_
            rw [abs_mul]
            gcongr
          simp only [F, zero_pow (Nat.succ_ne_zero k), sub_zero, Real.norm_eq_abs,
            abs_mul, abs_pow, abs_of_pos (exp_pos _), pow_succ', mul_assoc]
          gcongr) (hf.abs.mul_const _) (.of_forall fun x v _ ↦ by
            simpa [F, pow_succ, mul_left_comm, mul_assoc, mul_comm] using
              ((((hasDerivAt_id' v).mul_const (f x)).exp).const_mul (f x ^ k)).sub_const
                ((0 : ℝ) ^ k))
      rw [iteratedDeriv_succ, funext fun v ↦ (ih v).2]
      exact ⟨hd.1, hd.2.deriv⟩
  simpa only [F, zero_pow hn, sub_zero] using (key n t).2

end MeasureTheory.Integrable
