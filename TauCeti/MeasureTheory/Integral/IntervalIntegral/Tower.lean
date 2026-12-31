/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.SlidingWindow

/-!
# Integrability of intermediate derivatives on the line

If a function on the real line and its derivative of order `n` are integrable, then so are all the
derivatives in between. The derivatives are given as a tower `h 0, h 1, …, h n` in which each member
is a primitive of the next one, `∫ t in a..b, h (k + 1) t = h k b - h k a`. This is the form in
which the statement applies when `h (n - 1)` is only locally absolutely continuous, and `h n` is its
derivative almost everywhere.

The mean of `h k` over the window `[t, t + 1]` is `h (k - 1) (t + 1) - h (k - 1) t`, and it differs
from `h k t` by at most the integral of `‖h (k + 1)‖` over the window. Both are integrable functions
of `t` when `h (k - 1)` and `h (k + 1)` are integrable.

## Main results

* `TauCeti.integrable_of_forall_integral_eq_sub`: the integrability of the whole tower.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a tower of successive primitives whose last member is integrable, the members before it are
continuous. -/
private theorem continuous_of_forall_integral_eq_sub {h : ℕ → ℝ → E} {n : ℕ}
    (hsub : ∀ k < n, ∀ a b, ∫ t in a..b, h (k + 1) t = h k b - h k a)
    (hn : Integrable (h n)) {k : ℕ} (hk : k < n) : Continuous (h k) := by
  have hstep {k : ℕ} (hk : k < n) (hi : ∀ a b, IntervalIntegrable (h (k + 1)) volume a b) :
      Continuous (h k) := by
    have he : h k = fun b ↦ h k 0 + ∫ t in (0 : ℝ)..b, h (k + 1) t := by
      funext b
      rw [hsub k hk, add_sub_cancel]
    rw [he]
    exact continuous_const.add (intervalIntegral.continuous_primitive hi 0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
  induction m generalizing k with
  | zero => exact hstep hk fun _ _ ↦ hn.intervalIntegrable
  | succ m ih =>
    refine hstep hk fun _ _ ↦ Continuous.intervalIntegrable ?_ _ _
    have he : k + (m + 1) + 1 = k + 1 + m + 1 := by omega
    exact ih (k := k + 1) (he ▸ hsub) (he ▸ hn) (by omega) (fun hk hi ↦ hstep (by omega) hi)

/-- If `u` is a continuous primitive of an integrable function `v`, then the mean of `u` over the
window `[t, t + 1]` differs from `u t` by at most the integral of `‖v‖` over the window. -/
private theorem norm_integral_window_sub_le [CompleteSpace E] {u v : ℝ → E} (hu : Continuous u)
    (huv : ∀ a b, ∫ t in a..b, v t = u b - u a) (hv : Integrable v) (t : ℝ) :
    ‖(∫ r in t..t + 1, u r) - u t‖ ≤ ∫ r in t..t + 1, ‖v r‖ := by
  have he : (∫ r in t..t + 1, u r) - u t = ∫ r in t..t + 1, (u r - u t) := by
    rw [intervalIntegral.integral_sub (hu.intervalIntegrable _ _) (by simp),
      intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
  rw [he]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ∫ r in t..t + 1, ‖v r‖) fun r hr ↦ ?_).trans_eq (by simp)
  rw [uIoc_of_le (by linarith)] at hr
  rw [← huv]
  refine (intervalIntegral.norm_integral_le_integral_norm hr.1.le).trans ?_
  exact intervalIntegral.integral_mono_interval le_rfl hr.1.le hr.2
    (.of_forall fun _ ↦ norm_nonneg _) hv.norm.intervalIntegrable

/-- **Integrability of intermediate derivatives.** Let `h 0, h 1, …, h n` be functions on the real
line such that each of them is a primitive of the next one. If the first and the last are
integrable, then all of them are. -/
theorem integrable_of_forall_integral_eq_sub [CompleteSpace E] {h : ℕ → ℝ → E} {n : ℕ}
    (hsub : ∀ k < n, ∀ a b, ∫ t in a..b, h (k + 1) t = h k b - h k a)
    (h0 : Integrable (h 0)) (hn : Integrable (h n)) {k : ℕ} (hk : k ≤ n) :
    Integrable (h k) := by
  induction n generalizing h k with
  | zero => rwa [Nat.le_zero.1 hk]
  | succ n ih =>
    have hcont {k : ℕ} (hk : k < n + 1) : Continuous (h k) :=
      continuous_of_forall_integral_eq_sub hsub hn hk
    obtain rfl | hk := hk.eq_or_lt
    · exact hn
    suffices hi : Integrable (h n) from
      ih (fun k hk ↦ hsub k (by omega)) h0 hi (Nat.lt_succ_iff.1 hk)
    obtain _ | n := n
    · exact h0
    -- The window means `h n (t + 1) - h n t` of `h (n + 1)` are integrable by induction.
    have hmean : Integrable fun t ↦ h n (t + 1) - h n t := by
      refine ih (h := fun k t ↦ h k (t + 1) - h k t) (fun k hk a b ↦ ?_)
        ((h0.comp_add_right 1).sub h0) ?_ n.le_succ
      · have hc := hcont (k := k + 1) (by omega)
        rw [intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) _ _) (hc.intervalIntegrable _ _),
          intervalIntegral.integral_comp_add_right (h (k + 1)), hsub k (by omega),
          hsub k (by omega)]
        abel
      · simpa only [hsub (n + 1) (by omega)] using hn.intervalIntegral_add 1
    -- They differ from `h (n + 1)` by at most the window integrals of `‖h (n + 2)‖`.
    have hc := hcont (k := n + 1) (by omega)
    refine (hmean.norm.add (hn.norm.intervalIntegral_add 1)).mono' hc.aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    have hdiff := norm_integral_window_sub_le hc (hsub (n + 1) (by omega)) hn t
    rw [hsub n (by omega)] at hdiff
    calc ‖h (n + 1) t‖ = ‖(h n (t + 1) - h n t) - (h n (t + 1) - h n t - h (n + 1) t)‖ := by
          rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (by simpa using hdiff)

end TauCeti
