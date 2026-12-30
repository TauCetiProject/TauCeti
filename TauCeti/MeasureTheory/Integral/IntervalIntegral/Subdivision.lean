/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Topology.Order.LocalMonotone

/-!
# Integrated inequalities from inequalities on subintervals

Let `f` be a real function on an interval `[a, b]`, not assumed continuous or measurable. An
inequality between the values of `f` at any two points of `[a, b]` can be improved by summing it
over fine subdivisions of `[a, b]`.

* `TauCeti.intervalIntegral.le_add_integral_mul_of_forall_le`: if
  `f s ≤ f t + A t ∫_s^t w` for `s < t`, with `A` monotone and `w` integrable, then
  `f a ≤ f b + ∫_a^b A w`. The coefficient `A t` is the value of `A` at the right end. On a
  subinterval `[s, t]` the error is at most `(A t - A s) ∫_s^t |w|`, and the sum of these errors
  over a subdivision tends to `0` with the mesh. In the proof the summation over a subdivision is
  replaced by `TauCeti.monotoneOn_Icc_of_eventually_le`: for `ε > 0`, the function
  `t ↦ f t + ∫_a^t A w + ε A t` does not decrease between nearby points, so it is monotone.
-/

public section

open Filter MeasureTheory Set

namespace TauCeti

/-- If `A` is monotone on `[s, t]`, then `A t ∫_s^t w` exceeds `∫_s^t A w` by at most
`(A t - A s) ∫_s^t |w|`. -/
private theorem mul_integral_le_integral_mul_add {A w : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hA : MonotoneOn A (uIcc s t)) (hw : IntervalIntegrable w volume s t) :
    A t * ∫ u in s..t, w u ≤
      (∫ u in s..t, A u * w u) + (A t - A s) * ∫ u in s..t, |w u| := by
  have hAw := hA.intervalIntegrable_mul hw
  have hle : (∫ u in s..t, A t * w u - A u * w u) ≤ ∫ u in s..t, (A t - A s) * |w u| := by
    rw [uIcc_of_le hst] at hA
    refine _root_.intervalIntegral.integral_mono_on hst ((hw.const_mul _).sub hAw)
      (hw.abs.const_mul _) fun u hu ↦ ?_
    rw [← sub_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hA hu ⟨hst, le_rfl⟩ hu.2))]
    gcongr
    exact hA ⟨le_rfl, hst⟩ hu hu.1
  rw [_root_.intervalIntegral.integral_sub (hw.const_mul _) hAw,
    _root_.intervalIntegral.integral_const_mul,
    _root_.intervalIntegral.integral_const_mul] at hle
  linarith

/-- **Integrating an inequality on subintervals.** If `A` is monotone on `[a, b]`, `w` is integrable
there, and `f s ≤ f t + A t ∫_s^t w` for all `s < t` in `[a, b]`, then `f a ≤ f b + ∫_a^b A w`. -/
theorem intervalIntegral.le_add_integral_mul_of_forall_le {f A w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA : MonotoneOn A (Icc a b)) (hw : IntervalIntegrable w volume a b)
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → f s ≤ f t + A t * ∫ u in s..t, w u) :
    f a ≤ f b + ∫ u in a..b, A u * w u := by
  rw [← uIcc_of_le hab] at hA
  have hAw := hA.intervalIntegrable_mul hw
  have hsub {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : uIcc s t ⊆ uIcc a b := by
    rw [uIcc_of_le hab]
    exact OrdConnected.uIcc_subset ordConnected_Icc hs ht
  -- The error on one interval.
  have hstep {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s < t) :
      f s ≤ f t + (∫ u in s..t, A u * w u) + (A t - A s) * ∫ u in s..t, |w u| := by
    linarith [h s hs t ht hst, mul_integral_le_integral_mul_add hst.le (hA.mono (hsub hs ht))
      (hw.mono_set (hsub hs ht))]
  -- For `ε > 0`, `g = f + ∫_a A w + ε A` does not decrease on intervals so short that the integral
  -- of `|w|` over them is at most `ε`. Hence `g` is monotone.
  have key (ε : ℝ) (hε : 0 < ε) :
      f a ≤ f b + (∫ u in a..b, A u * w u) + ε * (A b - A a) := by
    have hcont : ContinuousOn (fun t ↦ ∫ u in a..t, |w u|) (uIcc a b) :=
      _root_.intervalIntegral.continuousOn_primitive_interval' hw.abs left_mem_uIcc
    obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuousOn_iff_le.1
      (isCompact_uIcc.uniformContinuousOn_of_continuous hcont) ε hε
    rw [uIcc_of_le hab] at hδε hA
    have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
    let g : ℝ → ℝ := fun t ↦ f t + (∫ u in a..t, A u * w u) + ε * A t
    have hg {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s < t) (hd : t - s ≤ δ) :
        g s ≤ g t := by
      have h1 := hδε t ht s hs (by rwa [Real.dist_eq, abs_of_pos (sub_pos.2 hst)])
      rw [Real.dist_eq, _root_.intervalIntegral.integral_interval_sub_left
        (hw.abs.mono_set (hsub ha ht)) (hw.abs.mono_set (hsub ha hs))] at h1
      have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1)
        (sub_nonneg.2 (hA hs ht hst.le))
      have h3 := _root_.intervalIntegral.integral_interval_sub_left
        (hAw.mono_set (hsub ha ht)) (hAw.mono_set (hsub ha hs))
      linarith [hstep hs ht hst]
    have := monotoneOn_Icc_of_eventually_le (f := g)
      (fun s hs ↦ by
        filter_upwards [Ioc_mem_nhdsGT hs.2, Ioc_mem_nhdsGT (lt_add_of_pos_right s hδ)] with t h1 h2
        exact hg ⟨hs.1, hs.2.le⟩ ⟨hs.1.trans h1.1.le, h1.2⟩ h1.1 (by linarith [h2.2]))
      (fun t ht ↦ by
        filter_upwards [Ico_mem_nhdsLT ht.1, Ico_mem_nhdsLT (sub_lt_self t hδ)] with s h1 h2
        exact hg ⟨h1.1, h1.2.le.trans ht.2⟩ ⟨ht.1.le, ht.2⟩ h1.2 (by linarith [h2.1]))
      ha ⟨hab, le_rfl⟩ hab
    simp only [g, _root_.intervalIntegral.integral_same] at this
    linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hAab : 0 ≤ A b - A a := sub_nonneg.2 (hA left_mem_uIcc right_mem_uIcc hab)
  have h1 := key (ε / (A b - A a + 1)) (by positivity)
  have h2 : ε / (A b - A a + 1) * (A b - A a) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end TauCeti
