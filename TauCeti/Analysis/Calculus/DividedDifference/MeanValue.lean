/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DividedDifference.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Spline.BSpline.Integral
import TauCeti.Analysis.Spline.BSpline.PeanoKernel
import TauCeti.Order.Fin.Basic
import TauCeti.Order.Fin.Clamp

/-!
# The mean value theorem and continuity in the nodes for divided differences

On nondecreasing real nodes `x₀ ≤ ⋯ ≤ xₙ`, possibly repeated, the divided difference of a function
of class `C^n` is a normalized derivative at an intermediate point,
`[x₀, …, xₙ] f = f⁽ⁿ⁾(ξ) / n!` with `ξ ∈ [x₀, xₙ]`. It is also a continuous function of the
nodes. In particular the value `f⁽ⁿ⁾(c) / n!` on a single repeated node `c`, which is part of the
definition of `TauCeti.dividedDifference`, is the limit of the values on distinct nodes tending
to `c`, so identities between divided differences pass from distinct to repeated nodes.

For `x₀ < xₙ` the mean value theorem is the first mean value theorem for integrals applied to the
Peano kernel formula `Monotone.dividedDifference_eq_integral_bSpline`: the kernel is a B-spline,
which is nonnegative and has integral `(xₙ - x₀) / n` (`Monotone.integral_bSpline`). Continuity
at a tuple with `x₀ < xₙ` follows from the recurrence by induction, and at a repeated node from
the mean value theorem.

The hypotheses matter. The function `f` has to be smooth on all of `[x₀, xₙ]` in the mean value
theorem: the indicator function of `[3/2, ∞)` is smooth near the nodes `0, 3` and has the divided
difference `1/3` there, while its derivative, with the convention that it is `0` where it does not
exist, vanishes everywhere. Continuity needs smoothness only near the nodes themselves, but it
fails off the nondecreasing tuples: for `f y = y³` the divided difference is `0` on the nodes
`(0, 1, 0)`, where the definition takes the derivative branch, and `1 + ε` on the nodes
`(0, 1, ε)`.

## Main results

* `TauCeti.exists_dividedDifference_eq_iteratedDeriv`: the mean value theorem for divided
  differences.
* `ContDiffAt.tendsto_dividedDifference_nhdsWithin_const`: if `f` is of class `C^n` at `c`, the
  divided differences on nondecreasing nodes tend to `f⁽ⁿ⁾(c) / n!` as the nodes tend to `c`.
* `TauCeti.continuousOn_dividedDifference`: the divided difference of a function of class `C^n` on
  an open set `U` is continuous on the nondecreasing tuples of `n + 1` nodes in `U`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften 303, Springer (1993), Chapter 4, §7, p. 120: properties (e), (7.4), and (f).
* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press (2007),
  Theorem 2.51, (2.93), p. 47.
-/

public section

open Set Filter Topology

namespace TauCeti

/-- **The mean value theorem for divided differences.** If `f` is of class `C^n` on an open set
containing `[x₀, xₙ]`, then on the nondecreasing nodes `x₀ ≤ ⋯ ≤ xₙ` the divided difference of `f`
is `f⁽ⁿ⁾(ξ) / n!` for some `ξ ∈ [x₀, xₙ]`. -/
theorem exists_dividedDifference_eq_iteratedDeriv (f : ℝ → ℝ) (n : ℕ) {x : Fin (n + 1) → ℝ}
    (hx : Monotone x) {U : Set ℝ} (hU : IsOpen U) (hxU : Icc (x 0) (x (Fin.last n)) ⊆ U)
    (hf : ContDiffOn ℝ n f U) :
    ∃ ξ ∈ Icc (x 0) (x (Fin.last n)),
      dividedDifference f n x = iteratedDeriv n f ξ / n.factorial := by
  rcases (hx (Fin.zero_le (Fin.last n))).eq_or_lt with h | h
  · exact ⟨x 0, left_mem_Icc.2 h.le, dividedDifference_of_last_eq f h.symm⟩
  obtain _ | n := n
  · exact absurd h (lt_irrefl _)
  -- Extend the nodes to a nondecreasing knot sequence `t`, constant from the last node on.
  set t : ℕ → ℝ := fun i ↦ x (Fin.clamp i (n + 1))
  have ht : Monotone t := hx.comp Fin.clamp_monotone
  have htx : (fun j : Fin (n + 2) ↦ t (0 + j)) = x := by
    funext j
    simp only [t, zero_add, Fin.clamp_val_self]
  have h0 : t 0 = x 0 := congrArg x (Fin.clamp_val_self (0 : Fin (n + 2)))
  have hl : t (0 + n + 1) = x (Fin.last (n + 1)) := by
    simp only [t, zero_add]
    exact congrArg x (Fin.clamp_val_self (Fin.last (n + 1)))
  rw [← h0, ← hl] at h hxU ⊢
  have hc : ContinuousOn (iteratedDeriv (n + 1) f) (uIcc (t 0) (t (0 + n + 1))) := by
    rw [uIcc_of_le h.le]
    exact ((hf.of_le (by simp)).iteratedDeriv_of_isOpen (m := 0) hU).continuousOn.mono hxU
  obtain ⟨ξ, hξ, hint⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg
    (μ := MeasureTheory.volume) hc (integrable_bSpline t n 0).intervalIntegrable
    fun y _ ↦ bSpline_nonneg ht n 0 y
  -- The B-spline vanishes outside its knot span, so its integral over the span is its mass.
  have hmass : ∫ y in t 0..t (0 + n + 1), bSpline t n 0 y =
      (t (0 + n + 1) - t 0) / (n + 1) := by
    rw [← ht.integral_bSpline n 0, intervalIntegral.integral_of_le h.le,
      ← MeasureTheory.integral_Ico_eq_integral_Ioc,
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        fun _ hy ↦ bSpline_eq_zero_of_notMem ht n 0 hy]
  refine ⟨ξ, uIcc_of_le h.le ▸ hξ, ?_⟩
  have hd := ht.dividedDifference_eq_integral_bSpline n 0 h f hU hxU (by exact_mod_cast hf)
  rw [htx, hint, hmass] at hd
  rw [hd, Nat.factorial_succ]
  push_cast
  field_simp [sub_ne_zero.2 h.ne']

/-- **Coalescing nodes.** If `f` is of class `C^n` at `c`, the divided differences of `f` on
nondecreasing nodes `x₀ ≤ ⋯ ≤ xₙ` tend to `f⁽ⁿ⁾(c) / n!` as all the nodes tend to `c`. -/
theorem _root_.ContDiffAt.tendsto_dividedDifference_nhdsWithin_const {f : ℝ → ℝ} {n : ℕ} {c : ℝ}
    (hf : ContDiffAt ℝ n f c) :
    Tendsto (dividedDifference f n) (𝓝[{x | Monotone x}] fun _ ↦ c)
      (𝓝 (iteratedDeriv n f c / n.factorial)) := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨U, hUu, hU, hcU⟩ := mem_nhds_iff.1 hu
  replace hfu := hfu.mono hUu
  have hc : ContinuousAt (fun y ↦ iteratedDeriv n f y / n.factorial) c :=
    (((hfu.of_le (by simp)).iteratedDeriv_of_isOpen (m := 0) hU).continuousOn.continuousAt
      (hU.mem_nhds hcU)).div_const _
  refine tendsto_def.2 fun V hV ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds hcU) (hc hV))
  have hnear : ∀ᶠ y : Fin (n + 1) → ℝ in 𝓝 fun _ ↦ c, ∀ i, y i ∈ Metric.ball c δ :=
    eventually_all.2 fun i ↦ (continuous_apply i).continuousAt.eventually_mem
      (Metric.ball_mem_nhds _ hδ)
  filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with y hy hyδ
  -- The intermediate point of the mean value theorem lies in the ball with the nodes.
  have hsub : Icc (y 0) (y (Fin.last n)) ⊆ Metric.ball c δ :=
    (convex_ball _ _).ordConnected.out (hyδ _) (hyδ _)
  obtain ⟨ξ, hξ, hyξ⟩ := exists_dividedDifference_eq_iteratedDeriv f n hy hU
    (fun z hz ↦ (hball (hsub hz)).1) hfu
  rw [mem_preimage, hyξ]
  exact (hball (hsub hξ)).2

/-- **Continuity of divided differences in the nodes.** For `f` of class `C^n` on an open set `U`,
the divided difference of `f` is continuous on the nondecreasing tuples of `n + 1` nodes in `U`.
The nodes may repeat, and they may lie in different components of `U`. -/
theorem continuousOn_dividedDifference (f : ℝ → ℝ) (n : ℕ) {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ n f U) :
    ContinuousOn (dividedDifference f n) {x | Monotone x ∧ ∀ i, x i ∈ U} := by
  induction n with
  | zero =>
    simp_rw [funext (dividedDifference_zero f)]
    exact hf.continuousOn.comp (by fun_prop) fun x hx ↦ hx.2 0
  | succ n ih =>
    intro x hx
    by_cases h : x 0 = x (Fin.last (n + 1))
    · -- All the nodes agree.
      have hxc : x = fun _ ↦ x 0 := funext (hx.1.eq_apply_zero_of_zero_eq_last h)
      rw [ContinuousWithinAt, dividedDifference_succ_of_eq f h, hxc]
      exact (hf.contDiffAt (hU.mem_nhds (hx.2 0))).tendsto_dividedDifference_nhdsWithin_const
        |>.mono_left (nhdsWithin_mono _ fun _ hy ↦ hy.1)
    · -- The outer nodes differ, also nearby: the recurrence.
      have ih' := ih (hf.of_le (by exact_mod_cast n.le_succ))
      have htail : ContinuousOn (fun y : Fin (n + 2) → ℝ ↦ dividedDifference f n (Fin.tail y))
          {y | Monotone y ∧ ∀ i, y i ∈ U} :=
        ih'.comp (by fun_prop) fun _ hy ↦
          ⟨hy.1.comp Fin.strictMono_succ.monotone, fun _ ↦ hy.2 _⟩
      have hinit : ContinuousOn (fun y : Fin (n + 2) → ℝ ↦ dividedDifference f n (Fin.init y))
          {y | Monotone y ∧ ∀ i, y i ∈ U} :=
        ih'.comp (by fun_prop) fun _ hy ↦
          ⟨hy.1.comp Fin.strictMono_castSucc.monotone, fun _ ↦ hy.2 _⟩
      have hne : ∀ᶠ y : Fin (n + 2) → ℝ in 𝓝 x, y 0 ≠ y (Fin.last (n + 1)) :=
        (isOpen_ne_fun (continuous_apply 0) (continuous_apply (Fin.last (n + 1)))).mem_nhds h
      refine (((htail x hx).sub (hinit x hx)).div
        (by fun_prop : ContinuousWithinAt (fun y : Fin (n + 2) → ℝ ↦
          y (Fin.last (n + 1)) - y 0) _ x)
        (sub_ne_zero.2 (Ne.symm h))).congr_of_eventuallyEq ?_ (dividedDifference_succ_of_ne f h)
      filter_upwards [hne.filter_mono nhdsWithin_le_nhds] with y hy
      exact dividedDifference_succ_of_ne f hy

end TauCeti
