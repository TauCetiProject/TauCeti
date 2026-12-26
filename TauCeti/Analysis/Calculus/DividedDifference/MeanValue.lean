/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DividedDifference.Basic
import Mathlib.MeasureTheory.Integral.MeanValue
import Mathlib.Order.Fin.Clamp
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Spline.BSpline.Integral
import TauCeti.Analysis.Spline.BSpline.PeanoKernel
import TauCeti.Order.Fin.Basic

/-!
# The mean value theorem and continuity in the nodes for divided differences

On nondecreasing real nodes `x₀ ≤ ⋯ ≤ xₙ`, possibly repeated, the divided difference of a function
of class `C^n` is a normalized derivative at an intermediate point,
`[x₀, …, xₙ] f = f⁽ⁿ⁾(ξ) / n!` with `ξ ∈ [x₀, xₙ]`. It is also a continuous function of the
nodes. In particular the value `f⁽ⁿ⁾(c) / n!` on a single repeated node `c`, which is part of the
definition of `TauCeti.dividedDifference`, is the limit of the values on distinct nodes tending
to `c`, so identities between divided differences pass from distinct to repeated nodes.

The hypotheses matter. The function `f` has to be smooth on all of `[x₀, xₙ]` in the mean value
theorem: the indicator function of `[3/2, ∞)` is smooth near the nodes `0, 3` and has the divided
difference `1/3` there, while its derivative, with the convention that it is `0` where it does not
exist, vanishes everywhere. Continuity needs smoothness only near the nodes themselves, but it
fails off the nondecreasing tuples: for `f y = y³` the divided difference is `0` on the nodes
`(0, 1, 0)`, where the definition takes the derivative branch, and `1 + ε` on the nodes
`(0, 1, ε)`.

## Main results

* `TauCeti.exists_dividedDifference_eq_iteratedDeriv`: the mean value theorem for divided
  differences on nondecreasing nodes.
* `ContDiffAt.tendsto_dividedDifference_nhdsWithin_const`: if `f` is of class `C^n` at `c`, the
  divided differences on nondecreasing nodes tend to `f⁽ⁿ⁾(c) / n!` as the nodes tend to `c`.
* `TauCeti.continuousOn_dividedDifference`: the divided difference of a function of class `C^n` on
  an open set `U` is continuous on the nondecreasing tuples of `n + 1` nodes in `U`.

## Implementation notes

If `x₀ = xₙ` the nodes are all equal and the divided difference is `f⁽ⁿ⁾(x₀) / n!` by
definition. Otherwise the Peano-kernel form `Monotone.dividedDifference_eq_integral_bSpline`
writes the divided difference as the integral of `f⁽ⁿ⁾` against the B-spline with knots
`x₀, …, xₙ`, divided by `(n - 1)! (xₙ - x₀)`. The B-spline is nonnegative with integral
`(xₙ - x₀) / n` (`Monotone.integral_bSpline`), so the first mean value theorem for integrals
(`exists_eq_const_mul_setIntegral_of_nonneg`) gives `ξ`. This route needs neither Rolle's
theorem with multiplicities nor the continuity of divided differences in the nodes.

Continuity at a tuple with `x₀ < xₙ` follows from the recurrence by induction, and at a repeated
node from the mean value theorem.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 4,
  §7, properties (e), (7.4) and (f), p. 120.
* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press, 2007,
  Theorem 2.51, (2.93), p. 47.
-/

public section

open Set Filter MeasureTheory Topology

namespace TauCeti

/-- **The mean value theorem for divided differences.** If the nodes `x₀ ≤ ⋯ ≤ xₙ` are
nondecreasing and `f` is of class `C^n` on an open set containing `[x₀, xₙ]`, then
`[x₀, …, xₙ] f = f⁽ⁿ⁾(ξ) / n!` for some `ξ ∈ [x₀, xₙ]`. -/
theorem exists_dividedDifference_eq_iteratedDeriv (f : ℝ → ℝ) (n : ℕ) {x : Fin (n + 1) → ℝ}
    (hx : Monotone x) {U : Set ℝ} (hU : IsOpen U) (hxU : Icc (x 0) (x (Fin.last n)) ⊆ U)
    (hf : ContDiffOn ℝ n f U) :
    ∃ ξ ∈ Icc (x 0) (x (Fin.last n)),
      dividedDifference f n x = iteratedDeriv n f ξ / n.factorial := by
  rcases (hx (Fin.zero_le (Fin.last n))).eq_or_lt with heq | hlt
  · exact ⟨x 0, left_mem_Icc.2 heq.le, dividedDifference_of_last_eq f heq.symm⟩
  rcases n with _ | m
  · rw [Fin.last_zero] at hlt
    exact (lt_irrefl _ hlt).elim
  -- Extend the nodes to a knot sequence that is constant from the index `m + 1` on.
  set t : ℕ → ℝ := fun j => x (Fin.clamp j (m + 1)) with ht_def
  have ht : Monotone t := hx.comp Fin.clamp_monotone
  have htx : (fun j : Fin (m + 2) => t (0 + j)) = x := by
    funext j
    simp only [ht_def, zero_add]
    exact congrArg x (Fin.ext (by simp [Nat.min_eq_left (Nat.lt_succ_iff.1 j.is_lt)]))
  have ht0 : t 0 = x 0 := congrArg x (Fin.ext (by simp))
  have htl : t (0 + m + 1) = x (Fin.last (m + 1)) :=
    congrArg x (Fin.clamp_eq_last _ _ (by omega))
  set a := x 0
  set b := x (Fin.last (m + 1))
  have hpeano := ht.dividedDifference_eq_integral_bSpline m 0 (by rwa [ht0, htl]) f hU
    (by rwa [ht0, htl]) hf
  rw [htx, ht0, htl] at hpeano
  -- The first mean value theorem for the integral against the nonnegative B-spline.
  have hcont : ContinuousOn (iteratedDeriv (m + 1) f) (Icc a b) :=
    ((hf.of_le (by simp)).iteratedDeriv_of_isOpen (m := 0) hU).continuousOn.mono hxU
  have hint : IntegrableOn (bSpline t m 0) (Icc a b) := (integrable_bSpline t m 0).integrableOn
  obtain ⟨ξ, hξ, hmean⟩ := exists_eq_const_mul_setIntegral_of_nonneg (isConnected_Icc hlt.le)
    measurableSet_Icc hcont hint (hint.continuousOn_mul hcont isCompact_Icc)
    (fun y _ => bSpline_nonneg ht m 0 y)
  refine ⟨ξ, hξ, ?_⟩
  have hmass : ∫ y in Icc a b, bSpline t m 0 y = (b - a) / (m + 1) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      bSpline_eq_zero_of_notMem ht m 0 fun hy' => by
        rw [ht0, htl] at hy'
        exact hy (Ico_subset_Icc_self hy'),
      ht.integral_bSpline, htl, ht0]
  rw [hpeano, intervalIntegral.integral_of_le hlt.le, ← integral_Icc_eq_integral_Ioc, hmean,
    hmass, Nat.factorial_succ]
  have hba : b - a ≠ 0 := sub_ne_zero.2 hlt.ne'
  push_cast
  field_simp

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
