/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.Compact
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Topology.ContinuousMap.Compact
import TauCeti.Topology.Order.IntermediateValue

/-!
# de la Vallée Poussin's lower bound for uniform approximation

Let `S` be a set of continuous real functions on an interval `[a, b]`, and `f`, `g` continuous
functions on `[a, b]`. Suppose the values of `f - g` alternate in sign at `k + 1` nondecreasing
points of `[a, b]`, and that every function in `S` which agrees with `g` at `k` increasing points
is equal to `g`. Then every common lower bound of the values of `|f - g|` at the `k + 1` points is
at most the distance `Metric.infDist f S` from `f` to `S`.

The set `S` need not be a linear space. The second assumption is a zero count for the differences
`h - g` with `h ∈ S`. It holds with `k = n + 1` for a Haar space `S` of dimension `n + 1` and
`g ∈ S` (`TauCeti.inf'_abs_le_infDist_of_isHaarSpace`), and with `k = m + n + 1 - d` for the
rational functions of type `(m, n)` and one of them, `g`, of defect `d`
(`TauCeti.le_infDist_rationalSet_of_alternating`).

## Main statements

* `TauCeti.le_infDist_of_alternating`: de la Vallée Poussin's lower bound.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 3,
  Theorems 5.1 and 5.2, pp. 74–75.
* D. Braess, *Nonlinear Approximation Theory*, Springer, 1986, Chapter III, Theorem 3.8, p. 69.
-/

public section

open Metric Set

namespace TauCeti

/-- **de la Vallée Poussin's lower bound.** Let `S` be a nonempty set of continuous functions on
`[a, b]`, and let `x₀ ≤ x₁ ≤ ⋯ ≤ x_k` be points of `[a, b]` at which the values of `f - g`
alternate in sign: each product of two consecutive values is nonpositive. If every function in `S`
that agrees with `g` at `k` increasing points is equal to `g`, then every common lower bound `c` of
the values of `|f - g|` at the points `xᵢ` is at most the distance from `f` to `S`. -/
theorem le_infDist_of_alternating {X : Type*} [ConditionallyCompleteLinearOrder X]
    [TopologicalSpace X] [OrderTopology X] [DenselyOrdered X] {a b : X}
    {S : Set C(Icc a b, ℝ)} (hS : S.Nonempty) (f : C(Icc a b, ℝ)) {g : C(Icc a b, ℝ)} {k : ℕ}
    (hzero : ∀ h ∈ S, ∀ z : Fin k → Icc a b, StrictMono z → (∀ i, h (z i) = g (z i)) → h = g)
    (x : Fin (k + 1) → Icc a b) (hx : Monotone x)
    (hsign : ∀ i : Fin k, (f - g) (x i.castSucc) * (f - g) (x i.succ) ≤ 0) {c : ℝ}
    (hc : ∀ i, c ≤ |(f - g) (x i)|) :
    c ≤ infDist f S := by
  by_contra! hlt
  obtain ⟨h, hh, hfh⟩ := (infDist_lt_iff hS).1 hlt
  rw [dist_eq_norm] at hfh
  -- `h - g = (f - g) - (f - h)` has the sign of `f - g` at every `xᵢ`, as `‖f - h‖ < c`.
  have hpos (i : Fin (k + 1)) : 0 < (f - g) (x i) * (h - g) (x i) := by
    have h1 : |(f - h) (x i)| < |(f - g) (x i)| :=
      ((f - h).abs_apply_le_norm (x i)).trans_lt (hfh.trans_le (hc i))
    have h2 : (h - g) (x i) = (f - g) (x i) - (f - h) (x i) := by simp
    rw [h2]
    exact mul_sub_pos_of_abs_lt h1
  -- Hence `h - g` changes sign, and vanishes, strictly between consecutive points `xᵢ`.
  obtain ⟨z, hzmono, -, hz⟩ := (h - g).continuous.exists_strictMono_eq_zero_of_mul_neg hx
    fun i ↦ by nlinarith [hsign i, mul_pos (hpos i.castSucc) (hpos i.succ)]
  have hhg : h = g := hzero h hh z hzmono fun i ↦ sub_eq_zero.1 (hz i)
  simpa [hhg] using hpos 0

end TauCeti
