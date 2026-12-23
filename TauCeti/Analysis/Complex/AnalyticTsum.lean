/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Analyticity of series of entire functions in several variables

A series of entire functions on a finite-dimensional complex normed space whose tail is dominated,
uniformly on a ball, by a summable sequence is analytic at the centre of the ball: on the ball the
partial sums converge uniformly, so the sum is holomorphic there, hence analytic. The first terms
need no bound: they are bounded on the compact closed ball.

This is the common step behind the joint analyticity of hypergeometric series in their parameters
and their argument.

## Main results

* `TauCeti.exists_summable_bound_of_norm_add_le`: continuous functions `T n` on a proper metric
  space with `‖T (M + k) q‖ ≤ u k` on a ball, `u` summable, are bounded on the ball by a summable
  sequence at every index.
* `TauCeti.analyticAt_tsum_of_norm_add_le`: if entire functions `T n` satisfy
  `‖T (M + k) q‖ ≤ u k` on a ball about `p`, with `u` summable, then `q ↦ ∑' n, T n q` is
  analytic at `p`.
-/

public section

open Filter

namespace TauCeti

/-- A sequence of continuous functions on a proper metric space that is bounded on a ball about `p`
from the index `M` on by a summable sequence, `‖T (M + k) q‖ ≤ u k`, is bounded on that ball at
every index by a summable sequence: the first `M` functions are bounded on the compact closed
ball. -/
theorem exists_summable_bound_of_norm_add_le {X F : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [SeminormedAddCommGroup F] {T : ℕ → X → F} (hT : ∀ n, Continuous (T n)) {p : X} {ε : ℝ}
    {M : ℕ} {u : ℕ → ℝ} (hu : Summable u)
    (hbound : ∀ k, ∀ q ∈ Metric.ball p ε, ‖T (M + k) q‖ ≤ u k) :
    ∃ v : ℕ → ℝ, Summable v ∧ ∀ n, ∀ q ∈ Metric.ball p ε, ‖T n q‖ ≤ v n := by
  choose B hB using fun n ↦ (isCompact_closedBall p ε).exists_bound_of_continuousOn
    (hT n).continuousOn
  refine ⟨fun n ↦ if n < M then B n else u (n - M), ?_, fun n q hq ↦ ?_⟩
  · rw [← summable_nat_add_iff M]
    exact hu.congr fun k ↦ by simp
  · dsimp only
    split_ifs with hn
    · exact hB n q (Metric.ball_subset_closedBall hq)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn)
      rw [Nat.add_sub_cancel_left]
      exact hbound k q hq

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Analyticity of a series of entire functions.** Let `T n` be entire functions on a
finite-dimensional complex normed space, with values in a complex Banach space. If from the index
`M` on they are bounded on a ball about `p` by a summable sequence, `‖T (M + k) q‖ ≤ u k`, then the
sum `q ↦ ∑' n, T n q` is analytic at `p`. -/
theorem analyticAt_tsum_of_norm_add_le {T : ℕ → V → E} (hT : ∀ n, Differentiable ℂ (T n))
    {p : V} {ε : ℝ} (hε : 0 < ε) {M : ℕ} {u : ℕ → ℝ} (hu : Summable u)
    (hbound : ∀ k, ∀ q ∈ Metric.ball p ε, ‖T (M + k) q‖ ≤ u k) :
    AnalyticAt ℂ (fun q ↦ ∑' n, T n q) p := by
  -- The first `M` terms are bounded on the closed ball, which is compact.
  have := FiniteDimensional.proper ℂ V
  obtain ⟨v, hv, hle⟩ :=
    exists_summable_bound_of_norm_add_le (fun n ↦ (hT n).continuous) hu hbound
  -- The partial sums are entire and converge uniformly on the ball.
  have hd : DifferentiableOn ℂ (fun q ↦ ∑' n, T n q) (Metric.ball p ε) :=
    (tendstoUniformlyOn_tsum hv hle).differentiableOn
      (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum fun n _ ↦ (hT n).differentiableOn)
      Metric.isOpen_ball
  exact hd.analyticAt_of_finiteDimensional (Metric.ball_mem_nhds p hε)

end TauCeti
