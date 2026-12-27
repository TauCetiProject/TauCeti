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
partial sums converge uniformly, so the sum is holomorphic there, hence analytic. The uniform
convergence test only needs a bound on the tail.

This is the common step behind the joint analyticity of hypergeometric series in their parameters
and their argument.

## Main results

* `TauCeti.analyticAt_tsum_of_norm_add_le`: if entire functions `T n` satisfy
  `‖T (M + k) q‖ ≤ u k` on a ball about `p`, with `u` summable, then `q ↦ ∑' n, T n q` is
  analytic at `p`.
-/

public section

open Filter

namespace TauCeti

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
  have hv : Summable (fun n ↦ u (n - M)) := by
    rw [← summable_nat_add_iff M]
    simpa using hu
  have hle : ∀ᶠ n in atTop, ∀ q ∈ Metric.ball p ε, ‖T n q‖ ≤ u (n - M) := by
    filter_upwards [eventually_ge_atTop M] with n hn
    simpa only [Nat.add_sub_of_le hn] using hbound (n - M)
  -- The partial sums are entire and converge uniformly on the ball.
  have hd : DifferentiableOn ℂ (fun q ↦ ∑' n, T n q) (Metric.ball p ε) :=
    (tendstoUniformlyOn_tsum_nat_eventually hv hle).differentiableOn
      (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum fun n _ ↦ (hT n).differentiableOn)
      Metric.isOpen_ball
  exact hd.analyticAt_of_finiteDimensional (Metric.ball_mem_nhds p hε)

end TauCeti
