/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.LocallyUniformLimit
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

* `TauCeti.analyticAt_tsum_of_norm_add_le`: if entire functions `T n` satisfy
  `‖T (M + k) q‖ ≤ u k` on a ball about `p`, with `u` summable, then `q ↦ ∑' n, T n q` is
  analytic at `p`.
* `TauCeti.hasSum_deriv_comp_of_norm_add_le`: under the same bound such a series may be
  differentiated term by term along a curve that is complex-differentiable at the point.
-/

public section

open Filter

namespace TauCeti

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- If from the index `M` on the functions `T n` are bounded on a ball by a summable sequence, then
all of them are, since the first `M` ones are bounded on the closed ball. -/
private theorem exists_summable_forall_norm_le {T : ℕ → V → E} (hT : ∀ n, Differentiable ℂ (T n))
    {p : V} {ε : ℝ} {M : ℕ} {u : ℕ → ℝ} (hu : Summable u)
    (hbound : ∀ k, ∀ q ∈ Metric.ball p ε, ‖T (M + k) q‖ ≤ u k) :
    ∃ v : ℕ → ℝ, Summable v ∧ ∀ n, ∀ q ∈ Metric.ball p ε, ‖T n q‖ ≤ v n := by
  have := FiniteDimensional.proper ℂ V
  choose B hB using fun n ↦ (isCompact_closedBall p ε).exists_bound_of_continuousOn
    (hT n).continuous.continuousOn
  refine ⟨fun n ↦ if n < M then B n else u (n - M), ?_, fun n q hq ↦ ?_⟩
  · rw [← summable_nat_add_iff M]
    exact hu.congr fun k ↦ by simp
  · dsimp only
    split_ifs with hn
    · exact hB n q (Metric.ball_subset_closedBall hq)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn)
      rw [Nat.add_sub_cancel_left]
      exact hbound k q hq

/-- **Analyticity of a series of entire functions.** Let `T n` be entire functions on a
finite-dimensional complex normed space, with values in a complex Banach space. If from the index
`M` on they are bounded on a ball about `p` by a summable sequence, `‖T (M + k) q‖ ≤ u k`, then the
sum `q ↦ ∑' n, T n q` is analytic at `p`. -/
theorem analyticAt_tsum_of_norm_add_le {T : ℕ → V → E} (hT : ∀ n, Differentiable ℂ (T n))
    {p : V} {ε : ℝ} (hε : 0 < ε) {M : ℕ} {u : ℕ → ℝ} (hu : Summable u)
    (hbound : ∀ k, ∀ q ∈ Metric.ball p ε, ‖T (M + k) q‖ ≤ u k) :
    AnalyticAt ℂ (fun q ↦ ∑' n, T n q) p := by
  obtain ⟨v, hv, hle⟩ := exists_summable_forall_norm_le hT hu hbound
  -- The partial sums are entire and converge uniformly on the ball.
  have hd : DifferentiableOn ℂ (fun q ↦ ∑' n, T n q) (Metric.ball p ε) :=
    (tendstoUniformlyOn_tsum hv hle).differentiableOn
      (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum fun n _ ↦ (hT n).differentiableOn)
      Metric.isOpen_ball
  exact hd.analyticAt_of_finiteDimensional (Metric.ball_mem_nhds p hε)

/-- **Termwise differentiation along a curve.** Under the hypotheses of
`TauCeti.analyticAt_tsum_of_norm_add_le` at the point `γ w₀` of a curve `γ` that is
complex-differentiable at `w₀`, the series `∑' n, T n (γ w)` may be differentiated term by term at
`w₀`. -/
theorem hasSum_deriv_comp_of_norm_add_le {T : ℕ → V → E} (hT : ∀ n, Differentiable ℂ (T n))
    {γ : ℂ → V} {w₀ : ℂ} (hγ : DifferentiableAt ℂ γ w₀) {ε : ℝ} (hε : 0 < ε) {M : ℕ} {u : ℕ → ℝ}
    (hu : Summable u) (hbound : ∀ k, ∀ q ∈ Metric.ball (γ w₀) ε, ‖T (M + k) q‖ ≤ u k) :
    HasSum (fun n ↦ deriv (fun w ↦ T n (γ w)) w₀) (deriv (fun w ↦ ∑' n, T n (γ w)) w₀) := by
  obtain ⟨v, hv, hle⟩ := exists_summable_forall_norm_le hT hu hbound
  -- By the chain rule `γ` may be replaced by its tangent line, which is entire.
  let L : ℂ → V := fun t ↦ γ w₀ + t • deriv γ w₀
  have hL : Differentiable ℂ L := by fun_prop
  have hL₀ : L 0 = γ w₀ := by simp [L]
  have hL₁ : deriv L 0 = deriv γ w₀ := by simp [L, deriv_smul_const]
  have hchain {G : V → E} (hG : DifferentiableAt ℂ G (γ w₀)) :
      deriv (fun w ↦ G (γ w)) w₀ = deriv (fun t ↦ G (L t)) 0 := by
    have h₁ := fderiv_comp_deriv w₀ hG hγ
    have h₂ := fderiv_comp_deriv 0 (hL₀.symm ▸ hG) (hL 0)
    rw [hL₀, hL₁] at h₂
    exact h₁.trans h₂.symm
  rw [hchain (analyticAt_tsum_of_norm_add_le hT hε hu hbound).differentiableAt]
  simp only [fun n ↦ hchain (hT n (γ w₀))]
  exact Complex.hasSum_deriv_of_summable_norm hv (fun n ↦ ((hT n).comp hL).differentiableOn)
    (Metric.isOpen_ball.preimage hL.continuous) (fun n t ht ↦ hle n (L t) ht)
    (by simpa [hL₀] using hε)

end TauCeti
