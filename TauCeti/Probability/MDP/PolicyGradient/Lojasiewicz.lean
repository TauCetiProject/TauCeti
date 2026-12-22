/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Probability.MDP.PolicyGradient.Softmax
import Mathlib.Algebra.Order.Chebyshev

/-!
# The non-uniform Łojasiewicz inequality for softmax policies

The averaged value `θ ↦ V^{π_θ}(μ)` of the softmax policies `π_θ s = softmax (θ s)`
(`TauCeti.MDP.softmaxPolicy`) of a finite discounted Markov decision process is not concave, but
its gradient cannot be small far from optimality unless the policy gives small probability to
the actions of a better decision rule at some state. Precisely, for a deterministic decision
rule `d : S → A`, playing `d s` at every state `s`, the gap `V^d(ρ) - V^{π_θ}(ρ)` times the least
probability `min_s π_θ (d s | s)` is at most `√|S| · C` times the Euclidean norm of the gradient
`∇_θ V^{π_θ}(μ)` (`TauCeti.MDP.softmaxGrad`), where `C` bounds the distribution mismatch
`d^d_ρ ≤ C d^{π_θ}_μ` between the visitation vectors.

The inequality is *non-uniform* because of the factor `min_s π_θ (d s | s)`, which depends on
`θ` and cannot be dropped. When `π_θ` tends to a deterministic policy that differs from `d` at
some state, the factor tends to zero, and so does the gradient, since its coordinates
`d^{π_θ}_μ(s) π_θ(a | s) A^{π_θ}(s, a) / (1 - γ)` vanish at a deterministic policy; if that
limiting policy is worse than `d`, the gap stays positive. When `d` is optimal, the inequality
bounds the suboptimality of `π_θ` by the norm of the gradient; this is the key inequality in the
convergence analysis of softmax policy gradient ascent by Mei, Xiao, Szepesvári and Schuurmans.

The proof keeps the coordinates `(s, d s)` of the gradient, given by the softmax policy gradient
theorem (`TauCeti.MDP.softmaxGrad_apply`), applies the Cauchy–Schwarz inequality to them, and
recognises the gap by the performance difference identity (`TauCeti.MDP.objective_sub_objective`).

## Main results

* `TauCeti.MDP.inf'_mul_objective_sub_objective_le_sqrt_sum_softmaxGrad_sq`: the
  **non-uniform Łojasiewicz inequality**
  `(min_s π_θ (d s | s)) (V^d(ρ) - V^{π_θ}(ρ)) ≤ √|S| · C · ‖∇_θ V^{π_θ}(μ)‖₂`.

## References

* J. Mei, C. Xiao, Cs. Szepesvári and D. Schuurmans, *On the global convergence rates of softmax
  policy gradient methods*, ICML 2020, Lemma 8, inequality (258) (stated there for an optimal
  deterministic `d`).
-/

public section

noncomputable section

open Finset
open scoped NNReal

namespace TauCeti.MDP

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] {M : MDP S A}
  {γ : ℝ≥0}

/-- The gap from a softmax policy `π_θ` to a deterministic decision rule `d`, times
`min_s π_θ (d s | s)`, is at most `C` times the sum of the absolute values of the coordinates
`(s, d s)` of the softmax gradient, when `d^d_ρ ≤ C d^{π_θ}_μ`. -/
private theorem inf'_mul_objective_sub_objective_le_sum_abs_softmaxGrad [Nonempty S]
    (hγ : γ < 1) {μ ρ : S → ℝ} (hμ : 0 ≤ μ) (hρ : 0 ≤ ρ) (θ : S → A → ℝ) (d : S → A) {C : ℝ}
    (hC : ∀ s, M.visitation γ ρ (fun s ↦ Pi.single (d s) 1) s ≤
      C * M.visitation γ μ (softmaxPolicy θ) s) :
    univ.inf' univ_nonempty (fun s ↦ softmaxPolicy θ s (d s)) *
        (M.objective γ ρ (fun s ↦ Pi.single (d s) 1) - M.objective γ ρ (softmaxPolicy θ)) ≤
      C * ∑ s, |M.softmaxGrad γ μ θ (s, d s)| := by
  have : Nonempty A := ⟨d (Classical.arbitrary S)⟩
  have hγ' : 0 < 1 - (γ : ℝ) := sub_pos.2 (by exact_mod_cast hγ)
  set m := univ.inf' univ_nonempty (fun s ↦ softmaxPolicy θ s (d s))
  have hm0 : 0 ≤ m := le_inf' _ _ fun s _ ↦ (softmaxPolicy_pos θ s (d s)).le
  have hm : ∀ s, m ≤ softmaxPolicy θ s (d s) := fun s ↦ inf'_le _ (mem_univ s)
  have hD := visitation_nonneg (M := M) hγ (isChannel_single d) hρ
  have hE := visitation_nonneg (M := M) hγ (isChannel_softmaxPolicy θ) hμ
  -- The coordinate `(s, d s)` of the gradient has absolute value
  -- `d^{π_θ}_μ s * π_θ (d s | s) * |A^{π_θ} s (d s)| / (1 - γ)`.
  have habs : ∀ s, |M.softmaxGrad γ μ θ (s, d s)| = (1 - (γ : ℝ))⁻¹ *
      (M.visitation γ μ (softmaxPolicy θ) s *
        (softmaxPolicy θ s (d s) * |M.advantage γ (softmaxPolicy θ) s (d s)|)) := fun s ↦ by
    rw [softmaxGrad_apply hγ, abs_div, abs_mul, abs_mul, abs_of_nonneg (hE s),
      abs_of_pos (softmaxPolicy_pos θ s (d s)), abs_of_pos hγ']
    ring
  -- By the performance difference identity, the gap is the `d^d_ρ`-weighted sum of the
  -- advantages `A^{π_θ} s (d s)`, divided by `1 - γ`.
  rw [objective_sub_objective hγ (isChannel_single d)]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  calc m * ((1 - (γ : ℝ))⁻¹ * ∑ s, M.visitation γ ρ (fun s ↦ Pi.single (d s) 1) s *
        M.advantage γ (softmaxPolicy θ) s (d s))
      = (1 - (γ : ℝ))⁻¹ * ∑ s, M.visitation γ ρ (fun s ↦ Pi.single (d s) 1) s *
          (m * M.advantage γ (softmaxPolicy θ) s (d s)) := by
        rw [mul_left_comm, mul_sum]
        exact congrArg _ (sum_congr rfl fun s _ ↦ by ring)
    _ ≤ (1 - (γ : ℝ))⁻¹ * ∑ s, C * M.visitation γ μ (softmaxPolicy θ) s *
          (softmaxPolicy θ s (d s) * |M.advantage γ (softmaxPolicy θ) s (d s)|) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ ↦ ?_) (inv_nonneg.2 hγ'.le)
        refine (mul_le_mul_of_nonneg_left ?_ (hD s)).trans
          (mul_le_mul_of_nonneg_right (hC s)
            (mul_nonneg (softmaxPolicy_pos θ s (d s)).le (abs_nonneg _)))
        exact (mul_le_mul_of_nonneg_left (le_abs_self _) hm0).trans
          (mul_le_mul_of_nonneg_right (hm s) (abs_nonneg _))
    _ = C * ∑ s, |M.softmaxGrad γ μ θ (s, d s)| := by
        simp only [habs, mul_sum]
        exact sum_congr rfl fun s _ ↦ by ring

/-- **The non-uniform Łojasiewicz inequality** for the softmax parametrization. Let `S` be
nonempty, `γ < 1`, `μ ≥ 0` and `ρ ≥ 0`, let `d : S → A` be a deterministic decision rule, playing
`d s` at every state `s`, and let `C` be a real with `d^d_ρ ≤ C d^{π_θ}_μ` coordinatewise. Then
`(min_s π_θ (d s | s)) (V^d(ρ) - V^{π_θ}(ρ)) ≤ √|S| · C · ‖∇_θ V^{π_θ}(μ)‖₂`, where the
Euclidean norm of the softmax gradient is written `√(∑ i, (∂V^{π_θ}(μ) / ∂θ i) ^ 2)`.

When `d^{π_θ}_μ` has full support, the least admissible `C` is the distribution mismatch
coefficient `max_s d^d_ρ s / d^{π_θ}_μ s`. -/
theorem inf'_mul_objective_sub_objective_le_sqrt_sum_softmaxGrad_sq [Nonempty S] (hγ : γ < 1)
    {μ ρ : S → ℝ} (hμ : 0 ≤ μ) (hρ : 0 ≤ ρ) (θ : S → A → ℝ) (d : S → A) {C : ℝ}
    (hC : ∀ s, M.visitation γ ρ (fun s ↦ Pi.single (d s) 1) s ≤
      C * M.visitation γ μ (softmaxPolicy θ) s) :
    univ.inf' univ_nonempty (fun s ↦ softmaxPolicy θ s (d s)) *
        (M.objective γ ρ (fun s ↦ Pi.single (d s) 1) - M.objective γ ρ (softmaxPolicy θ)) ≤
      √(Fintype.card S) * C * √(∑ i, M.softmaxGrad γ μ θ i ^ 2) := by
  have : Nonempty A := ⟨d (Classical.arbitrary S)⟩
  have hgap := inf'_mul_objective_sub_objective_le_sum_abs_softmaxGrad hγ hμ hρ θ d hC
  rcases le_or_gt 0 C with hC0 | hC0
  · -- By Cauchy–Schwarz, the sum of the `|S|` coordinates `(s, d s)` of the gradient is at most
    -- `√|S|` times their Euclidean norm, which is at most the norm of the whole gradient.
    have hsq : ∑ s, |M.softmaxGrad γ μ θ (s, d s)| ^ 2 ≤ ∑ i, M.softmaxGrad γ μ θ i ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine sum_le_sum fun s _ ↦ ?_
      rw [sq_abs]
      exact single_le_sum (f := fun a ↦ M.softmaxGrad γ μ θ (s, a) ^ 2)
        (fun a _ ↦ sq_nonneg _) (mem_univ (d s))
    have hcs : ∑ s, |M.softmaxGrad γ μ θ (s, d s)| ≤
        √(Fintype.card S) * √(∑ i, M.softmaxGrad γ μ θ i ^ 2) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      refine Real.le_sqrt_of_sq_le ((sq_sum_le_card_mul_sum_sq (s := univ)).trans ?_)
      rw [card_univ]
      exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
    refine hgap.trans ?_
    rw [mul_comm (√_) C, mul_assoc]
    exact mul_le_mul_of_nonneg_left hcs hC0
  · -- For `C < 0`, the hypothesis `0 ≤ d^d_ρ ≤ C d^{π_θ}_μ` with `d^{π_θ}_μ ≥ 0` forces
    -- `d^{π_θ}_μ = 0`, so the gradient vanishes and both sides are at most zero.
    have hD := visitation_nonneg (M := M) hγ (isChannel_single d) hρ
    have hE := visitation_nonneg (M := M) hγ (isChannel_softmaxPolicy θ) hμ
    have hE0 : ∀ s, M.visitation γ μ (softmaxPolicy θ) s = 0 := fun s ↦ by
      have hDs : 0 ≤ M.visitation γ ρ (fun s ↦ Pi.single (d s) 1) s := hD s
      have hEs : 0 ≤ M.visitation γ μ (softmaxPolicy θ) s := hE s
      nlinarith [hC s]
    have hG : ∀ i, M.softmaxGrad γ μ θ i = 0 := fun i ↦ by
      rw [softmaxGrad_apply hγ, hE0, zero_mul, zero_mul, zero_div]
    simpa [hG] using hgap

end TauCeti.MDP
