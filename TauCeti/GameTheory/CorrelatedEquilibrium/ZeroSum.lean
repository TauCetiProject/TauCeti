/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.CorrelatedEquilibrium.SelfPlay
public import TauCeti.GameTheory.MatrixGame.SelfPlay
import Mathlib.Tactic.Linarith

/-!
# Coarse correlated equilibria of zero-sum games

In a zero-sum game of two players, player `0` receives `M (a 0) (a 1)` and player `1` pays it. A
coarse correlated equilibrium may correlate the two players, but its marginals are already an
approximate Nash equilibrium: neither player gains from a constant deviation, and such a deviation
is tested against the marginal of the other player only. The tolerances of the two players add up.
In particular the marginals of a coarse correlated equilibrium with tolerances `0` are optimal
strategies.

Applied to the empirical distribution of play, whose marginals are the averaged strategies, this
recovers the bound `(R₁ + R₂) / T` on the duality gap of no-regret play from the convergence of
no-regret play to coarse correlated equilibria.

## Main statements

* `TauCeti.IsCoarseCorrelatedEq.isApproxNash_neg`: the marginals of a coarse correlated equilibrium
  of a zero-sum game with tolerances `ε` are an `(ε 0 + ε 1)`-approximate Nash equilibrium.
* `TauCeti.selfPlay_eq_jointPlay`: the joint play of two online algorithms in a zero-sum game is
  their self-play `TauCeti.OnlineAlgorithm.selfPlay` in the matrix game.

## References

* N. Cesa-Bianchi and G. Lugosi, *Prediction, learning, and games*, Cambridge University Press,
  2006, Sections 7.3 and 7.4.
-/

public section

open Finset Function Matrix

namespace TauCeti

variable {A : Fin 2 → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {M : Matrix (A 0) (A 1) ℝ}

/-- **Coarse correlated equilibria of zero-sum games.** The marginals of a coarse correlated
equilibrium with tolerances `ε` of the zero-sum game in which player `0` receives `M` and player `1`
pays it are an `(ε 0 + ε 1)`-approximate Nash equilibrium. -/
theorem IsCoarseCorrelatedEq.isApproxNash_neg {μ : (∀ i, A i) → ℝ} {ε : Fin 2 → ℝ}
    (h : IsCoarseCorrelatedEq (fun i a ↦ ![M, -M] i (a 0) (a 1)) μ ε) :
    IsApproxNash M (-M) (ε 0 + ε 1) (fun x ↦ ∑ a with a 0 = x, μ a)
      (fun y ↦ ∑ a with a 1 = y, μ a) := by
  obtain ⟨hμ, hdev⟩ := isCoarseCorrelatedEq_iff.1 h
  obtain ⟨hμ₀, hμ₁⟩ := mem_simplex_iff.1 hμ
  have hmem (i : Fin 2) : (fun x ↦ ∑ a with a i = x, μ a) ∈ simplex (A i) :=
    mem_simplex_iff.2 ⟨fun x ↦ sum_nonneg fun a _ ↦ hμ₀ a, (sum_fiberwise _ _ _).trans hμ₁⟩
  -- The average of a function of the action of one player is its average under the marginal.
  have hmarg (i : Fin 2) (f : A i → ℝ) :
      (fun x ↦ ∑ a with a i = x, μ a) ⬝ᵥ f = ∑ a, μ a * f (a i) := by
    rw [dotProduct, ← sum_fiberwise univ (fun a : ∀ i, A i ↦ a i)]
    exact sum_congr rfl fun x _ ↦ by
      rw [sum_mul]; exact sum_congr rfl fun a ha ↦ by rw [(mem_filter.1 ha).2]
  refine M.isApproxNash_neg_of_payoff_sub_payoff_le (hmem 0) (hmem 1) fun x' hx' y' hy' ↦ ?_
  have h₀ : M.payoff x' (fun y ↦ ∑ a with a 1 = y, μ a) ≤ ∑ a, μ a * M (a 0) (a 1) + ε 0 := by
    rw [payoff_def]
    refine dotProduct_le_of_mem_simplex hx' fun x ↦ ?_
    rw [mulVec, dotProduct_comm, hmarg 1]
    simpa using hdev 0 x
  have h₁ : ∑ a, μ a * M (a 0) (a 1) - ε 1 ≤ M.payoff (fun x ↦ ∑ a with a 0 = x, μ a) y' := by
    rw [payoff_eq_vecMul_dotProduct, dotProduct_comm]
    refine le_dotProduct_of_mem_simplex hy' fun y ↦ ?_
    have h' := hdev 1 y
    simp only [cons_val_one, cons_val_fin_one, Matrix.neg_apply, mul_neg, sum_neg_distrib,
      update_self, update_of_ne zero_ne_one] at h'
    rw [vecMul, hmarg 0]
    linarith
  linarith

/-- The joint play of two online algorithms in the zero-sum game in which player `0` receives `M`
and player `1` pays it is their self-play in the matrix game `M`. -/
theorem selfPlay_eq_jointPlay (alg : ∀ i, OnlineAlgorithm (A i)) (M : Matrix (A 0) (A 1) ℝ)
    (t : ℕ) :
    (alg 0).selfPlay (alg 1) M t =
      (jointPlay (fun i a ↦ ![M, -M] i (a 0) (a 1)) alg t 0,
        jointPlay (fun i a ↦ ![M, -M] i (a 0) (a 1)) alg t 1) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [jointPlay_apply _ alg t 0, jointPlay_apply _ alg t 1]
    refine Prod.ext ((OnlineAlgorithm.selfPlay_fst _ _ M t).trans ?_)
      ((OnlineAlgorithm.selfPlay_snd _ _ M t).trans ?_)
    · refine OnlineAlgorithm.play_congr _ fun s hs ↦ ?_
      rw [deviationPayoff_fin_two_zero ![M, -M], ih s hs, cons_val_zero]
    · refine OnlineAlgorithm.play_congr _ fun s hs ↦ ?_
      rw [deviationPayoff_fin_two_one ![M, -M], ih s hs, cons_val_one, cons_val_fin_one,
        vecMul_neg]

/-- The convergence of no-regret play to coarse correlated equilibria gives a second proof of
`Matrix.isApproxNash_neg_of_regret_le`: if the regrets of the two players over `T ≥ 1` rounds are at
most `R 0` and `R 1`, the averaged strategies are an `(R 0 + R 1) / T`-approximate Nash
equilibrium. -/
example {σ : ℕ → ∀ i, A i → ℝ} {T : ℕ} (hT : 1 ≤ T) (hσ : ∀ t < T, ∀ i, σ t i ∈ simplex (A i))
    {R : Fin 2 → ℝ} (h₀ : ∀ x, regret (fun t ↦ σ t 0) (fun t ↦ M *ᵥ σ t 1) T x ≤ R 0)
    (h₁ : ∀ y, regret (fun t ↦ σ t 1) (fun t ↦ -(σ t 0 ᵥ* M)) T y ≤ R 1) :
    IsApproxNash M (-M) ((R 0 + R 1) / T) ((T : ℝ)⁻¹ • ∑ t ∈ range T, σ t 0)
      ((T : ℝ)⁻¹ • ∑ t ∈ range T, σ t 1) := by
  have h := (isCoarseCorrelatedEq_of_regret (fun i a ↦ ![M, -M] i (a 0) (a 1)) σ hσ hT R <| by
    refine Fin.forall_fin_two.2 ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · convert h₀ x using 2
      exact funext fun t ↦ deviationPayoff_fin_two_zero ![M, -M] σ t
    · convert h₁ y using 2
      exact funext fun t ↦ (deviationPayoff_fin_two_one ![M, -M] σ t).trans
        (vecMul_neg _ _)).isApproxNash_neg
  have hsum (t : ℕ) (ht : t < T) (j : Fin 2) := (mem_simplex_iff.1 (hσ t ht j)).2
  convert h using 1
  · exact add_div _ _ _
  · exact funext fun x ↦ (sum_filter_empiricalDistribution (fun t ht j _ ↦ hsum t ht j) x).symm
  · exact funext fun y ↦ (sum_filter_empiricalDistribution (fun t ht j _ ↦ hsum t ht j) y).symm

end TauCeti
