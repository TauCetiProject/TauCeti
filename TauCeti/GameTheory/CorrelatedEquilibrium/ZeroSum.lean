/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.CorrelatedEquilibrium.SelfPlay
public import TauCeti.GameTheory.MatrixGame.SelfPlay
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic

/-!
# Coarse correlated equilibria of zero-sum games

In a zero-sum game of two players, player `0` receives `M (a 0) (a 1)` and player `1` pays it. A
coarse correlated equilibrium may correlate the two players, but its marginals already have a small
duality gap: no player `i` gains more than its tolerance `ε i` from a constant deviation, and such a
deviation is tested against the marginal of the other player only. The tolerances of the two players
add up. Hence the marginals are an approximate Nash equilibrium, and those of a coarse correlated
equilibrium with tolerances `0` are optimal strategies.

Applied to the empirical distribution of play, whose marginals are the averaged strategies, this
recovers the bound `(R₁ + R₂) / T` on the duality gap of no-regret play from the convergence of
no-regret play to coarse correlated equilibria.

## Main statements

* `TauCeti.IsCoarseCorrelatedEq.payoff_sub_payoff_le`: the marginals of a coarse correlated
  equilibrium of a zero-sum game with tolerances `ε` have duality gap at most `ε 0 + ε 1`.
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

/-- **The duality gap of coarse correlated equilibria.** Let `μ` be a coarse correlated equilibrium
with tolerances `ε` of the zero-sum game in which player `0` receives `M` and player `1` pays it.
Then the marginals `μ₀` and `μ₁` of `μ` satisfy `payoff M x' μ₁ - payoff M μ₀ y' ≤ ε 0 + ε 1` for
all mixed strategies `x'` and `y'`. -/
theorem IsCoarseCorrelatedEq.payoff_sub_payoff_le {μ : (∀ i, A i) → ℝ} {ε : Fin 2 → ℝ}
    (h : IsCoarseCorrelatedEq (fun i a ↦ ![M, -M] i (a 0) (a 1)) μ ε) {x' : A 0 → ℝ}
    (hx' : x' ∈ simplex (A 0)) {y' : A 1 → ℝ} (hy' : y' ∈ simplex (A 1)) :
    M.payoff x' (fun y ↦ ∑ a with a 1 = y, μ a) - M.payoff (fun x ↦ ∑ a with a 0 = x, μ a) y' ≤
      ε 0 + ε 1 := by
  have hdev := (isCoarseCorrelatedEq_iff.1 h).2
  -- The average of a function of the action of one player is its average under the marginal.
  have hmarg (i : Fin 2) (f : A i → ℝ) :
      (fun x ↦ ∑ a with a i = x, μ a) ⬝ᵥ f = ∑ a, μ a * f (a i) :=
    sum_sum_filter_mul_eq_sum_mul_comp (fun _ _ ↦ mem_univ _) μ f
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

/-- **Coarse correlated equilibria of zero-sum games.** The marginals of a coarse correlated
equilibrium with tolerances `ε` of the zero-sum game in which player `0` receives `M` and player `1`
pays it are an `(ε 0 + ε 1)`-approximate Nash equilibrium. -/
theorem IsCoarseCorrelatedEq.isApproxNash_neg {μ : (∀ i, A i) → ℝ} {ε : Fin 2 → ℝ}
    (h : IsCoarseCorrelatedEq (fun i a ↦ ![M, -M] i (a 0) (a 1)) μ ε) :
    IsApproxNash M (-M) (ε 0 + ε 1) (fun x ↦ ∑ a with a 0 = x, μ a)
      (fun y ↦ ∑ a with a 1 = y, μ a) := by
  obtain ⟨hμ₀, hμ₁⟩ := mem_simplex_iff.1 (isCoarseCorrelatedEq_iff.1 h).1
  have hmem (i : Fin 2) : (fun x ↦ ∑ a with a i = x, μ a) ∈ simplex (A i) :=
    mem_simplex_iff.2 ⟨fun x ↦ sum_nonneg fun a _ ↦ hμ₀ a, (sum_fiberwise _ _ _).trans hμ₁⟩
  exact M.isApproxNash_neg_of_payoff_sub_payoff_le (hmem 0) (hmem 1) fun _ hx' _ hy' ↦
    h.payoff_sub_payoff_le hx' hy'

/-- The joint play of two online algorithms in the zero-sum game in which player `0` receives `M`
and player `1` pays it is their self-play in the matrix game `M`. -/
theorem selfPlay_eq_jointPlay (alg : ∀ i, OnlineAlgorithm (A i)) (M : Matrix (A 0) (A 1) ℝ)
    (t : ℕ) :
    (alg 0).selfPlay (alg 1) M t =
      (jointPlay (fun i a ↦ ![M, -M] i (a 0) (a 1)) alg t 0,
        jointPlay (fun i a ↦ ![M, -M] i (a 0) (a 1)) alg t 1) := by
  -- The self-play, as a sequence of profiles, satisfies the recursion of the joint play.
  let σ (t : ℕ) : ∀ i, A i → ℝ :=
    (piFinTwoEquiv fun i ↦ A i → ℝ).symm ((alg 0).selfPlay (alg 1) M t)
  have hσ₀ (t : ℕ) : σ t 0 = ((alg 0).selfPlay (alg 1) M t).1 := by
    simp only [σ, piFinTwoEquiv_symm_apply, Fin.cons_zero]
  have hσ₁ (t : ℕ) : σ t 1 = ((alg 0).selfPlay (alg 1) M t).2 := by
    simp only [σ, piFinTwoEquiv_symm_apply, Fin.cons_one, Fin.cons_zero]
  have hσ : σ = jointPlay (fun i a ↦ ![M, -M] i (a 0) (a 1)) alg := by
    refine eq_jointPlay fun t ↦ Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [funext (deviationPayoff_fin_two_zero ![M, -M] σ), cons_val_zero]
      simp only [hσ₀, hσ₁]
      exact OnlineAlgorithm.selfPlay_fst _ _ M t
    · rw [funext (deviationPayoff_fin_two_one ![M, -M] σ), cons_val_one, cons_val_fin_one]
      simp only [hσ₀, hσ₁, vecMul_neg]
      exact OnlineAlgorithm.selfPlay_snd _ _ M t
  rw [← hσ]
  exact Prod.ext (hσ₀ t).symm (hσ₁ t).symm

/-- The convergence of no-regret play to coarse correlated equilibria gives a second proof of
`Matrix.payoff_sub_payoff_le_of_regret_le` for mixed strategies: if the regrets of the two players
over `T ≥ 1` rounds are at most `R 0` and `R 1`, the averaged strategies have duality gap at most
`(R 0 + R 1) / T`. -/
example {σ : ℕ → ∀ i, A i → ℝ} {T : ℕ} (hT : 1 ≤ T) (hσ : ∀ t < T, ∀ i, σ t i ∈ simplex (A i))
    {R : Fin 2 → ℝ} (h₀ : ∀ x, regret (fun t ↦ σ t 0) (fun t ↦ M *ᵥ σ t 1) T x ≤ R 0)
    (h₁ : ∀ y, regret (fun t ↦ σ t 1) (fun t ↦ -(σ t 0 ᵥ* M)) T y ≤ R 1)
    {x' : A 0 → ℝ} (hx' : x' ∈ simplex (A 0)) {y' : A 1 → ℝ} (hy' : y' ∈ simplex (A 1)) :
    M.payoff x' ((T : ℝ)⁻¹ • ∑ t ∈ range T, σ t 1) -
        M.payoff ((T : ℝ)⁻¹ • ∑ t ∈ range T, σ t 0) y' ≤ (R 0 + R 1) / T := by
  have h := (isCoarseCorrelatedEq_of_regret (fun i a ↦ ![M, -M] i (a 0) (a 1)) σ hσ hT R <| by
    refine Fin.forall_fin_two.2 ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · rw [funext (deviationPayoff_fin_two_zero ![M, -M] σ)]
      simpa only [cons_val_zero] using h₀ x
    · rw [funext (deviationPayoff_fin_two_one ![M, -M] σ)]
      simpa only [cons_val_one, cons_val_fin_one, vecMul_neg] using
        h₁ y).payoff_sub_payoff_le hx' hy'
  have hsum (t : ℕ) (ht : t < T) (j : Fin 2) := (mem_simplex_iff.1 (hσ t ht j)).2
  have h₀' : (fun x ↦ ∑ a with a 0 = x, empiricalDistribution σ T a) =
      (T : ℝ)⁻¹ • ∑ t ∈ range T, σ t 0 :=
    funext fun x ↦ sum_filter_empiricalDistribution (fun t ht j _ ↦ hsum t ht j) x
  have h₁' : (fun y ↦ ∑ a with a 1 = y, empiricalDistribution σ T a) =
      (T : ℝ)⁻¹ • ∑ t ∈ range T, σ t 1 :=
    funext fun y ↦ sum_filter_empiricalDistribution (fun t ht j _ ↦ hsum t ht j) y
  rwa [h₀', h₁', ← add_div] at h

end TauCeti
