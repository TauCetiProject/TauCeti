/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.CorrelatedEquilibrium.Defs
public import TauCeti.GameTheory.Regret.Basic
import TauCeti.Data.Matrix.DotProduct
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Combination

/-!
# Correlated equilibria of no-regret play

In a finite game, the players `N` choose actions `A i`, and `u i a` is the utility of player `i`
at the action profile `a : ∀ i, A i`. The expected utilities and the (coarse) correlated
equilibria are in `TauCeti.GameTheory.CorrelatedEquilibrium.Defs`.

If each player plays the mixed strategy `σ t i` at the times `t < T`, the payoff sequence of
player `i` is the expected utility of each pure deviation against the other players. This file
shows that the empirical distribution of the product profiles is a coarse correlated equilibrium
with tolerances `R i / T` when the external regrets are at most `R i`, and a correlated
equilibrium with tolerances `SR i / T` when the swap regrets are at most `SR i`.

## Main definitions

* `TauCeti.deviationPayoff u σ i`: the payoff sequence of player `i` against the other players'
  mixed strategies.
* `TauCeti.empiricalDistribution σ T`: the average of the product distributions of the mixed
  profiles `σ t` for `t < T`.

## Main statements

* `TauCeti.sum_filter_empiricalDistribution`: the marginals of the empirical distribution are the
  averages of the strategies of the single players.
* `TauCeti.dotProduct_deviationPayoff`: `σ t i ⬝ᵥ deviationPayoff u σ i t` is the expected
  utility of player `i` at time `t`.
* `TauCeti.hasRange_deviationPayoff`: the payoff sequence of player `i` has range `Δ` if no change
  of its own action raises its utility by more than `Δ`.
* `TauCeti.deviationPayoff_fin_two_zero`, `TauCeti.deviationPayoff_fin_two_one`: for two players
  with payoff matrices, the payoff sequences are matrix-vector products.
* `TauCeti.isCoarseCorrelatedEq_of_regret`: external regrets at most `R i` give a coarse
  correlated equilibrium with tolerances `R i / T`.
* `TauCeti.isCorrelatedEq_of_swapRegret`: swap regrets at most `SR i` give a correlated
  equilibrium with tolerances `SR i / T`.

## References

* S. Hart and A. Mas-Colell, *A simple adaptive procedure leading to correlated equilibrium*,
  Econometrica **68** (2000), 1127-1150, Section 3, Proposition, for the correlated case in its
  asymptotic form.
* A. Blum and Y. Mansour, *From external to internal regret*, J. Mach. Learn. Res. **8** (2007),
  1307-1324, Section 2.1, Theorem 3.
* N. Cesa-Bianchi and G. Lugosi, *Prediction, learning, and games*, Cambridge University Press,
  2006, Section 7.4.

The finite-`T` statements are proved here.
-/

public section

open Finset Matrix Function

namespace TauCeti

variable {N : Type*} {A : N → Type*}

section Empirical

variable [Fintype N]

/-- The empirical distribution of the product profiles `σ t` over the first `T` rounds: the
average over `t < T` of the probabilities `∏ j, σ t j (a j)` of the action profiles `a`. -/
noncomputable def empiricalDistribution (σ : ℕ → ∀ i, A i → ℝ) (T : ℕ) : (∀ i, A i) → ℝ :=
  fun a ↦ (1 / (T : ℝ)) * ∑ t ∈ range T, ∏ j, σ t j (a j)

/-- The value of the empirical distribution at the action profile `a`. -/
theorem empiricalDistribution_apply (σ : ℕ → ∀ i, A i → ℝ) (T : ℕ) (a : ∀ i, A i) :
    empiricalDistribution σ T a = (1 / (T : ℝ)) * ∑ t ∈ range T, ∏ j, σ t j (a j) :=
  (rfl)

/-- Before any round, the empirical distribution is `0`. -/
@[simp]
theorem empiricalDistribution_zero (σ : ℕ → ∀ i, A i → ℝ) : empiricalDistribution σ 0 = 0 := by
  funext a
  simp [empiricalDistribution_apply]

/-- The `empiricalDistribution σ T`-average of a function `g` of the action profiles is `1 / T`
times the sum over `t < T` of the averages of `g` under the product profiles `σ t`. -/
theorem sum_empiricalDistribution_mul [DecidableEq N] [∀ i, Fintype (A i)]
    (σ : ℕ → ∀ i, A i → ℝ) (T : ℕ) (g : (∀ i, A i) → ℝ) :
    ∑ a, empiricalDistribution σ T a * g a =
      1 / (T : ℝ) * ∑ t ∈ range T, ∑ a, (∏ j, σ t j (a j)) * g a := by
  simp only [empiricalDistribution_apply, mul_assoc, sum_mul, ← mul_sum]
  exact congrArg _ sum_comm

/-- If each `σ t` with `t < T` is a mixed profile and `T ≠ 0`, the empirical distribution is a
distribution on the action profiles: it is the average of the product distributions of the
`σ t`, which lie in the simplex by `prod_mem_simplex`. -/
theorem empiricalDistribution_mem_simplex [∀ i, Finite (A i)] {σ : ℕ → ∀ i, A i → ℝ} {T : ℕ}
    (hσ : ∀ t < T, ∀ i, σ t i ∈ simplex (A i)) (hT : T ≠ 0) :
    empiricalDistribution σ T ∈ simplex (∀ i, A i) := by
  have h : empiricalDistribution σ T =
      (T : ℝ)⁻¹ • ∑ t ∈ range T, fun a : ∀ i, A i ↦ ∏ j, σ t j (a j) := by
    funext a
    simp only [empiricalDistribution_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      one_div]
  rw [h]
  exact (convex_simplex _).inv_smul_sum_range_mem hT fun t ht ↦ prod_mem_simplex (hσ t ht)

/-- The marginal of the empirical distribution at player `i` is the average of the strategies of
player `i`, if the strategies of the other players have total weight `1`. -/
theorem sum_filter_empiricalDistribution [DecidableEq N] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] {σ : ℕ → ∀ i, A i → ℝ} {T : ℕ} {i : N}
    (hσ : ∀ t < T, ∀ j ≠ i, ∑ c, σ t j c = 1) (b : A i) :
    ∑ a with a i = b, empiricalDistribution σ T a = ((T : ℝ)⁻¹ • ∑ t ∈ range T, σ t i) b := by
  simp only [empiricalDistribution_apply, ← mul_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    one_div]
  rw [sum_comm]
  refine congrArg _ (sum_congr rfl fun t ht ↦ ?_)
  -- The profiles that play `b` at `i` form a product set, and the sum over it factors.
  have h := Fintype.piFinset_update_singleton_eq_filter_piFinset_eq
    (fun j ↦ (univ : Finset (A j))) i (mem_univ b)
  rw [Fintype.piFinset_univ] at h
  rw [← h, ← prod_univ_sum, prod_eq_single i]
  · simp
  · intro j _ hj
    rw [update_of_ne hj]
    exact hσ t (mem_range.1 ht) j hj
  · simp

end Empirical

section Game

variable [Fintype N] [DecidableEq N] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- The payoff sequence of player `i` against the other players' mixed strategies: at time `t`,
the payoff of the action `b` is the expected utility of the pure deviation to `b` from the mixed
profile `σ t`. -/
noncomputable def deviationPayoff (u : N → (∀ i, A i) → ℝ) (σ : ℕ → ∀ i, A i → ℝ) (i : N) :
    ℕ → A i → ℝ :=
  fun t b ↦ expectedUtility u (Function.update (σ t) i (Pi.single b 1)) i

/-- The payoff of the action `b` at time `t` is the expected utility of the pure deviation to
`b` from the mixed profile `σ t`. -/
theorem deviationPayoff_apply (u : N → (∀ i, A i) → ℝ) (σ : ℕ → ∀ i, A i → ℝ) (i : N) (t : ℕ)
    (b : A i) :
    deviationPayoff u σ i t b = expectedUtility u (Function.update (σ t) i (Pi.single b 1)) i :=
  (rfl)

/-- The expected payoff `σ t i ⬝ᵥ deviationPayoff u σ i t` of the play of player `i` at time `t`
is its expected utility under the mixed profile `σ t`. -/
theorem dotProduct_deviationPayoff (u : N → (∀ i, A i) → ℝ) (σ : ℕ → ∀ i, A i → ℝ) (i : N)
    (t : ℕ) : σ t i ⬝ᵥ deviationPayoff u σ i t = expectedUtility u (σ t) i := by
  simpa only [dotProduct, deviationPayoff_apply] using
    (expectedUtility_eq_dotProduct u (σ t) i i).symm

/-- If no change of its own action raises the utility of player `i` by more than `Δ`, whatever the
others do, and the other players play mixed strategies, then the payoff sequence of player `i` has
range `Δ`. -/
theorem hasRange_deviationPayoff {u : N → (∀ i, A i) → ℝ} {σ : ℕ → ∀ i, A i → ℝ} {i : N} {Δ : ℝ}
    (hu : ∀ a b, u i (update a i b) - u i a ≤ Δ) (hσ : ∀ t, ∀ j ≠ i, σ t j ∈ simplex (A j)) :
    HasRange (deviationPayoff u σ i) Δ := by
  refine hasRange_iff.2 fun t b c ↦ ?_
  -- Compare the deviation to `b` with the mixed profile in which player `i` plays `c`.
  have hτ : ∀ j, update (σ t) i (Pi.single c 1) j ∈ simplex (A j) := fun j ↦ by
    rcases eq_or_ne j i with rfl | hj
    · simpa only [update_self] using single_mem_simplex c
    · simpa only [update_of_ne hj] using hσ t j hj
  have h := sum_prod_mul_update_eq u (update (σ t) i (Pi.single c 1)) i fun _ ↦ b
  simp only [update_idem, update_self, ← sum_mul, sum_pi_single', mem_univ, ite_true,
    one_mul] at h
  rw [deviationPayoff_apply, deviationPayoff_apply, ← h, expectedUtility_def, ← sum_sub_distrib]
  simp only [← mul_sub]
  exact dotProduct_le_of_mem_simplex (prod_mem_simplex hτ) fun a ↦ hu a b

/-- In a game of two players with payoff matrices `M 0` and `M 1`, the payoffs of the rows against
the column player's strategies `σ t 1` are `M 0 *ᵥ σ t 1`. -/
theorem deviationPayoff_fin_two_zero {A : Fin 2 → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (M : Fin 2 → Matrix (A 0) (A 1) ℝ) (σ : ℕ → ∀ i, A i → ℝ) (t : ℕ) :
    deviationPayoff (fun i a ↦ M i (a 0) (a 1)) σ 0 t = M 0 *ᵥ σ t 1 := by
  funext b
  simp [deviationPayoff_apply, expectedUtility_fin_two, mulVec, dotProduct, Pi.single_apply,
    mul_comm]

/-- In a game of two players with payoff matrices `M 0` and `M 1`, the payoffs of the columns
against the row player's strategies `σ t 0` are `σ t 0 ᵥ* M 1`. -/
theorem deviationPayoff_fin_two_one {A : Fin 2 → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (M : Fin 2 → Matrix (A 0) (A 1) ℝ) (σ : ℕ → ∀ i, A i → ℝ) (t : ℕ) :
    deviationPayoff (fun i a ↦ M i (a 0) (a 1)) σ 1 t = σ t 0 ᵥ* M 1 := by
  funext b
  simp [deviationPayoff_apply, expectedUtility_fin_two, vecMul, dotProduct, Pi.single_apply]

/-- The gain of player `i` from replacing each action `c` by `φ c` under the empirical
distribution is `1 / T` times the sum over `t < T` of the `σ t i`-averages of the gains
`deviationPayoff u σ i t (φ c) - deviationPayoff u σ i t c`. -/
theorem sum_empiricalDistribution_mul_update_sub (u : N → (∀ i, A i) → ℝ)
    (σ : ℕ → ∀ i, A i → ℝ) (i : N) (T : ℕ) (φ : A i → A i) :
    ∑ a, empiricalDistribution σ T a * u i (update a i (φ (a i))) -
        ∑ a, empiricalDistribution σ T a * u i a =
      1 / (T : ℝ) * ∑ t ∈ range T, ∑ c, σ t i c *
        (deviationPayoff u σ i t (φ c) - deviationPayoff u σ i t c) := by
  rw [sum_empiricalDistribution_mul, sum_empiricalDistribution_mul, ← mul_sub,
    ← sum_sub_distrib]
  refine congrArg _ (sum_congr rfl fun t _ ↦ ?_)
  rw [sum_prod_mul_update_eq, ← expectedUtility_def, ← dotProduct_deviationPayoff]
  simp only [dotProduct, mul_sub, sum_sub_distrib, deviationPayoff_apply]

/-- **No external regret gives a coarse correlated equilibrium.** If each player `i` plays mixed
strategies for `T ≥ 1` rounds with external regret at most `R i` against its payoff sequence
`deviationPayoff u σ i`, the empirical distribution of the product profiles is a coarse
correlated equilibrium with tolerances `R i / T`. -/
theorem isCoarseCorrelatedEq_of_regret (u : N → (∀ i, A i) → ℝ) (σ : ℕ → ∀ i, A i → ℝ)
    {T : ℕ} (hσ : ∀ t < T, ∀ i, σ t i ∈ simplex (A i)) (hT : 1 ≤ T) (R : N → ℝ)
    (hR : ∀ i b, regret (fun t ↦ σ t i) (deviationPayoff u σ i) T b ≤ R i) :
    IsCoarseCorrelatedEq u (empiricalDistribution σ T) fun i ↦ R i / T := by
  refine isCoarseCorrelatedEq_iff.2 ⟨empiricalDistribution_mem_simplex hσ (by omega), fun i b ↦ ?_⟩
  have h := sum_empiricalDistribution_mul_update_sub u σ i T fun _ ↦ b
  have hreg : ∑ t ∈ range T, ∑ c, σ t i c *
      (deviationPayoff u σ i t b - deviationPayoff u σ i t c) =
        regret (fun t ↦ σ t i) (deviationPayoff u σ i) T b := by
    rw [regret_def]
    exact sum_congr rfl fun t ht ↦
      sum_mul_sub_eq_sub_dotProduct (mem_simplex_iff.1 (hσ t (mem_range.1 ht) i)).2 _ _
  have hle : 1 / (T : ℝ) * regret (fun t ↦ σ t i) (deviationPayoff u σ i) T b ≤
      1 / (T : ℝ) * R i :=
    mul_le_mul_of_nonneg_left (hR i b) (by positivity)
  rw [hreg] at h
  have hdiv : R i / T = 1 / (T : ℝ) * R i := by ring
  linarith

/-- **No swap regret gives a correlated equilibrium.** If each player `i` plays mixed strategies
for `T ≥ 1` rounds with swap regret at most `SR i` against its payoff sequence
`deviationPayoff u σ i`, the empirical distribution of the product profiles is a correlated
equilibrium with tolerances `SR i / T`. -/
theorem isCorrelatedEq_of_swapRegret (u : N → (∀ i, A i) → ℝ) (σ : ℕ → ∀ i, A i → ℝ)
    {T : ℕ} (hσ : ∀ t < T, ∀ i, σ t i ∈ simplex (A i)) (hT : 1 ≤ T) (SR : N → ℝ)
    (hSR : ∀ i, swapRegret (fun t ↦ σ t i) (deviationPayoff u σ i) T ≤ SR i) :
    IsCorrelatedEq u (empiricalDistribution σ T) fun i ↦ SR i / T := by
  refine isCorrelatedEq_iff.2 ⟨empiricalDistribution_mem_simplex hσ (by omega), fun i φ ↦ ?_⟩
  have h := sum_empiricalDistribution_mul_update_sub u σ i T φ
  have hsw : ∑ t ∈ range T, ∑ c, σ t i c *
      (deviationPayoff u σ i t (φ c) - deviationPayoff u σ i t c) ≤ SR i :=
    (le_swapRegret (fun t ↦ σ t i) (deviationPayoff u σ i) T φ).trans (hSR i)
  have hle := mul_le_mul_of_nonneg_left hsw (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))
  have hdiv : SR i / T = 1 / (T : ℝ) * SR i := by ring
  linarith

/-- With one round, the product distribution of a mixed profile is a correlated equilibrium with
the swap regrets of that round as tolerances. -/
example (u : N → (∀ i, A i) → ℝ) (σ : ℕ → ∀ i, A i → ℝ)
    (hσ : ∀ i, σ 0 i ∈ simplex (A i)) :
    IsCorrelatedEq u (empiricalDistribution σ 1)
      fun i ↦ swapRegret (fun t ↦ σ t i) (deviationPayoff u σ i) 1 := by
  simpa using isCorrelatedEq_of_swapRegret u σ (fun t ht ↦ by rwa [Nat.lt_one_iff.1 ht]) le_rfl _
    fun _ ↦ le_rfl

/-- If both players of a game with two actions each play action `0` in the first round and action
`1` in the second, the empirical distribution puts weight `1 / 2` on each of the profiles `(0, 0)`
and `(1, 1)`. The product of the averaged strategies would put weight `1 / 4` on every profile. -/
example : empiricalDistribution (A := fun _ : Fin 2 ↦ Fin 2)
      (fun t _ ↦ if t = 0 then ![1, 0] else ![0, 1]) 2 =
    fun a ↦ !![1 / 2, 0; 0, 1 / 2] (a 0) (a 1) := by
  funext a
  simp only [empiricalDistribution_apply, sum_range_succ, range_zero, sum_empty,
    Fin.prod_univ_two]
  generalize a 0 = x, a 1 = y
  fin_cases x <;> fin_cases y <;> norm_num

/-- In matching pennies, if player `1` plays its first action, the payoffs of player `0` are
`![1, -1]`, whatever player `0` plays. If player `0` plays `![1 / 4, 3 / 4]`, its expected payoff
is `-1 / 2`. -/
example (σ : ℕ → Fin 2 → Fin 2 → ℝ) (h₁ : σ 0 1 = ![1, 0]) :
    let u := fun (i : Fin 2) (a : Fin 2 → Fin 2) ↦
      (![!![1, -1; -1, 1], !![-1, 1; 1, -1]] i : Matrix (Fin 2) (Fin 2) ℝ) (a 0) (a 1)
    deviationPayoff u σ 0 0 = ![1, -1] ∧
      (σ 0 0 = ![1 / 4, 3 / 4] → σ 0 0 ⬝ᵥ deviationPayoff u σ 0 0 = -1 / 2) := by
  have h := deviationPayoff_fin_two_zero (A := fun _ ↦ Fin 2)
    ![!![1, -1; -1, 1], !![-1, 1; 1, -1]] σ 0
  rw [h₁] at h
  refine ⟨h.trans ?_, fun h₀ ↦ ?_⟩
  · simp [← List.ofFn_inj]
  · rw [h₀]
    refine (congrArg _ h).trans ?_
    norm_num [mulVec, dotProduct, Fin.sum_univ_two]

end Game

end TauCeti
