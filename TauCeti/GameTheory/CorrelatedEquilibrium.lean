/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Regret.Basic
import TauCeti.Data.Matrix.DotProduct
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correlated equilibria of no-regret play

In a finite game, the players `N` choose actions `A i`, and `u i a` is the utility of player `i`
at the action profile `a : ∀ i, A i`. A mixed profile `σ : ∀ i, A i → ℝ` gives player `i` the
expected utility `∑ a, (∏ j, σ j (a j)) * u i a`. A correlated distribution is a point `μ` of the
simplex on the action profiles. It is a correlated equilibrium if no player gains more than its
tolerance `ε i` in expectation by replacing each recommended action `a i` by `φ (a i)`, and a
coarse correlated equilibrium if this holds for the constant replacements.

If each player plays the mixed strategy `σ t i` at the times `t < T`, the payoff sequence of
player `i` is the expected utility of each pure deviation against the other players. This file
shows that the empirical distribution of the product profiles is a coarse correlated equilibrium
with tolerances `R i / T` when the external regrets are at most `R i`, and a correlated
equilibrium with tolerances `SR i / T` when the swap regrets are at most `SR i`.

## Main definitions

* `TauCeti.expectedUtility u σ i`: the expected utility of player `i` under the mixed profile `σ`.
* `TauCeti.IsCoarseCorrelatedEq u μ ε` and `TauCeti.IsCorrelatedEq u μ ε`: coarse correlated and
  correlated equilibria with per-player tolerances `ε`.
* `TauCeti.deviationPayoff u σ i`: the payoff sequence of player `i` against the other players'
  mixed strategies.
* `TauCeti.empiricalDistribution σ T`: the average of the product distributions of the mixed
  profiles `σ t` for `t < T`.

## Main statements

* `TauCeti.IsCorrelatedEq.isCoarseCorrelatedEq`: a correlated equilibrium is coarse correlated.
* `TauCeti.dotProduct_deviationPayoff`: `σ t i ⬝ᵥ deviationPayoff u σ i t` is the expected
  utility of player `i` at time `t`.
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

end Empirical

section Game

variable [Fintype N] [DecidableEq N] [∀ i, Fintype (A i)]

/-- The expected utility of player `i` under the mixed profile `σ`. -/
noncomputable def expectedUtility (u : N → (∀ i, A i) → ℝ) (σ : ∀ i, A i → ℝ) (i : N) : ℝ :=
  ∑ a : ∀ j, A j, (∏ j, σ j (a j)) * u i a

/-- The expected utility is the sum over the action profiles `a` of the probability
`∏ j, σ j (a j)` of `a` times the utility `u i a`. -/
theorem expectedUtility_def (u : N → (∀ i, A i) → ℝ) (σ : ∀ i, A i → ℝ) (i : N) :
    expectedUtility u σ i = ∑ a : ∀ j, A j, (∏ j, σ j (a j)) * u i a :=
  (rfl)

/-- `μ` is a coarse correlated equilibrium with per-player tolerances `ε`: it is a distribution on
the action profiles, and no player `i` gains more than `ε i` by a constant deviation `b`. -/
def IsCoarseCorrelatedEq (u : N → (∀ i, A i) → ℝ) (μ : (∀ i, A i) → ℝ) (ε : N → ℝ) : Prop :=
  μ ∈ simplex (∀ i, A i) ∧
    ∀ i, ∀ b : A i, ∑ a, μ a * u i (Function.update a i b) ≤ ∑ a, μ a * u i a + ε i

/-- `μ` is a correlated equilibrium with per-player tolerances `ε`: it is a distribution on the
action profiles, and no player `i` gains more than `ε i` by replacing each recommended action
`a i` by `φ (a i)`. -/
def IsCorrelatedEq (u : N → (∀ i, A i) → ℝ) (μ : (∀ i, A i) → ℝ) (ε : N → ℝ) : Prop :=
  μ ∈ simplex (∀ i, A i) ∧
    ∀ i, ∀ φ : A i → A i,
      ∑ a, μ a * u i (Function.update a i (φ (a i))) ≤ ∑ a, μ a * u i a + ε i

/-- Unfolds `IsCoarseCorrelatedEq` into its two conditions. -/
theorem isCoarseCorrelatedEq_iff {u : N → (∀ i, A i) → ℝ} {μ : (∀ i, A i) → ℝ} {ε : N → ℝ} :
    IsCoarseCorrelatedEq u μ ε ↔ μ ∈ simplex (∀ i, A i) ∧
      ∀ i, ∀ b : A i, ∑ a, μ a * u i (Function.update a i b) ≤ ∑ a, μ a * u i a + ε i :=
  Iff.rfl

/-- Unfolds `IsCorrelatedEq` into its two conditions. -/
theorem isCorrelatedEq_iff {u : N → (∀ i, A i) → ℝ} {μ : (∀ i, A i) → ℝ} {ε : N → ℝ} :
    IsCorrelatedEq u μ ε ↔ μ ∈ simplex (∀ i, A i) ∧
      ∀ i, ∀ φ : A i → A i,
        ∑ a, μ a * u i (Function.update a i (φ (a i))) ≤ ∑ a, μ a * u i a + ε i :=
  Iff.rfl

/-- A correlated equilibrium is a coarse correlated equilibrium with the same tolerances: a
constant deviation is the replacement by a constant map. -/
theorem IsCorrelatedEq.isCoarseCorrelatedEq {u : N → (∀ i, A i) → ℝ} {μ : (∀ i, A i) → ℝ}
    {ε : N → ℝ} (h : IsCorrelatedEq u μ ε) : IsCoarseCorrelatedEq u μ ε :=
  isCoarseCorrelatedEq_iff.2
    ⟨(isCorrelatedEq_iff.1 h).1, fun i b ↦ (isCorrelatedEq_iff.1 h).2 i fun _ ↦ b⟩

/-- The `empiricalDistribution σ T`-average of a function `g` of the action profiles is `1 / T`
times the sum over `t < T` of the averages of `g` under the product profiles `σ t`. -/
theorem sum_empiricalDistribution_mul (σ : ℕ → ∀ i, A i → ℝ) (T : ℕ) (g : (∀ i, A i) → ℝ) :
    ∑ a, empiricalDistribution σ T a * g a =
      1 / (T : ℝ) * ∑ t ∈ range T, ∑ a, (∏ j, σ t j (a j)) * g a := by
  simp only [empiricalDistribution_apply, mul_assoc, sum_mul, ← mul_sum]
  exact congrArg _ sum_comm

omit [DecidableEq N] [∀ i, Fintype (A i)] in
/-- If each `σ t` with `t < T` is a mixed profile and `T ≠ 0`, the empirical distribution is a
distribution on the action profiles. -/
theorem empiricalDistribution_mem_simplex [∀ i, Finite (A i)] {σ : ℕ → ∀ i, A i → ℝ} {T : ℕ}
    (hσ : ∀ t < T, ∀ i, σ t i ∈ simplex (A i)) (hT : T ≠ 0) :
    empiricalDistribution σ T ∈ simplex (∀ i, A i) := by
  classical
  have : ∀ i, Fintype (A i) := fun i ↦ Fintype.ofFinite (A i)
  refine mem_simplex_iff.2 ⟨fun a ↦ ?_, ?_⟩
  · rw [empiricalDistribution_apply]
    exact mul_nonneg (by positivity) (sum_nonneg fun t ht ↦ prod_nonneg fun j _ ↦
      (mem_simplex_iff.1 (hσ t (mem_range.1 ht) j)).1 _)
  · have h := sum_empiricalDistribution_mul σ T fun _ ↦ 1
    simp only [mul_one] at h
    have h1 (t : ℕ) (ht : t ∈ range T) : ∑ a : ∀ j, A j, ∏ j, σ t j (a j) = 1 :=
      (Fintype.prod_sum fun j x ↦ σ t j x).symm.trans
        (prod_eq_one fun j _ ↦ (mem_simplex_iff.1 (hσ t (mem_range.1 ht) j)).2)
    rw [h, sum_congr rfl h1, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact one_div_mul_cancel (Nat.cast_ne_zero.2 hT)

section Deviation

variable [∀ i, DecidableEq (A i)]

/-- Changing the action of player `i` from `c` to `d` maps the profiles with `a i = c`
bijectively onto those with `a i = d`. -/
@[to_additive /-- Changing the action of player `i` from `c` to `d` maps the profiles with
`a i = c` bijectively onto those with `a i = d`. -/]
theorem prod_filter_apply_eq_update {M : Type*} [CommMonoid M] (f : (∀ j, A j) → M) (i : N)
    (c d : A i) : ∏ a with a i = c, f (update a i d) = ∏ a with a i = d, f a := by
  refine prod_nbij' (update · i d) (update · i c) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro a _
    simp
  · intro a _
    simp
  · intro a ha
    rw [mem_filter] at ha
    rw [update_idem, ← ha.2, update_eq_self]
  · intro a ha
    rw [mem_filter] at ha
    rw [update_idem, ← ha.2, update_eq_self]

/-- The expected utility of player `i` when it plays the pure strategy `d` against the mixed
profile `σ` of the other players. -/
theorem expectedUtility_update_single (u : N → (∀ i, A i) → ℝ) (σ : ∀ i, A i → ℝ) (i : N)
    (d : A i) : expectedUtility u (update σ i (Pi.single d 1)) i =
      ∑ a with a i = d, (∏ j ∈ univ.erase i, σ j (a j)) * u i a := by
  rw [expectedUtility_def, sum_filter]
  refine sum_congr rfl fun a _ ↦ ?_
  have hprod : ∏ j, update σ i (Pi.single d 1) j (a j) =
      (Pi.single d 1 : A i → ℝ) (a i) * ∏ j ∈ univ.erase i, σ j (a j) := by
    rw [prod_congr rfl fun j _ ↦ apply_update (fun j (s : A j → ℝ) ↦ s (a j)) σ i _ j,
      prod_update_of_mem (mem_univ i), sdiff_singleton_eq_erase]
  rw [hprod, Pi.single_apply]
  split_ifs <;> simp only [one_mul, zero_mul]

/-- The expected utility of player `i` after it replaces each action `c` by `φ c`, under the
product of the mixed profile `σ`, is the `σ i`-average of the utilities of the pure deviations
`φ c` against the other players. -/
theorem sum_prod_mul_update_eq (u : N → (∀ i, A i) → ℝ) (σ : ∀ i, A i → ℝ) (i : N)
    (φ : A i → A i) :
    ∑ a, (∏ j, σ j (a j)) * u i (update a i (φ (a i))) =
      ∑ c, σ i c * expectedUtility u (update σ i (Pi.single (φ c) 1)) i := by
  rw [← sum_fiberwise univ (fun a : ∀ j, A j ↦ a i)]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [expectedUtility_update_single, ← sum_filter_apply_eq_update _ i c (φ c), mul_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  have hc : a i = c := (mem_filter.1 ha).2
  have hsplit : ∏ j, σ j (a j) = σ i (a i) * ∏ j ∈ univ.erase i, σ j (a j) :=
    (mul_prod_erase univ (fun j ↦ σ j (a j)) (mem_univ i)).symm
  have hrest : ∏ j ∈ univ.erase i, σ j (update a i (φ c) j) =
      ∏ j ∈ univ.erase i, σ j (a j) :=
    prod_congr rfl fun j hj ↦ by rw [update_of_ne (ne_of_mem_erase hj)]
  rw [hsplit, hrest, hc, mul_assoc]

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
  have h := sum_prod_mul_update_eq u (σ t) i id
  simp only [id_eq, update_eq_self] at h
  simp only [dotProduct, deviationPayoff_apply]
  rw [expectedUtility_def u (σ t) i, h]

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

end Deviation

end Game

end TauCeti
