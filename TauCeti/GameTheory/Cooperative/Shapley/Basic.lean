/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Cooperative.MarginalVector
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Shapley value

The Shapley value averages a player's marginal contribution over coalitions, with factorial
weights. Equivalently, it is the average of the marginal vectors over all player orders.
The weights are positive and sum to one, so constant marginal contributions are recovered.
The construction is linear in the worth function and does not require the empty coalition
to have worth zero.

The coalition formula and its random-order interpretation follow L. S. Shapley,
*A value for n-person games*, RAND P-295 (1952), formulas (12)–(13) and Section 6.
-/

public noncomputable section

open Finset
open scoped Nat

namespace Nat

/-- The coefficient of a coalition of size `k` in the Shapley formula for `n` players. -/
def shapleyWeight (n k : ℕ) : ℝ :=
  (k.factorial : ℝ) * (n - k - 1).factorial / n.factorial

/-- The factorial expression for a Shapley weight. -/
theorem shapleyWeight_def (n k : ℕ) :
    shapleyWeight n k = (k.factorial : ℝ) * (n - k - 1).factorial / n.factorial := (rfl)

/-- Shapley weights are strictly positive. -/
theorem shapleyWeight_pos (n k : ℕ) : 0 < shapleyWeight n k := by
  rw [shapleyWeight_def]
  positivity

/-- The Shapley weights are symmetric: a coalition of size `k` among the other `n - 1`
players has the same weight as its complement there, of size `n - 1 - k`. -/
theorem shapleyWeight_sub_one_sub {n k : ℕ} (hk : k ≤ n - 1) :
    shapleyWeight n (n - 1 - k) = shapleyWeight n k := by
  rw [shapleyWeight_def, shapleyWeight_def, show n - (n - 1 - k) - 1 = k by omega,
    show n - 1 - k = n - k - 1 by omega, mul_comm]

end Nat

namespace TauCeti

open Nat (shapleyWeight shapleyWeight_def)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Shapley value is the factorially weighted sum of marginal contributions over
coalitions that do not contain the player. -/
def shapleyValue (v : Finset ι → ℝ) (i : ι) : ℝ :=
  ∑ S ∈ (univ.erase i).powerset,
    shapleyWeight (Fintype.card ι) S.card * (v (insert i S) - v S)

/-- The coalition formula for the Shapley value. -/
theorem shapleyValue_def (v : Finset ι → ℝ) (i : ι) :
    shapleyValue v i = ∑ S ∈ (univ.erase i).powerset,
      shapleyWeight (Fintype.card ι) S.card * (v (insert i S) - v S) := (rfl)

/-- The Shapley value is the average marginal payoff over all orders of the players. -/
theorem shapleyValue_eq_sum_marginalVector (v : Finset ι → ℝ) (i : ι) :
    shapleyValue v i =
      (∑ σ : ι ≃ Fin (Fintype.card ι), marginalVector v σ i) /
        (Fintype.card ι).factorial := by
  have hmap (σ : ι ≃ Fin (Fintype.card ι)) (_ : σ ∈ univ) :
      predecessors σ i ∈ (univ.erase i).powerset := by
    simp only [mem_powerset, subset_erase, subset_univ, true_and]
    simp
  simp_rw [marginalVector_apply]
  rw [← sum_fiberwise_of_maps_to' hmap (fun S ↦ v (insert i S) - v S),
    sum_div, shapleyValue_def]
  refine sum_congr rfl fun S hS ↦ ?_
  have hi : i ∉ S := (subset_erase.mp (mem_powerset.mp hS)).2
  rw [sum_const, nsmul_eq_mul, card_filter_predecessors_eq hi, Nat.cast_mul,
    shapleyWeight_def, tsub_right_comm (a := Fintype.card ι) (b := 1) (c := #S)]
  ring

/-- The Shapley value of an additive worth function is its vector of singleton payoffs. -/
@[simp]
theorem shapleyValue_fun_sum_eq_self (a : ι → ℝ) :
    shapleyValue (fun S ↦ ∑ j ∈ S, a j) = a := by
  ext i
  rw [shapleyValue_eq_sum_marginalVector]
  simp only [marginalVector_fun_sum_eq_self, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_equiv (Fintype.equivFin ι)]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- The coalition weights in the Shapley formula sum to one. -/
@[simp]
theorem sum_shapleyWeight (i : ι) :
    ∑ S ∈ (univ.erase i).powerset, shapleyWeight (Fintype.card ι) S.card = 1 := by
  have h := congrFun (shapleyValue_fun_sum_eq_self (fun _ : ι ↦ (1 : ℝ))) i
  rw [shapleyValue_def] at h
  convert h using 1
  refine sum_congr rfl fun S hS ↦ ?_
  have hi : i ∉ S := (subset_erase.mp (mem_powerset.mp hS)).2
  simp [sum_insert hi]

/-- Shapley values preserve addition of worth functions. -/
@[simp]
theorem shapleyValue_add (v w : Finset ι → ℝ) :
    shapleyValue (v + w) = shapleyValue v + shapleyValue w := by
  ext i
  simp only [shapleyValue_eq_sum_marginalVector, marginalVector_add, Pi.add_apply,
    sum_add_distrib, add_div]

/-- Shapley values preserve scalar multiplication of worth functions. -/
@[simp]
theorem shapleyValue_smul (c : ℝ) (v : Finset ι → ℝ) :
    shapleyValue (c • v) = c • shapleyValue v := by
  ext i
  simp only [shapleyValue_eq_sum_marginalVector, marginalVector_smul, Pi.smul_apply,
    smul_eq_mul, ← mul_sum, mul_div_assoc]

/-- The linear map sending a worth function to its Shapley payoff vector. -/
def shapleyValueLinearMap : (Finset ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun := shapleyValue
  map_add' := shapleyValue_add
  map_smul' := shapleyValue_smul

/-- The Shapley linear map evaluates to the Shapley value. -/
@[simp]
theorem shapleyValueLinearMap_apply (v : Finset ι → ℝ) :
    shapleyValueLinearMap v = shapleyValue v := (rfl)

/-- The zero worth function has zero Shapley value. -/
@[simp]
theorem shapleyValue_zero : shapleyValue (0 : Finset ι → ℝ) = 0 :=
  map_zero shapleyValueLinearMap

/-- Shapley values preserve negation of worth functions. -/
@[simp]
theorem shapleyValue_neg (v : Finset ι → ℝ) :
    shapleyValue (-v) = -shapleyValue v :=
  map_neg shapleyValueLinearMap v

/-- Shapley values preserve subtraction of worth functions. -/
@[simp]
theorem shapleyValue_sub (v w : Finset ι → ℝ) :
    shapleyValue (v - w) = shapleyValue v - shapleyValue w :=
  map_sub shapleyValueLinearMap v w

/-- With only one player, the Shapley payoff is the difference between the singleton
and empty worths. -/
@[simp]
theorem shapleyValue_of_subsingleton [Subsingleton ι] (v : Finset ι → ℝ) (i : ι) :
    shapleyValue v i = v {i} - v ∅ := by
  let : Unique ι := uniqueOfSubsingleton i
  simp [shapleyValue_def, univ_unique, Unique.default_eq i, shapleyWeight_def]

/-- For two distinct players exhausting the player set, each of a player's two possible
marginal contributions has weight one half. -/
theorem shapleyValue_of_pair (v : Finset ι → ℝ) {i j : ι} (hij : i ≠ j)
    (hu : (univ : Finset ι) = {i, j}) :
    shapleyValue v i = ((v {i} - v ∅) + (v {i, j} - v {j})) / 2 := by
  have hn : Fintype.card ι = 2 := by rw [← card_univ, hu, card_pair hij]
  have hp : ({j} : Finset ι).powerset = {∅, {j}} := by
    ext S
    simp [subset_singleton_iff]
  simp [shapleyValue_def, hu, hn, hij, hp, shapleyWeight_def]
  ring

/-! ### Examples -/

private theorem shapleyValue_fin_three_zero (v : Finset (Fin 3) → ℝ) :
    shapleyValue v 0 = (v {0} - v ∅) / 3 + (v {0, 1} - v {1}) / 6 +
      (v {0, 2} - v {2}) / 6 + (v {0, 1, 2} - v {1, 2}) / 3 := by
  have hp : (univ.erase (0 : Fin 3)).powerset = {∅, {1}, {2}, {1, 2}} := by decide
  rw [shapleyValue_def, hp]
  simp (disch := decide) only [sum_insert, sum_singleton]
  norm_num [shapleyWeight_def, Nat.factorial]
  ring

-- In the three-player majority game, only singleton predecessor coalitions contribute.
example : shapleyValue (fun S : Finset (Fin 3) ↦ if 2 ≤ S.card then 1 else 0) 0 = 1 / 3 := by
  rw [shapleyValue_fin_three_zero]
  norm_num

-- The player holding the unique left glove has value two thirds.
example : shapleyValue (fun S : Finset (Fin 3) ↦
    if 0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S) then 1 else 0) 0 = 2 / 3 := by
  rw [shapleyValue_fin_three_zero]
  norm_num

-- A nonzero empty worth is subtracted, even in the one-player case.
example : shapleyValue (fun S : Finset (Fin 1) ↦ if S = ∅ then 1 else 3) 0 = 2 := by
  rw [shapleyValue_of_subsingleton]
  norm_num

end TauCeti
