/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card

/-!
# The Banzhaf value

`banzhafValue` uses `Finset.expect` to average a player's marginal contribution over the
`Finset.powerset` of the other players. `banzhafValue_add` and `banzhafValue_smul` establish
linearity on arbitrary worth functions, without requiring the empty coalition to have worth zero.

For the Banzhaf index in voting games, see Dubey and Shapley,
*Mathematical properties of the Banzhaf power index* (1979).
-/

public noncomputable section

namespace TauCeti

open Finset

variable {ι : Type*} [Fintype ι]

open Classical in
/-- The Banzhaf value of player `i` for the worth function `v` is the sum of their marginal
contributions over coalitions not containing `i`, divided by the number of such coalitions. -/
def banzhafValue (v : Finset ι → ℝ) : ι → ℝ := fun i ↦
  Finset.expect (univ.erase i).powerset (fun S ↦ v (insert i S) - v S)

open Classical in
/-- Evaluating `banzhafValue` at `i` averages the marginal contribution over coalitions
not containing `i`. -/
@[simp]
theorem banzhafValue_apply (v : Finset ι → ℝ) (i : ι) :
    banzhafValue v i = Finset.expect (univ.erase i).powerset (fun S ↦ v (insert i S) - v S) := by
  rw [banzhafValue]

open Classical in
/-- The coalition formula for the Banzhaf value of player `i` in the worth function `v`. -/
theorem banzhafValue_eq_sum (v : Finset ι → ℝ) (i : ι) :
    banzhafValue v i =
      (∑ S ∈ (univ.erase i).powerset, (v (insert i S) - v S)) / 2 ^ (Fintype.card ι - 1) := by
  have hcard : (univ.erase i).powerset.card = 2 ^ (Fintype.card ι - 1) := by
    rw [card_powerset, card_erase_of_mem (mem_univ i), card_univ]
  rw [banzhafValue_apply, expect_eq_sum_div_card, hcard]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

/-- `banzhafValue` preserves addition of worth functions `v` and `w`. -/
@[simp]
theorem banzhafValue_add (v w : Finset ι → ℝ) :
    banzhafValue (v + w) = banzhafValue v + banzhafValue w := by
  ext i
  simp only [Pi.add_apply, banzhafValue_apply, add_sub_add_comm, expect_add_distrib]

/-- `banzhafValue` preserves scalar multiplication of a worth function `v` by `c`. -/
@[simp]
theorem banzhafValue_smul (c : ℝ) (v : Finset ι → ℝ) :
    banzhafValue (c • v) = c • banzhafValue v := by
  ext i
  simp only [Pi.smul_apply, banzhafValue_apply, ← smul_sub, smul_expect]

/-- The zero worth function has zero `banzhafValue`. -/
@[simp]
theorem banzhafValue_zero : banzhafValue (0 : Finset ι → ℝ) = 0 := by
  ext i
  simp only [Pi.zero_apply, banzhafValue_apply, sub_self, expect_const_zero]

/-- The Banzhaf value of the negation of `v` is the negation of its Banzhaf value. -/
@[simp]
theorem banzhafValue_neg (v : Finset ι → ℝ) : banzhafValue (-v) = -banzhafValue v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← banzhafValue_add, neg_add_cancel, banzhafValue_zero]

/-- The Banzhaf value of `v - w` is the difference of the Banzhaf values of `v` and `w`. -/
@[simp]
theorem banzhafValue_sub (v w : Finset ι → ℝ) :
    banzhafValue (v - w) = banzhafValue v - banzhafValue w := by
  simp only [sub_eq_add_neg, banzhafValue_add, banzhafValue_neg]

end TauCeti
