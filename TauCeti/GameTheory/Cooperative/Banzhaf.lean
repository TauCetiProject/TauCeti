/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The Banzhaf value

`banzhafValue` uses `Finset.powerset` to average a player's marginal contribution over all
coalitions that exclude that player. `banzhafValue_add` and `banzhafValue_smul` establish
linearity on arbitrary worth functions, without requiring the empty coalition to have worth zero.

For the Banzhaf index in voting games, see Dubey and Shapley,
*Mathematical properties of the Banzhaf power index* (1979).
-/

public noncomputable section

namespace TauCeti

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Banzhaf value of player `i` for the worth function `v` is the sum of their marginal
contributions over coalitions not containing `i`, divided by the number of such coalitions. -/
def banzhafValue (v : Finset ι → ℝ) : ι → ℝ := fun i ↦
  (∑ S ∈ (univ.erase i).powerset, (v (insert i S) - v S)) / 2 ^ (Fintype.card ι - 1)

/-- The coalition formula for the Banzhaf value of player `i` in the worth function `v`. -/
theorem banzhafValue_eq_sum (v : Finset ι → ℝ) (i : ι) :
    banzhafValue v i =
      (∑ S ∈ (univ.erase i).powerset, (v (insert i S) - v S)) / 2 ^ (Fintype.card ι - 1) :=
  (rfl)

/-- `banzhafValue` preserves addition of worth functions `v` and `w`. -/
@[simp]
theorem banzhafValue_add (v w : Finset ι → ℝ) :
    banzhafValue (v + w) = banzhafValue v + banzhafValue w := by
  ext i
  simp only [banzhafValue_eq_sum, Pi.add_apply, add_sub_add_comm, sum_add_distrib, add_div]

/-- `banzhafValue` preserves scalar multiplication of a worth function `v` by `c`. -/
@[simp]
theorem banzhafValue_smul (c : ℝ) (v : Finset ι → ℝ) :
    banzhafValue (c • v) = c • banzhafValue v := by
  ext i
  simp only [banzhafValue_eq_sum, Pi.smul_apply, smul_eq_mul, ← mul_sub, ← mul_sum, mul_div_assoc]

/-- The zero worth function has zero `banzhafValue`. -/
@[simp]
theorem banzhafValue_zero : banzhafValue (0 : Finset ι → ℝ) = 0 := by
  ext i
  simp only [banzhafValue_eq_sum, Pi.zero_apply, sub_self, sum_const_zero, zero_div]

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
