/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.MaximalChains
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Units

/-!
# Regression examples: units of incidence algebras and chain counts

The unit criterion is checked over `ℤ`, and the recursion for the inverse over `ℚ` on the
two-element chain. The counts of chains are checked on small posets: `(ζ - 1)³` and `(2 - ζ)⁻¹` on
the boolean algebra of rank two, `(2 - ζ)⁻¹` on the three-element chain, the inverse of `1 - κ` for
the indicator `κ` of the relation `x + 2 ≤ y` on `ℕ`, whose values are the numbers of compositions
into parts at least `2`, and the number of maximal chains of the boolean algebra of rank two.
-/

open Finset IncidenceAlgebra TauCeti
open scoped Ring

/-! ### Units -/

-- On the chain `0 < 1`, a function with the value `2` at `(0, 0)` is not a unit over `ℤ`.
example (f : IncidenceAlgebra ℤ (Fin 2)) (h0 : f 0 0 = 2) : ¬IsUnit f := fun h =>
  absurd (Int.isUnit_iff.1 (h0 ▸ isUnit_iff_forall_isUnit_apply_self.1 h 0)) (by decide)

-- Over `ℚ`, the inverse of the function with the values `2`, `1`, `3` at `(0, 0)`, `(0, 1)`,
-- `(1, 1)` has the values `1/2`, `-1/6`, `1/3`.
example (f : IncidenceAlgebra ℚ (Fin 2)) (h0 : f 0 0 = 2) (h01 : f 0 1 = 1) (h1 : f 1 1 = 3) :
    f⁻¹ʳ 0 0 = 1 / 2 ∧ f⁻¹ʳ 0 1 = -1 / 6 ∧ f⁻¹ʳ 1 1 = 1 / 3 := by
  have hf : IsUnit f :=
    isUnit_iff_forall_isUnit_apply_self.2 fun a => by fin_cases a <;> simp [h0, h1]
  have h (a : Fin 2) : f⁻¹ʳ a a = (f a a)⁻¹ := by
    rw [inverse_apply_self hf, Ring.inverse_eq_inv]
  refine ⟨by rw [h, h0]; norm_num, ?_, by rw [h, h1]; norm_num⟩
  rw [inverse_apply_of_ne f (by decide), (by decide : Ioc (0 : Fin 2) 1 = {1}), sum_singleton, h,
    Ring.inverse_eq_inv, h0, h01, h1]
  norm_num

-- Over `ℤ` the values on the diagonal may be any units, for instance `-1`.
example {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]
    (f : IncidenceAlgebra ℤ P) (hf : ∀ a, f a a = -1) : IsUnit f :=
  isUnit_iff_forall_isUnit_apply_self.2 fun a => by simp [hf]

/-! ### All chains -/

-- On the subsets of a two-element set, `(ζ - 1)³ = 0`.
example : (zeta ℤ - 1 : IncidenceAlgebra ℤ (Finset (Fin 2))) ^ 3 = 0 := by
  ext a b
  refine pow_apply_eq_zero_of_rank_lt _ card zeta_sub_one_apply_self card_strictMono ?_
  have := card_le_univ b
  rw [Fintype.card_fin] at this
  omega

-- There are three chains from the empty set to a two-element set, one of length `1` and two of
-- length `2`.
example : (2 - zeta ℤ : IncidenceAlgebra ℤ (Finset (Fin 2)))⁻¹ʳ ∅ univ = 3 := by
  have h : Ico ∅ (univ : Finset (Fin 2)) = {∅, {0}, {1}} := by decide
  rw [inverse_two_sub_zeta_apply, ← sum_range_numChains le_rfl,
    (by decide : #(Icc ∅ (univ : Finset (Fin 2))) = 4)]
  simp only [sum_range_succ, sum_range_zero, numChains_succ, numChains_zero, h]
  decide

-- There are two chains from the least to the greatest element of a three-element chain.
example : (2 - zeta ℤ : IncidenceAlgebra ℤ (Fin 3))⁻¹ʳ 0 2 = 2 := by
  have h : Ico (0 : Fin 3) 2 = {0, 1} := by decide
  rw [inverse_two_sub_zeta_apply, ← sum_range_numChains le_rfl,
    (by decide : #(Icc (0 : Fin 3) 2) = 3)]
  simp only [sum_range_succ, sum_range_zero, numChains_succ, numChains_zero, h]
  decide

/-! ### Chains with prescribed steps -/

-- For the relation `x + 2 ≤ y` on `ℕ`, the inverse of `1 - κ` counts compositions into parts at
-- least `2`. For `0, …, 5` there are `1, 0, 1, 1, 2, 3` of them.
example (κ : IncidenceAlgebra ℤ ℕ)
    (hκ : κ = indicator ℤ (fun x y => x + 2 ≤ y) fun _ _ h => by omega) :
    (List.range 6).map ((1 - κ)⁻¹ʳ 0) = [1, 0, 1, 1, 2, 3] := by
  have hunit : IsUnit (1 - κ) := hκ ▸ isUnit_one_sub_indicator _
  have hdiag (a : ℕ) : (1 - κ) a a = 1 := by simp [IncidenceAlgebra.sub_apply, hκ]
  have hself (a : ℕ) : (1 - κ)⁻¹ʳ a a = 1 := by
    rw [inverse_apply_self hunit, hdiag, Ring.inverse_one]
  -- the recursion for the inverse, by the first part `x - a ≥ 2`
  have hrec {a b : ℕ} (hab : a ≠ b) :
      (1 - κ)⁻¹ʳ a b = ∑ x ∈ Ioc a b, if a + 2 ≤ x then (1 - κ)⁻¹ʳ x b else 0 := by
    rw [inverse_apply_of_ne _ hab, hdiag, Ring.inverse_one, one_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun x hx => ?_
    simp [IncidenceAlgebra.sub_apply, hκ, (mem_Ioc.1 hx).1.ne]
  simp [List.range_succ, hrec, hself, sum_Ioc_succ_top]

/-! ### Maximal chains -/

-- The subsets of a two-element set have two maximal chains.
example : Nat.card (Flag (Finset (Fin 2))) = 2 := by
  have h : Ico ∅ (univ : Finset (Fin 2)) = {∅, {0}, {1}} := by decide
  rw [natCard_flag_eq_numChains, Finset.grade_eq]
  simp only [top_eq_univ, bot_eq_empty, card_univ, Fintype.card_fin, numChains_succ,
    numChains_zero, h]
  decide
