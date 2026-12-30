/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SetFamily.GreedyCover
public import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Data.Fintype.Fin
import TauCeti.NumberTheory.Harmonic.Basic

/-!
# Sharpness of the harmonic bound for greedy set cover

For `n` elements, the family contains each singleton and the full universe. The latter costs
one. The singleton with index `i : Fin n` costs `(n - i)⁻¹`, so the increasing index order
corresponds to the descending sizes of the denominators. The greedy rule permits that order
and its total cost is exactly the harmonic number `H_n`. The full set gives a fractional
cover of cost one, attaining the harmonic bound.
-/

public section

namespace TauCeti

open Finset

/-- The set system in the harmonic tightness example: one full set and all singletons. -/
def harmonicTightSets (n : ℕ) : Option (Fin n) → Finset (Fin n)
  | none => univ
  | some i => {i}

/-- The cost of the full set is one; the singleton indexed by `i` costs `1/(n - i)`. -/
noncomputable def harmonicTightCost (n : ℕ) : Option (Fin n) → ℝ
  | none => 1
  | some i => ((n - i.val : ℕ) : ℝ)⁻¹

/-- Choose the singletons in increasing index order. -/
def harmonicTightChoices (n : ℕ) : List (Option (Fin n)) :=
  List.ofFn some

/-- The full set in the harmonic tightness family contains every index. -/
@[simp]
theorem harmonicTightSets_none (n : ℕ) : harmonicTightSets n none = univ := by
  simp [harmonicTightSets]

/-- The set indexed by a singleton contains exactly that index. -/
@[simp]
theorem harmonicTightSets_some (n : ℕ) (i : Fin n) :
    harmonicTightSets n (some i) = {i} := by
  simp [harmonicTightSets]

/-- The cost of the full set is one. -/
@[simp]
theorem harmonicTightCost_none (n : ℕ) : harmonicTightCost n none = 1 := by
  simp [harmonicTightCost]

/-- The singleton cost is the reciprocal of its remaining index count. -/
@[simp]
theorem harmonicTightCost_some (n : ℕ) (i : Fin n) :
    harmonicTightCost n (some i) = ((n - i.val : ℕ) : ℝ)⁻¹ := by
  simp [harmonicTightCost]

/-- The singleton sequence in increasing index order is `List.ofFn some`. -/
theorem harmonicTightChoices_def (n : ℕ) :
    harmonicTightChoices n = List.ofFn (fun i : Fin n ↦ some i) := by
  unfold harmonicTightChoices
  rfl

/-- The singleton sequence contains exactly `n` choices. -/
@[simp]
theorem length_harmonicTightChoices (n : ℕ) : (harmonicTightChoices n).length = n := by
  simp [harmonicTightChoices]

/-- The choice at each valid index is the singleton at that index. -/
@[simp]
theorem getElem_harmonicTightChoices (n k : ℕ) (hk : k < (harmonicTightChoices n).length) :
    (harmonicTightChoices n)[k] = some ⟨k, by simpa using hk⟩ := by
  simp [harmonicTightChoices]

private theorem harmonicTight_mem_take_iff {n k : ℕ} (e : Fin n) :
    some e ∈ (harmonicTightChoices n).take k ↔ e.val < k := by
  rw [harmonicTightChoices, List.ofFn_eq_map, ← List.map_take,
    List.mem_map_of_injective (Option.some_injective _),
    List.mem_take_iff_idxOf_lt (List.mem_finRange e), List.idxOf_finRange]

private theorem harmonicTight_none_not_mem_take (n k : ℕ) :
    none ∉ (harmonicTightChoices n).take k := by
  rw [harmonicTightChoices, List.ofFn_eq_map]
  intro h
  obtain ⟨j, -, hj⟩ := List.mem_map.mp (List.mem_of_mem_take h)
  cases hj

private theorem harmonicTight_uncovered_iff {n k : ℕ} (e : Fin n) :
    (∀ i ∈ (harmonicTightChoices n).take k, e ∉ harmonicTightSets n i) ↔ k ≤ e.val := by
  constructor
  · intro h
    by_contra! h'
    exact h (some e) ((harmonicTight_mem_take_iff e).mpr h') (by simp [harmonicTightSets])
  · intro h i hi
    cases i with
    | none => exact (harmonicTight_none_not_mem_take n k hi).elim
    | some j =>
      have hj := (harmonicTight_mem_take_iff j).mp hi
      simp only [harmonicTightSets, mem_singleton]
      intro hEq
      subst j
      omega

private theorem harmonicTight_gain_some {n k : ℕ} (e : Fin n) :
    gain (harmonicTightSets n) ((harmonicTightChoices n).take k) (some e) =
      if k ≤ e.val then 1 else 0 := by
  rw [gain_def, harmonicTightSets, filter_singleton]
  simp only [harmonicTight_uncovered_iff]
  split <;> simp

private theorem harmonicTight_gain_none (n k : ℕ) :
    gain (harmonicTightSets n) ((harmonicTightChoices n).take k) none = n - k := by
  rw [gain_def, harmonicTightSets]
  calc
    _ = #{e : Fin n | k ≤ e.val} := by
      congr 1
      ext e
      simp [harmonicTight_uncovered_iff]
    _ = n - k := Fin.card_filter_le_val n k

/-- Choosing the singletons of the harmonic tightness family in increasing index order
satisfies the greedy rule, including ties with the full set. -/
theorem isGreedy_harmonicTightChoices (n : ℕ) :
    IsGreedy (harmonicTightCost n) (harmonicTightSets n) (harmonicTightChoices n) := by
  rw [isGreedy_iff]
  intro k hk
  have hk' : k < n := by simpa [harmonicTightChoices] using hk
  have heq : (harmonicTightChoices n)[k] = some ⟨k, hk'⟩ := by
    simp [harmonicTightChoices]
  rw [heq, harmonicTight_gain_some]
  simp only [le_refl, ite_true, zero_lt_one, true_and]
  intro j
  cases j with
  | none =>
    rw [harmonicTight_gain_none]
    simp [harmonicTightCost, show n - k ≠ 0 by omega]
  | some j =>
    rw [harmonicTight_gain_some]
    by_cases hj : k ≤ j.val
    · simp only [hj, ite_true, Nat.cast_one, mul_one, harmonicTightCost]
      exact (inv_le_inv₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (n - k : ℕ))
        (Nat.cast_pos.mpr (Nat.sub_pos_of_lt j.isLt) : (0 : ℝ) < (n - j.val : ℕ))).2
        (by exact_mod_cast Nat.sub_le_sub_left hj n)
    · simp [hj, harmonicTightCost]

/-- The singleton sequence covers every element in the family, so no further
greedy choice has positive gain. -/
@[simp]
theorem gain_harmonicTightChoices_eq_zero (n : ℕ) (j : Option (Fin n)) :
    gain (harmonicTightSets n) (harmonicTightChoices n) j = 0 := by
  rw [gain_eq_zero_iff]
  intro e _
  exact ⟨some e, by simp [harmonicTightChoices, List.mem_ofFn], by simp [harmonicTightSets]⟩

/-- The cost of the greedy singleton sequence is exactly the harmonic number. -/
@[simp]
theorem sum_harmonicTightCost (n : ℕ) :
    ((harmonicTightChoices n).map (harmonicTightCost n)).sum = (harmonic n : ℝ) := by
  rw [harmonicTightChoices, List.map_ofFn, List.sum_ofFn,
    cast_harmonic_eq_sum_range_succ_inv_sub]
  simp only [Function.comp_apply, harmonicTightCost]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((n - i : ℕ) : ℝ)⁻¹) n,
    Finset.sum_range_succ, sub_self, inv_zero, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Nat.cast_sub (Finset.mem_range.mp hi).le]

/-- The costs of all sets in the tightness family are nonnegative. -/
theorem harmonicTightCost_nonneg (n : ℕ) (i : Option (Fin n)) :
    0 ≤ harmonicTightCost n i := by
  cases i <;> simp [harmonicTightCost]

/-- The whole-set indicator is a fractional cover of the tightness family. -/
theorem isFractionalCover_harmonicTightWhole (n : ℕ) :
    IsFractionalCover (harmonicTightSets n) (({none} : Set (Option (Fin n))).indicator 1) := by
  rw [isFractionalCover_indicator_one_iff]
  intro _ _ _
  exact ⟨none, by simp, by simp [harmonicTightSets]⟩

/-- The whole-set fractional cover costs one. -/
@[simp]
theorem sum_harmonicTightWholeCost (n : ℕ) :
    (∑ i, harmonicTightCost n i * ({none} : Set (Option (Fin n))).indicator 1 i) = 1 := by
  classical
  simp [Set.indicator_apply, mul_ite, harmonicTightCost]

end TauCeti
