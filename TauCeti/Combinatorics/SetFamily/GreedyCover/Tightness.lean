/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SetFamily.GreedyCover
public import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Data.List.TakeDrop
import TauCeti.NumberTheory.Harmonic.Basic

/-!
# Sharpness of the harmonic bound for greedy set cover

For `n` elements, the family contains each singleton and the full universe. The latter costs
one. The singleton with index `i : Fin n` costs `(n - i)⁻¹`, so the increasing index order
corresponds to the descending sizes of the denominators. The greedy rule permits that order
and its total cost is exactly the harmonic number `H_n`. This gives the tightness example
in the ApproximationGuarantees roadmap, §1.2.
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

private theorem harmonicTight_mem_take_iff {n k : ℕ} (e : Fin n) :
    some e ∈ (harmonicTightChoices n).take k ↔ e.val < k := by
  constructor
  · intro h
    obtain ⟨j, hj, h⟩ := List.mem_take_iff_getElem.mp h
    have hval : j = e.val := by
      simpa [harmonicTightChoices] using congrArg (fun x : Option (Fin n) ↦ x.map Fin.val) h
    omega
  · intro he
    refine List.mem_take_iff_getElem.mpr ⟨e.val, ?_, ?_⟩
    · simpa [harmonicTightChoices] using Nat.lt_min.mpr ⟨he, e.isLt⟩
    · simp [harmonicTightChoices]

private theorem harmonicTight_none_not_mem_take (n k : ℕ) :
    none ∉ (harmonicTightChoices n).take k := by
  intro h
  obtain ⟨j, hj, h⟩ := List.mem_take_iff_getElem.mp h
  simp [harmonicTightChoices] at h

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
  by_cases hk : k < n
  · rw [gain_def, harmonicTightSets]
    calc
      _ = #(Ici (⟨k, hk⟩ : Fin n)) := by
        congr 1
        ext e
        simp [harmonicTight_uncovered_iff, Fin.le_iff_val_le_val]
      _ = n - k := Fin.card_Ici _
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hk), gain_eq_zero_iff]
    intro e _
    refine ⟨some e, (harmonicTight_mem_take_iff e).mpr ?_, by simp [harmonicTightSets]⟩
    have := e.isLt
    omega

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
theorem gain_harmonicTightChoices_eq_zero (n : ℕ) (j : Option (Fin n)) :
    gain (harmonicTightSets n) (harmonicTightChoices n) j = 0 := by
  rw [gain_eq_zero_iff]
  intro e _
  exact ⟨some e, by simp [harmonicTightChoices, List.mem_ofFn], by simp [harmonicTightSets]⟩

/-- The cost of the greedy singleton sequence is exactly the harmonic number. -/
theorem sum_harmonicTightCost (n : ℕ) :
    ((harmonicTightChoices n).map (harmonicTightCost n)).sum = (harmonic n : ℝ) := by
  rw [harmonicTightChoices, List.map_ofFn, List.sum_ofFn, cast_harmonic_eq_sum_range]
  simp only [Function.comp_apply, harmonicTightCost]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((n - i : ℕ) : ℝ)⁻¹) n]
  rw [← Finset.sum_range_reflect (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ)⁻¹) n]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  congr 2
  omega

/-- The costs of all sets in the tightness family are nonnegative. -/
theorem harmonicTightCost_nonneg (n : ℕ) (i : Option (Fin n)) :
    0 ≤ harmonicTightCost n i := by
  cases i <;> simp [harmonicTightCost]

/-- The largest set in the tightness family contains at most `n` elements. -/
theorem card_harmonicTightSets_le (n : ℕ) (i : Option (Fin n)) :
    #(harmonicTightSets n i) ≤ n := by
  cases i with
  | none => simp [harmonicTightSets]
  | some j =>
    simp [harmonicTightSets]
    have := j.isLt
    omega

/-- The whole-set indicator is a fractional cover of the tightness family. -/
theorem isFractionalCover_harmonicTightWhole (n : ℕ) :
    IsFractionalCover (harmonicTightSets n) (({none} : Set (Option (Fin n))).indicator 1) := by
  rw [isFractionalCover_indicator_one_iff]
  intro _ _ _
  exact ⟨none, by simp, by simp [harmonicTightSets]⟩

/-- The whole-set fractional cover costs one. -/
theorem sum_harmonicTightWholeCost (n : ℕ) :
    (∑ i, harmonicTightCost n i * ({none} : Set (Option (Fin n))).indicator 1 i) = 1 := by
  classical
  simp [Set.indicator_apply, mul_ite, harmonicTightCost]

end TauCeti
