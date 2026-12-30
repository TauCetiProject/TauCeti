/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Group.ConjInvariant
public import Mathlib.Data.Fintype.Perm
import TauCeti.GroupTheory.Perm.FinThree.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A weighted word norm on the symmetric group on three points

Give the adjacent transpositions `(0 1)` and `(1 2)` weights one and two respectively.
The minimum weight of a word defines a group norm which distinguishes these conjugate
transpositions. This supplies a small example for testing which gauge identities require
a conjugation-invariant norm.
-/

public section

namespace Equiv.Perm

private def weight (σ : Perm (Fin 3)) : ℕ :=
  if σ = 1 then 0 else if σ = swap 0 1 then 1 else if σ = swap 1 2 then 2
  else if σ = swap 0 2 then 4 else 3

/-- The weighted word norm on `S₃` for the generators `(0 1)` and `(1 2)` of weights one
and two respectively. -/
def _root_.TauCeti.weightedWordNormFinThree : GroupNorm (Perm (Fin 3)) where
  toFun σ := weight σ
  map_one' := by simp [weight]
  mul_le' σ τ := by
    exact_mod_cast (by decide +kernel : ∀ a b, weight (a * b) ≤ weight a + weight b) σ τ
  inv' σ := by
    exact_mod_cast (by decide : ∀ a, weight a⁻¹ = weight a) σ
  eq_one_of_map_eq_zero' σ h := by
    exact (by decide : ∀ a, weight a = 0 → a = 1) σ (by exact_mod_cast h)

open TauCeti

/-- The three transpositions have weights one, two and four, and both rotations have
weight three. -/
@[simp] theorem weightedWordNormFinThree_apply (σ : Perm (Fin 3)) :
    weightedWordNormFinThree σ =
      if σ = 1 then 0 else if σ = swap 0 1 then 1 else if σ = swap 1 2 then 2
      else if σ = swap 0 2 then 4 else 3 := by
  have h : weightedWordNormFinThree σ = (weight σ : ℝ) := rfl
  simp [h, weight, Nat.cast_ite]

/-- The norm is exactly the minimum word weight. The letters `false` and `true` stand
for the two adjacent transpositions in order. -/
theorem isLeast_weightedWordNormFinThree (σ : Perm (Fin 3)) :
    IsLeast {r : ℝ | ∃ w : List Bool,
      (w.map fun b => if b then swap 1 2 else swap 0 1).prod = σ ∧
      (w.map fun b => if b then (2 : ℝ) else 1).sum = r} (weightedWordNormFinThree σ) := by
  constructor
  · have hw : ∃ w : List Bool,
        (w.map fun b => if b then swap 1 2 else swap 0 1).prod = σ ∧
        (w.map fun b => if b then 2 else 1).sum = weight σ := by
      rcases σ.fin_three_cases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨[], by decide⟩
      · exact ⟨[false], by decide⟩
      · exact ⟨[true], by decide⟩
      · exact ⟨[false, true, false], by decide⟩
      · exact ⟨[false, true], by decide⟩
      · exact ⟨[true, false], by decide⟩
    obtain ⟨w, hw, h⟩ := hw
    refine ⟨w, hw, ?_⟩
    have hσ : weightedWordNormFinThree σ = (weight σ : ℝ) := rfl
    simp [hσ, ← h, Nat.cast_list_sum, Function.comp_def, Nat.cast_ite]
  · rintro _ ⟨w, rfl, rfl⟩
    refine (List.apply_prod_le_sum_map _ weightedWordNormFinThree
      (map_one_eq_zero _).le (map_mul_le_add _)).trans_eq ?_
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun b _ => by cases b <;> simp +decide)

/-- The weighted word norm on `S₃` is not conjugation invariant. -/
theorem _root_.TauCeti.not_isConjInvariant_weightedWordNormFinThree :
    ¬ weightedWordNormFinThree.toGroupSeminorm.IsConjInvariant := by
  intro h
  have he := h.map_conj (swap 0 1) (finRotate 3)
  rw [show finRotate 3 * swap 0 1 * (finRotate 3)⁻¹ = swap 1 2 by decide] at he
  simp +decide at he

end Equiv.Perm
