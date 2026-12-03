/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.Basic.Real.Basic
public import TauCeti.LinearAlgebra.Matrix.PathWeight
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Closed-walk weights and cycle means

A closed walk is a nonempty word read cyclically; vertices may repeat. Its weight is the sum
of its arc weights, including the arc from the last vertex back to the first. For a max-plus
matrix, `Matrix.cycleMeans` consists of the real means of closed walks of finite weight.
Keeping all closed walks, rather than only simple cycles, allows a walk extracted from an
eigenvector's maximizing arcs to witness membership directly.

Adding a finite constant to every matrix entry translates every cycle mean by that constant.
This is the normalization used to study eigenvectors at eigenvalue zero.

## References

* F. Baccelli, G. Cohen, G. J. Olsder and J.-P. Quadrat, *Synchronization and Linearity: An
  Algebra for Discrete Event Systems*, Wiley, 1992, §3.2.4.
-/

public section

open Finset

namespace Matrix

variable {n R : Type*}

section Weight

variable [AddCommMonoid R]

/-- The weight of a nonempty closed walk, with its vertices read cyclically. -/
def cycleWeight (A : Matrix n n R) {k : ℕ} (c : Fin (k + 1) → n) : R :=
  ∑ t, A (c t) (c (t + 1))

theorem cycleWeight_def (A : Matrix n n R) {k : ℕ} (c : Fin (k + 1) → n) :
    A.cycleWeight c = ∑ t, A (c t) (c (t + 1)) :=
  (rfl)

/-- A closed walk consisting of one vertex has the weight of its loop. -/
@[simp]
theorem cycleWeight_fin_one (A : Matrix n n R) (c : Fin 1 → n) :
    A.cycleWeight c = A (c 0) (c 0) := by
  simp [cycleWeight_def]

/-- A closed walk has finite weight precisely when all of its arcs have finite weight. -/
@[simp]
theorem cycleWeight_ne_bot_iff (A : Matrix n n (WithBot R)) {k : ℕ}
    (c : Fin (k + 1) → n) :
    A.cycleWeight c ≠ ⊥ ↔ ∀ t, A (c t) (c (t + 1)) ≠ ⊥ := by
  simp [cycleWeight_def, WithBot.sum_eq_bot_iff]

/-- Closing a word by appending its first vertex gives its closed-walk weight. -/
theorem cycleWeight_eq_walkWeight (A : Matrix n n R) {k : ℕ} (c : Fin (k + 1) → n) :
    A.cycleWeight c = A.walkWeight (Fin.snoc c (c 0)) := by
  rw [cycleWeight_def, Fin.sum_univ_castSucc, walkWeight_snoc, walkWeight_def]
  simp only [Fin.last_add_one]
  congr 1
  apply sum_congr rfl
  intro t _
  congr 2
  apply Fin.ext
  simp

/-- Adding a constant to every arc adds the length times that constant to a closed-walk weight. -/
theorem cycleWeight_map_add (A : Matrix n n R) (a : R) {k : ℕ} (c : Fin (k + 1) → n) :
    (A.map (· + a)).cycleWeight c = A.cycleWeight c + (k + 1) • a := by
  simp [cycleWeight_def, sum_add_distrib]

end Weight

section Saturated

variable [AddCancelCommMonoid R]

/-- Summing saturated equations around a closed walk gives its weight.
Only the coordinates on that walk need to be finite. -/
theorem cycleWeight_eq_of_saturated (A : Matrix n n (WithBot R)) {μ : R} {x : n → WithBot R}
    {k : ℕ} (c : Fin (k + 1) → n) (hx : ∀ t, x (c t) ≠ ⊥)
    (hc : ∀ t, A (c t) (c (t + 1)) + x (c (t + 1)) = μ + x (c t)) :
    A.cycleWeight c = ↑((k + 1) • μ) := by
  have hsum := congrArg (fun f : Fin (k + 1) → WithBot R ↦ ∑ t, f t) (funext hc)
  have hrotate : ∑ t, x (c (t + 1)) = ∑ t, x (c t) :=
    Equiv.sum_comp (Equiv.addRight 1) (fun t ↦ x (c t))
  simp only [sum_add_distrib, ← cycleWeight_def, sum_const, card_univ, Fintype.card_fin,
    hrotate, ← WithBot.coe_nsmul] at hsum
  exact WithBot.add_right_cancel (by simpa [WithBot.sum_eq_bot_iff] using hx) hsum

end Saturated

/-- The real means of nonempty closed walks of finite weight in a max-plus matrix. -/
def cycleMeans (A : Matrix n n (WithBot ℝ)) : Set ℝ :=
  {μ | ∃ k : ℕ, ∃ c : Fin (k + 1) → n, A.cycleWeight c = ↑((k + 1) • μ)}

@[simp]
theorem mem_cycleMeans_iff (A : Matrix n n (WithBot ℝ)) (μ : ℝ) :
    μ ∈ A.cycleMeans ↔
      ∃ k : ℕ, ∃ c : Fin (k + 1) → n, A.cycleWeight c = ↑((k + 1) • μ) :=
  (Iff.rfl)

/-- A finite loop weight is a cycle mean. -/
theorem mem_cycleMeans_of_apply_self_eq {A : Matrix n n (WithBot ℝ)} {i : n} {μ : ℝ}
    (hi : A i i = μ) : μ ∈ A.cycleMeans := by
  exact ⟨0, fun _ ↦ i, by simpa using hi⟩

/-- There are no cycle means on an empty index type. -/
@[simp]
theorem cycleMeans_of_isEmpty [IsEmpty n] (A : Matrix n n (WithBot ℝ)) :
    A.cycleMeans = ∅ := by
  ext μ
  simp only [mem_cycleMeans_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  exact fun k c ↦ isEmptyElim (c 0)

/-- Translating finite arc weights translates all cycle means by the same amount. -/
theorem cycleMeans_map_add (A : Matrix n n (WithBot ℝ)) (a : ℝ) :
    (A.map (· + (a : WithBot ℝ))).cycleMeans = (· + a) '' A.cycleMeans := by
  ext μ
  constructor
  · rintro ⟨k, c, hc⟩
    refine ⟨μ - a, ⟨k, c, ?_⟩, sub_add_cancel μ a⟩
    rw [cycleWeight_map_add, ← WithBot.coe_nsmul] at hc
    apply WithBot.add_right_cancel (z := ↑((k + 1) • a)) WithBot.coe_ne_bot
    rw [← WithBot.coe_add, ← nsmul_add]
    simpa only [sub_add_cancel] using hc
  · rintro ⟨ν, ⟨k, c, hc⟩, rfl⟩
    refine ⟨k, c, ?_⟩
    rw [cycleWeight_map_add, hc, ← WithBot.coe_nsmul, ← WithBot.coe_add, ← nsmul_add]

end Matrix
