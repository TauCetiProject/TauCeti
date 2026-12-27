/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.BackAndForth.Unary

/-!
# Back-and-forth equivalence of pure sets

A pure set is a structure in the empty language. Tuples of two pure sets have the same atomic
type exactly when they have the same equality pattern, and the back-and-forth levels then only
measure how many elements lie outside each tuple. Writing `cₐ` for the number of elements, in
`ℕ∞`, outside the range of the tuple `a`:

* at a finite level `k`, tuples with the same equality pattern are equivalent exactly when
  `min cₐ k = min c_b k`: every round can use up one fresh element, and `k` rounds cannot tell
  apart two supplies of at least `k` fresh elements;
* at every level from `ω` on, they are equivalent exactly when `cₐ = c_b`.

For the empty tuples this compares the cardinalities of the two sets. In particular an infinite
set and a finite set with `m` elements are equivalent exactly at the levels `k ≤ m`, and never at
level `ω`. This is the basic separation of finite components from infinite ones used when
structures are assembled from pure-set fibers.

These are the classical Ehrenfeucht–Fraïssé computations for pure sets; see Wilfrid Hodges,
*Model Theory* (1993), Chapter 3, for back-and-forth equivalence and its games.

## Main results

* `TauCeti.sameAtomicType_empty_iff`: atomic types of pure sets are equality patterns.
* `TauCeti.bfEquiv_empty_natCast_iff`: back-and-forth equivalence at a finite level.
* `TauCeti.bfEquiv_empty_iff_of_omega0_le`: back-and-forth equivalence from level `ω` on.
* `TauCeti.bfEquiv_empty_elim0_natCast_iff_le_card`: an infinite pure set and a pure set `N` are
  equivalent at level `k` exactly when `N` has at least `k` elements.
-/

public section

universe w w' o

namespace TauCeti

open FirstOrder Fin Set

variable {M : Type w} {N : Type w'} {n : ℕ} {a : Fin n → M} {b : Fin n → N}

variable [Language.empty.Structure M] [Language.empty.Structure N]

/-- Tuples of pure sets have the same atomic type exactly when they have the same equality
pattern. -/
theorem sameAtomicType_empty_iff (a : Fin n → M) (b : Fin n → N) :
    SameAtomicType (L := Language.empty) a b ↔ ∀ i j, a i = a j ↔ b i = b j := by
  rw [sameAtomicType_iff]
  exact and_iff_left fun r => isEmptyElim r

/-- The empty language has only one unary profile, realized by every element. -/
private theorem setOf_unaryProfile_empty_eq (p : Set (Language.empty.Relations 1)) :
    {z : M | Language.empty.unaryProfile z = p} = univ :=
  eq_univ_of_forall fun _ => Subsingleton.elim _ _

/-- Tuples of pure sets with the same equality pattern and the same number of elements outside
their ranges are back-and-forth equivalent at every level. -/
theorem bfEquiv_empty_of_encard_compl_range_eq (hab : ∀ i j, a i = a j ↔ b i = b j)
    (h : (range a)ᶜ.encard = (range b)ᶜ.encard) (α : Ordinal.{o}) :
    BFEquiv (L := Language.empty) α n a b := by
  refine ((sameAtomicType_empty_iff a b).mpr hab).bfEquiv_of_encard_unaryProfile_eq ?_ α
  intro p
  simpa only [setOf_unaryProfile_empty_eq, ← compl_eq_univ_sdiff] using h

/-- Tuples of pure sets are back-and-forth equivalent at a finite level `k` exactly when they
have the same equality pattern and the numbers of elements outside their ranges agree after
truncation at `k`. -/
theorem bfEquiv_empty_natCast_iff (k : ℕ) (a : Fin n → M) (b : Fin n → N) :
    BFEquiv (L := Language.empty) (k : Ordinal.{o}) n a b ↔
      (∀ i j, a i = a j ↔ b i = b j) ∧
        min (range a)ᶜ.encard k = min (range b)ᶜ.encard k := by
  simp only [bfEquiv_natCast_iff_of_unary, sameAtomicType_empty_iff, setOf_unaryProfile_empty_eq,
    ← compl_eq_univ_sdiff, forall_const]

/-- From level `ω` on, tuples of pure sets are back-and-forth equivalent exactly when they have
the same equality pattern and the same number of elements outside their ranges. -/
theorem bfEquiv_empty_iff_of_omega0_le {α : Ordinal.{o}} (hα : Ordinal.omega0 ≤ α)
    (a : Fin n → M) (b : Fin n → N) :
    BFEquiv (L := Language.empty) α n a b ↔
      (∀ i j, a i = a j ↔ b i = b j) ∧ (range a)ᶜ.encard = (range b)ᶜ.encard := by
  refine ⟨fun h => ?_, fun h => bfEquiv_empty_of_encard_compl_range_eq h.1 h.2 α⟩
  have hk (k : ℕ) := (bfEquiv_empty_natCast_iff k a b).mp
    (h.mono ((Ordinal.natCast_lt_omega0 k).le.trans hα))
  refine ⟨(hk 0).1, ENat.eq_of_forall_natCast_le_iff fun k => ?_⟩
  simp only [← min_eq_left_iff, min_comm (k : ℕ∞), (hk k).2]

/-- The empty tuples of two pure sets are back-and-forth equivalent at a finite level `k`
exactly when the sizes of the sets agree after truncation at `k`. -/
theorem bfEquiv_empty_elim0_natCast_iff (k : ℕ) :
    BFEquiv (L := Language.empty) (k : Ordinal.{o}) 0 (Fin.elim0 : Fin 0 → M)
      (Fin.elim0 : Fin 0 → N) ↔
      min (ENat.card M) k = min (ENat.card N) k := by
  simp [bfEquiv_empty_natCast_iff, range_eq_empty]

/-- An infinite pure set and a pure set `N` are back-and-forth equivalent at a finite level `k`
exactly when `N` has at least `k` elements. In particular an infinite set and a finite set with
`m` elements are equivalent exactly at the levels `k ≤ m`. -/
theorem bfEquiv_empty_elim0_natCast_iff_le_card [Infinite M] (k : ℕ) :
    BFEquiv (L := Language.empty) (k : Ordinal.{o}) 0 (Fin.elim0 : Fin 0 → M)
      (Fin.elim0 : Fin 0 → N) ↔ k ≤ ENat.card N := by
  rw [bfEquiv_empty_elim0_natCast_iff, ENat.card_eq_top_of_infinite, min_top_left, eq_comm,
    min_eq_right_iff]

end TauCeti
