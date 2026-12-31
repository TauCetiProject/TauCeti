/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Cover
public import Mathlib.Order.Interval.Set.Defs

/-!
# Differential posets

A poset `P` with a least element is *`r`-differential*, for an integer `r ≥ 1`, if

* (D1) its principal down-sets are finite and it is graded: some rank function vanishes at the
  bottom and rises by one along every cover;
* (D2) an element covering exactly `k` elements is covered by exactly `k + r` elements;
* (D3) two distinct elements have as many common upper covers as common lower covers.

The motivating example is Young's lattice of all partitions, which is `1`-differential. The axioms
are what is needed for the operators summing a function over the lower and over the upper covers to
satisfy the relation `D U - U D = r` of the Weyl algebra, from which one counts saturated chains
and walks in the Hasse diagram of `P`.

## Main definitions

* `TauCeti.IsDifferential P r`: the poset `P` is `r`-differential.

## Main results

* `TauCeti.IsDifferential.finite_upperCovers`: every element has finitely many upper covers.
* `TauCeti.IsDifferential.encard_commonLowerCovers_le_one` and
  `TauCeti.IsDifferential.encard_commonUpperCovers_le_one`: two distinct elements have at most one
  common lower cover and at most one common upper cover.

## References

* R. P. Stanley, *Differential posets*, J. Amer. Math. Soc. 1 (1988), 919–961.
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Section 3.21: Definition 3.21.1
  and note (a) after it.
-/

public section

namespace TauCeti

variable {P : Type*} [PartialOrder P] [OrderBot P] {r : ℕ} {s t : P}

/-- A poset `P` with a least element is **`r`-differential** (Stanley) if `r` is positive, the
principal down-sets of `P` are finite, `P` is graded, every element has `r` more upper covers than
lower covers, and any two distinct elements have as many common upper covers as common lower
covers. The numbers of covers are values of `Set.encard`, so the axioms include that every element
has finitely many upper covers. -/
structure IsDifferential (P : Type*) [PartialOrder P] [OrderBot P] (r : ℕ) : Prop where
  /-- The parameter of a differential poset is positive. -/
  pos : 0 < r
  /-- Principal down-sets are finite. -/
  finite_Iic (t : P) : (Set.Iic t).Finite
  /-- Some rank function vanishes at `⊥` and rises by one along every cover. -/
  graded : ∃ ρ : P → ℕ, ρ ⊥ = 0 ∧ ∀ a b : P, a ⋖ b → ρ b = ρ a + 1
  /-- Every element has `r` more upper covers than lower covers. -/
  encard_upperCovers (t : P) : {u | t ⋖ u}.encard = {s | s ⋖ t}.encard + r
  /-- Distinct elements have as many common upper covers as common lower covers. -/
  encard_commonUpperCovers (s t : P) (hst : s ≠ t) :
    {u | s ⋖ u ∧ t ⋖ u}.encard = {u | u ⋖ s ∧ u ⋖ t}.encard

namespace IsDifferential

/-- An element of a differential poset has finitely many lower covers. -/
theorem finite_lowerCovers (hP : IsDifferential P r) (t : P) : {s | s ⋖ t}.Finite :=
  (hP.finite_Iic t).subset fun _ hs ↦ hs.le

/-- An element of a differential poset has finitely many upper covers. -/
theorem finite_upperCovers (hP : IsDifferential P r) (t : P) : {u | t ⋖ u}.Finite := by
  rw [← Set.encard_lt_top_iff, hP.encard_upperCovers, ← (hP.finite_lowerCovers t).cast_ncard_eq]
  exact mod_cast ENat.natCast_lt_top _

/-- An element of an `r`-differential poset has `r` more upper covers than lower covers, as natural
numbers. -/
theorem ncard_upperCovers (hP : IsDifferential P r) (t : P) :
    {u | t ⋖ u}.ncard = {s | s ⋖ t}.ncard + r := by
  have h := hP.encard_upperCovers t
  rw [← (hP.finite_upperCovers t).cast_ncard_eq, ← (hP.finite_lowerCovers t).cast_ncard_eq] at h
  exact mod_cast h

/-- The least element of an `r`-differential poset has exactly `r` upper covers. -/
theorem ncard_upperCovers_bot (hP : IsDifferential P r) : {u : P | ⊥ ⋖ u}.ncard = r := by
  rw [hP.ncard_upperCovers]
  simp

/-- Distinct elements of a differential poset have as many common upper covers as common lower
covers, as natural numbers. -/
theorem ncard_commonUpperCovers (hP : IsDifferential P r) (hst : s ≠ t) :
    {u | s ⋖ u ∧ t ⋖ u}.ncard = {u | u ⋖ s ∧ u ⋖ t}.ncard :=
  congrArg ENat.toNat (hP.encard_commonUpperCovers s t hst)

/-- Two distinct elements of a differential poset have at most one common lower cover. -/
theorem encard_commonLowerCovers_le_one (hP : IsDifferential P r) (hst : s ≠ t) :
    {u | u ⋖ s ∧ u ⋖ t}.encard ≤ 1 := by
  obtain ⟨ρ, -, hρ⟩ := hP.graded
  induction hn : ρ s using Nat.strong_induction_on generalizing s t with
  | _ n ih =>
    subst hn
    by_contra! h
    obtain ⟨u, v, ⟨hus, hut⟩, ⟨hvs, hvt⟩, huv⟩ := Set.one_lt_encard_iff.1 h
    -- `s` and `t` are two common upper covers of `u` and `v`, whose rank is smaller.
    have h_le := ih (ρ u) (by rw [hρ u s hus]; exact Nat.lt_succ_self _) huv rfl
    rw [← hP.encard_commonUpperCovers u v huv] at h_le
    exact hst (Set.encard_le_one_iff.1 h_le s t ⟨hus, hvs⟩ ⟨hut, hvt⟩)

/-- Two distinct elements of a differential poset have at most one common upper cover. -/
theorem encard_commonUpperCovers_le_one (hP : IsDifferential P r) (hst : s ≠ t) :
    {u | s ⋖ u ∧ t ⋖ u}.encard ≤ 1 :=
  (hP.encard_commonUpperCovers s t hst).trans_le (hP.encard_commonLowerCovers_le_one hst)

end IsDifferential

end TauCeti
