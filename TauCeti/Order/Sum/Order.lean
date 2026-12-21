/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Sum.Order
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Logic.Equiv.Sum

/-!
# Subtypes of lexicographic sums

A subtype of the lexicographic sum `α ⊕ₗ β` is order isomorphic to the lexicographic sum of its
part in `α` and its part in `β`: `OrderIso.subtypeSumLex`. This is the order version of Mathlib's
`Equiv.subtypeSum`. For finite ordinals, `OrderIso.sumLexFinSuccAbove` removes one
index from each summand using `finSuccAboveOrderIso`, and `OrderIso.finSuccSumLex` splits
`Fin (k + 1)` into its first element and the remaining `k` elements.
-/

public section

namespace OrderIso

variable {α β : Type*} [LE α] [LE β] {p : α ⊕ₗ β → Prop}

/-- A subtype of a lexicographic sum is order isomorphic to the lexicographic sum of its two
parts. -/
def subtypeSumLex :
    {c // p c} ≃o {a // p (toLex (Sum.inl a))} ⊕ₗ {b // p (toLex (Sum.inr b))} where
  toEquiv := (Equiv.subtypeEquiv ofLex fun _ => Iff.rfl).trans (Equiv.subtypeSum.trans toLex)
  map_rel_iff' {c c'} := by
    obtain ⟨c, h⟩ := c
    obtain ⟨c', h'⟩ := c'
    -- `Equiv.subtypeSum` is defined by matching on the summand, so the map sends
    -- `⟨toLex (inl a), h⟩` to `toLex (inl ⟨a, h⟩)` and `⟨toLex (inr b), h⟩` to
    -- `toLex (inr ⟨b, h⟩)` by definition, and `≤` on a subtype is `≤` on the values. The `Sum.Lex`
    -- lemmas below therefore apply to both sides of each goal up to this unfolding.
    obtain ⟨a | b, rfl⟩ := toLex.surjective c <;> obtain ⟨a' | b', rfl⟩ := toLex.surjective c'
    · exact Sum.Lex.inl_le_inl_iff.trans
        (Sum.Lex.inl_le_inl_iff (β := β) (a := a) (b := a')).symm
    · exact iff_of_true (Sum.Lex.inl_le_inr _ _) (Sum.Lex.inl_le_inr _ _)
    · exact iff_of_false Sum.Lex.not_inr_le_inl Sum.Lex.not_inr_le_inl
    · exact Sum.Lex.inr_le_inr_iff.trans
        (Sum.Lex.inr_le_inr_iff (α := α) (a := b) (b := b')).symm

@[simp]
theorem subtypeSumLex_apply_inl (a : α) (h : p (toLex (Sum.inl a))) :
    subtypeSumLex ⟨toLex (Sum.inl a), h⟩ = toLex (Sum.inl ⟨a, h⟩) :=
  (rfl)

@[simp]
theorem subtypeSumLex_apply_inr (b : β) (h : p (toLex (Sum.inr b))) :
    subtypeSumLex ⟨toLex (Sum.inr b), h⟩ = toLex (Sum.inr ⟨b, h⟩) :=
  (rfl)

@[simp]
theorem subtypeSumLex_symm_apply_inl (a : {a // p (toLex (Sum.inl a))}) :
    subtypeSumLex.symm (toLex (Sum.inl a)) = ⟨toLex (Sum.inl a.val), a.property⟩ :=
  (rfl)

@[simp]
theorem subtypeSumLex_symm_apply_inr (b : {b // p (toLex (Sum.inr b))}) :
    subtypeSumLex.symm (toLex (Sum.inr b)) = ⟨toLex (Sum.inr b.val), b.property⟩ :=
  (rfl)

/-- Removing one index from each summand of a lexicographic sum of finite ordinals
gives the lexicographic sum of the two remaining finite ordinals. -/
def sumLexFinSuccAbove {m n : ℕ} (i : Fin (m + 1)) (j : Fin (n + 1)) :
    Fin m ⊕ₗ Fin n ≃o
      {x : Fin (m + 1) ⊕ₗ Fin (n + 1) // x ≠ toLex (Sum.inl i) ∧ x ≠ toLex (Sum.inr j)} :=
  let p (x : Fin (m + 1) ⊕ₗ Fin (n + 1)) :=
    x ≠ toLex (Sum.inl i) ∧ x ≠ toLex (Sum.inr j)
  let left : {a : Fin (m + 1) // a ≠ i} ≃o {a // p (toLex (Sum.inl a))} :=
    { toEquiv := Equiv.subtypeEquivRight fun _ ↦ by simp [p]
      map_rel_iff' := Iff.rfl }
  let right : {i : Fin (n + 1) // i ≠ j} ≃o {i // p (toLex (Sum.inr i))} :=
    { toEquiv := Equiv.subtypeEquivRight fun _ ↦ by simp [p]
      map_rel_iff' := Iff.rfl }
  (((finSuccAboveOrderIso i).trans left).sumLexCongr
    ((finSuccAboveOrderIso j).trans right)).trans OrderIso.subtypeSumLex.symm

/-- On indices, `sumLexFinSuccAbove` skips `i` on the left and `j` on the right. -/
@[simp]
theorem sumLexFinSuccAbove_apply {m n : ℕ} (i : Fin (m + 1)) (j : Fin (n + 1))
    (x : Fin m ⊕ₗ Fin n) :
    (sumLexFinSuccAbove i j x).val = toLex (Sum.map i.succAbove j.succAbove (ofLex x)) := by
  rw [sumLexFinSuccAbove]
  obtain ⟨a | b, rfl⟩ := toLex.surjective x <;>
    simp only [OrderIso.trans_apply, OrderIso.sumLexCongr_apply,
      OrderIso.subtypeSumLex_symm_apply_inl, OrderIso.subtypeSumLex_symm_apply_inr,
      finSuccAboveOrderIso_apply, ofLex_toLex, Sum.map_inl, Sum.map_inr] <;>
    rw [← OrderIso.coe_toEquiv] <;>
    simp only [Equiv.subtypeEquivRight_apply]

-- Exposed: downstream families indexed through this isomorphism are compared by unfolding it on
-- `toLex (Sum.inl ())` and `toLex (Sum.inr j)`.
/-- `Fin (k + 1)` as the lexicographic sum of its first element and the remaining `k` elements.
Both directions are defined by cases, so that `0` corresponds to the left summand and `j.succ` to
`j` in the right summand by definition. -/
@[expose]
def finSuccSumLex (k : ℕ) : Fin (k + 1) ≃o Unit ⊕ₗ Fin k where
  toFun := Fin.cases (toLex (Sum.inl ())) fun j ↦ toLex (Sum.inr j)
  invFun s := Sum.elim (fun _ ↦ 0) Fin.succ (ofLex s)
  left_inv i := by cases i using Fin.cases <;> rfl
  right_inv s := by rcases s with (_ | j) <;> rfl
  map_rel_iff' {i j} := by
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact iff_of_true le_rfl le_rfl
    · exact iff_of_true (Sum.Lex.inl_le_inr _ _) (Fin.zero_le _)
    · exact iff_of_false Sum.Lex.not_inr_le_inl (Fin.succ_pos _).not_ge
    · exact Sum.Lex.inr_le_inr_iff.trans Fin.succ_le_succ_iff.symm

/-- `OrderIso.finSuccSumLex` sends `0` to the left summand. -/
@[simp]
theorem finSuccSumLex_zero (k : ℕ) : finSuccSumLex k 0 = toLex (Sum.inl ()) :=
  (rfl)

/-- `OrderIso.finSuccSumLex` sends `j.succ` to `j` in the right summand. -/
@[simp]
theorem finSuccSumLex_succ {k : ℕ} (j : Fin k) : finSuccSumLex k j.succ = toLex (Sum.inr j) :=
  (rfl)

/-- The inverse of `OrderIso.finSuccSumLex` sends the left summand to `0`. -/
@[simp]
theorem finSuccSumLex_symm_inl (k : ℕ) (u : Unit) :
    (finSuccSumLex k).symm (toLex (Sum.inl u)) = 0 :=
  (rfl)

/-- The inverse of `OrderIso.finSuccSumLex` sends `j` in the right summand to `j.succ`. -/
@[simp]
theorem finSuccSumLex_symm_inr {k : ℕ} (j : Fin k) :
    (finSuccSumLex k).symm (toLex (Sum.inr j)) = j.succ :=
  (rfl)

end OrderIso
