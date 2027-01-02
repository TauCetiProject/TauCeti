/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Suprema in lexicographic products

The supremum of a set `s` in a lexicographic product `α ×ₗ β` is computed one coordinate at a time.
Its first coordinate is the supremum `a` of the first coordinates of the elements of `s`; its second
coordinate is the supremum of those `b` with `(a, b) ∈ s`. When `a` is not attained there are no
such `b`, and the second coordinate is the least element of `β`.

Consequently the lexicographic product of two complete linear orders is a complete linear order.
Mathlib has the corresponding instance for lexicographically ordered dependent functions `Πₗ i, α i`
in `Mathlib.Order.CompleteLattice.PiLex`.

## Main declarations

* `IsLUB.toLex`, `IsGLB.toLex`: least upper bounds and greatest lower bounds in a lexicographic
  product, from those of the coordinates.
* `Prod.Lex.instSupSet`, `Prod.Lex.instInfSet`: the operations `sSup` and `sInf` on a lexicographic
  product, with `Prod.Lex.sSup_eq` and `Prod.Lex.sInf_eq` computing them from those of the factors.
* `Prod.Lex.completeLinearOrder`: the lexicographic product of complete linear orders is a complete
  linear order for these operations.
-/

public section

open Set

namespace Prod.Lex

variable {α β : Type*}

section IsLUB

variable [PartialOrder α] [Preorder β] {s : Set (α ×ₗ β)} {a : α} {b : β}

/-- If `a` is the least upper bound of the first coordinates of the elements of `s`, and `b` is the
least upper bound of the second coordinates of the elements of `s` with first coordinate `a`, then
`(a, b)` is the least upper bound of `s` in the lexicographic order. -/
@[to_dual
/-- If `a` is the greatest lower bound of the first coordinates of the elements of `s`, and `b` is
the greatest lower bound of the second coordinates of the elements of `s` with first coordinate `a`,
then `(a, b)` is the greatest lower bound of `s` in the lexicographic order. -/]
theorem _root_.IsLUB.toLex (ha : IsLUB ((fun x ↦ (ofLex x).1) '' s) a)
    (hb : IsLUB {b | toLex (a, b) ∈ s} b) : IsLUB s (toLex (a, b)) := by
  refine ⟨fun x hx ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨⟨c, d⟩, rfl⟩ := _root_.toLex.surjective x
    obtain hc | rfl := (ha.1 (mem_image_of_mem _ hx)).lt_or_eq
    · exact toLex_le_toLex.2 (.inl hc)
    · exact toLex_le_toLex.2 (.inr ⟨rfl, hb.1 hx⟩)
  · obtain ⟨⟨c, d⟩, rfl⟩ := _root_.toLex.surjective u
    have hac : a ≤ c := ha.2 (monotone_fst_ofLex.mem_upperBounds_image hu)
    obtain hac | rfl := hac.lt_or_eq
    · exact toLex_le_toLex.2 (.inl hac)
    · exact toLex_le_toLex.2 (.inr ⟨rfl, hb.2 fun e he ↦ (toLex_le_toLex'.1 (hu he)).2 rfl⟩)

end IsLUB

/-- The supremum in a lexicographic product, computed one coordinate at a time: the supremum `a` of
the first coordinates, paired with the supremum of those `b` with `(a, b) ∈ s`. By `IsLUB.toLex` it
is the least upper bound of `s` whenever these two suprema are least upper bounds. -/
@[to_dual
/-- The infimum in a lexicographic product, computed one coordinate at a time: the infimum `a` of
the first coordinates, paired with the infimum of those `b` with `(a, b) ∈ s`. By `IsGLB.toLex` it
is the greatest lower bound of `s` whenever these two infima are greatest lower bounds. -/]
instance instSupSet [SupSet α] [SupSet β] : SupSet (α ×ₗ β) where
  sSup s := toLex (sSup ((fun x ↦ (ofLex x).1) '' s),
    sSup {b | toLex (sSup ((fun x ↦ (ofLex x).1) '' s), b) ∈ s})

/-- The supremum of a set in a lexicographic product, computed one coordinate at a time. -/
@[to_dual
/-- The infimum of a set in a lexicographic product, computed one coordinate at a time. -/]
theorem sSup_eq [SupSet α] [SupSet β] (s : Set (α ×ₗ β)) :
    sSup s = toLex (sSup ((fun x ↦ (ofLex x).1) '' s),
      sSup {b | toLex (sSup ((fun x ↦ (ofLex x).1) '' s), b) ∈ s}) :=
  rfl

/-- The lexicographic product of two complete linear orders is a complete linear order. -/
noncomputable instance completeLinearOrder [CompleteLinearOrder α] [CompleteLinearOrder β] :
    CompleteLinearOrder (α ×ₗ β) :=
  letI : CompleteLattice (α ×ₗ β) :=
    { LinearOrder.toLattice, boundedOrder, instSupSet, instInfSet with
      isLUB_sSup _ := (isLUB_sSup _).toLex (isLUB_sSup _)
      isGLB_sInf _ := (isGLB_sInf _).toLex (isGLB_sInf _) }
  { this, instLinearOrder α β, LinearOrder.toBiheytingAlgebra (α ×ₗ β) with }

end Prod.Lex

end
