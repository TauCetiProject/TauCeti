/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.CharPoly
public import TauCeti.Order.Partition.Grade
public import TauCeti.Order.Partition.Lattice
public import TauCeti.Order.Partition.Refinement

import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.FallingFactorial
import TauCeti.Data.Setoid.Finite

/-!
# The characteristic polynomial of the partition lattice

The partitions of a set with `n ≥ 1` elements, ordered by refinement, form a graded lattice of rank
`n - 1`, and its characteristic polynomial is `(X - 1) (X - 2) ⋯ (X - (n - 1))`. Multiplied by `X`
it is the falling factorial `X (X - 1) ⋯ (X - n + 1)`. This file proves both forms for the
equivalence relations `Setoid α` on a finite type `α` and for the partitions `Finpartition s` of a
finite set `s`.

For `n = 0` there is one partition and the characteristic polynomial is `1`. The product formula
still holds, as an empty product, but the form with the factor `X` does not.

## Main results

* `TauCeti.X_mul_charPoly_setoid`, `Finset.Nonempty.X_mul_charPoly_finpartition`: `X` times the
  characteristic polynomial is `X (X - 1) ⋯ (X - n + 1)`, for `n ≥ 1`.
* `TauCeti.charPoly_setoid`, `Finset.charPoly_finpartition`: the characteristic polynomial is
  `(X - 1) (X - 2) ⋯ (X - (n - 1))`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University Press,
  2012, Example 3.10.4, (3.38), and (3.39) with the remarks after it, pp. 318–320.
* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie 2 (1964), 340–368, §7.
-/

public section

open Finset IncidenceAlgebra Polynomial

namespace TauCeti

section Setoid

variable (α : Type*) [Fintype (Setoid α)] [LocallyFiniteOrder (Setoid α)] [GradeOrder ℕ (Setoid α)]

/-- For a type `α` with `n ≥ 1` elements, `X` times the characteristic polynomial of the lattice of
equivalence relations on `α` is the falling factorial `X (X - 1) ⋯ (X - n + 1)`.

It holds for every grading by `ℕ`, such as `Setoid.instGradeMinOrderNat`. -/
theorem X_mul_charPoly_setoid [Nonempty α] :
    X * charPoly (Setoid α) = descPochhammer ℤ (Nat.card α) := by
  classical
  have := Setoid.finite_of_locallyFiniteOrder (α := α)
  let := Fintype.ofFinite α
  -- The characteristic polynomial does not depend on the grading, so compute with the grading of
  -- the partitions of `α` by the number of parts.
  rw [Finpartition.equivSetoid.symm.charPoly_eq, charPoly_def, mul_sum, Nat.card_eq_fintype_card,
    ← card_univ, ← sum_mu_finpartition_mul_X_pow_card_parts]
  refine sum_congr rfl fun π _ ↦ ?_
  have hpos := (π.parts_nonempty univ_nonempty.ne_empty).card_pos
  have hgrade := π.grade_add_card_parts
  rw [X_mul, mul_assoc, ← pow_succ, Finpartition.grade_top]
  congr 2
  omega

/-- The characteristic polynomial of the lattice of equivalence relations on a type with `n`
elements is `(X - 1) (X - 2) ⋯ (X - (n - 1))`, which is `1` for `n = 0`.

It holds for every grading by `ℕ`, such as `Setoid.instGradeMinOrderNat`. -/
@[simp]
theorem charPoly_setoid :
    charPoly (Setoid α) = ∏ i ∈ range (Nat.card α - 1), (X - ((i : ℤ[X]) + 1)) := by
  have := Setoid.finite_of_locallyFiniteOrder (α := α)
  cases isEmpty_or_nonempty α
  · have : Subsingleton (Setoid α) := ⟨fun r t ↦ Setoid.ext fun a ↦ isEmptyElim a⟩
    simp
  · refine mul_left_cancel₀ X_ne_zero ?_
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (Nat.card_pos (α := α))
    rw [X_mul_charPoly_setoid, hn, descPochhammer_eq_prod_range, prod_range_succ']
    simp [mul_comm]

end Setoid

section Finpartition

variable {α : Type*} [DecidableEq α]

/-- The characteristic polynomial of the lattice of partitions of a finite set `s` with `n` elements
is `(X - 1) (X - 2) ⋯ (X - (n - 1))`, which is `1` for `n = 0`.

It holds for every grading by `ℕ`, such as `Finpartition.instGradeMinOrderNat`. -/
@[simp]
theorem _root_.Finset.charPoly_finpartition (s : Finset α) [LocallyFiniteOrder (Finpartition s)]
    [GradeOrder ℕ (Finpartition s)] :
    charPoly (Finpartition s) = ∏ i ∈ range (#s - 1), (X - ((i : ℤ[X]) + 1)) := by
  have := Fintype.ofFinite (Setoid s)
  let : LocallyFiniteOrder (Setoid s) := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  rw [(Finpartition.equivSetoidCoe s).charPoly_eq, charPoly_setoid, Nat.card_eq_finsetCard]

/-- For a finite set `s` with `n ≥ 1` elements, `X` times the characteristic polynomial of the
lattice of partitions of `s` is the falling factorial `X (X - 1) ⋯ (X - n + 1)`.

It holds for every grading by `ℕ`, such as `Finpartition.instGradeMinOrderNat`. -/
theorem _root_.Finset.Nonempty.X_mul_charPoly_finpartition {s : Finset α} (hs : s.Nonempty)
    [LocallyFiniteOrder (Finpartition s)] [GradeOrder ℕ (Finpartition s)] :
    X * charPoly (Finpartition s) = descPochhammer ℤ #s := by
  have := hs.to_subtype
  have := Fintype.ofFinite (Setoid s)
  let : LocallyFiniteOrder (Setoid s) := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  rw [(Finpartition.equivSetoidCoe s).charPoly_eq, X_mul_charPoly_setoid, Nat.card_eq_finsetCard]

end Finpartition

end TauCeti
