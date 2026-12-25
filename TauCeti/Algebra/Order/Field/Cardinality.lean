/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.SetTheory.Cardinal.Basic

import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.Data.Finsupp.Lex
import Mathlib.RingTheory.HahnSeries.Lex
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.SetTheory.Cardinal.Subfield

/-!
# Ordered fields of every infinite cardinality

Every infinite cardinal is the cardinality of a linearly ordered field.

Let `X` be a linearly ordered set of cardinality `κ`. The finitely supported functions `X →₀ ℤ`
form a linearly ordered group `Γ` under the lexicographic order, and the Hahn series over `Γ` with
rational coefficients form a linearly ordered field, where the sign of a series is the sign of its
leading coefficient. The monomials with exponents the basis vectors of `X →₀ ℤ` are `κ` distinct
elements of that field, and the subfield they generate has cardinality `κ`.

## Main results

* `TauCeti.exists_isStrictOrderedRing_mk_eq`: an ordered field of any given infinite cardinality.

## References

* D. Marker, *Lectures on Infinitary Model Theory*, lecture notes, University of Illinois at
  Chicago, Fall 2013, Exercise 5.12, p. 59. The exercise asks for highly order-transitive linear
  orders of prescribed cardinality, and its hint, that ordered fields are highly order-transitive,
  leads to the statement proved here. The construction by Hahn series is not taken from the notes.
-/

public section

open Cardinal

universe u

namespace TauCeti

/-- Every infinite cardinal `κ` is the cardinality of a linearly ordered field. -/
theorem exists_isStrictOrderedRing_mk_eq {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∃ (K : Type u) (_ : Field K) (_ : LinearOrder K), IsStrictOrderedRing K ∧ #K = κ := by
  classical
  let _ : LinearOrder κ.out := linearOrderOfSTO WellOrderingRel
  have : Infinite κ.out := infinite_iff.2 (hκ.trans_eq κ.mk_out.symm)
  let t : κ.out → Lex (HahnSeries (Lex (κ.out →₀ ℤ)) ℚ) := fun x ↦
    toLex (HahnSeries.single (toLex (Finsupp.single x 1)) 1)
  -- A monomial determines its exponent, the order of the series.
  have ht : Function.Injective t := fun x y hxy ↦ by
    have := congrArg (fun f ↦ (ofLex f).order) hxy
    simpa [t, HahnSeries.order_single, Finsupp.single_left_inj] using this
  have : Infinite (Set.range t) := (Set.infinite_range_of_injective ht).to_subtype
  exact ⟨Subfield.closure (Set.range t), inferInstance, inferInstance, inferInstance, by
    rw [Subfield.cardinalMk_closure, mk_range_eq t ht, κ.mk_out]⟩

end TauCeti
