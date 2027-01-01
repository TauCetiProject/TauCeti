/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.MeasurableSpace.List

/-!
# The measurable structure on multisets

Mathlib equips no type of multisets with a measurable structure. A multiset is a list up to
permutation, `Multiset α = Quotient (List.isSetoid α)`, so this file gives `Multiset α` Mathlib's
quotient structure `Quotient.instMeasurableSpace` of the measurable structure on lists
`TauCeti.instMeasurableSpaceList`: a set of multisets is measurable when the lists representing its
elements form a measurable set.

When `α` is countable with measurable singletons, lists over `α` form a discrete measurable space,
hence so do multisets over `α`. For instance a law of a random finite multiset of positive integers,
such as the sizes of the subtrees at the root of a random tree, is a measure on the countable
discrete space `Multiset ℕ`.

## Main declarations

* `TauCeti.instMeasurableSpaceMultiset`: the quotient measurable structure on `Multiset α`.
* `TauCeti.instDiscreteMeasurableSpaceMultiset`: discreteness when `α` is countable with
  measurable singletons.
-/

public section

namespace TauCeti

variable {α : Type*} [MeasurableSpace α]

/-- The measurable structure on multisets: the quotient of the measurable structure on lists. -/
instance instMeasurableSpaceMultiset : MeasurableSpace (Multiset α) :=
  Quotient.instMeasurableSpace

/-- Multisets over a countable measurable space with measurable singletons form a discrete
measurable space. -/
instance instDiscreteMeasurableSpaceMultiset [Countable α] [MeasurableSingletonClass α] :
    DiscreteMeasurableSpace (Multiset α) :=
  Quotient.instDiscreteMeasurableSpace

end TauCeti

end
