/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Discrete measurable spaces

On a discrete measurable space every set is measurable, so every σ-algebra on the underlying
type is a sub-σ-algebra of the ambient one. This is the hypothesis `m ≤ mα` that conditional
expectations with respect to `m` require. Every subtype of a discrete measurable space is again
discrete.

## Main results

* `MeasurableSpace.le_of_discrete`: every σ-algebra on a discrete measurable space is a
  sub-σ-algebra.
* `Subtype.instDiscreteMeasurableSpace`: a subtype of a discrete measurable space is discrete.
-/

public section

namespace MeasurableSpace

/-- On a discrete measurable space, every σ-algebra is contained in the ambient one. -/
theorem le_of_discrete {α : Type*} [mα : MeasurableSpace α] [hα : DiscreteMeasurableSpace α]
    (m : MeasurableSpace α) : m ≤ mα :=
  fun s _ ↦ hα.forall_measurableSet s

end MeasurableSpace

/-- A subtype of a discrete measurable space is discrete. -/
instance Subtype.instDiscreteMeasurableSpace {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {p : α → Prop} : DiscreteMeasurableSpace (Subtype p) :=
  ⟨fun t ↦ ⟨Subtype.val '' t, .of_discrete, Set.preimage_image_eq t Subtype.val_injective⟩⟩
