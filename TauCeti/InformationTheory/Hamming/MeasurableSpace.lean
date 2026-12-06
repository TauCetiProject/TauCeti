/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# The measurable structure of Hamming space

Mathlib's Hamming space `Hamming β` carries the discrete topology, induced by the Hamming
distance. This file gives it the matching discrete σ-algebra, in which every set is measurable.
With it, Hamming space is a Borel space (`DiscreteMeasurableSpace.toBorelSpace`), and a standard
Borel space when it is countable, so measures on words can be compared with the Wasserstein
distances of the Hamming metric. This is the setting of path coupling for chains that change
one coordinate of a word at a time, such as Glauber dynamics. When the words themselves form a
countable space with measurable singletons, `MeasurableEquiv.toHamming` identifies them with
Hamming space as measurable spaces, so a chain on words can be transported to Hamming space.
-/

public section

namespace Hamming

variable {ι : Type*} {β : ι → Type*}

/-- Hamming space carries the discrete σ-algebra, the Borel σ-algebra of its discrete
topology. -/
instance instMeasurableSpace : MeasurableSpace (Hamming β) := ⊤

instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace (Hamming β) :=
  ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩

/-- Leaving Hamming space is measurable, for every σ-algebra on the words. -/
theorem measurable_ofHamming [MeasurableSpace (∀ i, β i)] :
    Measurable (ofHamming : Hamming β → ∀ i, β i) :=
  .of_discrete

/-- Entering Hamming space is measurable when the words form a countable space with measurable
singletons. -/
theorem measurable_toHamming [MeasurableSpace (∀ i, β i)] [Countable (∀ i, β i)]
    [MeasurableSingletonClass (∀ i, β i)] : Measurable (toHamming : (∀ i, β i) → Hamming β) :=
  measurable_of_countable _

end Hamming

namespace MeasurableEquiv

variable {ι : Type*} {β : ι → Type*} [MeasurableSpace (∀ i, β i)] [Countable (∀ i, β i)]
  [MeasurableSingletonClass (∀ i, β i)]

/-- The map from words to Hamming space as a measurable equivalence, when the words form a
countable space with measurable singletons. -/
@[expose] protected def toHamming : (∀ i, β i) ≃ᵐ Hamming β where
  toEquiv := Hamming.toHamming
  measurable_toFun := Hamming.measurable_toHamming
  measurable_invFun := Hamming.measurable_ofHamming

@[simp]
theorem toHamming_apply (x : ∀ i, β i) : MeasurableEquiv.toHamming x = Hamming.toHamming x := rfl

@[simp]
theorem toHamming_symm_apply (x : Hamming β) :
    MeasurableEquiv.toHamming.symm x = Hamming.ofHamming x := rfl

end MeasurableEquiv
