/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.Order.Setoid.Partition
public import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Measurable atoms of finite σ-algebras

The measurable atom `measurableAtom x` of a point is the intersection of all measurable sets
containing it. The atoms of any σ-algebra partition the space. Mathlib proves that atoms are
measurable in countable and in countably generated spaces. This file records the case of a
σ-algebra with finitely many measurable sets: its atoms are measurable and there are only finitely
many of them, so they form a finite measurable partition of the space. Atoms shrink when the
σ-algebra grows, the atom of every point in the trivial σ-algebra is the whole space, and a
measurable function into a space with measurable singletons, or a strongly measurable function
into a metrizable space, is constant on every atom.

These facts identify a level of a filtration by finite σ-algebras with the finite partition of
its atoms.

The σ-algebra is an implicit argument rather than an instance, so that the lemmas apply to the
levels of a filtration.
-/

public section

open Set

variable {α β : Type*} {m : MeasurableSpace α}

namespace TauCeti

/-- The measurable atoms partition the space. -/
theorem isPartition_range_measurableAtom :
    Setoid.IsPartition (range (measurableAtom : α → Set α)) :=
  ⟨fun ⟨x, hx⟩ => (hx ▸ mem_measurableAtom_self x : x ∈ (∅ : Set α)),
    fun ω => ⟨measurableAtom ω, ⟨⟨ω, rfl⟩, mem_measurableAtom_self ω⟩,
      fun _ ⟨⟨_, hz⟩, hωA⟩ => hz ▸ (measurableAtom_eq_of_mem (hz ▸ hωA)).symm⟩⟩

/-- In a σ-algebra with finitely many measurable sets, every measurable atom is measurable. -/
theorem measurableSet_measurableAtom_of_finite (h : {s : Set α | MeasurableSet s}.Finite)
    (x : α) : MeasurableSet (measurableAtom x) :=
  have := MeasurableSpace.CountablyGenerated.of_finite h
  MeasurableSpace.measurableSet_measurableAtom x

/-- A σ-algebra with finitely many measurable sets has finitely many measurable atoms. -/
theorem finite_range_measurableAtom (h : {s : Set α | MeasurableSet s}.Finite) :
    (range (measurableAtom : α → Set α)).Finite :=
  h.subset <| range_subset_iff.2 (measurableSet_measurableAtom_of_finite h)

/-- The measurable atoms of a finer σ-algebra are contained in those of a coarser one. -/
theorem measurableAtom_subset_of_le {m' : MeasurableSpace α} (h : m ≤ m') (x : α) :
    @measurableAtom α m' x ⊆ @measurableAtom α m x := by
  intro y hy
  simp only [measurableAtom, mem_iInter] at hy ⊢
  exact fun s hxs hs => hy s hxs (h s hs)

/-- In the trivial σ-algebra the measurable atom of every point is the whole space. -/
-- Not `@[simp]`: on this left-hand side `simp` first tries
-- `measurableAtom_of_measurableSingletonClass`, whose search for `MeasurableSingletonClass α`
-- times out once the whole library is imported.
theorem measurableAtom_bot (x : α) : @measurableAtom α ⊥ x = univ :=
  eq_univ_of_forall fun _ => by
    simp only [measurableAtom, mem_iInter]
    intro s hxs hs
    rcases MeasurableSpace.measurableSet_bot_iff.1 hs with rfl | rfl
    · exact absurd hxs (notMem_empty x)
    · trivial

end TauCeti

/-- A measurable function into a space with measurable singletons is constant on every
measurable atom. -/
theorem Measurable.eq_of_mem_measurableAtom [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : α → β} (hf : Measurable f) {x y : α} (hy : y ∈ measurableAtom x) : f y = f x :=
  mem_of_mem_measurableAtom hy (hf (measurableSet_singleton (f x))) rfl

/-- A strongly measurable function into a pseudometrizable T₁ space is constant on every
measurable atom. -/
theorem MeasureTheory.StronglyMeasurable.eq_of_mem_measurableAtom [TopologicalSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [T1Space β] {f : α → β}
    (hf : MeasureTheory.StronglyMeasurable f) {x y : α} (hy : y ∈ measurableAtom x) :
    f y = f x := by
  borelize β
  exact hf.measurable.eq_of_mem_measurableAtom hy
