/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.IsLocalHomeomorph

/-!
# Measures on the base of a local homeomorphism

Let `q : X → Y` be a surjective local homeomorphism with `X` Lindelöf, for instance a quotient
covering map. Countably many images of open sets on which `q` is injective cover `Y`, so a measure
on `Y` is determined by its values on the measurable subsets of such images
(`IsLocalHomeomorph.measure_ext_of_injOn`).
-/

public section

open MeasureTheory Set

/-- Two measures on the base of a surjective local homeomorphism with Lindelöf total space are equal
if they agree on the measurable subsets of the images of the open sets on which the map is
injective. -/
theorem IsLocalHomeomorph.measure_ext_of_injOn {X Y : Type*} [TopologicalSpace X] [LindelofSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {q : X → Y}
    (hq : IsLocalHomeomorph q) (hsurj : Function.Surjective q) {μ ν : Measure Y}
    (h : ∀ V : Set X, IsOpen V → InjOn q V → ∀ C : Set Y, MeasurableSet C → C ⊆ q '' V →
      μ C = ν C) : μ = ν := by
  -- The images of countably many open sets on which `q` is injective cover `Y`; compare the two
  -- measures on each of them.
  choose U hU hxU hinj using hq.isLocallyInjective
  obtain ⟨T, hTc, hcover⟩ := LindelofSpace.elim_nhds_subcover U fun x ↦ (hU x).mem_nhds (hxU x)
  refine Measure.ext_of_biUnion_eq_univ (s := fun x ↦ q '' U x) hTc
    (by rw [← image_iUnion₂, hcover, image_univ, hsurj.range_eq]) fun x _ ↦ ?_
  ext B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
  exact h _ (hU x) (hinj x) _ (hB.inter (hq.isOpenMap _ (hU x)).measurableSet) inter_subset_right
