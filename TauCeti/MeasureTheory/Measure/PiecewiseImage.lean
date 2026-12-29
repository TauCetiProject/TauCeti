/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Images under maps that agree piecewise with measure-nonincreasing maps

Let `F` be a map that agrees on countably many measurable pieces of a set `S` with maps `Φ i`, each
of which does not increase the measure of measurable sets. Then `F` does not increase the measure
of `S` (`TauCeti.measure_image_le_of_forall_exists_eq`). The images of the pieces may overlap, so
no injectivity is needed.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable ι]

/-- If at every point of `S` the map `F` agrees with one of the countably many maps `Φ i`, the set
of the points of `S` where it agrees with `Φ i` is measurable, and no `Φ i` increases the measure
of measurable sets, then `F` does not increase the measure of `S`. -/
theorem measure_image_le_of_forall_exists_eq {μ : Measure α} {ν : Measure β} {S : Set α}
    {F : α → β} {Φ : ι → α → β} (hmeas : ∀ i, MeasurableSet {x | x ∈ S ∧ F x = Φ i x})
    (hcover : ∀ x ∈ S, ∃ i, F x = Φ i x)
    (hle : ∀ i s, MeasurableSet s → ν (Φ i '' s) ≤ μ s) : ν (F '' S) ≤ μ S := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hS : S = ∅ := eq_empty_of_forall_notMem fun x hx =>
      let ⟨i, _⟩ := hcover x hx
      hι.elim i
    simp [hS]
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  set E : ℕ → Set α := fun n => {x | x ∈ S ∧ F x = Φ (e n) x}
  have hE : ∀ n, MeasurableSet (disjointed E n) :=
    MeasurableSet.disjointed fun n => hmeas (e n)
  have hU : ⋃ n, disjointed E n = S := by
    rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun n x hx => hx.1) fun x hx => ?_
    obtain ⟨i, hi⟩ := hcover x hx
    obtain ⟨n, rfl⟩ := he i
    exact mem_iUnion.2 ⟨n, hx, hi⟩
  calc ν (F '' S) = ν (⋃ n, Φ (e n) '' disjointed E n) := by
        rw [← hU, image_iUnion]
        exact congrArg ν (iUnion_congr fun n =>
          image_congr fun x hx => (disjointed_le E n hx).2)
    _ ≤ ∑' n, ν (Φ (e n) '' disjointed E n) := measure_iUnion_le _
    _ ≤ ∑' n, μ (disjointed E n) := tsum_le_tsum fun n => hle _ _ (hE n)
    _ = μ S := by rw [← measure_iUnion (disjoint_disjointed E) hE, hU]

end TauCeti
