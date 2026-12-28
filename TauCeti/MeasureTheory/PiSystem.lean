/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.PiSystem

/-!
# π-systems of fibres

Let `f i : X → Y i` be a family of maps indexed by a linear order, each of which is determined by
the later ones: if `f j` agrees on two points then so does `f i` for every `i ≤ j`. Then the fibres
`f i ⁻¹' {y}` of all the maps form a π-system: of two fibres that meet, the one at the larger index
is contained in the other.

This is the shape of cylinder sets fixing a restriction to an initial segment, for instance the
window cylinders `SimpleGraph.restrictFinCylinders` and the partition cylinders
`Setoid.finCylinders`.

## Main results

* `TauCeti.isPiSystem_setOf_preimage_singleton`: the fibres of such a family form a π-system.
-/

public section

namespace TauCeti

/-- **Fibres of a refining family of maps form a π-system.** If, for `i ≤ j`, the map `f i` is
determined by `f j`, then the fibres `f i ⁻¹' {y}` form a π-system: of two fibres that meet, the
one at the larger index is contained in the other. -/
theorem isPiSystem_setOf_preimage_singleton {ι X : Type*} [LinearOrder ι] {Y : ι → Type*}
    {f : ∀ i, X → Y i} (hf : ∀ ⦃i j⦄, i ≤ j → ∀ ⦃x x'⦄, f j x = f j x' → f i x = f i x') :
    IsPiSystem {s | ∃ (i : ι) (y : Y i), s = f i ⁻¹' {y}} := by
  -- The ordered case; the general case follows by symmetry.
  have key {i j : ι} (hij : i ≤ j) (y : Y i) (y' : Y j)
      (hne : (f i ⁻¹' {y} ∩ f j ⁻¹' {y'}).Nonempty) :
      f i ⁻¹' {y} ∩ f j ⁻¹' {y'} = f j ⁻¹' {y'} := by
    obtain ⟨x₀, hx₀i, hx₀j⟩ := hne
    refine Set.inter_eq_right.2 fun x hx => ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx₀i hx₀j hx ⊢
    rw [hf hij (hx.trans hx₀j.symm), hx₀i]
  rintro _ ⟨i, y, rfl⟩ _ ⟨j, y', rfl⟩ hne
  rcases le_total i j with hij | hji
  · exact ⟨j, y', key hij y y' hne⟩
  · rw [Set.inter_comm] at hne ⊢
    exact ⟨i, y, key hji y' y hne⟩

end TauCeti
