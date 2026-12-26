/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic

/-!
# Isomorphism loci of maps from coproducts

A restriction can be tested on one summand when the other summands miss the open.
For locally finite closed covers this applies away from intersections and centres.

The restriction to a single summand generalizes the argument for the non-crossing open
in `TauCeti/AlgebraicGeometry/NormalCrossings/NonCrossing.lean`. Here the summand maps
are arbitrary and the open is given.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace TauCeti.AlgebraicGeometry

variable {ι : Type v} [Small.{u} ι] {X Y : ι → Scheme.{u}} {Z : Scheme.{u}}

/-- If one summand restricts to an isomorphism over an open and all the others miss it,
the map from the coproduct restricts to an isomorphism there. -/
theorem isIso_morphismRestrict_sigmaDesc (g : ∀ i, X i ⟶ Z) (i : ι) (U : Z.Opens)
    (hi : IsIso (g i ∣_ U)) (ho : ∀ k, k ≠ i → ∀ x, g k x ∉ U) :
    IsIso (Sigma.desc g ∣_ U) := by
  let f := Sigma.desc g
  have hσ : f ⁻¹ᵁ U ≤ (Sigma.ι X i).opensRange := by
    intro x hx
    obtain ⟨k, y, rfl⟩ := sigmaι_jointly_surjective X x
    by_cases hk : k = i
    · subst k
      exact ⟨y, rfl⟩
    apply (ho k hk y _).elim
    have := f.mem_preimage.mp hx
    rwa [← Scheme.Hom.comp_apply, show Sigma.ι X k ≫ f = g k from Sigma.ι_comp_desc _ _] at this
  apply f.isIso_morphismRestrict_of_isIso_comp (Sigma.ι X i) hσ
  rwa [show Sigma.ι X i ≫ f = g i from Sigma.ι_comp_desc _ _]

variable (r : ∀ i, X i ⟶ Y i) (j : ∀ i, Y i ⟶ Z)
    [IsReduced Z]

variable [∀ i, IsClosedImmersion (j i)]

/-- For a locally finite closed cover of a reduced scheme the assembled map is an
isomorphism near each point that belongs to a single member and avoids its centre. -/
theorem mem_isoLocus_sigmaDesc (hlf : LocallyFinite fun i ↦ Set.range (j i))
    (hc : ∀ z, ∃ i, z ∈ Set.range (j i)) (i : ι) (y : Y i)
    (hy : y ∉ (r i).centre) (ho : ∀ k, k ≠ i → j i y ∉ Set.range (j k)) :
    j i y ∈ (Sigma.desc fun k ↦ r k ≫ j k).isoLocus := by
  -- Remove the other components and the image of the centre on this component.
  let T := ⋃ k : {k // k ≠ i}, Set.range (j k.val)
  have hT : IsClosed T :=
    (hlf.comp_injective (Subtype.val_injective (p := (· ≠ i)))).isClosed_iUnion
      fun k ↦ (j k.val).isClosedMap.isClosed_range
  let U : Z.Opens := ⟨(T ∪ j i '' (r i).centre)ᶜ,
    (hT.union ((j i).isClosedMap _ (r i).isClosed_centre)).isOpen_compl⟩
  refine (Scheme.Hom.mem_isoLocus_iff _).mpr ⟨U, ?_, isIso_morphismRestrict_sigmaDesc _ i U ?_ ?_⟩
  · rintro (ht | ⟨z, hz, he⟩)
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ht
      exact ho k k.property hk
    · exact hy ((j i).injective he ▸ hz)
  · have h : (U : Set Z) ⊆ Set.range (j i) := by
      intro z hz
      obtain ⟨k, hk⟩ := hc z
      by_cases h : k = i
      · exact h ▸ hk
      exact (hz (.inl (Set.mem_iUnion.mpr ⟨⟨k, h⟩, hk⟩))).elim
    have := (j i).surjective_morphismRestrict_of_subset_range h
    have hj := isIso_of_isClosedImmersion_of_surjective (j i ∣_ U)
    have hr : j i ⁻¹ᵁ U ≤ (r i).isoLocus := fun y hy ↦
      (r i).mem_isoLocus_iff_notMem_centre.mpr fun h ↦ hy (.inr ⟨y, h, rfl⟩)
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' ((r i).le_isoLocus_iff.mp hr) hj
  · intro k hk y hy
    rw [Scheme.Hom.comp_apply] at hy
    exact hy (.inl (Set.mem_iUnion.mpr ⟨⟨k, hk⟩, r k y, rfl⟩))

end TauCeti.AlgebraicGeometry
