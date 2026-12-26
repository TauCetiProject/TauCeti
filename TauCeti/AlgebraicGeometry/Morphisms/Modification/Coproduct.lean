/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Proper
import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic

/-!
# Modifications by components

For a locally finite closed cover by irreducible components of a reduced scheme, take a modification
of each component. The map from the coproduct is proper and is an isomorphism away from the
pairwise intersections and the images of the centres. Its iso locus has dense preimage.

Use `IsModification.sigmaDesc_of_irreducibleComponents` for the canonical indexing by
components, or `IsModification.sigmaDesc_of_isClosedImmersion` for an explicit family
of pairwise incomparable closed subschemes covering the target.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

universe u v

namespace TauCeti.AlgebraicGeometry.IsModification

variable {ι : Type v} [Small.{u} ι] {X Y : ι → Scheme.{u}} {Z : Scheme.{u}}

variable (r : ∀ i, X i ⟶ Y i) (j : ∀ i, Y i ⟶ Z)
    [IsReduced Z]

private theorem isIso_restrict_sigmaDesc (i : ι) [IsClosedImmersion (j i)] (U : Z.Opens)
    (h : (U : Set Z) ⊆ Set.range (j i))
    (h' : ∀ k, k ≠ i → ∀ x, j k x ∉ U)
    (hr : j i ⁻¹ᵁ U ≤ (r i).isoLocus) :
    IsIso ((Sigma.desc fun k ↦ r k ≫ j k) ∣_ U) := by
  let f := Sigma.desc fun k ↦ r k ≫ j k
  have hσ : f ⁻¹ᵁ U ≤ (Sigma.ι X i).opensRange := by
    intro x hx
    obtain ⟨k, y, rfl⟩ := sigmaι_jointly_surjective X x
    by_cases hk : k = i
    · subst k
      exact ⟨y, rfl⟩
    apply (h' k hk (r k y) _).elim
    have := f.mem_preimage.mp hx
    rwa [← Scheme.Hom.comp_apply, show Sigma.ι X k ≫ f = r k ≫ j k from
      Sigma.ι_comp_desc _ _, Scheme.Hom.comp_apply] at this
  have := (j i).surjective_morphismRestrict_of_subset_range h
  have hj := isIso_of_isClosedImmersion_of_surjective (j i ∣_ U)
  have hri := (r i).le_isoLocus_iff.mp hr
  apply f.isIso_morphismRestrict_of_isIso_comp (Sigma.ι X i) hσ
  rw [show Sigma.ι X i ≫ f = r i ≫ j i from Sigma.ι_comp_desc _ _, morphismRestrict_comp]
  exact IsIso.comp_isIso' hri hj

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
  refine (Scheme.Hom.mem_isoLocus_iff _).mpr ⟨U, ?_, isIso_restrict_sigmaDesc r j i U ?_ ?_ ?_⟩
  · rintro (ht | ⟨z, hz, he⟩)
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ht
      exact ho k k.property hk
    · exact hy ((j i).injective he ▸ hz)
  · intro z hz
    obtain ⟨k, hk⟩ := hc z
    by_cases h : k = i
    · exact h ▸ hk
    exact (hz (.inl (Set.mem_iUnion.mpr ⟨⟨k, h⟩, hk⟩))).elim
  · exact fun k hk y hy ↦ hy (.inl (Set.mem_iUnion.mpr ⟨⟨k, hk⟩, y, rfl⟩))
  · exact fun y hy ↦ (r i).mem_isoLocus_iff_notMem_centre.mpr fun h ↦
      hy (.inr ⟨y, h, rfl⟩)

private theorem genericPoint_mem_isoLocus_sigmaDesc
    (hlf : LocallyFinite fun i ↦ Set.range (j i))
    (hc : ∀ z, ∃ i, z ∈ Set.range (j i))
    (hn : Pairwise fun i k ↦ ¬ Set.range (j i) ⊆ Set.range (j k))
    (i : ι) [IsModification (r i)] [IrreducibleSpace (X i)] :
    j i (r i (genericPoint (X i))) ∈ (Sigma.desc fun k ↦ r k ≫ j k).isoLocus := by
  apply mem_isoLocus_sigmaDesc r j hlf hc i
  · have : Nonempty (r i ⁻¹ᵁ (r i).isoLocus) :=
      (witness_isoLocus (r i)).dense_preimage.nonempty.to_subtype
    exact (r i).mem_isoLocus_iff_notMem_centre.mp
      ((r i).mem_preimage.mp (Scheme.genericPoint_mem (r i ⁻¹ᵁ (r i).isoLocus)))
  intro k hk he
  apply hn hk.symm
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, rfl⟩ := (r i).surjective y
  exact ((genericPoint_specializes x).map ((j i).continuous.comp (r i).continuous)).mem_closed
    (j k).isClosedMap.isClosed_range he

/-- Let a locally finite family of closed immersions cover a reduced scheme with pairwise
incomparable images. Modifications of these subschemes with irreducible sources assemble
into a modification from the coproduct. -/
theorem sigmaDesc_of_isClosedImmersion [∀ i, IsModification (r i)]
    [∀ i, IrreducibleSpace (X i)]
    (hlf : LocallyFinite fun i ↦ Set.range (j i))
    (hc : ∀ z, ∃ i, z ∈ Set.range (j i))
    (hn : Pairwise fun i k ↦ ¬ Set.range (j i) ⊆ Set.range (j k)) :
    IsModification (Sigma.desc fun i ↦ r i ≫ j i) := by
  let f := Sigma.desc fun i ↦ r i ≫ j i
  have he (i : ι) : Sigma.ι X i ≫ f = r i ≫ j i := Sigma.ι_comp_desc _ _
  have : IsProper f := isProper_sigmaDesc_of_locallyFinite _ (hlf.subset fun i _ hx ↦ by
    obtain ⟨x, rfl⟩ := hx
    exact ⟨r i x, rfl⟩)
  have : Surjective f := Surjective.sigmaDesc_of_union_range_eq_univ (by
    apply Set.iUnion_eq_univ_iff.mpr
    intro z
    obtain ⟨i, y, rfl⟩ := hc z
    obtain ⟨x, rfl⟩ := (r i).surjective y
    exact ⟨i, x, rfl⟩)
  -- The preimage of the iso locus contains the generic point of every summand.
  have hd : Dense (f ⁻¹ᵁ f.isoLocus : Set ↑(∐ X)) := by
    intro x
    obtain ⟨i, y, rfl⟩ := sigmaι_jointly_surjective X x
    apply closure_mono _ ((genericPoint_specializes y).map (Sigma.ι X i).continuous).mem_closure
    apply Set.singleton_subset_iff.mpr
    apply f.mem_preimage.mpr
    rw [← Scheme.Hom.comp_apply, he, Scheme.Hom.comp_apply]
    exact genericPoint_mem_isoLocus_sigmaDesc r j hlf hc hn i
  exact ⟨f.isoLocus, f.surjective.denseRange.dense_of_mapsTo f.continuous hd
    (fun _ hx ↦ f.mem_preimage.mp hx), hd, inferInstance⟩

/-- On a reduced scheme with locally finite irreducible components, modifications of
closed subschemes representing those components induce a modification from the coproduct. -/
theorem sigmaDesc_of_irreducibleComponents {S : Scheme.{u}} [IsReduced S]
    {A B : irreducibleComponents S → Scheme.{u}}
    (p : ∀ i, A i ⟶ B i) (j : ∀ i, B i ⟶ S)
    [∀ i, IsModification (p i)] [∀ i, IsClosedImmersion (j i)]
    (hj : ∀ i, Set.range (j i) = i.val)
    (hlf : LocallyFinite fun i : irreducibleComponents S ↦ (i : Set S)) :
    IsModification (Sigma.desc fun i ↦ p i ≫ j i) := by
  have hi (i : irreducibleComponents S) : IrreducibleSpace (B i) := by
    rw [(j i).isClosedEmbedding.isEmbedding.toHomeomorph.irreducibleSpace_iff,
      ← isIrreducible_iff_irreducibleSpace, hj]
    exact i.property.1
  have (i : irreducibleComponents S) : IrreducibleSpace (A i) :=
    (birational (p i)).irreducibleSpace
  apply sigmaDesc_of_isClosedImmersion p j
  · simpa only [hj] using hlf
  · intro x
    refine ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩, ?_⟩
    rw [hj]
    exact mem_irreducibleComponent
  · intro i k h he
    rw [hj, hj] at he
    exact h (Subtype.ext (Set.Subset.antisymm he (i.property.2 k.property.1 he)))

end TauCeti.AlgebraicGeometry.IsModification
