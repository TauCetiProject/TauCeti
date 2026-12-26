/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Proper
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# Modifications by components

For a finite closed cover by irreducible components of a reduced scheme, take a modification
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

private theorem surjective_morphismRestrict_of_subset_range {A B : Scheme.{u}}
    (p : A ⟶ B) (U : B.Opens)
    (h : (U : Set B) ⊆ Set.range p) : Surjective (p ∣_ U) := by
  constructor
  intro y
  change y ∈ Set.range (p ∣_ U)
  rw [Scheme.Pullback.range_fst_of_isPullback (isPullback_morphismRestrict p U)]
  exact h y.property

variable (r : ∀ i, X i ⟶ Y i) (j : ∀ i, Y i ⟶ Z)
    [∀ i, IsClosedImmersion (j i)] [IsReduced Z]

private theorem isIso_restrict_sigmaDesc (i : ι) (U : Z.Opens)
    (h : (U : Set Z) ⊆ Set.range (j i))
    (h' : ∀ k, k ≠ i → ∀ x, j k x ∉ U)
    (hr : j i ⁻¹ᵁ U ≤ (r i).isoLocus) :
    IsIso ((Sigma.desc fun k ↦ r k ≫ j k) ∣_ U) := by
  let f := Sigma.desc fun k ↦ r k ≫ j k
  have hσ : (f ⁻¹ᵁ U : Set ↑(∐ X)) ⊆ Set.range (Sigma.ι X i) := by
    intro x hx
    obtain ⟨k, y, rfl⟩ := sigmaι_jointly_surjective X x
    by_cases hk : k = i
    · subst k
      exact ⟨y, rfl⟩
    apply (h' k hk (r k y) _).elim
    have := f.mem_preimage.mp hx
    rwa [← Scheme.Hom.comp_apply, show Sigma.ι X k ≫ f = r k ≫ j k from
      Sigma.ι_comp_desc _ _, Scheme.Hom.comp_apply] at this
  have := surjective_morphismRestrict_of_subset_range (Sigma.ι X i) _ hσ
  have := surjective_morphismRestrict_of_subset_range (j i) U h
  have hj := isIso_of_isClosedImmersion_of_surjective (j i ∣_ U)
  have hri := (r i).le_isoLocus_iff.mp hr
  have : IsIso ((Sigma.ι X i ∣_ f ⁻¹ᵁ U) ≫ f ∣_ U) := by
    rw [← morphismRestrict_comp]
    change IsIso ((Sigma.ι X i ≫ f) ∣_ U)
    rw [show Sigma.ι X i ≫ f = r i ≫ j i from
      Sigma.ι_comp_desc _ _, morphismRestrict_comp]
    exact IsIso.comp_isIso' hri hj
  have : IsIso (Sigma.ι X i ∣_ f ⁻¹ᵁ U) :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩
  exact IsIso.of_isIso_comp_left (Sigma.ι X i ∣_ f ⁻¹ᵁ U) (f ∣_ U)

variable [Finite ι] [∀ i, IsModification (r i)]

omit [Small.{u} ι] [Finite ι] in
private theorem surjective_of_isModification (i : ι) : Function.Surjective (r i) := by
  have := surjective_of_isDominant_of_isClosed_range (r i) (r i).isClosedMap.isClosed_range
  exact (r i).surjective

private theorem mem_isoLocus_sigmaDesc [∀ i, IrreducibleSpace (X i)]
    (hc : ∀ z, ∃ i, z ∈ Set.range (j i))
    (hn : Pairwise fun i k ↦ ¬ Set.range (j i) ⊆ Set.range (j k))
    (i : ι) :
    j i (r i (genericPoint (X i))) ∈ (Sigma.desc fun k ↦ r k ≫ j k).isoLocus := by
  -- Remove the other components and the image of the centre on this component.
  let T := ⋃ k : {k // k ≠ i}, Set.range (j k.val)
  have hT : IsClosed T := isClosed_iUnion_of_finite fun k ↦ (j k.val).isClosedMap.isClosed_range
  let U : Z.Opens := ⟨(T ∪ j i '' (r i).centre)ᶜ,
    (hT.union ((j i).isClosedMap _ (r i).isClosed_centre)).isOpen_compl⟩
  refine (Scheme.Hom.mem_isoLocus_iff _).mpr ⟨U, ?_, isIso_restrict_sigmaDesc r j i U ?_ ?_ ?_⟩
  · rintro (ht | ⟨y, hy, he⟩)
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ht
      apply hn k.property.symm
      rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := surjective_of_isModification r i y
      exact ((genericPoint_specializes x).map ((j i).continuous.comp (r i).continuous)).mem_closed
        (j k.val).isClosedMap.isClosed_range hk
    · obtain rfl := (j i).injective he
      obtain ⟨x, hx⟩ := (witness_isoLocus (r i)).dense_preimage.nonempty
      apply (r i).mem_isoLocus_iff_notMem_centre.mp _ hy
      exact (r i).mem_preimage.mp ((genericPoint_specializes x).mem_open
        (r i ⁻¹ᵁ (r i).isoLocus).isOpen hx)
  · intro z hz
    obtain ⟨k, hk⟩ := hc z
    by_cases h : k = i
    · exact h ▸ hk
    exact (hz (.inl (Set.mem_iUnion.mpr ⟨⟨k, h⟩, hk⟩))).elim
  · exact fun k hk y hy ↦ hy (.inl (Set.mem_iUnion.mpr ⟨⟨k, hk⟩, y, rfl⟩))
  · exact fun y hy ↦ (r i).mem_isoLocus_iff_notMem_centre.mpr fun h ↦
      hy (.inr ⟨y, h, rfl⟩)

/-- Modifications of the irreducible components of a reduced scheme assemble into
a modification. The closed immersions must cover the target with pairwise
incomparable images, and the sources of the modifications are irreducible. -/
theorem sigmaDesc_of_isClosedImmersion [∀ i, IrreducibleSpace (X i)]
    (hc : ∀ z, ∃ i, z ∈ Set.range (j i))
    (hn : Pairwise fun i k ↦ ¬ Set.range (j i) ⊆ Set.range (j k)) :
    IsModification (Sigma.desc fun i ↦ r i ≫ j i) := by
  let f := Sigma.desc fun i ↦ r i ≫ j i
  have he (i : ι) : Sigma.ι X i ≫ f = r i ≫ j i := Sigma.ι_comp_desc _ _
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨i, y, rfl⟩ := hc z
    obtain ⟨x, rfl⟩ := surjective_of_isModification r i y
    exact ⟨Sigma.ι X i x, by rw [← Scheme.Hom.comp_apply, he, Scheme.Hom.comp_apply]⟩
  -- The preimage of the iso locus contains the generic point of every summand.
  have hd : Dense (f ⁻¹ᵁ f.isoLocus : Set ↑(∐ X)) := by
    intro x
    obtain ⟨i, y, rfl⟩ := sigmaι_jointly_surjective X x
    apply closure_mono _ ((genericPoint_specializes y).map (Sigma.ι X i).continuous).mem_closure
    apply Set.singleton_subset_iff.mpr
    apply f.mem_preimage.mpr
    rw [← Scheme.Hom.comp_apply, he, Scheme.Hom.comp_apply]
    exact mem_isoLocus_sigmaDesc r j hc hn i
  exact ⟨f.isoLocus, hs.denseRange.dense_of_mapsTo f.continuous hd
    (fun _ hx ↦ f.mem_preimage.mp hx), hd, inferInstance⟩

/-- For a closed presentation indexed by the irreducible components, coverage and
incomparability follow from the indexing. No Noetherian hypothesis is needed. -/
theorem sigmaDesc_of_irreducibleComponents {S : Scheme.{u}} [IsReduced S]
    [Finite (irreducibleComponents S)] {A B : irreducibleComponents S → Scheme.{u}}
    (p : ∀ i, A i ⟶ B i) (j : ∀ i, B i ⟶ S)
    [∀ i, IsModification (p i)] [∀ i, IsClosedImmersion (j i)]
    (hj : ∀ i, Set.range (j i) = i.val) :
    IsModification (Sigma.desc fun i ↦ p i ≫ j i) := by
  have hi (i : irreducibleComponents S) : IrreducibleSpace (B i) := by
    rw [(j i).isClosedEmbedding.isEmbedding.toHomeomorph.irreducibleSpace_iff,
      ← isIrreducible_iff_irreducibleSpace, hj]
    exact i.property.1
  have (i : irreducibleComponents S) : IrreducibleSpace (A i) :=
    (birational (p i)).irreducibleSpace
  apply sigmaDesc_of_isClosedImmersion p j
  · intro x
    refine ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩, ?_⟩
    rw [hj]
    exact mem_irreducibleComponent
  · intro i k h he
    rw [hj, hj] at he
    exact h (Subtype.ext (Set.Subset.antisymm he (i.property.2 k.property.1 he)))

end TauCeti.AlgebraicGeometry.IsModification
