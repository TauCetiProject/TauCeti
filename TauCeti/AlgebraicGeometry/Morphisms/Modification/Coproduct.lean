/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Coproduct.IsoLocus
public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Proper
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Modifications by components

For a locally finite closed cover of a reduced scheme, suppose the complement of each
other member is dense in each member. This allows reducible and empty members.
Modifications of the members assemble into a proper map from the coproduct, which is an
isomorphism away from the pairwise intersections and the images of the centres. Its
iso locus has dense preimage.

Use `IsModification.sigmaDesc_of_irreducibleComponents` for the canonical indexing by
components, or `IsModification.sigmaDesc_of_isClosedImmersion` for an explicit family.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

universe u v

namespace TauCeti.AlgebraicGeometry.IsModification

variable {ι : Type v} [Small.{u} ι] {X Y : ι → Scheme.{u}} {Z : Scheme.{u}}

variable (r : ∀ i, X i ⟶ Y i) (j : ∀ i, Y i ⟶ Z)
    [IsReduced Z]

variable [∀ i, IsClosedImmersion (j i)]

private theorem dense_compl_union {T : Type*} [TopologicalSpace T] {κ : Type*}
    {s : κ → Set T} (hf : LocallyFinite s) (hc : ∀ i, IsClosed (s i))
    (hd : ∀ i, Dense (s i)ᶜ) : Dense (⋃ i, s i)ᶜ := by
  intro x
  rw [mem_closure_iff_nhds]
  intro U hU
  let I := {i | x ∈ s i}
  have : Finite I := (hf.point_finite x).to_subtype
  have hn (i : I) : IsNowhereDense (s i) :=
    (isClosed_isNowhereDense_iff_compl.mpr ⟨(hc i).isOpen_compl, hd i⟩).2
  have hD : Dense (⋃ i : I, s i)ᶜ :=
    (isClosed_isNowhereDense_iff_compl.mp
      ⟨isClosed_iUnion_of_finite fun i : I ↦ hc i, IsNowhereDense.iUnion hn⟩).2
  obtain ⟨y, hy, hyU, hy'⟩ :=
    hD.inter_nhds_nonempty (Filter.inter_mem hU (hf.iInter_compl_mem_nhds hc x))
  refine ⟨y, hyU, ?_⟩
  rintro h
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
  by_cases hx : x ∈ s i
  · exact hy (Set.mem_iUnion.mpr ⟨⟨i, hx⟩, hi⟩)
  exact Set.mem_iInter₂.mp hy' i hx hi

/-- On each member of a locally finite closed cover of a reduced scheme, suppose the
complement of every other member is dense. Modifications of the members then assemble
into a modification from the coproduct. -/
theorem sigmaDesc_of_isClosedImmersion [∀ i, IsModification (r i)]
    (hlf : LocallyFinite fun i ↦ Set.range (j i))
    (hc : ∀ z, ∃ i, z ∈ Set.range (j i))
    (hn : Pairwise fun i k ↦ Dense (j i ⁻¹' (Set.range (j k))ᶜ)) :
    IsModification (Sigma.desc fun i ↦ r i ≫ j i) := by
  let f := Sigma.desc fun i ↦ r i ≫ j i
  have he (i : ι) : Sigma.ι X i ≫ f = r i ≫ j i := Sigma.ι_comp_desc _ _
  have hr (i : ι) := range_eq_range_of_surjective (r i ≫ j i) (j i) (r i) rfl
  have : IsProper f := isProper_sigmaDesc_of_locallyFinite _ (by simp_rw [hr]; exact hlf)
  have : Surjective f := Surjective.sigmaDesc_of_union_range_eq_univ (by
    simp_rw [hr]
    exact Set.iUnion_eq_univ_iff.mpr hc)
  have hd : Dense (f ⁻¹ᵁ f.isoLocus : Set ↑(∐ X)) := by
    have hdense (i : ι) : Dense ((Sigma.ι X i) ⁻¹' (f ⁻¹ᵁ f.isoLocus : Set ↑(∐ X))) := by
      let S (k : {k // k ≠ i}) := j i ⁻¹' Set.range (j k.val)
      have hs : LocallyFinite S :=
        (hlf.comp_injective Subtype.val_injective).preimage_continuous (j i).continuous
      have hclosed (k) : IsClosed (S k) :=
        (j k.val).isClosedMap.isClosed_range.preimage (j i).continuous
      let U : (Y i).Opens := ⟨(⋃ k, S k)ᶜ, (hs.isClosed_iUnion hclosed).isOpen_compl⟩
      have hu : Dense (U : Set (Y i)) :=
        dense_compl_union hs hclosed fun k ↦ hn k.property.symm
      have h := (dense_isoLocus (r i)).inter_of_isOpen_left hu (r i).isoLocus.isOpen
      refine (dense_preimage (f := r i) (V := (r i).isoLocus ⊓ U) inferInstance h).mono ?_
      intro x hx
      obtain ⟨hx₁, hx₂⟩ := (r i).mem_preimage.mp hx
      apply f.mem_preimage.mpr
      rw [← Scheme.Hom.comp_apply, he, Scheme.Hom.comp_apply]
      exact mem_isoLocus_sigmaDesc r j hlf hc i _ ((r i).mem_isoLocus_iff_notMem_centre.mp hx₁)
        fun k hk hmem ↦ hx₂ (Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hmem⟩)
    exact (sigmaOpenCover X).dense_of_forall_dense_subset
      (s := fun i : ι ↦ (Sigma.ι X i) ⁻¹' (f ⁻¹ᵁ f.isoLocus : Set ↑(∐ X))) hdense
      (fun i ↦ by
        rw [sigmaOpenCover_f X i]
        exact fun _ hx ↦ hx)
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
  apply sigmaDesc_of_isClosedImmersion p j
  · simpa only [hj] using hlf
  · simp_rw [hj]
    rw [← Set.iUnion_eq_univ_iff, ← Set.sUnion_eq_iUnion, sUnion_irreducibleComponents]
  · intro i k hik
    apply ((j k).isClosedMap.isClosed_range.isOpen_compl.preimage (j i).continuous).dense
    have hn : ¬ Set.range (j i) ⊆ Set.range (j k) := by
      rw [hj, hj]
      exact Set.Pairwise.subtype _ _ (setOfPred_maximal_antichain (IsIrreducible (X := S))) hik
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Set.not_subset.mp hn
    exact ⟨x, hx⟩

end TauCeti.AlgebraicGeometry.IsModification
