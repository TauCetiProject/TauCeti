/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Coproduct.IsoLocus
public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Proper
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Modifications by components

For a locally finite closed cover by irreducible components of a reduced scheme, take a modification
of each component. The map from the coproduct is proper and is an isomorphism away from the
pairwise intersections and the images of the centres. Its iso locus has dense preimage.

Use `IsModification.sigmaDesc_of_irreducibleComponents` for the canonical indexing by
components, or `IsModification.sigmaDesc_of_isClosedImmersion` for an explicit family
of pairwise incomparable closed subschemes covering the target.

This generalizes `IsTransverse.isModification_branchToDivisor` in
`NormalCrossings/Normalization.lean`. As in `NormalCrossings/NonCrossing.lean`, density
is checked on each summand using generic points. Here the summands may themselves
be modifications of the components.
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
  have hr (i : ι) := range_eq_range_of_surjective (r i ≫ j i) (j i) (r i) rfl
  have : IsProper f := isProper_sigmaDesc_of_locallyFinite _ (by simp_rw [hr]; exact hlf)
  have : Surjective f := Surjective.sigmaDesc_of_union_range_eq_univ (by
    simp_rw [hr]
    exact Set.iUnion_eq_univ_iff.mpr hc)
  have hd : Dense (f ⁻¹ᵁ f.isoLocus : Set ↑(∐ X)) := by
    have hdense (i : ι) : Dense ({genericPoint (X i)} : Set (X i)) :=
      dense_iff_closure_eq.mpr (genericPoint_closure _)
    refine (sigmaOpenCover X).dense_of_forall_dense_subset
      (s := fun i : ι ↦ {genericPoint (X i)}) hdense ?_
    refine fun (i : ι) ↦ ?_
    rw [sigmaOpenCover_f X i]
    apply Set.singleton_subset_iff.mpr
    apply f.mem_preimage.mpr
    erw [← Scheme.Hom.comp_apply, he, Scheme.Hom.comp_apply]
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
  · simp_rw [hj]
    rw [← Set.iUnion_eq_univ_iff, ← Set.sUnion_eq_iUnion, sUnion_irreducibleComponents]
  · simp_rw [hj]
    exact Set.Pairwise.subtype _ _ (setOfPred_maximal_antichain (IsIrreducible (X := S)))

end TauCeti.AlgebraicGeometry.IsModification
