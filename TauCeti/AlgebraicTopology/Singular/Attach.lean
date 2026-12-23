/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.RelativeHomeomorphism
public import TauCeti.Topology.Homotopy.Attach
public import TauCeti.Topology.Maps.IsClosedEmbedding

/-!
# Relative homology of an attachment

Let `P = (A, S)` be a topological pair and let `Z` be obtained from a closed subset `X` by attaching
`A` along `S` through a map of pairs `f : (A, S) ⟶ (Z, X)`: the map `φ : A → Z` underlying `f` is a
closed embedding, it sends a point into `X` only if the point lies in `S`, and `X` together with the
image of `φ` is all of `Z`. Suppose that `S` has an open neighbourhood `O` in `A` and that there is
a deformation `H` of `A`, starting at the identity, which fixes `S` pointwise and pushes `O` into
`S` at time one. Then `f` induces isomorphisms `Hₙ(A, S) ≅ Hₙ(Z, X)` on
relative singular homology, with coefficients in any abelian category with coproducts, in every
degree (`TopPair.isIso_singularHomologyMap_of_attach`).

This is the homology of a relative homeomorphism out of a good pair. Typical instances are the
attachment of a closed disc along its boundary sphere, where `O` is the outer half of the disc and
`H` the radial push onto the sphere, and of the disc bundle of a vector bundle along its sphere
bundle, where the same push runs in every fibre.

This is the case of a closed embedding of the theorem on relative homeomorphisms
(`TopPair.isIso_singularHomologyMap_ofSubsetMap_of_neighborhoodDeformation`). The deformation `H`
extends by the identity of `X` to `Z` (`Topology.IsClosedEmbedding.attachDeformation`), and the
extension pushes the open set `X ∪ φ(O)` (`Topology.IsClosedEmbedding.isOpen_union_image`) into `X`.

The file also contains the open cover of `Z` by `X ∪ φ(O)` and the complement of `X`, with which the
corresponding theorem in cohomology is proved by excision
(`TopPair.isIso_singularCohomologyMap_of_attach`, in `TauCeti.AlgebraicTopology.Cohomology.Attach`).

## Main results

* `TopPair.isOpen_cond_union_image_compl`, `TopPair.iUnion_cond_union_image_compl` and
  `TopPair.cond_union_image_compl_subset_range_or_subset_range_fst`: the open cover of `Z` by
  `X ∪ φ(O)` and the complement of `X` to which excision is applied, in homology and in
  cohomology.
* `TopPair.comp_ofSubsetMap_id_eq`: the comparison square of maps of pairs relating `f` to the map
  of the enlarged pairs, in homology and in cohomology.
* `TopPair.isIso_singularHomologyMap_ofSubsetMap_union_image`: excision of the complement of the
  attached space from the thickened pair `(Z, X ∪ φ(O))`.
* `TopPair.isIso_singularHomologyMap_of_attach`: attaching along a subspace with a deformation
  neighbourhood induces isomorphisms on relative singular homology.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.1,
  Proposition 2.22 and its proof (good pairs and excision).
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology TauCeti
open scoped unitInterval

universe w v u

namespace TopPair

section Cover

variable {A Z : TopCat.{w}} {O : Set A} {X : Set Z} (φ : A ⟶ Z)

/-- If an injective map `φ : A → Z` sends a point into `X` only if it lies in `O`, the subspace `O`
of `(A, O)` is the full preimage of the subspace of `(Z, X ∪ φ(O))`. -/
lemma mem_range_map_of_fst_ofSubsetMap_union_image_mem (hφ : Function.Injective φ)
    (hφX : ∀ a, φ a ∈ X → a ∈ O) (hφO : MapsTo φ O (X ∪ φ '' O)) (a : (ofSubset O).fst)
    (ha : Hom.fst (ofSubsetMap φ hφO) a ∈ range (ofSubset (X ∪ φ '' O)).map) :
    a ∈ range (ofSubset O).map := by
  rw [range_ofSubset_map, ofSubsetMap_fst] at ha
  rw [range_ofSubset_map]
  obtain hX' | ⟨b, hb, hba⟩ := ha
  exacts [hφX a hX', hφ hba ▸ hb]

/-- Under the hypotheses of `Topology.IsClosedEmbedding.isOpen_union_image`, with `X` closed, the
thickening `X ∪ φ(O)` and the complement of `X` are open. -/
lemma isOpen_cond_union_image_compl (hX : IsClosed X) (hφ : IsClosedEmbedding φ) (hO : IsOpen O)
    (hφX : ∀ a, φ a ∈ X → a ∈ O) (hcover : X ∪ range φ = univ) (b : Bool) :
    IsOpen (bif b then X ∪ φ '' O else Xᶜ) := by
  cases b
  exacts [hX.isOpen_compl, hφ.isOpen_union_image hO hφX hcover]

/-- The thickening `X ∪ φ(O)` and the complement of `X` cover `Z`. -/
lemma iUnion_cond_union_image_compl :
    ⋃ b : Bool, (bif b then X ∪ φ '' O else Xᶜ) = univ :=
  union_eq_iUnion.symm.trans (eq_univ_of_forall fun z ↦ (em (z ∈ X)).imp Or.inl id)

/-- If `X` together with the image of `φ` is all of `Z`, the thickening `X ∪ φ(O)` is the subspace
of `(Z, X ∪ φ(O))` and the complement of `X` lies in the image of `φ`: this is the cover to which
the excision theorems for maps of pairs are applied. -/
lemma cond_union_image_compl_subset_range_or_subset_range_fst (hcover : X ∪ range φ = univ)
    (hφO : MapsTo φ O (X ∪ φ '' O)) (b : Bool) :
    (bif b then X ∪ φ '' O else Xᶜ) ⊆ range (ofSubset (X ∪ φ '' O)).map ∨
      (bif b then X ∪ φ '' O else Xᶜ) ⊆ range (Hom.fst (ofSubsetMap φ hφO)) := by
  cases b
  · rw [ofSubsetMap_fst]
    exact Or.inr fun z hz ↦ (hcover.symm ▸ mem_univ z : z ∈ X ∪ _).resolve_left hz
  · exact Or.inl (range_ofSubset_map (X := Z) (B := X ∪ φ '' O)).ge

end Cover

variable {P : TopPair.{w}} {Z : TopCat.{w}} {X : Set Z} {O : Set P.fst}

/-- **The comparison square of an attachment.** A map of pairs `f : (A, S) ⟶ (Z, X)` followed by an
enlargement `(Z, X) ⟶ (Z, N)` is the isomorphism of `(A, S)` with the pair of `A` and the range of
the embedding of `S`, followed by an enlargement `(A, S) ⟶ (A, O)` and the map `(A, O) ⟶ (Z, N)`
induced by the map `φ` underlying `f`: on the ambient spaces both composites are `φ`. -/
lemma comp_ofSubsetMap_id_eq {N : Set Z} (f : P ⟶ ofSubset X) (hXN : MapsTo (𝟙 Z) X N)
    (hSO : MapsTo (𝟙 P.fst) (range P.map) O) (hφO : MapsTo (Hom.fst f) O N) :
    f ≫ ofSubsetMap (𝟙 Z) hXN =
      (isoOfSubsetRange P).hom ≫ ofSubsetMap (𝟙 P.fst) hSO ≫
        ofSubsetMap (Y := Z) (Hom.fst f) hφO :=
  (congrArg (· ≫ ofSubsetMap (𝟙 Z) hXN) (isoOfSubsetRange_hom_comp_ofSubsetMap f)).symm.trans <|
    (Category.assoc _ _ _).trans <| congrArg ((isoOfSubsetRange P).hom ≫ ·) <|
      ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (n : ℕ)

/-- **Excision for the thickening of an attachment.** Let `φ : A → Z` be a closed embedding with `X`
closed in `Z` and `X` together with the image of `φ` all of `Z`, and let `O` be an open subset of
`A` containing every point which `φ` sends into `X`. Then the map of pairs
`(A, O) ⟶ (Z, X ∪ φ(O))` induced by `φ` induces isomorphisms on relative singular homology: the
open sets `X ∪ φ(O)` and `Z ∖ X` cover `Z`, and the second lies in the image of `φ`. -/
theorem isIso_singularHomologyMap_ofSubsetMap_union_image {A : TopCat.{w}} {O : Set A}
    (φ : A ⟶ Z) (hX : IsClosed X) (hφ : IsClosedEmbedding φ) (hO : IsOpen O)
    (hφX : ∀ a, φ a ∈ X → a ∈ O) (hcover : X ∪ range φ = univ)
    (hφO : MapsTo φ O (X ∪ φ '' O)) :
    IsIso (TopPair.singularHomologyMap (ofSubsetMap φ hφO) R n) :=
  isIso_singularHomologyMap_of_open_cover R (ofSubsetMap φ hφO)
    (by rw [ofSubsetMap_fst]; exact hφ.isEmbedding)
    (mem_range_map_of_fst_ofSubsetMap_union_image_mem φ hφ.injective hφX hφO) _
    (isOpen_cond_union_image_compl φ hX hφ hO hφX hcover) (iUnion_cond_union_image_compl φ)
    (cond_union_image_compl_subset_range_or_subset_range_fst φ hcover hφO) n

/-- **Attaching along a subspace with a deformation neighbourhood induces isomorphisms on relative
homology.** Let `f : (A, S) ⟶ (Z, X)` be a map of pairs with `X` closed in `Z`, whose map
`φ : A → Z` is a closed embedding sending a point into `X` only if it lies in `S`, and such that
`X` together with the image of `φ` is all of `Z`. Let `O` be an open neighbourhood of `S` in `A`,
and `H : I × A → A` a deformation starting at the identity, fixing `S` pointwise, and pushing `O`
into `S` at time one. Then `f` induces isomorphisms
`Hₙ(A, S) ≅ Hₙ(Z, X)` on relative singular homology, with coefficients in any abelian category with
coproducts, in every degree. -/
theorem isIso_singularHomologyMap_of_attach (f : P ⟶ ofSubset X) (hX : IsClosed X)
    (hf : IsClosedEmbedding (Hom.fst f)) (hfX : ∀ a, Hom.fst f a ∈ X → a ∈ range P.map)
    (hcover : X ∪ range (Hom.fst f) = univ) (hO : IsOpen O) (hSO : range P.map ⊆ O)
    (H : C(I × P.fst, P.fst)) (hH₀ : ∀ a, H (0, a) = a)
    (hHS : ∀ t, ∀ a ∈ range P.map, H (t, a) = a)
    (hH₁ : ∀ a ∈ O, H (1, a) ∈ range P.map) :
    IsIso (TopPair.singularHomologyMap f R n) := by
  have hfS := mapsTo_range_map_of_hom f
  let N : NeighborhoodDeformation X :=
    { deformation := hf.attachDeformation hX hfX hcover H hHS
      deformation_zero := hf.attachDeformation_zero hX hfX hcover H hHS hH₀
      mapsTo_deformation := fun t z hz ↦
        mem_of_eq_of_mem (hf.attachDeformation_apply_of_mem hX hfX hcover H hHS t hz) hz
      preimage_deformation_one_mem_nhdsSet := Filter.mem_of_superset
        ((hf.isOpen_union_image hO (fun a ha ↦ hSO (hfX a ha)) hcover).mem_nhdsSet.2
          subset_union_left)
        fun _ hz ↦ hf.attachDeformation_one_mem hX hfX hcover H hHS hfS hH₁ hz }
  have hhomeo : IsHomeomorph (Xᶜ.restrictPreimage (Hom.fst f)) :=
    isHomeomorph_iff_isEmbedding_surjective.2 ⟨.restrictPreimage _ hf.isEmbedding, fun ⟨z, hz⟩ ↦ by
      obtain ⟨a, rfl⟩ := (hcover.symm ▸ mem_univ z : z ∈ X ∪ _).resolve_left hz
      exact ⟨⟨a, hz⟩, rfl⟩⟩
  have := isIso_singularHomologyMap_ofSubsetMap_of_neighborhoodDeformation R (Y := Z) (Hom.fst f)
    hfS hfX hX hhomeo N H hH₀
    (fun t a ↦ (hf.attachDeformation_apply hX hfX hcover H hHS t a).symm) n
  have := (singularHomologyMapIso R (isoOfSubsetRange P) n).isIso_hom
  rw [← isoOfSubsetRange_hom_comp_ofSubsetMap f, singularHomologyMap_comp]
  exact IsIso.comp_isIso' this ‹_›

end TopPair
