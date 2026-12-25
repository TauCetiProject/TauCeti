/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Restrict
public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Equiv

/-!
# The relative small-chain theorem

Let `P` be a topological pair and `U` a family of subsets of its ambient space.  The singular
simplices of the ambient space whose image lies in a member of `U` form a subcomplex
`TopPair.smallSingularSubcomplex P U` of the ambient simplicial set of the singular pair of `P`,
to which the singular pair restricts.  Its preimage in the singular simplicial set of the subspace
is the small subcomplex of the subspace for the pulled-back family
(`TopPair.smallSingularSubcomplex_preimage_hom`), and a map of pairs carries the simplices small
for the pulled-back family into the simplices small for the family
(`TopPair.smallSingularSubcomplex_le_preimage`).

The main result is the relative form of the small-chain theorem: when `U` is an open cover, the
inclusion of the restricted pair induces isomorphisms on relative singular homology in every degree
(`TopPair.isIso_homologyMap_restrictι_smallSingularSubcomplex`).  It identifies the relative
homology of a topological pair with that of its singular pair restricted to the simplices
subordinate to any open cover of the ambient space, and is the input from the small-chain theorem
to excision for relative singular homology.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.1, Proposition 2.21.
-/

public section

noncomputable section

open CategoryTheory Limits Topology

universe w v u

namespace TopPair

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  (P : TopPair.{w}) {ι : Type*} (U : ι → Set P.fst)

/-- The singular simplices of the ambient space of a topological pair whose image lies in a member
of the family `U`, as a subcomplex of the ambient simplicial set of the singular pair of `P`.  It is
`TopCat.smallSingularSubcomplex` of the ambient space, typed so that the singular pair can be
restricted to it. -/
def smallSingularSubcomplex : (toSSetPair.obj P).right.Subcomplex :=
  P.fst.smallSingularSubcomplex U

/-- The small subcomplex of a topological pair is the small subcomplex of its ambient space. -/
lemma smallSingularSubcomplex_eq :
    P.smallSingularSubcomplex U = P.fst.smallSingularSubcomplex U := (rfl)

@[simp]
lemma mem_smallSingularSubcomplex_iff {n : SimplexCategoryᵒᵖ}
    (σ : (toSSetPair.obj P).right.obj n) :
    σ ∈ (P.smallSingularSubcomplex U).obj n ↔
      ∃ i, Set.range (P.fst.toSSetObjEquiv n σ) ⊆ U i :=
  TopCat.mem_smallSingularSubcomplex_iff P.fst U σ

/-- The preimage of the small subcomplex of a pair in the singular simplicial set of its subspace
is the small subcomplex of the subspace for the restricted family. -/
lemma smallSingularSubcomplex_preimage_hom :
    (P.smallSingularSubcomplex U).preimage (toSSetPair.obj P).hom =
      P.snd.smallSingularSubcomplex (fun i ↦ P.map ⁻¹' U i) :=
  TopCat.preimage_smallSingularSubcomplex U P.map

variable (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ)

include hU hcov in
/-- **The relative small-chain theorem.** Restricting the singular pair of a topological pair to
the simplices subordinate to an open cover of the ambient space does not change relative
homology. -/
theorem isIso_homologyMap_restrictι_smallSingularSubcomplex (n : ℕ) :
    IsIso (SSetPair.homologyMap
      ((toSSetPair.obj P).restrictι (P.smallSingularSubcomplex U)) R n) := by
  refine SSetPair.isIso_homologyMap_restrictι R ?_ ?_ n
  · exact (congrArg (fun T : (toSSetPair.obj P).left.Subcomplex ↦
        QuasiIso (SSet.chainComplexMap T.ι R))
      (P.smallSingularSubcomplex_preimage_hom U)).mpr
      (TauCeti.quasiIso_chainComplexMap_smallSingularSubcomplex_ι R (fun i ↦ P.map ⁻¹' U i)
        (fun i ↦ (hU i).preimage P.map.hom.continuous)
        (by rw [← Set.preimage_iUnion, hcov, Set.preimage_univ]))
  · exact TauCeti.quasiIso_chainComplexMap_smallSingularSubcomplex_ι R U hU hcov

/-- The relative small-chain isomorphism for the pair defined by a subset. -/
lemma isIso_homologyMap_restrictι_smallSingularSubcomplex_ofSubset {X : TopCat.{w}}
    (S : Set X) {κ : Type*} (F : κ → Set X) (hF : ∀ i, IsOpen (F i))
    (hcov : ⋃ i, F i = Set.univ) (n : ℕ) :
    IsIso (SSetPair.homologyMap ((toSSetPair.obj (ofSubset S)).restrictι
      (X.smallSingularSubcomplex F)) R n) := by
  have hi := isIso_homologyMap_restrictι_smallSingularSubcomplex R (ofSubset S) F hF hcov n
  erw [smallSingularSubcomplex_eq (ofSubset S) F] at hi
  exact hi

variable {P} {P' : TopPair.{w}} (f : P ⟶ P') (U : ι → Set P'.fst)

/-- A map of pairs carries the simplices small for the pulled-back family into the simplices small
for the family.  This is `TopCat.preimage_smallSingularSubcomplex` at the pair-level types
required to restrict the map of singular pairs (`SSetPair.restrictMap`). -/
lemma smallSingularSubcomplex_le_preimage :
    P.smallSingularSubcomplex (fun i ↦ Hom.fst f ⁻¹' U i) ≤
      (P'.smallSingularSubcomplex U).preimage (toSSetPair.map f).right :=
  (TopCat.preimage_smallSingularSubcomplex U (Hom.fst f)).ge

end TopPair

namespace TopCat

section Subset

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] (R : C)
  (X : TopCat.{w}) {ι : Type*} (W : ι → Set X) {S : Set X} (hW : ∀ i, W i ⊆ S)

/-- The map of pairs from `X` relative to its singular simplices lying in a member of a family of
subsets of `S` to `(X, S)`, given by `TopCat.smallSingularSubcomplexToSubset` on subobjects and the
identity on the singular simplicial set of `X`. -/
def smallSingularSubcomplexPairToSubset :
    (X.smallSingularSubcomplex W).pair ⟶ TopPair.toSSetPair.obj (TopPair.ofSubset S) :=
  SSetPair.homMk (X.smallSingularSubcomplexToSubset W hW) (𝟙 _)
    ((X.smallSingularSubcomplexToSubset_comp W hW).trans (Category.comp_id _).symm)

@[simp]
lemma smallSingularSubcomplexPairToSubset_left :
    (X.smallSingularSubcomplexPairToSubset W hW).left = X.smallSingularSubcomplexToSubset W hW :=
  (rfl)

@[simp]
lemma smallSingularSubcomplexPairToSubset_right :
    (X.smallSingularSubcomplexPairToSubset W hW).right = 𝟙 (toSSet.obj X) :=
  (rfl)

section FamilyMap

variable {Y : TopCat.{w}} {κ : Type*} (V : κ → Set Y) (f : X ⟶ Y)
  (r : ι → κ) (hf : ∀ i, Set.MapsTo f (W i) (V (r i)))

/-- The map of pairs for a map of spaces carrying one indexed family into another. -/
def smallSingularSubcomplexPairMapOfFamily :
    (X.smallSingularSubcomplex W).pair ⟶ (Y.smallSingularSubcomplex V).pair :=
  SSetPair.homMk (X.smallSingularSubcomplexMap W V f r hf) (toSSet.map f)
    (smallSingularSubcomplexMap_ι _ _ _ _ _)

@[simp]
lemma smallSingularSubcomplexPairMapOfFamily_left :
    (X.smallSingularSubcomplexPairMapOfFamily W V f r hf).left =
      X.smallSingularSubcomplexMap W V f r hf := (rfl)

@[simp]
lemma smallSingularSubcomplexPairMapOfFamily_right :
    (X.smallSingularSubcomplexPairMapOfFamily W V f r hf).right = toSSet.map f := (rfl)

/-- On singular simplicial sets of subspaces, the map of pairs induced by `f` is the map induced by
the restriction of `f`. -/
lemma toSSetPair_map_ofSubsetMap_left_restrict {A : Set X} {A' : Set Y}
    (hA : Set.MapsTo f A A') :
    (TopPair.toSSetPair.map (TopPair.ofSubsetMap f hA)).left =
      toSSet.map (ofHom ⟨hA.restrict, f.hom.continuous.restrict hA⟩) := by
  rw [TopPair.toSSetPair_map_left]
  congr 1
  ext x
  exact Subtype.ext (TopPair.ofSubsetMap_snd_apply _ _ x)

/-- The relative comparison commutes with maps of indexed families over maps of subsets. -/
@[reassoc]
lemma smallSingularSubcomplexPairToSubset_comp_ofSubsetMap {T : Set Y} (hV : ∀ i, V i ⊆ T)
    (h : Set.MapsTo f S T) :
    X.smallSingularSubcomplexPairToSubset W hW ≫ TopPair.toSSetPair.map (TopPair.ofSubsetMap f h) =
      X.smallSingularSubcomplexPairMapOfFamily W V f r hf ≫
        Y.smallSingularSubcomplexPairToSubset V hV := by
  refine MorphismProperty.Arrow.Hom.ext ?_ ?_
  · rw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left,
      toSSetPair_map_ofSubsetMap_left_restrict]
    exact X.smallSingularSubcomplexToSubset_comp_restrict W hW V hV f r hf h
  · rw [MorphismProperty.Comma.comp_right, MorphismProperty.Comma.comp_right,
      TopPair.toSSetPair_map_right, TopPair.ofSubsetMap_fst]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

end FamilyMap

section Comparison

variable [Preadditive C] [CategoryWithHomology C]

/-- The map `TopCat.smallSingularSubcomplexToSubset` is a quasi-isomorphism on chains exactly when,
among the singular simplices of `X`, those lying in a member of the family include into those lying
in `S` by a quasi-isomorphism on chains. -/
lemma quasiIso_chainComplexMap_smallSingularSubcomplexToSubset_iff_homOfLE :
    QuasiIso (SSet.chainComplexMap (X.smallSingularSubcomplexToSubset W hW) R) ↔
      QuasiIso (SSet.chainComplexMap (SSet.Subcomplex.homOfLE
        (X.smallSingularSubcomplex_le_range W hW)) R) := by
  simp only [smallSingularSubcomplexToSubset_def, SSet.chainComplexMap, Functor.map_comp]
  exact quasiIso_iff_comp_right _ _

end Comparison

variable [Abelian C]

/-- The relative comparison intertwines the quotient maps out of the absolute chains. -/
@[reassoc]
lemma chainComplexπ_smallSingularSubcomplexPairToSubset :
    (X.smallSingularSubcomplex W).pair.chainComplexπ R ≫
        SSetPair.chainComplexMap (X.smallSingularSubcomplexPairToSubset W hW) R =
      (TopPair.ofSubset S).singularChainComplexπ R := by
  rw [← SSetPair.chainComplexπ_naturality, smallSingularSubcomplexPairToSubset_right]
  exact (SSet.chainComplexMap_id (toSSet.obj X) R =≫
    (TopPair.ofSubset S).singularChainComplexπ R).trans (Category.id_comp _)

/-- If `TopCat.smallSingularSubcomplexToSubset` is a quasi-isomorphism on chains, then the chains of
`X` relative to its singular simplices lying in a member of the family map to the relative chains of
`(X, S)` by a quasi-isomorphism. -/
lemma quasiIso_chainComplexMap_smallSingularSubcomplexPairToSubset_of_quasiIso
    (h : QuasiIso (SSet.chainComplexMap (X.smallSingularSubcomplexToSubset W hW) R)) :
    QuasiIso (SSetPair.chainComplexMap (X.smallSingularSubcomplexPairToSubset W hW) R) := by
  have : QuasiIso (SSet.chainComplexMap (X.smallSingularSubcomplexPairToSubset W hW).left R) := h
  have : IsIso (SSet.chainComplexMap (X.smallSingularSubcomplexPairToSubset W hW).right R) :=
    Functor.map_isIso _ (𝟙 (toSSet.obj X))
  have : QuasiIso (SSet.chainComplexMap (X.smallSingularSubcomplexPairToSubset W hW).right R) :=
    quasiIso_of_isIso _
  exact SSetPair.quasiIso_chainComplexMap _ R

end Subset

end TopCat
