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

For an indexed family `W` and a subset `A ⊆ W i`, `TopCat.toSmallSingularSubcomplexPair` maps
the singular pair of `(X, A)` to the pair of `X` relative to simplices lying in a member of `W`.

For a family in a subset `S`, no openness assumption is needed to compare `X` relative to its
small simplices with `(X, S)`. The map `TopCat.smallSingularSubcomplexPairToSubset` commutes with
the quotient on chains (`TopCat.chainComplexπ_smallSingularSubcomplexPairToSubset`) and is natural
for maps of families (`TopCat.smallSingularSubcomplexPairMap`). A quasi-isomorphism on the
subcomplexes gives one on relative chains
(`TopCat.quasiIso_chainComplexMap_smallSingularSubcomplexPairToSubset_of_quasiIso`).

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

/-- For `A ⊆ W i`, the map from the singular pair of `(X, A)` to `X` relative to its singular
simplices lying in a member of `W`. Its components are `TopCat.toSmallSingularSubcomplex` on
subobjects and the identity on the singular simplicial set of `X`. -/
def toSmallSingularSubcomplexPair {A : Set X} {i : ι} (h : A ⊆ W i) :
    TopPair.toSSetPair.obj (TopPair.ofSubset A) ⟶ (X.smallSingularSubcomplex W).pair :=
  SSetPair.homMk (toSmallSingularSubcomplex W h) (𝟙 _)
    ((toSmallSingularSubcomplex_ι _ _).trans (Category.comp_id _).symm)

@[simp]
lemma toSmallSingularSubcomplexPair_left {A : Set X} {i : ι} (h : A ⊆ W i) :
    (toSmallSingularSubcomplexPair X W h).left = toSmallSingularSubcomplex W h :=
  (rfl)

@[simp]
lemma toSmallSingularSubcomplexPair_right {A : Set X} {i : ι} (h : A ⊆ W i) :
    (toSmallSingularSubcomplexPair X W h).right = 𝟙 (toSSet.obj X) :=
  (rfl)

/-- Comparing with the containing subset recovers the inclusion of pairs. -/
@[reassoc (attr := simp)]
lemma toSmallSingularSubcomplexPair_comp_smallSingularSubcomplexPairToSubset
    {A : Set X} {i : ι} (h : A ⊆ W i) :
    X.toSmallSingularSubcomplexPair W h ≫ X.smallSingularSubcomplexPairToSubset W hW =
      TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) (h.trans (hW i))) := by
  refine MorphismProperty.Arrow.Hom.ext ?_ ?_
  · rw [MorphismProperty.Comma.comp_left,
      toSmallSingularSubcomplexPair_left, smallSingularSubcomplexPairToSubset_left,
      TopPair.toSSetPair_map_ofSubsetMap_id_left]
    exact X.toSmallSingularSubcomplex_comp_smallSingularSubcomplexToSubset W hW h
  · rw [MorphismProperty.Comma.comp_right, TopPair.toSSetPair_map_right,
      TopPair.ofSubsetMap_fst (𝟙 X) (h.trans (hW i)),
      toSSet.map_id X, toSmallSingularSubcomplexPair_right,
      smallSingularSubcomplexPairToSubset_right]
    exact Category.id_comp _

section FamilyMap

variable {Y : TopCat.{w}} {κ : Type*} (V : κ → Set Y) (f : X ⟶ Y)
  (r : ι → κ) (hf : ∀ i, Set.MapsTo f (W i) (V (r i)))

/-- The map from `X` relative to its singular simplices lying in a member of `W` to `Y` relative
to its singular simplices lying in a member of `V`. It acts by `TopCat.smallSingularSubcomplexMap`
on subobjects and by `TopCat.toSSet.map f` on the ambient singular simplicial sets. -/
def smallSingularSubcomplexPairMap :
    (X.smallSingularSubcomplex W).pair ⟶ (Y.smallSingularSubcomplex V).pair :=
  SSetPair.homMk (X.smallSingularSubcomplexMap W V f r hf) (toSSet.map f)
    (smallSingularSubcomplexMap_ι _ _ _ _ _)

@[simp]
lemma smallSingularSubcomplexPairMap_left :
    (X.smallSingularSubcomplexPairMap W V f r hf).left =
      X.smallSingularSubcomplexMap W V f r hf := (rfl)

@[simp]
lemma smallSingularSubcomplexPairMap_right :
    (X.smallSingularSubcomplexPairMap W V f r hf).right = toSSet.map f := (rfl)

/-- The identity of an indexed family induces the identity of its small singular pair. -/
@[simp]
lemma smallSingularSubcomplexPairMap_id :
    X.smallSingularSubcomplexPairMap W W (𝟙 X) id (fun i ↦ Set.mapsTo_id (W i)) = 𝟙 _ := by
  refine MorphismProperty.Arrow.Hom.ext ?_ ?_
  · rw [smallSingularSubcomplexPairMap_left X W W (𝟙 X) id (fun i ↦ Set.mapsTo_id (W i))]
    exact (X.smallSingularSubcomplexMap_id W).trans
      (MorphismProperty.Comma.id_left (X.smallSingularSubcomplex W).pair).symm
  · rw [smallSingularSubcomplexPairMap_right X W W (𝟙 X) id (fun i ↦ Set.mapsTo_id (W i))]
    exact (toSSet.map_id X).trans
      (MorphismProperty.Comma.id_right (X.smallSingularSubcomplex W).pair).symm

/-- Composition of maps of small singular pairs reindexes by the composite function. -/
lemma smallSingularSubcomplexPairMap_comp {Z : TopCat.{w}} {μ : Type*} (U : μ → Set Z)
    (g : Y ⟶ Z) (s : κ → μ) (hg : ∀ j, Set.MapsTo g (V j) (U (s j))) :
    X.smallSingularSubcomplexPairMap W U (f ≫ g) (s ∘ r) (fun i ↦ (hg (r i)).comp (hf i)) =
      X.smallSingularSubcomplexPairMap W V f r hf ≫
        Y.smallSingularSubcomplexPairMap V U g s hg := by
  refine MorphismProperty.Arrow.Hom.ext ?_ ?_
  · simp only [MorphismProperty.Comma.comp_left, smallSingularSubcomplexPairMap_left]
    exact X.smallSingularSubcomplexMap_comp W V U f g r s hf hg
  · simp only [MorphismProperty.Comma.comp_right, smallSingularSubcomplexPairMap_right,
      toSSet.map_comp]

/-- The relative comparison commutes with maps of indexed families over maps of subsets. -/
@[reassoc]
lemma smallSingularSubcomplexPairToSubset_comp_ofSubsetMap {T : Set Y} (hV : ∀ i, V i ⊆ T)
    (h : Set.MapsTo f S T) :
    X.smallSingularSubcomplexPairToSubset W hW ≫ TopPair.toSSetPair.map (TopPair.ofSubsetMap f h) =
      X.smallSingularSubcomplexPairMap W V f r hf ≫
        Y.smallSingularSubcomplexPairToSubset V hV := by
  refine MorphismProperty.Arrow.Hom.ext ?_ ?_
  · rw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left,
      TopPair.toSSetPair_map_ofSubsetMap_left, smallSingularSubcomplexPairMap_left,
      smallSingularSubcomplexPairToSubset_left, smallSingularSubcomplexPairToSubset_left]
    exact X.smallSingularSubcomplexToSubset_comp_restrict W hW V hV f r hf h
  · rw [MorphismProperty.Comma.comp_right, MorphismProperty.Comma.comp_right,
      TopPair.toSSetPair_map_right, TopPair.ofSubsetMap_fst, smallSingularSubcomplexPairMap_right,
      smallSingularSubcomplexPairToSubset_right, smallSingularSubcomplexPairToSubset_right]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- A map carrying each member of `W` into the corresponding member of `V` commutes
with the inclusions of pairs associated to `A` and `A'`. -/
@[reassoc]
lemma toSmallSingularSubcomplexPair_comp_smallSingularSubcomplexPairMap {A : Set X}
    {A' : Set Y} {i : ι}
    (h : A ⊆ W i) (h' : A' ⊆ V (r i)) (hA : Set.MapsTo f A A') :
    toSmallSingularSubcomplexPair X W h ≫
        X.smallSingularSubcomplexPairMap W V f r hf =
      TopPair.toSSetPair.map (TopPair.ofSubsetMap f hA) ≫
        toSmallSingularSubcomplexPair Y V h' := by
  refine MorphismProperty.Arrow.Hom.ext ?_ ?_
  · rw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left,
      TopPair.toSSetPair_map_ofSubsetMap_left, smallSingularSubcomplexPairMap_left]
    exact toSmallSingularSubcomplex_comp_smallSingularSubcomplexMap _ _ f r hf h h' hA
  · rw [MorphismProperty.Comma.comp_right, MorphismProperty.Comma.comp_right,
      TopPair.toSSetPair_map_right, TopPair.ofSubsetMap_fst, smallSingularSubcomplexPairMap_right]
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

section ChainMaps

variable [Preadditive C]

/-- The chain map induced by the ambient component of `TopCat.toSmallSingularSubcomplexPair` is
the identity. Not `@[simp]`: `TopCat.toSmallSingularSubcomplexPair_right` already rewrites its
left-hand side. -/
lemma chainComplexMap_toSmallSingularSubcomplexPair_right {A : Set X} {i : ι}
    (h : A ⊆ W i) :
    SSet.chainComplexMap (toSmallSingularSubcomplexPair X W h).right R = 𝟙 _ :=
  (congrArg (SSet.chainComplexMap · R) (toSmallSingularSubcomplexPair_right X W h)).trans
    (CategoryTheory.Functor.map_id _ _)

/-- For `A` contained in a member of `W`, the quotient map to the relative singular chains of
`(X, A)` followed by `TopCat.toSmallSingularSubcomplexPair` is the quotient map from the singular
chains of `X` to its chains relative to the singular simplices lying in a member of `W`. -/
@[reassoc]
lemma singularChainComplexπ_toSmallSingularSubcomplexPair {A : Set X} {i : ι}
    (h : A ⊆ W i) :
    (TopPair.ofSubset A).singularChainComplexπ R ≫
        SSetPair.chainComplexMap (toSmallSingularSubcomplexPair X W h) R =
      (X.smallSingularSubcomplex W).pair.chainComplexπ R := by
  rw [← SSetPair.chainComplexπ_naturality, chainComplexMap_toSmallSingularSubcomplexPair_right]
  exact Category.id_comp _

/-- The relative comparison intertwines the quotient maps out of the absolute chains. -/
@[reassoc]
lemma chainComplexπ_smallSingularSubcomplexPairToSubset :
    (X.smallSingularSubcomplex W).pair.chainComplexπ R ≫
        SSetPair.chainComplexMap (X.smallSingularSubcomplexPairToSubset W hW) R =
      (TopPair.ofSubset S).singularChainComplexπ R := by
  rw [← SSetPair.chainComplexπ_naturality, smallSingularSubcomplexPairToSubset_right]
  exact (SSet.chainComplexMap_id (toSSet.obj X) R =≫
    (TopPair.ofSubset S).singularChainComplexπ R).trans (Category.id_comp _)

end ChainMaps

variable [Abelian C]

/-- If `TopCat.smallSingularSubcomplexToSubset` is a quasi-isomorphism on chains, then the chains of
`X` relative to its singular simplices lying in a member of the family map to the relative chains of
`(X, S)` by a quasi-isomorphism. -/
lemma quasiIso_chainComplexMap_smallSingularSubcomplexPairToSubset_of_quasiIso
    (h : QuasiIso (SSet.chainComplexMap (X.smallSingularSubcomplexToSubset W hW) R)) :
    QuasiIso (SSetPair.chainComplexMap (X.smallSingularSubcomplexPairToSubset W hW) R) := by
  have : QuasiIso (SSet.chainComplexMap (X.smallSingularSubcomplexPairToSubset W hW).left R) := by
    rwa [smallSingularSubcomplexPairToSubset_left]
  have : IsIso (SSet.chainComplexMap (X.smallSingularSubcomplexPairToSubset W hW).right R) := by
    rw [smallSingularSubcomplexPairToSubset_right]
    exact Functor.map_isIso _ (𝟙 (toSSet.obj X))
  have : QuasiIso (SSet.chainComplexMap (X.smallSingularSubcomplexPairToSubset W hW).right R) :=
    quasiIso_of_isIso _
  exact SSetPair.quasiIso_chainComplexMap _ R

end Subset

end TopCat
