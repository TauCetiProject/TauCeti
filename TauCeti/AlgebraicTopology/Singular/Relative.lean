/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.Topology.Category.TopCat.EpiMono
public import Mathlib.Topology.Category.TopPair
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Vanishing
public import TauCeti.AlgebraicTopology.SimplicialSet.Restrict
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
public import TauCeti.AlgebraicTopology.Singular.Basic
public import TauCeti.Topology.Category.TopCat.Subspace
public import TauCeti.Topology.Category.TopCat.Opens
public import TauCeti.Topology.Category.TopPair
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Excision

/-!
# Relative singular chains

This file sends a topological pair to the corresponding pair of singular simplicial sets and
defines its relative singular chain complex.  The complex is the cokernel of the inclusion of the
singular chains of the subspace into those of the ambient space.  In an abelian coefficient
category this gives the short exact sequence of chain complexes used to construct the connecting
morphisms in relative singular homology.  For any preadditive coefficient category with
coproducts, the relative singular chain complex is identified with the cokernel of that inclusion
(`TopPair.cokernelSingularChainComplexIso`), and this identification commutes with maps of pairs
(`TopPair.cokernelSingularChainComplexIso_naturality`).  A simplex of the singular pair restricted
to a subcomplex of the ambient simplicial set comes from the subspace exactly when its image lies
in the subspace (`TopPair.mem_range_restrict_hom_app_iff`).

Relative homology only depends on the singular simplices of the ambient space and on which of them
lie in the subspace: a map of pairs bijective on the former and reflecting the latter induces
isomorphisms (`TopPair.isIso_singularHomologyMap_of_bijective_toSSet`).

The quotient map on zeroth homology is an epimorphism already for preadditive coefficients with
coproducts and homology. Degree equalities induce canonical isomorphisms on relative homology
(`TopPair.singularHomologyCongrDegreeIso`). The relative singular chains are additive in the
coefficient object (the `Functor.Additive` instance on `TopPair.singularChainComplexFunctor`).

The map `Hₙ(X) ⟶ Hₙ(X, A)` is `TopPair.singularHomologyπ`, and the sequence
`Hₙ(A) ⟶ Hₙ(X) ⟶ Hₙ(X, A)` is `TopPair.singularHomologyShortComplex`.

In abelian coefficients, the long exact sequence of a pair gives five lemmas comparing maps of
pairs: on relative homology (`TopPair.isIso_singularHomologyMap_of_isIso`), on the homology of the
subspaces (`TopPair.isIso_homologyMap_snd_of_isIso`, with the four lemma
`TopPair.epi_homologyMap_snd_of_epi`) and on the homology of the ambient spaces when the relative
homology vanishes (`TopPair.isIso_homologyMap_fst_of_isZero`).
The five lemma for the ambient spaces, `TopPair.isIso_homologyMap_fst_of_isIso`, is the case of
the zero objects of its form modulo a Serre class, in
`TauCeti.AlgebraicTopology.Singular.SerreClass`.

A morphism of coefficients `φ : R ⟶ R'` induces maps of relative singular homology
(`TopPair.singularHomologyCoefficientMap`), additive in `φ`
(`TopPair.singularHomologyCoefficientMap_add`), compatible with the maps induced by maps of pairs
and with the connecting morphisms (`TopPair.singularHomologyδ_coefficient_naturality`); an
isomorphism of coefficients induces mutually inverse maps
(`TopPair.singularHomologyCoefficientMap_hom_inv_id`).

The construction follows the quotient-chain presentation in Eilenberg--Steenrod, *Foundations of
Algebraic Topology*, Chapters I--III, and is implemented using Mathlib's `SSetPair` relative-chain
functor.
-/

@[expose] public section

noncomputable section

open Simplicial CategoryTheory Limits TopologicalSpace

universe w v u

namespace TopPair

/-- The inclusion of the subspace of a topological pair is a monomorphism, since an embedding is
injective. -/
instance (P : TopPair.{w}) : Mono P.map :=
  (TopCat.mono_iff_injective _).mpr P.isEmbedding_map.injective

/-- An embedding of topological spaces induces a monomorphism of singular simplicial sets. -/
instance (P : TopPair.{w}) : Mono (TopCat.toSSet.map P.map) := Functor.map_mono _ _

/-- The singular simplicial-set pair associated to a topological pair. -/
def toSSetPair : TopPair.{w} ⥤ SSetPair.{w} :=
  MorphismProperty.Comma.lift
    (MorphismProperty.Arrow.forget TopCat.isEmbedding ⊤ ⊤ ⋙ TopCat.toSSet.mapArrow)
    (fun P ↦ inferInstanceAs (Mono (TopCat.toSSet.map P.map)))
    (fun _ ↦ trivial) (fun _ ↦ trivial)

@[simp]
lemma toSSetPair_obj_left (P : TopPair.{w}) :
    (toSSetPair.obj P).left = TopCat.toSSet.obj P.snd := rfl

@[simp]
lemma toSSetPair_obj_right (P : TopPair.{w}) :
    (toSSetPair.obj P).right = TopCat.toSSet.obj P.fst := rfl

@[simp]
lemma toSSetPair_obj_hom (P : TopPair.{w}) :
    (toSSetPair.obj P).hom = TopCat.toSSet.map P.map := rfl

@[simp]
lemma toSSetPair_map_left {P P' : TopPair.{w}} (f : P ⟶ P') :
    (toSSetPair.map f).left = TopCat.toSSet.map (Hom.snd f) := rfl

@[simp]
lemma toSSetPair_map_right {P P' : TopPair.{w}} (f : P ⟶ P') :
    (toSSetPair.map f).right = TopCat.toSSet.map (Hom.fst f) := rfl

/-- A simplex of the singular pair of `P` restricted to a subcomplex `S` comes from the subspace
exactly when its image lies in the subspace. -/
lemma mem_range_restrict_hom_app_iff (P : TopPair.{w}) (S : (toSSetPair.obj P).right.Subcomplex)
    {n : SimplexCategoryᵒᵖ} (x : ((toSSetPair.obj P).restrict S).right.obj n) :
    x ∈ Set.range (((toSSetPair.obj P).restrict S).hom.app n) ↔
      Set.range (P.fst.toSSetObjEquiv n x.val) ⊆ Set.range P.map :=
  (SSetPair.mem_range_restrict_hom_app_iff _ _ x).trans
    (P.isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff n x.val)

section ofInclusionMap

variable {X : TopCat.{w}} {A₁ C₁ A₂ C₂ : Set X} (h₁ : C₁ ⊆ A₁) (h₂ : C₂ ⊆ A₂) (hA : A₁ ⊆ A₂)
  (hg : ∀ x : A₁, (x : X) ∈ C₁ → (ContinuousMap.inclusion hA x : X) ∈ C₂)

/-- On singular simplicial sets of subspaces, the map of pairs `(A₁, C₁) ⟶ (A₂, C₂)` induced by
the inclusion `A₁ ⊆ A₂` is the map induced by the inclusion `C₁ ⊆ C₂`. -/
lemma toSSetPair_map_ofInclusionMap_inclusion_left (hC : C₁ ⊆ C₂) :
    (toSSetPair.map (ofInclusionMap h₁ h₂ (ContinuousMap.inclusion hA) hg)).left =
      TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hC)) := by
  rw [toSSetPair_map_left]
  congr 1
  ext x
  exact Subtype.ext (ofInclusionMap_snd_apply _ _ x)

/-- On the ambient singular simplicial sets, the map of pairs `(A₁, C₁) ⟶ (A₂, C₂)` induced by
the inclusion `A₁ ⊆ A₂` is the map induced by that inclusion. -/
lemma toSSetPair_map_ofInclusionMap_inclusion_right :
    (toSSetPair.map (ofInclusionMap h₁ h₂ (ContinuousMap.inclusion hA) hg)).right =
      TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hA)) := by
  rw [toSSetPair_map_right]
  congr 1
  ext x
  exact ofInclusionMap_fst_apply _ _ x

/-- The map of pairs induced by an inclusion of subspaces is a monomorphism on the singular
simplicial sets of the subspaces. -/
lemma mono_toSSetPair_map_ofInclusionMap_inclusion_left :
    Mono (toSSetPair.map (ofInclusionMap h₁ h₂ (ContinuousMap.inclusion hA) hg)).left := by
  have hC : C₁ ⊆ C₂ := fun x hx ↦ hg ⟨x, h₁ hx⟩ hx
  rw [toSSetPair_map_ofInclusionMap_inclusion_left h₁ h₂ hA hg hC]
  exact Functor.map_mono _ _

/-- The map of pairs induced by an inclusion of subspaces is a monomorphism on the ambient
singular simplicial sets. -/
lemma mono_toSSetPair_map_ofInclusionMap_inclusion_right :
    Mono (toSSetPair.map (ofInclusionMap h₁ h₂ (ContinuousMap.inclusion hA) hg)).right := by
  rw [toSSetPair_map_ofInclusionMap_inclusion_right]
  exact Functor.map_mono _ _

end ofInclusionMap

/-- On singular simplicial sets of subspaces, the map of pairs induced by `f` is the map induced by
the restriction of `f`. -/
lemma toSSetPair_map_ofSubsetMap_left {X Y : TopCat.{w}}
    (f : X ⟶ Y) {A : Set X} {A' : Set Y}
    (hA : Set.MapsTo f A A') :
    (TopPair.toSSetPair.map (TopPair.ofSubsetMap f hA)).left =
      TopCat.toSSet.map (TopCat.ofHom ⟨hA.restrict, f.hom.continuous.restrict hA⟩) := by
  rw [TopPair.toSSetPair_map_left]
  congr 1
  ext x
  exact Subtype.ext (TopPair.ofSubsetMap_snd_apply _ _ x)

/-- On subspaces the identity of the ambient space induces the inclusion. -/
lemma toSSetPair_map_ofSubsetMap_id_left {X : TopCat.{w}} {A B : Set X} (h : A ⊆ B) :
    (toSSetPair.map (ofSubsetMap (𝟙 X) h)).left =
      TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion h)) := by
  rw [toSSetPair_map_ofSubsetMap_left (𝟙 X) h]
  apply congrArg TopCat.toSSet.map
  ext x
  -- Both maps retain the underlying point of X and change only the membership proof.
  rfl

section ofInclusionMapRestrict

variable {X Y : TopCat.{w}} (f : X ⟶ Y) {A₁ C₁ : Set X} {A₂ C₂ : Set Y} (h₁ : C₁ ⊆ A₁)
  (h₂ : C₂ ⊆ A₂) (hfA : Set.MapsTo f A₁ A₂) (hfC : Set.MapsTo f C₁ C₂)

/-- On the singular simplicial sets of the subspaces, the map of pairs `(A₁, C₁) ⟶ (A₂, C₂)`
induced by the restriction of `f` is the map induced by the restriction of `f` to `C₁`. -/
lemma toSSetPair_map_ofInclusionMap_restrict_left :
    (toSSetPair.map (ofInclusionMap h₁ h₂ ⟨hfA.restrict, f.hom.continuous.restrict hfA⟩
        fun _ hx ↦ hfC hx)).left =
      TopCat.toSSet.map (TopCat.ofHom ⟨hfC.restrict, f.hom.continuous.restrict hfC⟩) := by
  rw [toSSetPair_map_left]
  congr 1
  ext x
  exact Subtype.ext (ofInclusionMap_snd_apply _ _ x)

/-- On the ambient singular simplicial sets, the map of pairs `(A₁, C₁) ⟶ (A₂, C₂)` induced by
the restriction of `f` is the map induced by that restriction. -/
lemma toSSetPair_map_ofInclusionMap_restrict_right :
    (toSSetPair.map (ofInclusionMap h₁ h₂ ⟨hfA.restrict, f.hom.continuous.restrict hfA⟩
        fun _ hx ↦ hfC hx)).right =
      TopCat.toSSet.map (TopCat.ofHom ⟨hfA.restrict, f.hom.continuous.restrict hfA⟩) := by
  rw [toSSetPair_map_right]
  congr 1
  ext x
  exact ofInclusionMap_fst_apply _ _ x

end ofInclusionMapRestrict

variable (C : Type u) [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]

/-- The relative singular chain complex functor on topological pairs. -/
@[no_expose]
noncomputable def singularChainComplexFunctor :
    C ⥤ TopPair.{w} ⥤ ChainComplex C ℕ :=
  SSetPair.chainComplexFunctor C ⋙
    (Functor.whiskeringLeft _ _ _).obj toSSetPair

variable {C} (P P' : TopPair.{w}) (f : P ⟶ P') (R : C)

/-- A monomorphism of spaces induces a split monomorphism on singular chains in every degree. -/
theorem _root_.TopCat.isSplitMono_singularChainComplexMap_f (A : C) {X Y : TopCat.{w}}
    (f : X ⟶ Y) [Mono f] (i : ℕ) :
    IsSplitMono ((SSet.chainComplexMap (TopCat.toSSet.map f) A).f i) := by
  have : Mono (TopCat.toSSet.map f) := Functor.map_mono _ _
  exact SSet.isSplitMono_chainComplexMap_f A (TopCat.toSSet.map f) i

/-- Open inclusions induce monomorphisms of singular chains in each degree. -/
instance _root_.TopCat.mono_chainComplexMap_inclusion'_f {X : TopCat.{w}} (U : Opens X)
    (R : C) (q : ℕ) :
    Mono ((SSet.chainComplexMap (TopCat.toSSet.map (Opens.inclusion' U)) R).f q) :=
  inferInstanceAs (Mono ((SSet.chainComplexMap
    (TopPair.toSSetPair.obj (TopPair.ofSubset (U : Set X))).hom R).f q))


/-- The relative singular chain complex of a topological pair. -/
noncomputable abbrev singularChainComplex : ChainComplex C ℕ :=
  (toSSetPair.obj P).chainComplex R

@[simp]
lemma singularChainComplexFunctor_obj_obj :
    ((singularChainComplexFunctor C).obj R).obj P = P.singularChainComplex R := by
  rw [singularChainComplexFunctor.eq_def, singularChainComplex.eq_def,
    SSetPair.chainComplex.eq_def, Functor.comp_obj, Functor.whiskeringLeft_obj_obj,
    Functor.comp_obj]

@[simp]
lemma singularChainComplexFunctor_map_app {R R' : C} (g : R ⟶ R') :
    ((singularChainComplexFunctor C).map g).app P =
      eqToHom (singularChainComplexFunctor_obj_obj (C := C) P R) ≫
        ((SSetPair.chainComplexFunctor C).map g).app (toSSetPair.obj P) ≫
          eqToHom (singularChainComplexFunctor_obj_obj (C := C) P R').symm := by
  apply (conj_eqToHom_iff_heq _ _ (singularChainComplexFunctor_obj_obj (C := C) P R)
    (singularChainComplexFunctor_obj_obj (C := C) P R')).2
  rw [singularChainComplexFunctor.eq_def, Functor.comp_map,
    Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app]

/-- **Relative singular chains are additive in the coefficients**, as the relative chains of the
singular simplicial-set pair are. -/
instance : (singularChainComplexFunctor.{w} C).Additive where
  map_add {R R' f g} := NatTrans.ext <| funext fun P ↦ by
    simp only [NatTrans.app_add, singularChainComplexFunctor_map_app, Functor.map_add,
      Preadditive.add_comp, Preadditive.comp_add]

/-- The relative singular chain complex functor is the relative chain complex functor of the
singular simplicial-set pair. -/
lemma singularChainComplexFunctor_obj_eq_toSSetPair_comp :
    (singularChainComplexFunctor C).obj R =
      toSSetPair ⋙ (SSetPair.chainComplexFunctor C).obj R := by
  rw [singularChainComplexFunctor.eq_def]
  rfl

variable {P P'} in
/-- The chain map on relative singular chains induced by a map of topological pairs. -/
noncomputable abbrev singularChainComplexMap :
    P.singularChainComplex R ⟶ P'.singularChainComplex R :=
  SSetPair.chainComplexMap (toSSetPair.map f) R

/-- Relative singular chains send the identity map of a pair to the identity chain map. -/
@[simp]
lemma singularChainComplexMap_id : singularChainComplexMap (𝟙 P) R = 𝟙 _ := by
  simp only [singularChainComplexMap, SSetPair.chainComplexMap, CategoryTheory.Functor.map_id]

variable {P P'} in
/-- Relative singular chains send a composite of maps of pairs to the composite of the induced
chain maps. -/
@[reassoc]
lemma singularChainComplexMap_comp {P'' : TopPair.{w}} (g : P' ⟶ P'') :
    singularChainComplexMap (f ≫ g) R =
      singularChainComplexMap f R ≫ singularChainComplexMap g R := by
  simp only [singularChainComplexMap, SSetPair.chainComplexMap, Functor.map_comp]

@[simp]
lemma singularChainComplexFunctor_obj_map :
    ((singularChainComplexFunctor C).obj R).map f =
      eqToHom (singularChainComplexFunctor_obj_obj (C := C) P R) ≫
        singularChainComplexMap f R ≫
          eqToHom (singularChainComplexFunctor_obj_obj (C := C) P' R).symm := by
  apply (conj_eqToHom_iff_heq _ _ (singularChainComplexFunctor_obj_obj (C := C) P R)
    (singularChainComplexFunctor_obj_obj (C := C) P' R)).2
  rw [singularChainComplexFunctor.eq_def, Functor.comp_obj,
    Functor.whiskeringLeft_obj_obj, Functor.comp_map, singularChainComplexMap.eq_def]

variable {P P'} in
/-- Read in the relative singular chain complexes, the relative singular chain functor sends a map
of pairs to its chain map `TopPair.singularChainComplexMap`. -/
@[reassoc]
lemma singularChainComplexFunctor_obj_map_comp_eqToHom :
    ((singularChainComplexFunctor C).obj R).map f ≫
        eqToHom (singularChainComplexFunctor_obj_obj (C := C) P' R) =
      eqToHom (singularChainComplexFunctor_obj_obj (C := C) P R) ≫
        singularChainComplexMap f R := by
  simp [singularChainComplexFunctor_obj_map]

/-- The quotient map from ambient singular chains to relative singular chains. -/
noncomputable abbrev singularChainComplexπ :
    (toSSetPair.obj P).right.chainComplex R ⟶ P.singularChainComplex R :=
  (toSSetPair.obj P).chainComplexπ R

/-- The quotient map from ambient to relative singular chains is natural in maps of pairs. -/
@[simp]
lemma singularChainComplexπ_pair_naturality
    {P Q : TopPair.{w}} (f : P ⟶ Q) (M : C) :
    SSet.chainComplexMap (TopCat.toSSet.map (Hom.fst f)) M ≫
        Q.singularChainComplexπ M =
      P.singularChainComplexπ M ≫ singularChainComplexMap f M := by
  have h : SSet.chainComplexMap (toSSetPair.map f).right M ≫
      Q.singularChainComplexπ M =
        P.singularChainComplexπ M ≫ singularChainComplexMap f M :=
    ((SSetPair.chainComplexFunctorπ C).app M).naturality (toSSetPair.map f)
  rwa [toSSetPair_map_right] at h

/-- The quotient-map naturality square for relative singular chains, postcomposed with `k`. -/
-- Use simplicial naturality before rewriting the map: reassociating the topological square
-- does not unfold the two presentations of the ambient chain complex.
@[simp↓]
lemma singularChainComplexπ_pair_naturality_assoc
    {P Q : TopPair.{w}} (f : P ⟶ Q) (M : C) {K : ChainComplex C ℕ}
    (k : Q.singularChainComplex M ⟶ K) :
    SSet.chainComplexMap (TopCat.toSSet.map (Hom.fst f)) M ≫ Q.singularChainComplexπ M ≫ k =
      P.singularChainComplexπ M ≫ singularChainComplexMap f M ≫ k := by
  have h : SSet.chainComplexMap (toSSetPair.map f).right M ≫ Q.singularChainComplexπ M ≫ k =
      P.singularChainComplexπ M ≫ singularChainComplexMap f M ≫ k :=
    ((SSetPair.chainComplexFunctorπ C).app M).naturality_assoc (toSSetPair.map f) k
  rwa [toSSetPair_map_right] at h

/-- The relative chain map of a map of pairs `f` sends the class of a simplex `σ` of the ambient
space of `P` to the class of the simplex `f ∘ σ`. -/
-- No `reassoc`: the domain of `singularChainComplexπ` is the ambient chain complex only up to
-- unfolding `toSSetPair`, so the reassociated lemma would come out unassociated.
lemma ιChainComplex_singularChainComplexπ_f_singularChainComplexMap_f
    {P Q : TopPair.{w}} (f : P ⟶ Q) (M : C) {n : ℕ} (σ : (TopCat.toSSet.obj P.fst) _⦋n⦌) :
    (toSSetPair.obj P).right.ιChainComplex σ ≫ (P.singularChainComplexπ M).f n ≫
        (singularChainComplexMap f M).f n =
      (toSSetPair.obj Q).right.ιChainComplex ((TopCat.toSSet.map (Hom.fst f)).app _ σ) ≫
        (Q.singularChainComplexπ M).f n := by
  have h := (toSSetPair.obj P).right.ιChainComplex (R := M) σ ≫=
    congrArg (·.f n) (singularChainComplexπ_pair_naturality f M)
  rw [HomologicalComplex.comp_f] at h
  -- `erw`: the chain map of `f` lands in the singular chains of `Q.fst`, which are the source of
  -- the quotient map of `Q` only up to unfolding `toSSetPair`
  erw [HomologicalComplex.comp_f, SSet.ι_chainComplexMap_f_assoc] at h
  exact h.symm

/-- The quotient map from ambient to relative singular chains is natural in the map of pairs of
subsets `(X, B) ⟶ (Y, B')` induced by a continuous map `g : X ⟶ Y` carrying `B` into `B'`. -/
lemma singularChainComplexπ_ofSubsetMap_naturality {X Y : TopCat.{w}} (g : X ⟶ Y) {B : Set X}
    {B' : Set Y} (hB : Set.MapsTo g B B') (M : C) :
    SSet.chainComplexMap (TopCat.toSSet.map g) M ≫ (ofSubset B').singularChainComplexπ M =
      (ofSubset B).singularChainComplexπ M ≫ singularChainComplexMap (ofSubsetMap g hB) M := by
  have h := singularChainComplexπ_pair_naturality (ofSubsetMap g hB) M
  rwa [ofSubsetMap_fst] at h

/-- `singularChainComplexπ_ofSubsetMap_naturality` followed by a further map `h` out of the relative
chains. -/
-- Stated by hand rather than by `reassoc`: the domain of `singularChainComplexπ` agrees with the
-- codomain of `SSet.chainComplexMap` only up to unfolding `toSSetPair`, so `reassoc` cannot
-- reassociate the left-hand side. Elaborating `singularChainComplexπ M ≫ h` on its own keeps its
-- source in the form of the source of `singularChainComplexπ`.
lemma singularChainComplexπ_ofSubsetMap_naturality_assoc {X Y : TopCat.{w}} (g : X ⟶ Y)
    {B : Set X} {B' : Set Y} (hB : Set.MapsTo g B B') (M : C) {K : ChainComplex C ℕ}
    (h : (ofSubset B').singularChainComplex M ⟶ K) :
    SSet.chainComplexMap (TopCat.toSSet.map g) M ≫ ((ofSubset B').singularChainComplexπ M ≫ h :) =
      (ofSubset B).singularChainComplexπ M ≫ singularChainComplexMap (ofSubsetMap g hB) M ≫ h :=
  (Category.assoc _ _ _).symm.trans
    ((eq_whisker (singularChainComplexπ_ofSubsetMap_naturality g hB M) h).trans
      (Category.assoc _ _ _))

/-- A map of pairs `(X, A) ⟶ (X, B)` given by the identity of `X` carries the quotient map to the
relative singular chains of `(X, A)` to the quotient map to those of `(X, B)`. -/
@[reassoc]
lemma singularChainComplexπ_comp_singularChainComplexMap_of_fst_eq_id {X A B : TopCat.{w}}
    {i : A ⟶ X} {j : B ⟶ X} {hi : Topology.IsEmbedding i} {hj : Topology.IsEmbedding j}
    (f : TopPair.of i hi ⟶ TopPair.of j hj) (hf : Hom.fst f = 𝟙 X) :
    (TopPair.of i hi).singularChainComplexπ R ≫ singularChainComplexMap f R =
      (TopPair.of j hj).singularChainComplexπ R := by
  rw [← singularChainComplexπ_pair_naturality, hf]
  exact (congrArg (· ≫ _) ((TopCat.toSSet ⋙ (SSet.chainComplexFunctor C).obj R).map_id X)).trans
    (Category.id_comp _)

/-- The quotient map from ambient to relative singular chains is natural in the coefficient
object. -/
@[reassoc]
lemma singularChainComplexπ_coefficient_naturality
    (P : TopPair.{w}) {M N : C} (φ : M ⟶ N) :
    ((AlgebraicTopology.singularChainComplexFunctor C).map φ).app P.fst ≫
        P.singularChainComplexπ N =
      P.singularChainComplexπ M ≫
        ((SSetPair.chainComplexFunctor C).map φ).app (toSSetPair.obj P) := by
  rw [TauCeti.singularChainComplexFunctor_map_app]
  have h : ((SSet.chainComplexFunctor C).map φ).app (toSSetPair.obj P).right ≫
      P.singularChainComplexπ N = P.singularChainComplexπ M ≫
        ((SSetPair.chainComplexFunctor C).map φ).app (toSSetPair.obj P) :=
    congrArg (fun η ↦ η.app (toSSetPair.obj P))
      ((SSetPair.chainComplexFunctorπ C).naturality φ)
  simp only [toSSetPair_obj_right] at h
  exact h

@[simp]
lemma chainComplexMap_comp_singularChainComplexπ :
    SSet.chainComplexMap (TopCat.toSSet.map P.map) R ≫ P.singularChainComplexπ R = 0 := by
  rw [← toSSetPair_obj_hom]
  exact (toSSetPair.obj P).chainComplex_condition R

/-- A simplex lying in the subspace of a pair vanishes in relative singular chains. -/
lemma ιChainComplex_comp_singularChainComplexπ_eq_zero {n : ℕ}
    (σ : (TopCat.toSSet.obj P.fst) _⦋n⦌)
    (hσ : Set.range (P.fst.toSSetObjEquiv _ σ) ⊆ Set.range P.map) :
    (TopCat.toSSet.obj P.fst).ιChainComplex σ ≫ (P.singularChainComplexπ R).f n = 0 := by
  obtain ⟨τ, hτ⟩ := (P.isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff _ σ).2 hσ
  -- The relative quotient source is the ambient singular chains after toSSetPair unfolds.
  erw [← hτ, ← SSet.ι_chainComplexMap_f, Category.assoc, ← HomologicalComplex.comp_f,
    chainComplexMap_comp_singularChainComplexπ, HomologicalComplex.zero_f, comp_zero]

variable {P P'} in
/-- A map of pairs `f : (X, A) ⟶ (X', A')` whose map of ambient spaces factors through the
subspace `A'` induces the zero map on relative singular chains. -/
lemma singularChainComplexMap_eq_zero_of_fac (g : P.fst ⟶ P'.snd) (hg : g ≫ P'.map = Hom.fst f) :
    singularChainComplexMap f R = 0 := by
  have h : SSet.chainComplexMap (TopCat.toSSet.map (Hom.fst f)) R =
      SSet.chainComplexMap (TopCat.toSSet.map g) R ≫
        SSet.chainComplexMap (TopCat.toSSet.map P'.map) R := by
    rw [← hg, Functor.map_comp]
    exact Functor.map_comp _ _ _
  rw [← cancel_epi (P.singularChainComplexπ R), comp_zero,
    ← singularChainComplexπ_pair_naturality, h]
  -- `rw [Category.assoc]` fails here: the ambient chain complex of `P'` appears both as
  -- `(toSSetPair.obj P').right.chainComplex R` and as `(TopCat.toSSet.obj P'.fst).chainComplex R`.
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (chainComplexMap_comp_singularChainComplexπ P' R)).trans comp_zero)

/-- **A pair whose subspace is everything has zero relative singular chains.** If the embedding
of the subspace of `P` is surjective, for instance for `(X, X)`, the relative singular chain
complex of `P` is zero, and in particular acyclic. -/
lemma isZero_singularChainComplex_of_surjective_map (hP : Function.Surjective P.map) :
    IsZero (P.singularChainComplex R) := by
  -- The identity of `P` factors through the subspace, so it induces zero.
  rw [IsZero.iff_id_eq_zero, ← singularChainComplexMap_id]
  exact singularChainComplexMap_eq_zero_of_fac _ R
    (TopCat.ofHom (P.liftSnd (.id _) fun x ↦ hP x)) (by ext x; exact P.map_liftSnd _ _ x)

/-- The cokernel cofork presenting the relative singular chain complex as the quotient of the
ambient singular chains by the subspace singular chains. -/
noncomputable abbrev cokernelCoforkSingularChainComplex :
    CokernelCofork (SSet.chainComplexMap (toSSetPair.obj P).hom R) :=
  (toSSetPair.obj P).cokernelCoforkChainComplex R

/-- The relative singular chain complex is the cokernel of the map from the singular chains of
the subspace to those of the ambient space. -/
@[no_expose]
noncomputable def isColimitCokernelCoforkSingularChainComplex :
    IsColimit (P.cokernelCoforkSingularChainComplex R) :=
  (toSSetPair.obj P).isColimitCokernelCoforkChainComplex R

/-- The chain complex sequence of a topological pair: subspace chains, ambient chains, and
relative chains. -/
noncomputable abbrev singularChainComplexShortComplex : ShortComplex (ChainComplex C ℕ) :=
  (toSSetPair.obj P).chainComplexShortComplex R

/-- The second map in the singular chain sequence of a pair is the quotient map from ambient
to relative singular chains. -/
@[simp]
lemma singularChainComplexShortComplex_g :
    (P.singularChainComplexShortComplex R).g = P.singularChainComplexπ R :=
  rfl

/-- For a pair defined by a subset, the first map in the singular chain sequence is
ordinary singular pushforward along the subtype inclusion. -/
@[simp]
lemma ofSubset_singularChainComplexShortComplex_f (X : TopCat.{w}) (A : Set X) :
    ((ofSubset (X := X) A).singularChainComplexShortComplex R).f =
      ((AlgebraicTopology.singularChainComplexFunctor C).obj R).map
        (TopCat.ofHom (ContinuousMap.subtypeVal A)) :=
  -- Definitional by `toSSetPair_obj_hom`, `ofSubset_map` and
  -- `TauCeti.singularChainComplexFunctor_obj_map`. The `rfl` proof keeps this a `dsimp` lemma,
  -- which `simp` needs to apply it before reducing the short complex projection.
  rfl

section

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
  (P : TopPair.{w}) (R : A)

/-- The singular chain sequence of a topological pair is short exact. -/
lemma shortExact_singularChainComplexShortComplex :
    (P.singularChainComplexShortComplex R).ShortExact :=
  (toSSetPair.obj P).shortExact_chainComplexShortComplex R

/-- The inclusion of the subspace of a pair induces a monomorphism of singular chains. -/
instance mono_singularChainComplexFunctor_obj_map_map :
    Mono (((AlgebraicTopology.singularChainComplexFunctor A).obj R).map P.map) := by
  rw [TauCeti.singularChainComplexFunctor_obj_map, ← toSSetPair_obj_hom]
  exact (P.shortExact_singularChainComplexShortComplex R).mono_f

end

/-- The subspace inclusion on singular chains has a cokernel, given by relative chains. -/
instance hasCokernel_singularChainComplexFunctor_obj_map_map :
    HasCokernel (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map P.map) := by
  rw [TauCeti.singularChainComplexFunctor_obj_map, ← toSSetPair_obj_hom]
  exact HasColimit.mk ⟨_, P.isColimitCokernelCoforkSingularChainComplex R⟩

/-- The cokernel of the map of singular chains induced by the inclusion of the subspace of a pair
`P` is the relative singular chain complex of `P`. The isomorphism is induced by the quotient map
(`TopPair.π_cokernelSingularChainComplexIso_hom`). -/
@[no_expose]
noncomputable def cokernelSingularChainComplexIso :
    cokernel (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map P.map) ≅
      P.singularChainComplex R :=
  IsColimit.coconePointUniqueUpToIso
    (colimit.isColimit (parallelPair (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map
      P.map) 0)) (P.isColimitCokernelCoforkSingularChainComplex R)

/-- The identification of the cokernel with the relative singular chain complex of a pair is
induced by the quotient map from the singular chains of the ambient space. -/
@[reassoc]
lemma π_cokernelSingularChainComplexIso_hom :
    cokernel.π _ ≫ (P.cokernelSingularChainComplexIso R).hom = P.singularChainComplexπ R :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one

/-- The inverse identification of the relative singular chain complex of a pair with the cokernel
sends the quotient map from the singular chains of the ambient space to the cokernel map. -/
@[reassoc]
lemma singularChainComplexπ_comp_cokernelSingularChainComplexIso_inv :
    P.singularChainComplexπ R ≫ (P.cokernelSingularChainComplexIso R).inv =
      cokernel.π (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map P.map) :=
  (Iso.comp_inv_eq _).2 (π_cokernelSingularChainComplexIso_hom P R).symm

/-- The identification `TopPair.cokernelSingularChainComplexIso` commutes with the maps on
cokernels and relative chains induced by a morphism of topological pairs. -/
@[reassoc (attr := simp↓)]
lemma cokernelSingularChainComplexIso_naturality {P Q : TopPair.{w}} (f : P ⟶ Q) (R : C) :
    cokernel.map (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map P.map)
        (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map Q.map)
        (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map (Hom.snd f))
        (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map (Hom.fst f))
        (by rw [← Functor.map_comp, ← Functor.map_comp, Hom.w f]) ≫
      (Q.cokernelSingularChainComplexIso R).hom =
    (P.cokernelSingularChainComplexIso R).hom ≫ singularChainComplexMap f R := by
  have h :
      (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map (Hom.fst f)) ≫
          Q.singularChainComplexπ R =
        P.singularChainComplexπ R ≫ singularChainComplexMap f R := by
    rw [TauCeti.singularChainComplexFunctor_obj_map]
    exact singularChainComplexπ_pair_naturality f R
  apply (cancel_epi (cokernel.π _)).1
  simp only [cokernel.π_desc_assoc, Category.assoc, π_cokernelSingularChainComplexIso_hom,
    π_cokernelSingularChainComplexIso_hom_assoc]
  exact h

example {P Q : TopPair.{w}} (f : P ⟶ Q) (R : C) {K : ChainComplex C ℕ}
    (k : Q.singularChainComplex R ⟶ K) :
    cokernel.map (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map P.map)
        (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map Q.map)
        (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map (Hom.snd f))
        (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map (Hom.fst f))
        (by rw [← Functor.map_comp, ← Functor.map_comp, Hom.w f]) ≫
      (Q.cokernelSingularChainComplexIso R).hom ≫ k =
    (P.cokernelSingularChainComplexIso R).hom ≫ singularChainComplexMap f R ≫ k := by
  simp

example {P Q : TopPair.{w}} (f : P ⟶ Q) (M : C) {K : ChainComplex C ℕ}
    (k : Q.singularChainComplex M ⟶ K) :
    SSet.chainComplexMap (TopCat.toSSet.map (Hom.fst f)) M ≫ Q.singularChainComplexπ M ≫ k =
      P.singularChainComplexπ M ≫ singularChainComplexMap f M ≫ k := by
  simp

section Homology

variable [CategoryWithHomology C]

/-- The relative singular homology of a topological pair in degree `n`. -/
protected noncomputable abbrev singularHomology (n : ℕ) : C :=
  (toSSetPair.obj P).homology R n

variable {P P'} in
/-- The map on relative singular homology induced by a map of topological pairs. -/
protected noncomputable abbrev singularHomologyMap (n : ℕ) :
    P.singularHomology R n ⟶ P'.singularHomology R n :=
  SSetPair.homologyMap (toSSetPair.map f) R n

/-- Relative singular homology sends the identity map of a pair to the identity. -/
@[simp]
lemma singularHomologyMap_id (n : ℕ) : P.singularHomologyMap (𝟙 P) R n = 𝟙 _ := by
  rw [TopPair.singularHomologyMap, CategoryTheory.Functor.map_id, SSetPair.homologyMap_id]

variable {P P'} in
/-- Relative singular homology sends a composite of maps of pairs to the composite of the induced
maps. -/
@[reassoc]
lemma singularHomologyMap_comp {P'' : TopPair.{w}} (g : P' ⟶ P'') (n : ℕ) :
    P.singularHomologyMap (f ≫ g) R n =
      P.singularHomologyMap f R n ≫ P'.singularHomologyMap g R n := by
  rw [TopPair.singularHomologyMap, Functor.map_comp, SSetPair.homologyMap_comp]

variable {P P'} in
/-- An isomorphism of topological pairs induces an isomorphism on relative singular homology. -/
@[simps]
noncomputable def singularHomologyMapIso (e : P ≅ P') (n : ℕ) :
    P.singularHomology R n ≅ P'.singularHomology R n where
  hom := P.singularHomologyMap e.hom R n
  inv := P'.singularHomologyMap e.inv R n
  hom_inv_id := by rw [← singularHomologyMap_comp, e.hom_inv_id, singularHomologyMap_id]
  inv_hom_id := by rw [← singularHomologyMap_comp, e.inv_hom_id, singularHomologyMap_id]

/-- The canonical isomorphism `Hₘ(X, A; R) ≅ Hₙ(X, A; R)` induced by an equality of degrees
`m = n`. -/
noncomputable def singularHomologyCongrDegreeIso {m n : ℕ} (h : m = n) :
    P.singularHomology R m ≅ P.singularHomology R n :=
  eqToIso (congrArg (P.singularHomology R) h)

@[simp]
lemma singularHomologyCongrDegreeIso_hom {m n : ℕ} (h : m = n) :
    (P.singularHomologyCongrDegreeIso R h).hom =
      eqToHom (congrArg (P.singularHomology R) h) :=
  (rfl)

@[simp]
lemma singularHomologyCongrDegreeIso_inv {m n : ℕ} (h : m = n) :
    (P.singularHomologyCongrDegreeIso R h).inv =
      eqToHom (congrArg (P.singularHomology R) h).symm :=
  (rfl)

variable {P P'} in
/-- Relative singular homology sends the map of pairs `eqToHom h` of an equation `h : P = P'` to
`eqToHom` of the corresponding equation of homologies. -/
@[simp]
lemma singularHomologyMap_eqToHom (h : P = P') (n : ℕ) :
    P.singularHomologyMap (eqToHom h) R n =
      eqToHom (congrArg (TopPair.singularHomology · R n) h) := by
  subst h
  simp

variable {P P'} in
/-- A map of pairs `f : (X, A) ⟶ (X', A')` whose map of ambient spaces factors through the
subspace `A'` induces the zero map on relative singular homology. -/
lemma singularHomologyMap_eq_zero_of_fac (g : P.fst ⟶ P'.snd) (hg : g ≫ P'.map = Hom.fst f)
    (n : ℕ) : P.singularHomologyMap f R n = 0 := by
  rw [TopPair.singularHomologyMap, SSetPair.homologyMap,
    ← singularChainComplexMap, singularChainComplexMap_eq_zero_of_fac f R g hg,
    HomologicalComplex.homologyMap_zero]

/-- Whether the relative singular homology of a pair of subspaces vanishes only depends on the
subspaces, not on how they are written. -/
lemma isZero_singularHomology_ofInclusion_congr {X : TopCat.{w}} {A A' S S' : Set X}
    (h : S ⊆ A) (h' : S' ⊆ A') (hA : A = A') (hS : S = S') (n : ℕ) :
    IsZero ((ofInclusion h).singularHomology R n) ↔
      IsZero ((ofInclusion h').singularHomology R n) := by
  subst hA hS
  rfl

/-- A map of pairs `(t, s) ⟶ (t', s')` of subspaces induces on relative singular homology the
same map as a map of pairs `(t₁, s₁) ⟶ (t₁', s₁')` of equal subspaces, written differently, with
the same values, through the identifications `TopPair.ofInclusion_congr` of the pairs. -/
lemma singularHomologyMap_comp_eqToHom_of_eq {X Y : TopCat.{w}} {s t s₁ t₁ : Set X}
    {s' t' s₁' t₁' : Set Y} {h : s ⊆ t} {h₁ : s₁ ⊆ t₁} {h' : s' ⊆ t'} {h₁' : s₁' ⊆ t₁'}
    (hs : s = s₁) (ht : t = t₁) (hs' : s' = s₁') (ht' : t' = t₁')
    (φ : ofInclusion h ⟶ ofInclusion h') (ψ : ofInclusion h₁ ⟶ ofInclusion h₁')
    (hφψ : ∀ x : t, (Hom.fst φ x).val = (Hom.fst ψ ⟨x, ht ▸ x.property⟩).val) (n : ℕ) :
    TopPair.singularHomologyMap φ R n ≫
        eqToHom (congrArg (TopPair.singularHomology · R n) (ofInclusion_congr h' h₁' hs' ht')) =
      eqToHom (congrArg (TopPair.singularHomology · R n) (ofInclusion_congr h h₁ hs ht)) ≫
        TopPair.singularHomologyMap ψ R n := by
  subst hs ht hs' ht'
  obtain rfl : φ = ψ := hom_ext_of_fst _ (by ext x; exact Subtype.ext (hφψ x))
  simp

/-- Two maps of pairs of subspaces acting by the same map `g` induce the same map on homology, up
to equalities of the subspaces: one is an isomorphism exactly when the other is. -/
lemma isIso_singularHomologyMap_ofInclusion_congr {X Y : TopCat.{w}} (g : X → Y)
    {s t s₁ t₁ : Set X} {s' t' s₁' t₁' : Set Y} {h : s ⊆ t} {h' : s' ⊆ t'} {h₁ : s₁ ⊆ t₁}
    {h₁' : s₁' ⊆ t₁'} (hs : s = s₁) (ht : t = t₁) (hs' : s' = s₁') (ht' : t' = t₁')
    (φ : ofInclusion h ⟶ ofInclusion h') (ψ : ofInclusion h₁ ⟶ ofInclusion h₁')
    (hφ : ∀ x, (Hom.fst φ x).val = g x.val) (hψ : ∀ x, (Hom.fst ψ x).val = g x.val) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap φ R n) ↔ IsIso (TopPair.singularHomologyMap ψ R n) := by
  subst hs ht hs' ht'
  obtain rfl : φ = ψ := hom_ext_of_fst _ (by
    ext x
    exact Subtype.ext ((hφ x).trans (hψ x).symm))
  rfl

/-- **A pair whose subspace is everything has no relative homology.** If the embedding of the
subspace of `P` is surjective, the relative singular homology of `P` vanishes in every degree. -/
lemma isZero_singularHomology_of_surjective_map (hP : Function.Surjective P.map) (n : ℕ) :
    IsZero (P.singularHomology R n) :=
  (HomologicalComplex.homologyFunctor C _ n).map_isZero
    (isZero_singularChainComplex_of_surjective_map P R hP)

/-- **A subspace relative to itself has no relative homology.** For every subset `s` of `X`, the
relative singular homology of the pair `(s, s)` vanishes in every degree. -/
lemma isZero_singularHomology_ofInclusion_self {X : TopCat.{w}} (s : Set X) (n : ℕ) :
    IsZero ((ofInclusion (subset_refl s)).singularHomology R n) :=
  isZero_singularHomology_of_surjective_map _ R (fun x ↦ ⟨x, rfl⟩) n

/-- Relative singular homology as a functor on topological pairs. -/
@[no_expose]
noncomputable def singularHomologyFunctor (n : ℕ) : TopPair.{w} ⥤ C :=
  toSSetPair ⋙ SSetPair.homologyFunctor R n

@[simp]
lemma singularHomologyFunctor_obj (n : ℕ) :
    (singularHomologyFunctor R n).obj P = P.singularHomology R n := by
  rw [singularHomologyFunctor.eq_def, singularHomology.eq_def, Functor.comp_obj,
    SSetPair.homologyFunctor_obj]

@[simp]
lemma singularHomologyFunctor_map (n : ℕ) :
    (singularHomologyFunctor R n).map f =
      eqToHom (singularHomologyFunctor_obj P R n) ≫
        P.singularHomologyMap f R n ≫
          eqToHom (singularHomologyFunctor_obj P' R n).symm := by
  apply (conj_eqToHom_iff_heq _ _ (singularHomologyFunctor_obj P R n)
    (singularHomologyFunctor_obj P' R n)).2
  rw [singularHomologyFunctor.eq_def, Functor.comp_map, singularHomologyMap.eq_def,
    SSetPair.homologyFunctor_map]

/-- Relative singular homology is the relative homology of the singular simplicial-set pair. -/
lemma singularHomologyFunctor_eq_toSSetPair_comp (n : ℕ) :
    singularHomologyFunctor R n = toSSetPair ⋙ SSetPair.homologyFunctor R n := by
  rw [singularHomologyFunctor.eq_def]

/-- The singular homology of the subspace of a topological pair is the homology of the source of
its singular simplicial-set pair. -/
lemma proj₂_comp_singularHomologyFunctor_obj_eq_toSSetPair_comp (n : ℕ) :
    proj₂ ⋙ (AlgebraicTopology.singularHomologyFunctor C n).obj R =
      toSSetPair.{w} ⋙ (SSetPair.forget ⋙ Arrow.leftFunc) ⋙ SSet.homologyFunctor R n :=
  rfl

/-- Relative singular homology is obtained by applying homology to the relative singular chain
complex functor. -/
lemma singularHomologyFunctor_eq_chainComplexFunctor (n : ℕ) :
    singularHomologyFunctor R n =
      (singularChainComplexFunctor C).obj R ⋙
        HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n := by
  apply CategoryTheory.Functor.ext
  · intro Q Q' g
    simp only [Functor.comp_map]
    rw [singularChainComplexFunctor_obj_map]
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    simp only [HomologicalComplex.homologyFunctor_map]
    rw [singularHomologyFunctor_map]
    simp only [← Category.assoc, eqToHom_trans]
    apply eq_of_heq
    simp only [singularHomologyMap.eq_def, eqToHom_comp_heq_iff,
      comp_eqToHom_heq_iff, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
    -- After unfolding `singularHomologyMap` and stripping the `eqToHom` casts, both sides are
    -- the same homology map, so the `HEq` goal closes by `rfl`.
    rfl
  · intro Q
    exact (singularHomologyFunctor_obj Q R n).trans <|
      (congrArg (fun K : ChainComplex C ℕ ↦ K.homology n)
        (singularChainComplexFunctor_obj_obj (C := C) Q R)).symm

/-- The map from ambient singular homology to relative singular homology. -/
noncomputable abbrev singularHomologyπ (n : ℕ) :
    (toSSetPair.obj P).right.homology R n ⟶ P.singularHomology R n :=
  (toSSetPair.obj P).homologyπ R n

/-- The map from ambient zeroth homology to relative zeroth homology is an epimorphism. -/
instance : Epi (P.singularHomologyπ R 0) :=
  HomologicalComplex.epi_homologyMap_of_epi_of_not_rel (P.singularChainComplexπ R) 0 (by simp)

@[simp]
lemma homologyMap_comp_singularHomologyπ (n : ℕ) :
    SSet.homologyMap (TopCat.toSSet.map P.map) R n ≫ P.singularHomologyπ R n = 0 := by
  rw [← toSSetPair_obj_hom]
  exact (toSSetPair.obj P).homologyMap_hom_homologyπ R n

variable {P P'} in
/-- The map from ambient to relative singular homology is natural in maps of pairs. -/
@[simp, reassoc]
lemma singularHomologyπ_naturality (n : ℕ) :
    SSet.homologyMap (TopCat.toSSet.map (Hom.fst f)) R n ≫ P'.singularHomologyπ R n =
      P.singularHomologyπ R n ≫ TopPair.singularHomologyMap f R n :=
  SSetPair.homologyπ_naturality (toSSetPair.map f) R n

variable {P P'} in
/-- If `f` is a map of pairs which is an isomorphism on the ambient spaces, the map from ambient to
relative singular homology of its target is an isomorphism as soon as its composite with the map
induced by `f` on relative homology is. -/
lemma isIso_singularHomologyπ_of_isIso_comp [IsIso (Hom.fst f)] {n : ℕ}
    (h : IsIso (P.singularHomologyπ R n ≫ TopPair.singularHomologyMap f R n)) :
    IsIso (P'.singularHomologyπ R n) := by
  have : IsIso (SSet.homologyMap (TopCat.toSSet.map (Hom.fst f)) R n) := by
    rw [← TauCeti.singularHomologyFunctor_obj_map]
    exact Functor.map_isIso _ (Hom.fst f)
  have : IsIso (SSet.homologyMap (TopCat.toSSet.map (Hom.fst f)) R n ≫
      P'.singularHomologyπ R n) := by
    rw [singularHomologyπ_naturality]
    exact h
  exact IsIso.of_isIso_comp_left (SSet.homologyMap (TopCat.toSSet.map (Hom.fst f)) R n) _

variable {P P'} in
/-- If `Hₙ(X) ⟶ Hₙ(X, A)` is an epimorphism and a map of pairs `(X, A) ⟶ (X', A')` induces an
epimorphism on `Hₙ`, then `Hₙ(X') ⟶ Hₙ(X', A')` is an epimorphism. -/
lemma epi_singularHomologyπ_of_epi_singularHomologyMap {n : ℕ} (hP : Epi (P.singularHomologyπ R n))
    (hf : Epi (TopPair.singularHomologyMap f R n)) : Epi (P'.singularHomologyπ R n) := by
  have : Epi (SSet.homologyMap (TopCat.toSSet.map (Hom.fst f)) R n ≫ P'.singularHomologyπ R n) := by
    rw [singularHomologyπ_naturality]
    exact epi_comp' hP hf
  exact epi_of_epi (SSet.homologyMap (TopCat.toSSet.map (Hom.fst f)) R n) _

variable {P P'} in
/-- For isomorphic pairs, `Hₙ(X) ⟶ Hₙ(X, A)` is an epimorphism for one exactly when it is for the
other. -/
lemma epi_singularHomologyπ_iff_of_iso (e : P ≅ P') {n : ℕ} :
    Epi (P.singularHomologyπ R n) ↔ Epi (P'.singularHomologyπ R n) :=
  ⟨fun h ↦ epi_singularHomologyπ_of_epi_singularHomologyMap e.hom R h
      (singularHomologyMapIso R e n).isIso_hom.epi_of_iso,
    fun h ↦ epi_singularHomologyπ_of_epi_singularHomologyMap e.inv R h
      (singularHomologyMapIso R e n).isIso_inv.epi_of_iso⟩

/-- A map of pairs `(X, A) ⟶ (X, B)` given by the identity of `X` carries the map
`Hₙ(X) ⟶ Hₙ(X, A)` to the map `Hₙ(X) ⟶ Hₙ(X, B)`. -/
@[reassoc]
lemma singularHomologyπ_comp_singularHomologyMap_of_fst_eq_id {X A B : TopCat.{w}}
    {i : A ⟶ X} {j : B ⟶ X} {hi : Topology.IsEmbedding i} {hj : Topology.IsEmbedding j}
    (f : TopPair.of i hi ⟶ TopPair.of j hj) (hf : Hom.fst f = 𝟙 X) (n : ℕ) :
    (TopPair.of i hi).singularHomologyπ R n ≫ TopPair.singularHomologyMap f R n =
      (TopPair.of j hj).singularHomologyπ R n := by
  have hid : SSet.homologyMap (TopCat.toSSet.map (Hom.fst f)) R n = 𝟙 _ := by
    rw [hf]
    exact (congrArg (SSet.homologyMap · R n) (TopCat.toSSet.map_id X)).trans
      (SSet.homologyMap_id _ R n)
  rw [← singularHomologyπ_naturality, hid]
  exact Category.id_comp _

/-- For subsets `S' ⊆ S` of `X`, the map `Hₙ(X) ⟶ Hₙ(X, S)` factors through `Hₙ(X) ⟶ Hₙ(X, S')`,
via the map induced by the identity of `X` as a map of pairs `(X, S') ⟶ (X, S)`. -/
@[reassoc]
lemma singularHomologyπ_comp_singularHomologyMap_ofSubsetMap_id {X : TopCat.{w}}
    {S S' : Set X} (h : Set.MapsTo (𝟙 X) S' S) (n : ℕ) :
    (ofSubset S').singularHomologyπ R n ≫ TopPair.singularHomologyMap (ofSubsetMap (𝟙 X) h) R n =
      (ofSubset S).singularHomologyπ R n :=
  singularHomologyπ_comp_singularHomologyMap_of_fst_eq_id R _ (ofSubsetMap_fst _ _) n

/-- **Relative homology only depends on the singular simplices.** A map of pairs
`f : (X, A) ⟶ (Y, B)` that is bijective on the singular simplices of the ambient spaces, and for
which only points of `A` are sent into `B`, induces isomorphisms on relative singular homology. -/
theorem isIso_singularHomologyMap_of_bijective_toSSet {P Q : TopPair.{w}} (f : P ⟶ Q)
    (hf : ∀ n, Function.Bijective ((TopCat.toSSet.map (Hom.fst f)).app n))
    (hPQ : Hom.fst f ⁻¹' Set.range Q.map ⊆ Set.range P.map) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap f R n) := by
  have hmem (n : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj P.fst).obj n) :
      σ ∈ Set.range ((toSSetPair.obj P).hom.app n) ↔
        (TopCat.toSSet.map (Hom.fst f)).app n σ ∈ Set.range ((toSSetPair.obj Q).hom.app n) := by
    refine (P.isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff n σ).trans
      (Iff.trans ?_ (Q.isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff n _).symm)
    rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.coe_comp, Set.range_comp,
      Set.image_subset_iff]
    refine ⟨fun h ↦ h.trans ?_, fun h ↦ h.trans hPQ⟩
    exact mapsTo_range_map f
  exact SSetPair.isIso_homologyMap_of_relativeSimplex_equiv (toSSetPair.map f) R
    (fun n ↦ (Equiv.ofBijective _ (hf (.op (.mk n)))).subtypeEquiv fun σ ↦ (hmem _ σ).not)
    (fun _ _ ↦ rfl) n

/-- The sequence `Hₙ(A) ⟶ Hₙ(X) ⟶ Hₙ(X, A)` of a pair, with the first map written as a value of the
singular homology functor. It is exact by `TopPair.singularHomology_exact_space`. -/
abbrev singularHomologyShortComplex (n : ℕ) : ShortComplex C :=
  .mk (((AlgebraicTopology.singularHomologyFunctor C n).obj R).map P.map) (P.singularHomologyπ R n)
    (P.homologyMap_comp_singularHomologyπ R n)

/-- For a map of pairs `f : (X, A) ⟶ (Y, B)` that is an isomorphism on the singular simplicial sets
of the ambient spaces, and for which only points of `A` are sent into `B`, the map
`Hₙ(X) ⟶ Hₙ(X, A)` is an epimorphism as soon as `Hₙ(Y) ⟶ Hₙ(Y, B)` is. -/
theorem epi_singularHomologyπ_of_isIso_toSSet {P Q : TopPair.{w}} (f : P ⟶ Q)
    (hf : IsIso (TopCat.toSSet.map (Hom.fst f)))
    (hPQ : Hom.fst f ⁻¹' Set.range Q.map ⊆ Set.range P.map) {n : ℕ}
    (hQ : Epi (Q.singularHomologyπ R n)) : Epi (P.singularHomologyπ R n) := by
  have := isIso_singularHomologyMap_of_bijective_toSSet R f
    (fun _ ↦ (CategoryTheory.isIso_iff_bijective _).1 inferInstance) hPQ n
  have h : Epi (SSet.homologyMap (TopCat.toSSet.map (Hom.fst f)) R n) :=
    ((SSet.homologyFunctor R n).map_isIso (TopCat.toSSet.map (Hom.fst f))).epi_of_iso
  have := epi_comp' h hQ
  rw [singularHomologyπ_naturality] at this
  exact (epi_comp_iff_of_isIso _ (TopPair.singularHomologyMap f R n)).1 this

end Homology

section LongExactSequence

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
  (P : TopPair.{w}) (R : A)

/-- The connecting morphism from relative singular homology in degree `n` to the singular homology
of the subspace in degree `m`, where `m + 1 = n`. -/
noncomputable abbrev singularHomologyδ (n m : ℕ) (h : m + 1 = n := by lia) :
    P.singularHomology R n ⟶ (toSSetPair.obj P).left.homology R m :=
  (toSSetPair.obj P).homologyδ R n m h

@[simp]
lemma singularHomologyδ_comp (n m : ℕ) (h : m + 1 = n := by lia) :
    P.singularHomologyδ R n m h ≫ SSet.homologyMap (TopCat.toSSet.map P.map) R m = 0 := by
  rw [← toSSetPair_obj_hom]
  exact (toSSetPair.obj P).homologyδ_comp R n m h

@[simp]
lemma singularHomologyπ_comp_singularHomologyδ
    (n m : ℕ) (h : m + 1 = n := by lia) :
    P.singularHomologyπ R n ≫ P.singularHomologyδ R n m h = 0 :=
  (toSSetPair.obj P).comp_homologyδ R n m h

/-- Exactness at subspace homology in the long exact sequence of a topological pair. -/
lemma singularHomology_exact_subspace (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (P.singularHomologyδ_comp R n m h)).Exact :=
  (toSSetPair.obj P).homology_exact₁ R n m h

/-- Exactness at ambient homology in the long exact sequence of a topological pair. -/
lemma singularHomology_exact_space (n : ℕ) :
    (ShortComplex.mk _ _ (P.homologyMap_comp_singularHomologyπ R n)).Exact :=
  (toSSetPair.obj P).homology_exact₂ R n

/-- Exactness at relative homology in the long exact sequence of a topological pair. -/
lemma singularHomology_exact_relative (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (P.singularHomologyπ_comp_singularHomologyδ R n m h)).Exact :=
  (toSSetPair.obj P).homology_exact₃ R n m h

/-- If `Hₙ₊₁(X, A)` vanishes, the inclusion of the subspace induces a monomorphism
`Hₙ(A) ⟶ Hₙ(X)`. -/
lemma mono_homologyMap_map_of_isZero {n : ℕ} (h : IsZero (P.singularHomology R (n + 1))) :
    Mono (SSet.homologyMap (TopCat.toSSet.map P.map) R n) := by
  rw [← toSSetPair_obj_hom]
  exact (((toSSetPair.obj P).isZero_homology_iff R (n + 1)).1 h).2 n rfl

/-- If `Hₙ(X, A)` vanishes, the inclusion of the subspace induces an epimorphism
`Hₙ(A) ⟶ Hₙ(X)`. -/
lemma epi_homologyMap_map_of_isZero {n : ℕ} (h : IsZero (P.singularHomology R n)) :
    Epi (SSet.homologyMap (TopCat.toSSet.map P.map) R n) := by
  rw [← toSSetPair_obj_hom]
  exact (((toSSetPair.obj P).isZero_homology_iff R n).1 h).1

/-- If the inclusion of the subspace induces a monomorphism `Hₘ(A) ⟶ Hₘ(X)` for `m + 1 = n`, the
map `Hₙ(X) ⟶ Hₙ(X, A)` is an epimorphism. For `n = 0` there is no such `m` and nothing is asked. -/
lemma epi_singularHomologyπ_of_mono (n : ℕ)
    (h : ∀ m : ℕ, m + 1 = n → Mono (SSet.homologyMap (TopCat.toSSet.map P.map) R m)) :
    Epi (P.singularHomologyπ R n) := by
  rcases n with _ | m
  · infer_instance
  · exact (P.singularHomology_exact_relative R (m + 1) m).epi_f
      ((P.singularHomology_exact_subspace R (m + 1) m).mono_g_iff.1 (h m rfl))

/-- If `Hₙ₊₁(X, A)` and `Hₙ(X, A)` vanish, the inclusion of the subspace induces an isomorphism
`Hₙ(A) ≅ Hₙ(X)`. -/
lemma isIso_homologyMap_map_of_isZero {n : ℕ} (h₁ : IsZero (P.singularHomology R (n + 1)))
    (h₀ : IsZero (P.singularHomology R n)) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map P.map) R n) :=
  have := P.mono_homologyMap_map_of_isZero R h₁
  have := P.epi_homologyMap_map_of_isZero R h₀
  isIso_of_mono_of_epi _

/-- If `Hₙ(A)` and `Hₙ(X, A)` vanish, so does `Hₙ(X)`. -/
lemma isZero_singularHomology_fst_of_isZero {n : ℕ}
    (hA : IsZero ((toSSetPair.obj P).left.homology R n))
    (hXA : IsZero (P.singularHomology R n)) :
    IsZero ((toSSetPair.obj P).right.homology R n) :=
  (P.singularHomology_exact_space R n).isZero_X₂ (hA.eq_of_src _ _) (hXA.eq_of_tgt _ _)

/-- If the inclusion of the subspace induces an epimorphism `Hₙ(A) ⟶ Hₙ(X)` and a monomorphism
`Hₘ(A) ⟶ Hₘ(X)`, where `m + 1 = n`, then `Hₙ(X, A)` vanishes. -/
lemma isZero_singularHomology_of_epi_of_mono {n m : ℕ} (h : m + 1 = n)
    (he : Epi (SSet.homologyMap (TopCat.toSSet.map P.map) R n))
    (hm : Mono (SSet.homologyMap (TopCat.toSSet.map P.map) R m)) :
    IsZero (P.singularHomology R n) := by
  rw [← toSSetPair_obj_hom] at he hm
  exact ((toSSetPair.obj P).isZero_homology_iff R n).2
    ⟨he, fun k hk ↦ by rwa [Nat.add_right_cancel (hk.trans h.symm)]⟩

/-- If the inclusion of the subspace induces an epimorphism `H₀(A) ⟶ H₀(X)`, then `H₀(X, A)`
vanishes. -/
lemma isZero_singularHomology_zero_of_epi
    (he : Epi (SSet.homologyMap (TopCat.toSSet.map P.map) R 0)) :
    IsZero (P.singularHomology R 0) := by
  rw [← toSSetPair_obj_hom] at he
  exact ((toSSetPair.obj P).isZero_homology_iff R 0).2 ⟨he, fun m hm ↦ absurd hm m.succ_ne_zero⟩

/-- A map of pairs `f : (X, A) ⟶ (X', A')` such that `Hₙ` of both pairs and `Hₙ₊₁(X', A')` vanish
induces an isomorphism `Hₙ(X) ≅ Hₙ(X')` if it induces one on `Hₙ(A) ≅ Hₙ(A')`. -/
lemma isIso_homologyMap_fst_of_isZero {P P' : TopPair.{w}} (f : P ⟶ P') {n : ℕ}
    (h₀ : IsZero (P.singularHomology R n)) (h₁' : IsZero (P'.singularHomology R (n + 1)))
    (h₀' : IsZero (P'.singularHomology R n))
    (hsnd : IsIso (SSet.homologyMap (TopCat.toSSet.map (Hom.snd f)) R n)) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (Hom.fst f)) R n) := by
  have := P'.isIso_homologyMap_map_of_isZero R h₁' h₀'
  have hw : SSet.homologyMap (TopCat.toSSet.map P.map) R n ≫
      SSet.homologyMap (TopCat.toSSet.map (Hom.fst f)) R n =
        SSet.homologyMap (TopCat.toSSet.map (Hom.snd f)) R n ≫
          SSet.homologyMap (TopCat.toSSet.map P'.map) R n := by
    rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, ← Functor.map_comp, ← Functor.map_comp,
      Hom.w]
  -- `Hₙ(A) ⟶ Hₙ(X)` is a monomorphism, since following it by the map on `Hₙ(X)` is an
  -- isomorphism, and an epimorphism since `Hₙ(X, A)` vanishes.
  have := mono_of_mono_fac hw
  have := P.epi_homologyMap_map_of_isZero R h₀
  have := isIso_of_mono_of_epi (SSet.homologyMap (TopCat.toSSet.map P.map) R n)
  rw [← isIso_comp_left_iff (SSet.homologyMap (TopCat.toSSet.map P.map) R n), hw]
  infer_instance

/-- The connecting morphism of the long exact sequence of a topological pair is natural: for a
map of pairs `f : (X, A) ⟶ (X', A')`, following `Hₙ(X, A) ⟶ Hₘ(A)` by the map induced by `f` on
`Hₘ(A)` agrees with following the map induced by `f` on `Hₙ(X, A)` by `Hₙ(X', A') ⟶ Hₘ(A')`. -/
@[reassoc]
lemma singularHomologyδ_naturality {P P' : TopPair.{w}} (f : P ⟶ P') (n m : ℕ)
    (h : m + 1 = n := by lia) :
    P.singularHomologyδ R n m h ≫ SSet.homologyMap (TopCat.toSSet.map (Hom.snd f)) R m =
      TopPair.singularHomologyMap f R n ≫ P'.singularHomologyδ R n m h :=
  SSetPair.homologyδ_naturality (toSSetPair.map f) R n m h

/-- On homology, the subspace component of the morphism of chain sequences induced by a map of
pairs `f` is the singular homology map of `Hom.snd f`. -/
lemma homologyMap_chainComplexShortComplexMap_τ₁ {P P' : TopPair.{w}} (f : P ⟶ P') (n : ℕ) :
    HomologicalComplex.homologyMap (SSetPair.chainComplexShortComplexMap (toSSetPair.map f) R).τ₁
        n = ((AlgebraicTopology.singularHomologyFunctor A n).obj R).map (Hom.snd f) := by
  rw [SSetPair.chainComplexShortComplexMap_τ₁, toSSetPair_map_left]
  rfl

/-- On homology, the ambient component of the morphism of chain sequences induced by a map of
pairs `f` is the singular homology map of `Hom.fst f`. -/
lemma homologyMap_chainComplexShortComplexMap_τ₂ {P P' : TopPair.{w}} (f : P ⟶ P') (n : ℕ) :
    HomologicalComplex.homologyMap (SSetPair.chainComplexShortComplexMap (toSSetPair.map f) R).τ₂
        n = ((AlgebraicTopology.singularHomologyFunctor A n).obj R).map (Hom.fst f) := by
  rw [SSetPair.chainComplexShortComplexMap_τ₂, toSSetPair_map_right]
  rfl

/-- **The five lemma for relative singular homology.** A map of pairs `f : (X, A) ⟶ (X', A')`
inducing isomorphisms `Hₙ(X) ≅ Hₙ(X')` and `Hₙ(A) ≅ Hₙ(A')`, and also `Hₘ(X) ≅ Hₘ(X')` and
`Hₘ(A) ≅ Hₘ(A')` for `m + 1 = n`, induces an isomorphism `Hₙ(X, A) ≅ Hₙ(X', A')`. -/
lemma isIso_singularHomologyMap_of_isIso {P P' : TopPair.{w}} (f : P ⟶ P') (n : ℕ)
    (hfst : IsIso (SSet.homologyMap (TopCat.toSSet.map (Hom.fst f)) R n))
    (hsnd : IsIso (SSet.homologyMap (TopCat.toSSet.map (Hom.snd f)) R n))
    (hfst' : ∀ m, m + 1 = n → IsIso (SSet.homologyMap (TopCat.toSSet.map (Hom.fst f)) R m))
    (hsnd' : ∀ m, m + 1 = n → IsIso (SSet.homologyMap (TopCat.toSSet.map (Hom.snd f)) R m)) :
    IsIso (TopPair.singularHomologyMap f R n) := by
  have := HomologicalComplex.HomologySequence.isIso_homologyMap_τ₃
    (SSetPair.chainComplexShortComplexMap (toSSetPair.map f) R)
    ((toSSetPair.obj P).shortExact_chainComplexShortComplex R)
    ((toSSetPair.obj P').shortExact_chainComplexShortComplex R) n
  simp only [SSetPair.chainComplexShortComplexMap_τ₁, SSetPair.chainComplexShortComplexMap_τ₂,
    SSetPair.chainComplexShortComplexMap_τ₃, ComplexShape.down_Rel] at this
  -- The homology maps of these chain maps are `SSet.homologyMap` and
  -- `TopPair.singularHomologyMap` by definition.
  have h₁ : IsIso (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (toSSetPair.map f).left R) n) := hsnd
  exact this inferInstance hfst hsnd' fun m hm ↦
    have : IsIso (HomologicalComplex.homologyMap
        (SSet.chainComplexMap (toSSetPair.map f).right R) m) := hfst' m hm
    inferInstance

/-- **The four lemma for the subspace of a pair.** A map of pairs `f : (X, A) ⟶ (X', A')` inducing
epimorphisms on `Hₙ₊₁(X, A)` and on `Hₙ(X)` and a monomorphism on `Hₙ(X, A)` induces an epimorphism
`Hₙ(A) ⟶ Hₙ(A')`. -/
lemma epi_homologyMap_snd_of_epi {P P' : TopPair.{w}} (f : P ⟶ P') (n : ℕ)
    (hrel' : Epi (TopPair.singularHomologyMap f R (n + 1)))
    (hfst : Epi (SSet.homologyMap (TopCat.toSSet.map (Hom.fst f)) R n))
    (hrel : Mono (TopPair.singularHomologyMap f R n)) :
    Epi (SSet.homologyMap (TopCat.toSSet.map (Hom.snd f)) R n) := by
  have := HomologicalComplex.HomologySequence.epi_homologyMap_τ₁
    (SSetPair.chainComplexShortComplexMap (toSSetPair.map f) R)
    ((toSSetPair.obj P).shortExact_chainComplexShortComplex R)
    ((toSSetPair.obj P').shortExact_chainComplexShortComplex R) n
  simp only [SSetPair.chainComplexShortComplexMap_τ₁, SSetPair.chainComplexShortComplexMap_τ₂,
    SSetPair.chainComplexShortComplexMap_τ₃, ComplexShape.down_Rel] at this
  -- The homology maps are the expected ones by definition, as in
  -- `isIso_singularHomologyMap_of_isIso`.
  exact this (fun i (hi : n + 1 = i) ↦ hi ▸ hrel') hfst hrel

/-- **The five lemma for the subspace of a pair.** A map of pairs `f : (X, A) ⟶ (X', A')` inducing
isomorphisms on `Hₙ₊₁(X, A)` and on `Hₙ(X)`, an epimorphism on `Hₙ₊₁(X)` and a monomorphism on
`Hₙ(X, A)` induces an isomorphism `Hₙ(A) ≅ Hₙ(A')`. -/
lemma isIso_homologyMap_snd_of_isIso {P P' : TopPair.{w}} (f : P ⟶ P') (n : ℕ)
    (hfst' : Epi (SSet.homologyMap (TopCat.toSSet.map (Hom.fst f)) R (n + 1)))
    (hrel' : IsIso (TopPair.singularHomologyMap f R (n + 1)))
    (hfst : IsIso (SSet.homologyMap (TopCat.toSSet.map (Hom.fst f)) R n))
    (hrel : Mono (TopPair.singularHomologyMap f R n)) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (Hom.snd f)) R n) := by
  have := HomologicalComplex.HomologySequence.isIso_homologyMap_τ₁
    (SSetPair.chainComplexShortComplexMap (toSSetPair.map f) R)
    ((toSSetPair.obj P).shortExact_chainComplexShortComplex R)
    ((toSSetPair.obj P').shortExact_chainComplexShortComplex R) n
  simp only [SSetPair.chainComplexShortComplexMap_τ₁, SSetPair.chainComplexShortComplexMap_τ₂,
    SSetPair.chainComplexShortComplexMap_τ₃, ComplexShape.down_Rel] at this
  -- The homology maps are the expected ones by definition, as in
  -- `isIso_singularHomologyMap_of_isIso`.
  exact this (fun i (hi : n + 1 = i) ↦ hi ▸ hfst') (fun i (hi : n + 1 = i) ↦ hi ▸ hrel') hfst hrel

end LongExactSequence

section CoefficientMap

variable [CategoryWithHomology C] {R} {R' : C} (φ : R ⟶ R')

/-- The map `Hₙ(X, A; R) ⟶ Hₙ(X, A; R')` of relative singular homology induced by a morphism of
coefficients `φ : R ⟶ R'`. -/
def singularHomologyCoefficientMap (P : TopPair.{w}) (n : ℕ) :
    P.singularHomology R n ⟶ P.singularHomology R' n :=
  HomologicalComplex.homologyMap (((SSetPair.chainComplexFunctor C).map φ).app (toSSetPair.obj P)) n

lemma singularHomologyCoefficientMap_def (P : TopPair.{w}) (n : ℕ) :
    P.singularHomologyCoefficientMap φ n = HomologicalComplex.homologyMap
      (((SSetPair.chainComplexFunctor C).map φ).app (toSSetPair.obj P)) n :=
  (rfl)

@[simp]
lemma singularHomologyCoefficientMap_id (P : TopPair.{w}) (n : ℕ) :
    P.singularHomologyCoefficientMap (𝟙 R) n = 𝟙 _ := by
  simp [singularHomologyCoefficientMap]

@[reassoc]
lemma singularHomologyCoefficientMap_comp {R'' : C} (φ' : R' ⟶ R'') (P : TopPair.{w}) (n : ℕ) :
    P.singularHomologyCoefficientMap (φ ≫ φ') n =
      P.singularHomologyCoefficientMap φ n ≫ P.singularHomologyCoefficientMap φ' n := by
  simp [singularHomologyCoefficientMap, HomologicalComplex.homologyMap_comp]

/-- Changing the coefficients of relative singular homology along an isomorphism `e : R ≅ R'` and
back along its inverse is the identity. -/
@[reassoc (attr := simp)]
lemma singularHomologyCoefficientMap_hom_inv_id (e : R ≅ R') (P : TopPair.{w}) (n : ℕ) :
    P.singularHomologyCoefficientMap e.hom n ≫ P.singularHomologyCoefficientMap e.inv n = 𝟙 _ := by
  rw [← singularHomologyCoefficientMap_comp, e.hom_inv_id, singularHomologyCoefficientMap_id]

/-- Changing the coefficients of relative singular homology along the inverse of an isomorphism
`e : R ≅ R'` and back along `e` is the identity. -/
@[reassoc (attr := simp)]
lemma singularHomologyCoefficientMap_inv_hom_id (e : R ≅ R') (P : TopPair.{w}) (n : ℕ) :
    P.singularHomologyCoefficientMap e.inv n ≫ P.singularHomologyCoefficientMap e.hom n = 𝟙 _ := by
  rw [← singularHomologyCoefficientMap_comp, e.inv_hom_id, singularHomologyCoefficientMap_id]

/-- Element-wise form of `TopPair.singularHomologyCoefficientMap_hom_inv_id`, in a concrete
category. -/
@[simp]
lemma singularHomologyCoefficientMap_hom_inv_id_apply {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] (e : R ≅ R') (P : TopPair.{w})
    (n : ℕ) (z : ToType (P.singularHomology R n)) :
    P.singularHomologyCoefficientMap e.inv n (P.singularHomologyCoefficientMap e.hom n z) = z := by
  rw [← ConcreteCategory.comp_apply, singularHomologyCoefficientMap_hom_inv_id,
    ConcreteCategory.id_apply]

/-- Element-wise form of `TopPair.singularHomologyCoefficientMap_inv_hom_id`, in a concrete
category. -/
@[simp]
lemma singularHomologyCoefficientMap_inv_hom_id_apply {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] (e : R ≅ R') (P : TopPair.{w})
    (n : ℕ) (z : ToType (P.singularHomology R' n)) :
    P.singularHomologyCoefficientMap e.hom n (P.singularHomologyCoefficientMap e.inv n z) = z := by
  rw [← ConcreteCategory.comp_apply, singularHomologyCoefficientMap_inv_hom_id,
    ConcreteCategory.id_apply]

/-- The map of relative singular homology induced by a morphism of coefficients is additive in
the morphism. -/
@[simp]
lemma singularHomologyCoefficientMap_add (ψ : R ⟶ R') (P : TopPair.{w}) (n : ℕ) :
    P.singularHomologyCoefficientMap (φ + ψ) n =
      P.singularHomologyCoefficientMap φ n + P.singularHomologyCoefficientMap ψ n := by
  simp only [singularHomologyCoefficientMap_def, Functor.map_add, NatTrans.app_add,
    HomologicalComplex.homologyMap_add]

/-- The maps of relative singular homology induced by maps of pairs commute with changes of
coefficients. -/
@[reassoc]
lemma singularHomologyMap_singularHomologyCoefficientMap {P P' : TopPair.{w}} (f : P ⟶ P')
    (n : ℕ) :
    TopPair.singularHomologyMap f R n ≫ P'.singularHomologyCoefficientMap φ n =
      P.singularHomologyCoefficientMap φ n ≫ TopPair.singularHomologyMap f R' n := by
  simp only [singularHomologyCoefficientMap, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (HomologicalComplex.homologyMap · n)
    (((SSetPair.chainComplexFunctor C).map φ).naturality (toSSetPair.map f))

section Abelian

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] {R R' : A}
  (φ : R ⟶ R')

/-- **The connecting morphism `Hₙ(X, A) ⟶ Hₘ(A)` of a topological pair is natural in the
coefficients.** -/
@[reassoc]
lemma singularHomologyδ_coefficient_naturality (P : TopPair.{w}) (n m : ℕ) (h : m + 1 = n) :
    P.singularHomologyδ R n m h ≫
        ((AlgebraicTopology.singularHomologyFunctor A m).map φ).app P.snd =
      P.singularHomologyCoefficientMap φ n ≫ P.singularHomologyδ R' n m h :=
  SSetPair.homologyδ_coefficient_naturality φ (toSSetPair.obj P) n m h

end Abelian

end CoefficientMap

section OpenSupport

open TopologicalSpace

variable {R}

variable {X : TopCat.{w}} (U : Opens X) (A : Set X)

/-- The original subspace paired with the inverse image of the relative subset. -/
abbrev openSubspacePair : TopPair.{w} :=
  TopPair.ofSubset (Opens.inclusion' U ⁻¹' (A : Set X))

/-- The open-subspace pair of a complement is the complement pair of the inverse image. -/
lemma openSubspacePair_compl :
    openSubspacePair U Aᶜ = ofSubset (Opens.inclusion' U ⁻¹' A)ᶜ := rfl

/-- The map of original relative pairs induced by the open inclusion. -/
def openSubspaceInclusion :
    openSubspacePair U A ⟶ TopPair.ofSubset (A : Set X) :=
  TopPair.ofSubsetMap (Opens.inclusion' U) (fun _ hx ↦ hx)

/-- The ambient component of the native pair map is the open inclusion. -/
@[simp]
lemma openSubspaceInclusion_fst :
    TopPair.Hom.fst (openSubspaceInclusion U A) = Opens.inclusion' U := by
  erw [openSubspaceInclusion, TopPair.ofSubsetMap_fst]

variable (S : (TopCat.toSSet.obj X).Subcomplex)

/-- Enlarging the relative subset induces a map of the native restricted pairs. -/
def restrictSubsetMap
    {A B : Set X} (hAB : A ⊆ B) :
    (TopPair.toSSetPair.obj (TopPair.ofSubset A)).restrict S ⟶
      (TopPair.toSSetPair.obj (TopPair.ofSubset B)).restrict S :=
  SSetPair.restrictMap (TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) hAB)) (by
    erw [TopPair.toSSetPair_map_right, TopPair.ofSubsetMap_fst, CategoryTheory.Functor.map_id,
      SSet.Subcomplex.preimage_id]
    exact le_refl S)

/-- The ambient map of a support restriction is the identity. -/
@[simp]
lemma restrictSubsetMap_right
    {A B : Set X} (hAB : A ⊆ B) : (restrictSubsetMap S hAB).right = 𝟙 S.toSSet := by
  ext i σ
  apply Subtype.ext
  erw [restrictSubsetMap, SSetPair.restrictMap_right_app_coe]
  erw [TopPair.toSSetPair_map_right, TopPair.ofSubsetMap_fst, CategoryTheory.Functor.map_id]
  -- The identity natural transformation evaluates to the original simplex.
  rfl

/-- Relative quotient maps commute with support restriction. -/
@[reassoc]
lemma chainComplexπ_restrictSubsetMap
    {A B : Set X} (hAB : A ⊆ B) :
    ((TopPair.toSSetPair.obj (TopPair.ofSubset A)).restrict S).chainComplexπ R ≫
      SSetPair.chainComplexMap (restrictSubsetMap S hAB) R =
      ((TopPair.toSSetPair.obj (TopPair.ofSubset B)).restrict S).chainComplexπ R := by
  erw [← SSetPair.chainComplexπ_naturality, restrictSubsetMap_right]
  erw [SSet.chainComplexMap_id, Category.id_comp]

/-- Support change commutes with the original relative-chain inclusion. -/
lemma chainComplexMap_restrictSubsetMap_comp_restrictι
    {A B : Set X} (hAB : A ⊆ B) :
    SSetPair.chainComplexMap (restrictSubsetMap S hAB) R ≫
      SSetPair.chainComplexMap ((TopPair.toSSetPair.obj (TopPair.ofSubset B)).restrictι S) R =
    SSetPair.chainComplexMap ((TopPair.toSSetPair.obj (TopPair.ofSubset A)).restrictι S) R ≫
      TopPair.singularChainComplexMap (TopPair.ofSubsetMap (𝟙 X) hAB) R := by
  have hc : restrictSubsetMap S hAB ≫ (TopPair.toSSetPair.obj (TopPair.ofSubset B)).restrictι S =
      (TopPair.toSSetPair.obj (TopPair.ofSubset A)).restrictι S ≫
        TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) hAB) :=
    SSetPair.restrictMap_comp_restrictι _ _
  have h := congrArg (fun f ↦ SSetPair.chainComplexMap f R) hc
  simpa only [CategoryTheory.Functor.map_comp] using h

/-- Successive support restrictions compose. -/
@[reassoc (attr := simp)]
lemma chainComplexMap_restrictSubsetMap_comp
    {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) :
    SSetPair.chainComplexMap (restrictSubsetMap S hAB) R ≫
      SSetPair.chainComplexMap (restrictSubsetMap S hBC) R =
      SSetPair.chainComplexMap (restrictSubsetMap S (hAB.trans hBC)) R := by
  apply (cancel_epi (((toSSetPair.obj (ofSubset A)).restrict S).chainComplexπ R)).1
  erw [chainComplexπ_restrictSubsetMap_assoc, chainComplexπ_restrictSubsetMap,
    chainComplexπ_restrictSubsetMap]

end OpenSupport

end TopPair
