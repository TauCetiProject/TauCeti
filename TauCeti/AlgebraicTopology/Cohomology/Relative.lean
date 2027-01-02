/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Sequence
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.ShortExact

public import TauCeti.Algebra.Homology.HomologicalComplex.Projective.LinearYoneda
public import TauCeti.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Singular.Empty

public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Excision
public import TauCeti.AlgebraicTopology.Singular.Relative

/-!
# Relative singular cohomology and the long exact sequence of a pair

The relative singular cochain complex of a topological pair `(X, A)` is obtained by applying the
contravariant functor `Hom(-, M)` to its relative singular chain complex `C(X, A)`.  In each degree
the short exact sequence of chain complexes `0 ⟶ C(A) ⟶ C(X) ⟶ C(X, A) ⟶ 0` splits, since the
singular simplices of `A` form a subset of those of `X`.  Applying `Hom(-, M)` therefore gives a
short exact sequence of cochain complexes

`0 ⟶ C*(X, A) ⟶ C*(X) ⟶ C*(A) ⟶ 0`,

whose long exact cohomology sequence is the long exact sequence of the pair

`⋯ ⟶ Hⁿ(X, A) ⟶ Hⁿ(X) ⟶ Hⁿ(A) ⟶ Hⁿ⁺¹(X, A) ⟶ ⋯`.

A map of pairs `(X, A) ⟶ (Y, B)` induces maps from the relative cochains and cohomology of
`(Y, B)` to those of `(X, A)`, and the connecting morphism is natural for these maps.

The integer-graded relative cochain complex maps naturally and quasi-isomorphically to the
mapping cocone of restriction. The resulting cohomology isomorphism identifies the boundary
with the connecting map of the cocone triangle.

## Main declarations

* `SSetPair.cochainComplexMap`: the map of relative cochain complexes induced by a map of pairs of
  simplicial sets, a quasi-isomorphism when it is one on both components
  (`SSetPair.quasiIso_cochainComplexMap`); in particular for the inclusion of a restricted pair
  (`SSetPair.quasiIso_cochainComplexMap_restrictι`). A map of pairs bijecting the simplices
  outside the subspaces induces an isomorphism of relative cochain complexes
  (`SSetPair.isIso_cochainComplexMap_of_relativeSimplex_equiv`).
* `SSetPair.cochainComplexπ`: the map from relative to ambient cochains of a pair of simplicial
  sets, natural in maps of pairs (`SSetPair.cochainComplexπ_naturality`).
* `TopPair.singularCochainComplex`, `TopPair.singularCohomology`, and the maps
  `TopPair.singularCochainComplexMap` and `TopPair.singularCohomologyMap` induced by maps of
  pairs, with `TopPair.singularCohomologyFunctor` the functor `TopPairᵒᵖ ⥤ ModuleCat k`;
  `TopPair.singularCohomologyMap_eq` identifies `TopPair.singularCohomologyMap f` with the map
  induced by `SSetPair.cochainComplexMap` on cohomology; `TopPair.singularCohomologyMapIso` is the
  isomorphism on relative cohomology induced by an isomorphism of pairs.
* `TopPair.isIso_singularCohomologyMap_of_forall_isIso`: a map of pairs inducing isomorphisms on
  the cohomology of the ambient spaces and of the subspaces in every degree induces isomorphisms on
  relative cohomology.
* `TopPair.isZero_singularCohomology_of_isZero_singularHomology`: relative cohomology vanishes in
  degree `n` when relative homology with projective coefficients vanishes up to degree `n`.
* `TopPair.singularCohomologyMap_eq_zero_of_fac` and
  `TopPair.isZero_singularCohomology_of_surjective_map`: a map of pairs factoring through the
  target subspace induces zero on cohomology; in particular, a pair with surjective subspace map
  has vanishing relative cohomology in every degree.
* `TopPair.shortExact_singularCochainComplexShortComplex`: the cochain sequence of a pair is short
  exact. In particular the cochains of `X` coming from relative cochains are those vanishing on the
  singular simplices of `A`
  (`TopPair.mem_range_linearYonedaFunctor_map_singularChainComplexπ_f_iff`).
* `TopPair.singularCohomologyδ`: the connecting morphism `Hⁿ(A) ⟶ Hᵐ(X, A)` for `n + 1 = m`, with
  the three exactness statements `TopPair.singularCohomology_exact_relative`,
  `TopPair.singularCohomology_exact_space` and `TopPair.singularCohomology_exact_subspace`, and its
  naturality `TopPair.singularCohomologyδ_naturality`.
* `TopPair.isIso_singularCohomologyMap_map_of_isZero`: if `Hⁿ(X, A)` and `Hⁿ⁺¹(X, A)` vanish,
  restriction `Hⁿ(X) ⟶ Hⁿ(A)` is an isomorphism.
* `TopPair.shortExact_singularCohomology_of_injective` and
  `TopPair.shortExact_singularCohomology_of_surjective`: the long exact sequence of a pair splits
  where relative cohomology injects into absolute cohomology, and where restriction to the
  subspace is surjective.
* `TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap`: the map to absolute cohomology
  is natural under maps of pairs induced by continuous maps.
* `TopPair.singularCohomologyChainCoefficientMap`: the change of chain coefficients
  `Hⁿ(X, A; R, M) ⟶ Hⁿ(X, A; R', M)` along `R' ⟶ R`, with its naturality in the pair
  (`TopPair.singularCohomologyChainCoefficientMap_naturality`) and its compatibility with the map to
  absolute cohomology (`TopPair.singularCohomologyπ_comp_singularCohomologyChainCoefficientMap`);
  `TopPair.singularCohomologyπ_comp_homologyMap_linearYonedaObjMap` is the same compatibility for a
  change of cochain values.
* `TopPair.singularCohomologyMap_ofSubsetMap_id_comp_singularCohomologyπ`: for `S' ⊆ S`, the map
  `Hⁿ(X, S) ⟶ Hⁿ(X)` factors through `Hⁿ(X, S')`; and
  `TopPair.singularCohomologyπ_ofSubset_univ`: the map `Hⁿ(X, X) ⟶ Hⁿ(X)` vanishes. Their
  elementwise forms are `TopPair.mem_range_singularCohomologyπ_of_subset` and
  `TopPair.eq_zero_of_mem_range_singularCohomologyπ_ofSubset_univ`.
* `TopPair.isIso_singularCohomologyπ_of_isEmpty`: for an empty subspace, `Hⁿ(X, ∅) ⟶ Hⁿ(X)` is an
  isomorphism.
* `TopCat.singularCohomologyComplRestrict`: the restriction `Hⁿ(X, X ∖ S) ⟶ Hⁿ(X, X ∖ T)` for
  `S ⊆ T`, with its composition lemma
  `TopCat.singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict` and its
  compatibility `TopCat.singularCohomologyπ_singularCohomologyComplRestrict_apply` with the maps to
  absolute cohomology.
* `TopCat.isIso_singularCohomologyComplRestrict_of_isIso_ofSubsetMap`: that restriction is an
  isomorphism once a map `g : P ⟶ X` identifies both groups, compatibly, with those of pairs in
  `P` related by an isomorphism. This is a formal square argument; the maps induced by `g` are
  typically isomorphisms by excision along an open embedding, as for a tube about a closed set.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1.
* S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*, Chapters I--III.
* J. Riou and A. Yang, [relative homology of simplicial-set pairs in
  Mathlib](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/AlgebraicTopology/SimplicialSet/Homology/Relative.lean).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe w v u

namespace SSetPair

open TauCeti.ChainComplex

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R : C}
  {k : Type*} [Ring k] [Linear k C] {M : C}

/-- The map of relative cochain complexes `Hom(C(Q; R), M) ⟶ Hom(C(P; R), M)` induced by a map
`f : P ⟶ Q` of pairs of simplicial sets: precomposition with the relative chain map of `f`. -/
abbrev cochainComplexMap {P Q : SSetPair.{w}} (f : P ⟶ Q) :
    (Q.chainComplex R).linearYonedaObj k M ⟶ (P.chainComplex R).linearYonedaObj k M :=
  (linearYonedaFunctor k M).map (chainComplexMap f R).op

@[simp]
lemma cochainComplexMap_id (P : SSetPair.{w}) :
    cochainComplexMap (R := R) (k := k) (M := M) (𝟙 P) = 𝟙 _ := by
  simp [cochainComplexMap]

@[reassoc]
lemma cochainComplexMap_comp {P Q S : SSetPair.{w}} (f : P ⟶ Q) (g : Q ⟶ S) :
    cochainComplexMap (R := R) (k := k) (M := M) (f ≫ g) =
      cochainComplexMap g ≫ cochainComplexMap f := by
  simp [cochainComplexMap]

/-- A map of pairs of simplicial sets which induces quasi-isomorphisms on the cochains of the
subobjects and of the ambient simplicial sets induces a quasi-isomorphism on relative cochains. -/
lemma quasiIso_cochainComplexMap {P Q : SSetPair.{w}} (f : P ⟶ Q)
    [QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) f.left)]
    [QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) f.right)] :
    QuasiIso (cochainComplexMap (R := R) (k := k) (M := M) f) := by
  -- `Hom(-, M)` carries the morphism of chain sequences `C(X) ⟶ C(Y) ⟶ C(Y, X)` induced by `f` to
  -- a morphism between the short exact cochain sequences of `Q` and of `P`, whose first component
  -- is the relative cochain map and whose other two are the cochain maps of the components.
  have h := HomologicalComplex.HomologySequence.quasiIso_τ₁
    ((linearYonedaFunctor k M).mapShortComplex.map
      (ShortComplex.opMap (chainComplexShortComplexMap f R)))
    (shortExact_map_linearYonedaFunctor k M (Q.shortExact_chainComplexShortComplex R))
    (shortExact_map_linearYonedaFunctor k M (P.shortExact_chainComplexShortComplex R))
    (by
      rw [Functor.mapShortComplex_map_τ₂, ShortComplex.opMap_τ₂, chainComplexShortComplexMap_τ₂]
      exact ‹QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) f.right)›)
    (by
      rw [Functor.mapShortComplex_map_τ₃, ShortComplex.opMap_τ₃, chainComplexShortComplexMap_τ₁]
      exact ‹QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) f.left)›)
  rwa [Functor.mapShortComplex_map_τ₁, ShortComplex.opMap_τ₁, chainComplexShortComplexMap_τ₃] at h

/-- A map of simplicial-set pairs that bijects the ambient simplices outside the subspaces in
every degree induces an isomorphism of relative cochain complexes. -/
theorem isIso_cochainComplexMap_of_relativeSimplex_equiv {P P' : SSetPair.{w}} (f : P ⟶ P')
    (e : ∀ n, P.RelativeSimplex n ≃ P'.RelativeSimplex n)
    (he : ∀ n (x : P.RelativeSimplex n),
      (e n x).val = f.right.app (Opposite.op (SimplexCategory.mk n)) x.val) :
    IsIso (cochainComplexMap (R := R) (k := k) (M := M) f) := by
  have := isIso_chainComplexMap_of_relativeSimplex_equiv f R e he
  exact (linearYonedaFunctor k M).map_isIso (chainComplexMap f R).op

/-- If restricting cochains along the inclusions of a subcomplex `S` of the ambient simplicial set
of a pair `P` and of its preimage in the subcomplex of `P` are quasi-isomorphisms, then so is
restricting relative cochains along the inclusion of the restricted pair. -/
lemma quasiIso_cochainComplexMap_restrictι {P : SSetPair.{w}} (S : P.right.Subcomplex)
    (h₁ : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) (S.preimage P.hom).ι))
    (h₂ : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) S.ι)) :
    QuasiIso (cochainComplexMap (R := R) (k := k) (M := M) (P.restrictι S)) := by
  have : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) (P.restrictι S).left) := by
    rwa [restrictι_left]
  have : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) (P.restrictι S).right) := by
    rwa [restrictι_right]
  exact quasiIso_cochainComplexMap _

variable (R k M) in
/-- The map `Hom(C(P), M) ⟶ Hom(C(P.right), M)` from relative to ambient cochains of a pair of
simplicial sets: precomposition with the quotient map from ambient to relative chains. -/
abbrev cochainComplexπ (P : SSetPair.{w}) :
    (P.chainComplex R).linearYonedaObj k M ⟶ (P.right.chainComplex R).linearYonedaObj k M :=
  (linearYonedaFunctor k M).map (P.chainComplexπ R).op

variable (R k M) in
/-- The maps `cochainComplexπ` from relative to ambient cochains are natural in maps of pairs of
simplicial sets. -/
@[reassoc]
lemma cochainComplexπ_naturality {P Q : SSetPair.{w}} (f : P ⟶ Q) :
    cochainComplexπ R k M Q ≫ SSet.cochainComplexMap f.right =
      cochainComplexMap f ≫ cochainComplexπ R k M P := by
  have h := congrArg (fun φ ↦ (linearYonedaFunctor k M).map φ.op) (chainComplexπ_naturality R f)
  simp only [op_comp, Functor.map_comp] at h
  exact h

end SSetPair

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (P : TopPair.{w}) (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- The relative singular cochain complex of a topological pair: in degree `n`, the `k`-module of
morphisms from the relative singular `n`-chains with coefficients in `R` to `M`. -/
abbrev singularCochainComplex : CochainComplex (ModuleCat.{v} k) ℕ :=
  (P.singularChainComplex R).linearYonedaObj k M

variable {P R k M}

/-- The cochain map on relative singular cochains induced by a map of topological pairs. -/
abbrev singularCochainComplexMap {P P' : TopPair.{w}} (f : P ⟶ P') :
    P'.singularCochainComplex R k M ⟶ P.singularCochainComplex R k M :=
  (TauCeti.ChainComplex.linearYonedaFunctor k M).map (singularChainComplexMap f R).op

/-- The relative cochain map is the image under `Hom(-, M)` of the relative singular chain map
of the associated simplicial-set pair. -/
lemma singularCochainComplexMap_eq {P P' : TopPair.{w}} (f : P ⟶ P') :
    singularCochainComplexMap (R := R) (k := k) (M := M) f =
      (TauCeti.ChainComplex.linearYonedaFunctor k M).map
        (SSetPair.chainComplexMap (toSSetPair.map f) R).op := rfl

/-- The cochain map on ambient spaces is the image under `Hom(-, M)` of the ambient component
of the induced simplicial-set-pair map. -/
lemma singularCochainComplexMap_fst_eq {P P' : TopPair.{w}} (f : P ⟶ P') :
    TopCat.singularCochainComplexMap (R := R) (k := k) (M := M) (Hom.fst f) =
      (TauCeti.ChainComplex.linearYonedaFunctor k M).map
        (SSet.chainComplexMap (toSSetPair.map f).right R).op := by
  rw [toSSetPair_map_right]
  rfl

/-- The degree-`n` component of the cochain map induced by `f` acts by precomposition with the
degree-`n` component of the induced relative singular chain map. -/
@[simp]
lemma singularCochainComplexMap_f_apply {P P' : TopPair.{w}} (f : P ⟶ P') (n : ℕ)
    (g : (P'.singularCochainComplex R k M).X n) :
    dsimp% only [ChainComplex.linearYonedaObj_X, CategoryTheory.linearYoneda_obj_obj_carrier]
    (singularCochainComplexMap (R := R) (k := k) (M := M) f).f n g =
      (singularChainComplexMap f R).f n ≫ g := rfl

@[simp]
lemma singularCochainComplexMap_id (P : TopPair.{w}) :
    singularCochainComplexMap (R := R) (k := k) (M := M) (𝟙 P) = 𝟙 _ := by
  simp [singularCochainComplexMap, singularChainComplexMap]

@[reassoc]
lemma singularCochainComplexMap_comp {P P' P'' : TopPair.{w}} (f : P ⟶ P') (g : P' ⟶ P'') :
    singularCochainComplexMap (R := R) (k := k) (M := M) (f ≫ g) =
      singularCochainComplexMap g ≫ singularCochainComplexMap f := by
  simp [singularCochainComplexMap, singularChainComplexMap]

variable (P R k M)

/-- The relative singular cohomology of a topological pair in degree `n`. -/
protected abbrev singularCohomology (n : ℕ) : ModuleCat.{v} k :=
  (P.singularCochainComplex R k M).homology n

variable {P R k M}

/-- The map on relative singular cohomology induced by a map of topological pairs. -/
protected abbrev singularCohomologyMap {P P' : TopPair.{w}} (f : P ⟶ P') (n : ℕ) :
    P'.singularCohomology R k M n ⟶ P.singularCohomology R k M n :=
  HomologicalComplex.homologyMap (singularCochainComplexMap f) n

@[simp]
lemma singularCohomologyMap_id (P : TopPair.{w}) (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (𝟙 P) n = 𝟙 _ := by
  simp [TopPair.singularCohomologyMap]

@[reassoc]
lemma singularCohomologyMap_comp {P P' P'' : TopPair.{w}} (f : P ⟶ P') (g : P' ⟶ P'') (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (f ≫ g) n =
      TopPair.singularCohomologyMap g n ≫ TopPair.singularCohomologyMap f n := by
  simp [TopPair.singularCohomologyMap, singularCochainComplexMap_comp,
    HomologicalComplex.homologyMap_comp]

/-- Changing cochain coefficients by `f` commutes with pullback along any map of pairs `g`. -/
@[reassoc]
lemma singularCohomologyMap_comp_homologyMap_linearYonedaObjMap {P P' : TopPair.{w}} (g : P ⟶ P')
    {N : C} (f : M ⟶ N) (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) g n ≫
        HomologicalComplex.homologyMap ((P.singularChainComplex R).linearYonedaObjMap k f) n =
      HomologicalComplex.homologyMap ((P'.singularChainComplex R).linearYonedaObjMap k f) n ≫
        TopPair.singularCohomologyMap g n := by
  have hc : singularCochainComplexMap (R := R) (k := k) (M := M) g ≫
        (P.singularChainComplex R).linearYonedaObjMap k f =
      (P'.singularChainComplex R).linearYonedaObjMap k f ≫ singularCochainComplexMap g :=
    (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map k
      (singularChainComplexMap g R) f).symm
  simpa only [HomologicalComplex.homologyMap_comp] using
    congrArg (fun a ↦ HomologicalComplex.homologyMap a n) hc

/-- `TopPair.singularCohomologyMap_comp` evaluated at a class: the map induced by a composite of
maps of pairs is the composite of the induced maps. -/
lemma singularCohomologyMap_comp_apply {P P' P'' : TopPair.{w}} (f : P ⟶ P') (g : P' ⟶ P'')
    (n : ℕ) (x : P''.singularCohomology R k M n) :
    TopPair.singularCohomologyMap (f ≫ g) n x =
      TopPair.singularCohomologyMap f n (TopPair.singularCohomologyMap g n x) := by
  rw [singularCohomologyMap_comp, ConcreteCategory.comp_apply]

/-- The map `Hⁿ(X, A; R, M) ⟶ Hⁿ(X, A; R', M)` induced by a morphism `f : R' ⟶ R` of chain
coefficients: precomposition with the induced map of relative singular chains
`C(X, A; R') ⟶ C(X, A; R)`. The relative counterpart of
`TopCat.singularCohomologyChainCoefficientMap`. -/
abbrev singularCohomologyChainCoefficientMap (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C]
    (M : C) {R R' : C} (f : R' ⟶ R) (n : ℕ) :
    P.singularCohomology R k M n ⟶ P.singularCohomology R' k M n :=
  HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k M).map
    (((SSetPair.chainComplexFunctor C).map f).app (toSSetPair.obj P)).op) n

@[simp]
lemma singularCohomologyChainCoefficientMap_id (P : TopPair.{w}) (k : Type*) [Ring k]
    [Linear k C] (M : C) {R : C} (n : ℕ) :
    P.singularCohomologyChainCoefficientMap k M (𝟙 R) n = 𝟙 _ := by
  simp only [singularCohomologyChainCoefficientMap, CategoryTheory.Functor.map_id,
    NatTrans.id_app, op_id]
  exact HomologicalComplex.homologyMap_id _ _

@[reassoc]
lemma singularCohomologyChainCoefficientMap_comp (P : TopPair.{w}) (k : Type*) [Ring k]
    [Linear k C] (M : C) {R R' R'' : C} (f : R'' ⟶ R') (g : R' ⟶ R) (n : ℕ) :
    P.singularCohomologyChainCoefficientMap k M (f ≫ g) n =
      P.singularCohomologyChainCoefficientMap k M g n ≫
        P.singularCohomologyChainCoefficientMap k M f n := by
  simp only [singularCohomologyChainCoefficientMap, Functor.map_comp, NatTrans.comp_app, op_comp]
  exact HomologicalComplex.homologyMap_comp _ _ _

/-- The change of chain coefficients commutes with the maps induced by maps of pairs. -/
@[reassoc]
lemma singularCohomologyChainCoefficientMap_naturality {P P' : TopPair.{w}} (g : P ⟶ P')
    (k : Type*) [Ring k] [Linear k C] (M : C) {R R' : C} (f : R' ⟶ R) (n : ℕ) :
    TopPair.singularCohomologyMap g n ≫ P.singularCohomologyChainCoefficientMap k M f n =
      P'.singularCohomologyChainCoefficientMap k M f n ≫ TopPair.singularCohomologyMap g n := by
  have h := congrArg (fun φ ↦ (TauCeti.ChainComplex.linearYonedaFunctor k M).map φ.op)
    (((SSetPair.chainComplexFunctor C).map f).naturality (toSSetPair.map g))
  simp only [op_comp, Functor.map_comp] at h
  exact (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · n) h.symm).trans
      (HomologicalComplex.homologyMap_comp _ _ _))

/-- The change of chain coefficients commutes with the change of cochain values. -/
@[reassoc]
lemma homologyMap_linearYonedaObjMap_comp_singularCohomologyChainCoefficientMap
    (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C] {R R' M M' : C} (f : R' ⟶ R)
    (g : M ⟶ M') (n : ℕ) :
    HomologicalComplex.homologyMap ((P.singularChainComplex R).linearYonedaObjMap k g) n ≫
        P.singularCohomologyChainCoefficientMap k M' f n =
      P.singularCohomologyChainCoefficientMap k M f n ≫
        HomologicalComplex.homologyMap ((P.singularChainComplex R').linearYonedaObjMap k g) n := by
  have h := ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map k
    (((SSetPair.chainComplexFunctor C).map f).app (toSSetPair.obj P)) g
  exact (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · n) h).trans
      (HomologicalComplex.homologyMap_comp _ _ _))

variable (R k M) in
/-- An isomorphism of topological pairs `e : P ≅ P'` induces an isomorphism `Hⁿ(P') ≅ Hⁿ(P)` on
relative singular cohomology. -/
def singularCohomologyMapIso {P P' : TopPair.{w}} (e : P ≅ P') (n : ℕ) :
    P'.singularCohomology R k M n ≅ P.singularCohomology R k M n where
  hom := TopPair.singularCohomologyMap e.hom n
  inv := TopPair.singularCohomologyMap e.inv n
  hom_inv_id := by rw [← singularCohomologyMap_comp, e.inv_hom_id, singularCohomologyMap_id]
  inv_hom_id := by rw [← singularCohomologyMap_comp, e.hom_inv_id, singularCohomologyMap_id]

@[simp]
lemma singularCohomologyMapIso_hom {P P' : TopPair.{w}} (e : P ≅ P') (n : ℕ) :
    (singularCohomologyMapIso R k M e n).hom = TopPair.singularCohomologyMap e.hom n :=
  (rfl)

@[simp]
lemma singularCohomologyMapIso_inv {P P' : TopPair.{w}} (e : P ≅ P') (n : ℕ) :
    (singularCohomologyMapIso R k M e n).inv = TopPair.singularCohomologyMap e.inv n :=
  (rfl)

/-- Two maps of pairs of subspaces that agree on points induce the same map on relative singular
cohomology, up to the identifications of the pairs along equalities of the subspaces. This is the
cohomological counterpart of `TopPair.singularHomologyMap_comp_eqToHom_of_eq`. -/
lemma singularCohomologyMap_comp_eqToHom_of_eq {X Y : TopCat.{w}} {s t s₁ t₁ : Set X}
    {s' t' s₁' t₁' : Set Y} {h : s ⊆ t} {h₁ : s₁ ⊆ t₁} {h' : s' ⊆ t'} {h₁' : s₁' ⊆ t₁'}
    (hs : s = s₁) (ht : t = t₁) (hs' : s' = s₁') (ht' : t' = t₁')
    (φ : ofInclusion h ⟶ ofInclusion h') (ψ : ofInclusion h₁ ⟶ ofInclusion h₁')
    (hφψ : ∀ x : t, (Hom.fst φ x).val = (Hom.fst ψ ⟨x, ht ▸ x.property⟩).val) (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) φ n ≫
        eqToHom (congrArg (TopPair.singularCohomology · R k M n) (ofInclusion_congr h h₁ hs ht)) =
      eqToHom (congrArg (TopPair.singularCohomology · R k M n) (ofInclusion_congr h' h₁' hs' ht')) ≫
        TopPair.singularCohomologyMap ψ n := by
  subst hs ht hs' ht'
  obtain rfl : φ = ψ := hom_ext_of_fst _ (by ext x; exact Subtype.ext (hφψ x))
  simp

/-- The map induced on relative singular cohomology by a map of topological pairs is the one
induced on the relative cochains of the associated map of pairs of simplicial sets. -/
lemma singularCohomologyMap_eq {P P' : TopPair.{w}} (f : P ⟶ P') (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) f n =
      HomologicalComplex.homologyMap (SSetPair.cochainComplexMap (toSSetPair.map f)) n :=
  congrArg (HomologicalComplex.homologyMap · n) (singularCochainComplexMap_eq f)

/-- A map of topological pairs `(X, A) ⟶ (Y, B)` which induces isomorphisms `Hⁿ(Y) ≅ Hⁿ(X)` and
`Hⁿ(B) ≅ Hⁿ(A)` in every degree induces isomorphisms `Hⁿ(Y, B) ≅ Hⁿ(X, A)` in every degree. -/
lemma isIso_singularCohomologyMap_of_forall_isIso {P P' : TopPair.{w}} (f : P ⟶ P')
    (hfst : ∀ n, IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (Hom.fst f) n))
    (hsnd : ∀ n, IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (Hom.snd f) n))
    (n : ℕ) : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) f n) := by
  have : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) (toSSetPair.map f).left) :=
    (quasiIso_iff _).2 fun m ↦ (quasiIsoAt_iff_isIso_homologyMap _ m).2 (hsnd m)
  have : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) (toSSetPair.map f).right) :=
    (quasiIso_iff _).2 fun m ↦ (quasiIsoAt_iff_isIso_homologyMap _ m).2 (hfst m)
  rw [singularCohomologyMap_eq]
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).1
    ((quasiIso_iff _).1 (SSetPair.quasiIso_cochainComplexMap (toSSetPair.map f)) n)

variable (R k M)

/-- Relative singular cohomology in degree `n` as a contravariant functor from topological pairs
to `k`-modules. -/
-- `@[expose]` is mandated by the module system: without it `map` cannot be characterised at
-- all, since the statement that `map f` is `singularCohomologyMap f.unop n` only typechecks once
-- `obj` unfolds, and an exported statement may unfold only exposed definitions.
@[expose, simps]
def singularCohomologyFunctor (n : ℕ) : TopPair.{w}ᵒᵖ ⥤ ModuleCat.{v} k where
  obj P := P.unop.singularCohomology R k M n
  map f := TopPair.singularCohomologyMap f.unop n
  map_comp f g := singularCohomologyMap_comp g.unop f.unop n

variable (P) {k} in
/-- **Relative cohomology vanishes up to the degree where relative homology does**: for a
projective coefficient object `R`, if `Hⱼ(X, A; R) = 0` for `j ≤ n`, then
`Hⁿ(X, A; R, M) = 0` for every object `M`. The relative singular chains are projective, since they
are a direct summand of the singular chains of `X`, so their dual `Hom(C(X, A; R), M)` is exact
wherever they are (`ChainComplex.exactAt_linearYonedaObj_of_projective`). -/
theorem isZero_singularCohomology_of_isZero_singularHomology [Projective R] (n : ℕ)
    (h : ∀ j ≤ n, IsZero (P.singularHomology R j)) : IsZero (P.singularCohomology R k M n) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact ChainComplex.exactAt_linearYonedaObj_of_projective k _ M
    (fun i _ ↦ SSetPair.projective_chainComplex_X R (toSSetPair.obj P) i)
    (fun j hj ↦ (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 (h j hj)) le_rfl

/-- A map of pairs `f : (X, A) ⟶ (X', A')` whose map of ambient spaces factors through the
subspace `A'` induces the zero map on relative singular cohomology. -/
lemma singularCohomologyMap_eq_zero_of_fac {P P' : TopPair.{w}} (f : P ⟶ P')
    (g : P.fst ⟶ P'.snd) (hg : g ≫ P'.map = Hom.fst f) (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) f n = 0 := by
  have hzero : singularCochainComplexMap (R := R) (k := k) (M := M) f = 0 := by
    rw [singularCochainComplexMap, singularChainComplexMap_eq_zero_of_fac f R g hg, op_zero,
      Functor.map_zero]
    rfl
  rw [TopPair.singularCohomologyMap, hzero, HomologicalComplex.homologyMap_zero]

variable (P) in
/-- **A pair whose subspace is everything has no relative cohomology.** If the embedding of the
subspace of `P` is surjective, the relative singular cohomology of `P` vanishes in every degree. -/
lemma isZero_singularCohomology_of_surjective_map (hP : Function.Surjective P.map) (n : ℕ) :
    IsZero (P.singularCohomology R k M n) := by
  -- The identity of `P` factors through the subspace, so it induces zero.
  rw [IsZero.iff_id_eq_zero, ← singularCohomologyMap_id]
  exact singularCohomologyMap_eq_zero_of_fac R k M (𝟙 P)
    (TopCat.ofHom (P.liftSnd (.id _) fun x ↦ hP x)) (by ext x; exact P.map_liftSnd _ _ x) n

/-- **Excising nothing gives no relative cohomology.** If `T ⊆ X` is empty, `Hⁿ(X, X ∖ T)` vanishes
in every degree. -/
lemma isZero_singularCohomology_ofSubset_compl_of_eq_empty {X : TopCat.{w}} {T : Set X}
    (hT : T = ∅) (n : ℕ) : IsZero ((ofSubset Tᶜ).singularCohomology R k M n) :=
  isZero_singularCohomology_of_surjective_map (R := R) (k := k) (M := M) (P := ofSubset Tᶜ)
    (fun x ↦ ⟨⟨x, fun hx ↦ by rw [hT] at hx; exact hx⟩,
    -- The subspace map of `ofSubset` is `Subtype.val`, by definition.
    by rw [ofSubset_map]; rfl⟩) n

section LongExactSequence

variable (P)

/-- The cochain sequence `C*(X, A) ⟶ C*(X) ⟶ C*(A)` of a topological pair `(X, A)`: its maps are
induced by the quotient map from the chains of `X` to the relative chains of `(X, A)`, and by the
inclusion of `A` into `X`. -/
abbrev singularCochainComplexShortComplex : ShortComplex (CochainComplex (ModuleCat.{v} k) ℕ) :=
  ShortComplex.mk (X₁ := P.singularCochainComplex R k M) (X₂ := P.fst.singularCochainComplex R k M)
    (X₃ := P.snd.singularCochainComplex R k M)
    ((TauCeti.ChainComplex.linearYonedaFunctor k M).map (P.singularChainComplexπ R).op)
    (TopCat.singularCochainComplexMap P.map)
    -- The chain sequence of `P` has the chains of `P.fst` and `P.snd` as its middle and left terms
    -- by definition (`toSSetPair_obj_right`, `toSSetPair_obj_left`), so applying `Hom(-, M)` to it
    -- gives this sequence on the nose.
    ((P.singularChainComplexShortComplex R).op.map
      (TauCeti.ChainComplex.linearYonedaFunctor k M)).zero

/-- The cochain sequence of a pair is the image under `Hom(-, M)` of its singular chain
sequence. -/
lemma singularCochainComplexShortComplex_eq_map :
    P.singularCochainComplexShortComplex R k M =
      (P.singularChainComplexShortComplex R).op.map
        (TauCeti.ChainComplex.linearYonedaFunctor k M) := rfl

/-- The first map of the cochain sequence is the image under `Hom(-, M)` of the quotient map
from ambient to relative singular chains. -/
@[simp]
lemma singularCochainComplexShortComplex_f_eq :
    (P.singularCochainComplexShortComplex R k M).f =
      (TauCeti.ChainComplex.linearYonedaFunctor k M).map (P.singularChainComplexπ R).op := rfl

/-- The second map of the cochain sequence is restriction from the ambient space to the
subspace. -/
@[simp]
lemma singularCochainComplexShortComplex_g_eq :
    (P.singularCochainComplexShortComplex R k M).g =
      TopCat.singularCochainComplexMap P.map := rfl

/-- The cochain sequence `0 ⟶ C*(X, A) ⟶ C*(X) ⟶ C*(A) ⟶ 0` of a topological pair is short
exact. -/
lemma shortExact_singularCochainComplexShortComplex :
    (P.singularCochainComplexShortComplex R k M).ShortExact :=
  by
    rw [singularCochainComplexShortComplex_eq_map]
    exact TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor k M
      (P.shortExact_singularChainComplexShortComplex R)

/-- **Relative cochains are the cochains vanishing on the subspace.** A singular cochain of the
ambient space of a pair `(X, A)` comes from a relative cochain exactly when it vanishes on every
singular simplex of `X` whose image lies in `A`. -/
theorem mem_range_linearYonedaFunctor_map_singularChainComplexπ_f_iff (n : ℕ)
    (y : ((TopCat.toSSet.obj P.fst).chainComplex R).X n ⟶ M) :
    y ∈ LinearMap.range (((TauCeti.ChainComplex.linearYonedaFunctor k M).map
        (P.singularChainComplexπ R).op).f n).hom ↔
      ∀ σ : (TopCat.toSSet.obj P.fst) _⦋n⦌,
        Set.range (P.fst.toSSetObjEquiv _ σ) ⊆ Set.range P.map →
          (TopCat.toSSet.obj P.fst).ιChainComplex (R := R) σ ≫ y = 0 := by
  have hS := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
    (P.shortExact_singularCochainComplexShortComplex R k M) n
  refine (SetLike.ext_iff.1 hS.exact.moduleCat_range_eq_ker y).trans
    ((LinearMap.mem_ker (f := ModuleCat.Hom.hom _)).trans ?_)
  -- In degree `n` the restriction of cochains to the subspace is precomposition with the chain
  -- map of the inclusion.
  refine (congrArg (· = 0) (TopCat.singularCochainComplexMap_f_apply P.map n y)).to_iff.trans ?_
  have hP := P.isEmbedding_map.isInducing
  constructor
  · intro h σ hσ
    obtain ⟨τ, rfl⟩ := (hP.mem_range_toSSet_map_app_iff _ σ).2 hσ
    rw [← SSet.ι_chainComplexMap_f_assoc, h]
    exact comp_zero
  · intro h
    refine SSet.chainComplex_hom_ext fun τ ↦ ?_
    rw [SSet.ι_chainComplexMap_f_assoc]
    exact (h _ ((hP.mem_range_toSSet_map_app_iff _ _).1 ⟨τ, rfl⟩)).trans comp_zero.symm

/-- The map `Hⁿ(X, A) ⟶ Hⁿ(X)` from relative to absolute singular cohomology, induced by the
quotient map from the singular chains of `X` to the relative chains of `(X, A)`. -/
abbrev singularCohomologyπ (n : ℕ) :
    P.singularCohomology R k M n ⟶ P.fst.singularCohomology R k M n :=
  HomologicalComplex.homologyMap (P.singularCochainComplexShortComplex R k M).f n

/-- The connecting morphism `Hⁿ(A) ⟶ Hᵐ(X, A)` of the long exact sequence of a topological pair
`(X, A)`, where `n + 1 = m`. -/
abbrev singularCohomologyδ (n m : ℕ) (h : n + 1 = m := by lia) :
    P.snd.singularCohomology R k M n ⟶ P.singularCohomology R k M m :=
  (P.shortExact_singularCochainComplexShortComplex R k M).δ n m (by simpa)

@[reassoc (attr := simp), elementwise (attr := simp)]
lemma singularCohomologyπ_comp_singularCohomologyMap (n : ℕ) :
    P.singularCohomologyπ R k M n ≫ TopCat.singularCohomologyMap P.map n = 0 := by
  rw [← HomologicalComplex.homologyMap_comp, (P.singularCochainComplexShortComplex R k M).zero,
    HomologicalComplex.homologyMap_zero]

@[reassoc (attr := simp), elementwise (attr := simp)]
lemma singularCohomologyMap_comp_singularCohomologyδ (n m : ℕ) (h : n + 1 = m := by lia) :
    TopCat.singularCohomologyMap P.map n ≫ P.singularCohomologyδ R k M n m h = 0 :=
  (P.shortExact_singularCochainComplexShortComplex R k M).comp_δ n m (by simpa)

@[reassoc, elementwise]
lemma singularCohomologyδ_comp_singularCohomologyπ (n m : ℕ) (h : n + 1 = m := by lia) :
    P.singularCohomologyδ R k M n m h ≫ P.singularCohomologyπ R k M m = 0 :=
  (P.shortExact_singularCochainComplexShortComplex R k M).δ_comp n m (by simpa)

-- Only the element-wise form is `simp`: the parent is already proved by simp through Mathlib's
-- `ShortComplex.ShortExact.δ_comp`, so `elementwise (attr := simp)` would fail simpNF.
attribute [simp] singularCohomologyδ_comp_singularCohomologyπ_apply

/-- Exactness at relative cohomology: `Hⁿ(A) ⟶ Hᵐ(X, A) ⟶ Hᵐ(X)` is exact for `n + 1 = m`. -/
lemma singularCohomology_exact_relative (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _
      ((P.shortExact_singularCochainComplexShortComplex R k M).δ_comp n m (by simpa))).Exact :=
  (P.shortExact_singularCochainComplexShortComplex R k M).homology_exact₁ n m (by simpa)

/-- The map from relative to absolute zeroth singular cohomology is a monomorphism. -/
instance : Mono (P.singularCohomologyπ R k M 0) := by
  let _ : Mono (P.singularCochainComplexShortComplex R k M).f :=
    (P.shortExact_singularCochainComplexShortComplex R k M).mono_f
  let _ : Mono ((P.singularCochainComplexShortComplex R k M).f.f 0) :=
    Functor.map_mono (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) 0)
      (P.singularCochainComplexShortComplex R k M).f
  exact HomologicalComplex.mono_homologyMap_of_mono_of_not_rel
    (P.singularCochainComplexShortComplex R k M).f 0 fun i h ↦ by
      rw [ComplexShape.up_Rel] at h
      omega

/-- For a pair `(X, A)` with `A` empty, the map `Hⁿ(X, A) ⟶ Hⁿ(X)` is an isomorphism: the relative
singular chains of `(X, ∅)` are the singular chains of `X`. -/
instance isIso_singularCohomologyπ_of_isEmpty [IsEmpty P.snd] (n : ℕ) :
    IsIso (P.singularCohomologyπ R k M n) := by
  have : IsIso (P.singularChainComplexπ R) := SSetPair.isIso_chainComplexπ _ R
  have : IsIso (P.singularCochainComplexShortComplex R k M).f := by
    rw [singularCochainComplexShortComplex_f_eq]
    exact Functor.map_isIso _ _
  exact (HomologicalComplex.homologyFunctor _ _ n).map_isIso _

/-- Exactness at ambient cohomology: `Hⁿ(X, A) ⟶ Hⁿ(X) ⟶ Hⁿ(A)` is exact. -/
lemma singularCohomology_exact_space (n : ℕ) :
    (ShortComplex.mk _ _ (P.singularCohomologyπ_comp_singularCohomologyMap R k M n)).Exact :=
  (P.shortExact_singularCochainComplexShortComplex R k M).homology_exact₂ n

/-- Exactness at subspace cohomology: `Hⁿ(X) ⟶ Hⁿ(A) ⟶ Hᵐ(X, A)` is exact for `n + 1 = m`. -/
lemma singularCohomology_exact_subspace (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _ (P.singularCohomologyMap_comp_singularCohomologyδ R k M n m h)).Exact :=
  (P.shortExact_singularCochainComplexShortComplex R k M).homology_exact₃ n m (by simpa)

/-- If `Hⁿ(X, A)` and `Hⁿ⁺¹(X, A)` vanish, the inclusion of the subspace induces an isomorphism
`Hⁿ(X) ≅ Hⁿ(A)`. -/
lemma isIso_singularCohomologyMap_map_of_isZero {n : ℕ}
    (h₀ : IsZero (P.singularCohomology R k M n))
    (h₁ : IsZero (P.singularCohomology R k M (n + 1))) :
    IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) P.map n) :=
  have : Mono (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) P.map n) :=
    (P.singularCohomology_exact_space R k M n).mono_g (h₀.eq_of_src _ _)
  have : Epi (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) P.map n) :=
    (P.singularCohomology_exact_subspace R k M n (n + 1)).epi_f (h₁.eq_of_tgt _ _)
  isIso_of_mono_of_epi _

/-- **Splitting the long exact sequence of a pair.** If relative cohomology injects into the
cohomology of the ambient space of `P = (X, A)` in degrees `n` and `n + 1`, then
`0 → Hⁿ(X, A) → Hⁿ(X) → Hⁿ(A) → 0` is exact. -/
theorem shortExact_singularCohomology_of_injective {n : ℕ}
    (h : Function.Injective (P.singularCohomologyπ R k M n))
    (h' : Function.Injective (P.singularCohomologyπ R k M (n + 1))) :
    (ShortComplex.mk (P.singularCohomologyπ R k M n) (TopCat.singularCohomologyMap P.map n)
      (P.singularCohomologyπ_comp_singularCohomologyMap R k M n)).ShortExact := by
  have := (ModuleCat.mono_iff_injective _).2 h
  have := (ModuleCat.mono_iff_injective _).2 h'
  -- The connecting morphism vanishes, since it is followed by an injective map to zero.
  have hδ : P.singularCohomologyδ R k M n (n + 1) = 0 :=
    zero_of_comp_mono (P.singularCohomologyπ R k M (n + 1))
      (P.singularCohomologyδ_comp_singularCohomologyπ R k M n (n + 1))
  exact { exact := P.singularCohomology_exact_space R k M n
          mono_f := ‹_›
          epi_g := (P.singularCohomology_exact_subspace R k M n (n + 1)).epi_f hδ }

/-- **Splitting the long exact sequence of a pair by surjective restriction.** If restriction from
the ambient space of `P = (X, A)` to the subspace is surjective on cohomology in degree `n`, and in
degree `n - 1` when `n` is positive, then `0 → Hⁿ(X, A) → Hⁿ(X) → Hⁿ(A) → 0` is exact. -/
theorem shortExact_singularCohomology_of_surjective {n : ℕ}
    (h : Function.Surjective (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) P.map n))
    (h' : ∀ m, m + 1 = n →
      Function.Surjective (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) P.map m)) :
    (ShortComplex.mk (P.singularCohomologyπ R k M n) (TopCat.singularCohomologyMap P.map n)
      (P.singularCohomologyπ_comp_singularCohomologyMap R k M n)).ShortExact := by
  have hmono : Mono (P.singularCohomologyπ R k M n) := by
    cases n with
    | zero => infer_instance
    | succ m =>
      have := (ModuleCat.epi_iff_surjective _).2 (h' m rfl)
      -- The connecting morphism vanishes, since it is preceded by a surjective map to zero.
      exact (P.singularCohomology_exact_relative R k M m (m + 1)).mono_g
        (zero_of_epi_comp _ (P.singularCohomologyMap_comp_singularCohomologyδ R k M m (m + 1)))
  exact { exact := P.singularCohomology_exact_space R k M n
          mono_f := hmono
          epi_g := (ModuleCat.epi_iff_surjective _).2 h }

variable {P R k M}

/-- The morphism of cochain sequences `C*(Y, B) ⟶ C*(Y) ⟶ C*(B)` to `C*(X, A) ⟶ C*(X) ⟶ C*(A)`
induced by a map of pairs `(X, A) ⟶ (Y, B)`. -/
def singularCochainComplexShortComplexMap {P P' : TopPair.{w}} (f : P ⟶ P') :
    P'.singularCochainComplexShortComplex R k M ⟶ P.singularCochainComplexShortComplex R k M where
  τ₁ := singularCochainComplexMap f
  τ₂ := TopCat.singularCochainComplexMap (Hom.fst f)
  τ₃ := TopCat.singularCochainComplexMap (Hom.snd f)
  comm₁₂ := by
    rw [singularCochainComplexMap_eq, singularCochainComplexMap_fst_eq,
      singularCochainComplexShortComplex_f_eq]
    exact (SSetPair.cochainComplexπ_naturality _ k M (toSSetPair.map f)).symm
  comm₂₃ := by
    rw [← TopCat.singularCochainComplexMap_comp, ← TopCat.singularCochainComplexMap_comp, Hom.w]

@[simp]
lemma singularCochainComplexShortComplexMap_τ₁ {P P' : TopPair.{w}} (f : P ⟶ P') :
    (singularCochainComplexShortComplexMap (R := R) (k := k) (M := M) f).τ₁ =
      singularCochainComplexMap f := (rfl)

@[simp]
lemma singularCochainComplexShortComplexMap_τ₂ {P P' : TopPair.{w}} (f : P ⟶ P') :
    (singularCochainComplexShortComplexMap (R := R) (k := k) (M := M) f).τ₂ =
      TopCat.singularCochainComplexMap (Hom.fst f) := (rfl)

@[simp]
lemma singularCochainComplexShortComplexMap_τ₃ {P P' : TopPair.{w}} (f : P ⟶ P') :
    (singularCochainComplexShortComplexMap (R := R) (k := k) (M := M) f).τ₃ =
      TopCat.singularCochainComplexMap (Hom.snd f) := (rfl)

/-- On cohomology, the ambient component of the morphism of cochain sequences induced by a map of
pairs `f` is the singular cohomology map of `Hom.fst f`. -/
lemma homologyMap_singularCochainComplexShortComplexMap_τ₂ {P P' : TopPair.{w}} (f : P ⟶ P')
    (n : ℕ) :
    HomologicalComplex.homologyMap
        (singularCochainComplexShortComplexMap (R := R) (k := k) (M := M) f).τ₂ n =
      TopCat.singularCohomologyMap (Hom.fst f) n := by
  rw [singularCochainComplexShortComplexMap_τ₂]

/-- On cohomology, the subspace component of the morphism of cochain sequences induced by a map of
pairs `f` is the singular cohomology map of `Hom.snd f`. -/
lemma homologyMap_singularCochainComplexShortComplexMap_τ₃ {P P' : TopPair.{w}} (f : P ⟶ P')
    (n : ℕ) :
    HomologicalComplex.homologyMap
        (singularCochainComplexShortComplexMap (R := R) (k := k) (M := M) f).τ₃ n =
      TopCat.singularCohomologyMap (Hom.snd f) n := by
  rw [singularCochainComplexShortComplexMap_τ₃]

/-- The map from relative to absolute cohomology is natural in the pair. -/
@[reassoc]
lemma singularCohomologyπ_naturality {P P' : TopPair.{w}} (f : P ⟶ P') (n : ℕ) :
    P'.singularCohomologyπ R k M n ≫ TopCat.singularCohomologyMap (Hom.fst f) n =
      TopPair.singularCohomologyMap f n ≫ P.singularCohomologyπ R k M n :=
  (HomologicalComplex.homologyMap_comp _ _ n).symm.trans <|
    (congrArg (HomologicalComplex.homologyMap · n)
      (singularCochainComplexShortComplexMap (R := R) (k := k) (M := M) f).comm₁₂).symm.trans
        (HomologicalComplex.homologyMap_comp _ _ n)

/-- The change of chain coefficients commutes with the map `Hⁿ(X, A) ⟶ Hⁿ(X)` to absolute
cohomology. -/
@[reassoc]
lemma singularCohomologyπ_comp_singularCohomologyChainCoefficientMap (P : TopPair.{w})
    (k : Type*) [Ring k] [Linear k C] (M : C) {R R' : C} (f : R' ⟶ R) (n : ℕ) :
    P.singularCohomologyπ R k M n ≫ P.fst.singularCohomologyChainCoefficientMap k M f n =
      P.singularCohomologyChainCoefficientMap k M f n ≫ P.singularCohomologyπ R' k M n := by
  have h := congrArg (fun φ ↦ (TauCeti.ChainComplex.linearYonedaFunctor k M).map φ.op)
    (NatTrans.congr_app ((SSetPair.chainComplexFunctorπ C).naturality f) (toSSetPair.obj P))
  simp only [NatTrans.comp_app, op_comp, Functor.map_comp] at h
  exact (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · n) h).trans
      (HomologicalComplex.homologyMap_comp _ _ _))

/-- Changing cochain values by `g` commutes with the map `Hⁿ(X, A) ⟶ Hⁿ(X)` to absolute
cohomology. -/
@[reassoc]
lemma singularCohomologyπ_comp_homologyMap_linearYonedaObjMap (P : TopPair.{w}) (k : Type*)
    [Ring k] [Linear k C] {R N : C} (M : C) (g : M ⟶ N) (n : ℕ) :
    P.singularCohomologyπ R k M n ≫ HomologicalComplex.homologyMap
        (((TopCat.toSSet.obj P.fst).chainComplex R).linearYonedaObjMap k g) n =
      HomologicalComplex.homologyMap ((P.singularChainComplex R).linearYonedaObjMap k g) n ≫
        P.singularCohomologyπ R k N n :=
  (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · n)
      (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map k
        (P.singularChainComplexπ R) g).symm).trans (HomologicalComplex.homologyMap_comp _ _ _))

/-- The image in absolute cohomology of a class pulled back along the map of pairs induced by a
continuous map `g : X ⟶ Y` carrying `B` into `A` is the pull-back along `g` of its image. -/
lemma singularCohomologyπ_singularCohomologyMap_ofSubsetMap {X Y : TopCat.{w}} {A : Set Y}
    {B : Set X} (g : X ⟶ Y) (hg : Set.MapsTo g B A) (n : ℕ)
    (x : (ofSubset A).singularCohomology R k M n) :
    (ofSubset B).singularCohomologyπ R k M n
        (TopPair.singularCohomologyMap (ofSubsetMap g hg) n x) =
      TopCat.singularCohomologyMap g n ((ofSubset A).singularCohomologyπ R k M n x) := by
  have h := ConcreteCategory.congr_hom (singularCohomologyπ_naturality (R := R) (k := k)
    (M := M) (ofSubsetMap g hg) n) x
  rw [ofSubsetMap_fst] at h
  simp only [ConcreteCategory.comp_apply] at h
  exact h.symm

/-- The connecting morphism of the long exact sequence of a topological pair is natural: for a
map of pairs `f : (X, A) ⟶ (Y, B)`, following `Hⁿ(B) ⟶ Hᵐ(Y, B)` by the map induced by `f` on
relative cohomology agrees with following the map induced by `f` on `Hⁿ(B)` by
`Hⁿ(A) ⟶ Hᵐ(X, A)`. -/
@[reassoc]
lemma singularCohomologyδ_naturality {P P' : TopPair.{w}} (f : P ⟶ P') (n m : ℕ)
    (h : n + 1 = m := by lia) :
    P'.singularCohomologyδ R k M n m h ≫ TopPair.singularCohomologyMap f m =
      TopCat.singularCohomologyMap (Hom.snd f) n ≫ P.singularCohomologyδ R k M n m h :=
  HomologicalComplex.HomologySequence.δ_naturality (singularCochainComplexShortComplexMap f)
    (P'.shortExact_singularCochainComplexShortComplex R k M)
    (P.shortExact_singularCochainComplexShortComplex R k M) n m (by simpa)

/-- For subsets `S' ⊆ S` of `X`, the map `Hⁿ(X, S) ⟶ Hⁿ(X)` factors through `Hⁿ(X, S') ⟶ Hⁿ(X)`,
via the map induced by the identity of `X` as a map of pairs `(X, S') ⟶ (X, S)`. -/
@[reassoc]
lemma singularCohomologyMap_ofSubsetMap_id_comp_singularCohomologyπ {X : TopCat.{w}}
    {S S' : Set X} (h : Set.MapsTo (𝟙 X) S' S) (n : ℕ) :
    TopPair.singularCohomologyMap (ofSubsetMap (𝟙 X) h) n ≫
        (ofSubset S').singularCohomologyπ R k M n =
      (ofSubset S).singularCohomologyπ R k M n := by
  have hid : TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (Hom.fst (ofSubsetMap (𝟙 X) h)) n = 𝟙 _ := by
    rw [ofSubsetMap_fst]
    exact TopCat.singularCohomologyMap_id X n
  rw [← singularCohomologyπ_naturality, hid]
  exact Category.comp_id _

/-- The map `Hⁿ(X, X) ⟶ Hⁿ(X)` vanishes: it is killed by the restriction `Hⁿ(X) ⟶ Hⁿ(X)` along
the inclusion of the subspace `X`, which is a split monomorphism. -/
lemma singularCohomologyπ_ofSubset_univ (X : TopCat.{w}) (n : ℕ) :
    (ofSubset (Set.univ : Set X)).singularCohomologyπ R k M n = 0 := by
  let P := ofSubset (Set.univ : Set X)
  let r : P.fst ⟶ P.snd := TopCat.ofHom ⟨fun x ↦ ⟨x, Set.mem_univ x⟩, by fun_prop⟩
  have hr : r ≫ P.map = 𝟙 P.fst := TopCat.ext fun _ ↦ rfl
  have : Mono (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) P.map n) := by
    refine SplitMono.mono ⟨TopCat.singularCohomologyMap r n, ?_⟩
    rw [← TopCat.singularCohomologyMap_comp, hr, TopCat.singularCohomologyMap_id]
  rw [← cancel_mono (TopCat.singularCohomologyMap P.map n),
    singularCohomologyπ_comp_singularCohomologyMap, zero_comp]

/-- A class of `Hⁿ(X)` coming from `Hⁿ(X, S)` comes from `Hⁿ(X, S')` for every `S' ⊆ S`. -/
lemma mem_range_singularCohomologyπ_of_subset {X : TopCat.{w}} {S S' : Set X} (h : S' ⊆ S)
    {n : ℕ} {x : X.singularCohomology R k M n}
    (hx : x ∈ Set.range ((ofSubset S).singularCohomologyπ R k M n)) :
    x ∈ Set.range ((ofSubset S').singularCohomologyπ R k M n) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨_, ConcreteCategory.congr_hom
    (singularCohomologyMap_ofSubsetMap_id_comp_singularCohomologyπ (R := R) (k := k) (M := M)
      (fun _ hx ↦ h hx) n) a⟩

/-- A class of `Hⁿ(X)` coming from `Hⁿ(X, S)` with `S = X` vanishes. -/
lemma eq_zero_of_mem_range_singularCohomologyπ_ofSubset_univ {X : TopCat.{w}} {S : Set X}
    (hS : S = Set.univ) {n : ℕ} {x : X.singularCohomology R k M n}
    (hx : x ∈ Set.range ((ofSubset S).singularCohomologyπ R k M n)) : x = 0 := by
  subst hS
  obtain ⟨a, rfl⟩ := hx
  exact ConcreteCategory.congr_hom (singularCohomologyπ_ofSubset_univ X n) a

end LongExactSequence

end TopPair

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  (k : Type*) [Ring k] [Linear k C] (M : C) {X : TopCat.{w}}

/-- The restriction `Hⁿ(X, X ∖ S) ⟶ Hⁿ(X, X ∖ T)` for `S ⊆ T`, induced by the identity of `X`. -/
abbrev singularCohomologyComplRestrict {S T : Set X} (h : S ⊆ T) (n : ℕ) :
    (TopPair.ofSubset Sᶜ).singularCohomology R k M n ⟶
      (TopPair.ofSubset Tᶜ).singularCohomology R k M n :=
  TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_compl h)) n

variable {R k M}

/-- Restricting from the complement of `S` to the complement of `T`, then to the complement of
`Q`, is restricting from the complement of `S` to the complement of `Q`. -/
@[simp]
lemma singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict {S T Q : Set X}
    (h : S ⊆ T) (h' : T ⊆ Q) (n : ℕ) (a : (TopPair.ofSubset Sᶜ).singularCohomology R k M n) :
    singularCohomologyComplRestrict R k M h' n (singularCohomologyComplRestrict R k M h n a) =
      singularCohomologyComplRestrict R k M (h.trans h') n a := by
  rw [← TopPair.singularCohomologyMap_comp_apply,
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (mapsTo_id_compl (h.trans h'))
      (Category.id_comp _)]

/-- Restricting from the complement of `S` to the complement of `S` is the identity. -/
@[simp]
lemma singularCohomologyComplRestrict_self_apply {S : Set X} (h : S ⊆ S) (n : ℕ)
    (a : (TopPair.ofSubset Sᶜ).singularCohomology R k M n) :
    singularCohomologyComplRestrict R k M h n a = a := by
  dsimp only [singularCohomologyComplRestrict]
  rw [TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id, ConcreteCategory.id_apply]

/-- Restricting from the complement of `S` to the complement of `T` commutes with the maps to
`Hⁿ(X)`. -/
@[simp]
lemma singularCohomologyπ_singularCohomologyComplRestrict_apply {S T : Set X} (h : S ⊆ T)
    (n : ℕ) (a : (TopPair.ofSubset Sᶜ).singularCohomology R k M n) :
    (TopPair.ofSubset Tᶜ).singularCohomologyπ R k M n
        (singularCohomologyComplRestrict R k M h n a) =
      (TopPair.ofSubset Sᶜ).singularCohomologyπ R k M n a := by
  rw [← ConcreteCategory.comp_apply,
    TopPair.singularCohomologyMap_ofSubsetMap_id_comp_singularCohomologyπ]

variable (R k M) in
/-- **Restriction between supports through a square of isomorphisms.** Let `g : P ⟶ X`, with
`A ⊆ A'` in `P` and `S ⊆ T` in `X`, carry `A` off `T` and `A'` off `S`. If the maps
`Hⁿ(X, X ∖ T) ⟶ Hⁿ(P, A)` and `Hⁿ(X, X ∖ S) ⟶ Hⁿ(P, A')` induced by `g` and the restriction
`Hⁿ(P, A') ⟶ Hⁿ(P, A)` are isomorphisms, then so is the restriction
`Hⁿ(X, X ∖ S) ⟶ Hⁿ(X, X ∖ T)`, since both composites `Hⁿ(X, X ∖ S) ⟶ Hⁿ(P, A)` of the square are
induced by `g`. The maps induced by `g` are typically isomorphisms by excision along an open
embedding (`TopPair.isIso_singularCohomologyMap_ofSubsetMap_of_isOpenEmbedding`), as for a tube
about a closed set. -/
lemma isIso_singularCohomologyComplRestrict_of_isIso_ofSubsetMap {S T : Set X} {P : TopCat.{w}}
    (g : P ⟶ X) {A A' : Set P} (hA : A ⊆ A') (hST : S ⊆ T) (hgA : Set.MapsTo g A Tᶜ)
    (hgA' : Set.MapsTo g A' Sᶜ) (n : ℕ)
    (hT : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap g hgA) n))
    (hS : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap g hgA') n))
    (hAA' : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap (𝟙 P) hA) n)) :
    IsIso (singularCohomologyComplRestrict R k M hST n) := by
  have hsq := congrArg (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) · n)
    ((TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (g := 𝟙 P) hA hgA' (hgA'.mono_left hA)
        (Category.id_comp g)).trans
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (g := g) (g' := 𝟙 X) hgA
        (mapsTo_id_compl hST) (hgA'.mono_left hA) (Category.comp_id g)).symm)
  simp only [TopPair.singularCohomologyMap_comp] at hsq
  have : IsIso (singularCohomologyComplRestrict R k M hST n ≫
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap g hgA) n) := by
    rw [singularCohomologyComplRestrict, ← hsq]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (TopPair.singularCohomologyMap (TopPair.ofSubsetMap g hgA) n)

end TopCat

section relativeComparison

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex CochainComplex
open CochainComplex.mappingCocone

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (P : TopPair.{w}) (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- The cochain short complex of a pair extended to integer degrees. -/
abbrev singularCochainComplexShortComplexInt : ShortComplex (CochainComplex (ModuleCat.{v} k) ℤ) :=
  (P.singularCochainComplexShortComplex R k M).map
    (ComplexShape.embeddingUpNat.extendFunctor _)

/-- The extended cochain short complex of a pair is short exact. -/
lemma shortExact_singularCochainComplexShortComplexInt :
    (P.singularCochainComplexShortComplexInt R k M).ShortExact :=
  (P.shortExact_singularCochainComplexShortComplex R k M).extend _

/-- The inclusion of relative cochains into the mapping cocone of restriction. -/
def singularCochainToMappingCocone :
    (P.singularCochainComplexShortComplexInt R k M).X₁ ⟶
      mappingCocone (P.singularCochainComplexShortComplexInt R k M).g :=
  lift _ (P.singularCochainComplexShortComplexInt R k M).f 0 (by
    rw [(P.singularCochainComplexShortComplexInt R k M).zero]
    simp)

/-- Relative cochains and the mapping cocone of restriction have the same cohomology. -/
instance quasiIso_singularCochainToMappingCocone :
    QuasiIso (P.singularCochainToMappingCocone R k M) :=
  quasiIso_lift_of_shortExact (P.shortExact_singularCochainComplexShortComplexInt R k M)

/-- The first projection is the inclusion into ambient cochains. -/
@[reassoc (attr := simp)]
lemma singularCochainToMappingCocone_fst :
    P.singularCochainToMappingCocone R k M ≫
      mappingCocone.fst (extendMap (TopCat.singularCochainComplexMap P.map)
        ComplexShape.embeddingUpNat) =
      (P.singularCochainComplexShortComplexInt R k M).f :=
  lift_fst _ _ _ _

/-- The second projection of the relative comparison vanishes. -/
@[simp]
lemma singularCochainToMappingCocone_f_snd_v (p q : ℤ) (hpq : p + -1 = q) :
    (P.singularCochainToMappingCocone R k M).f p ≫
      (mappingCocone.snd (extendMap (TopCat.singularCochainComplexMap P.map)
        ComplexShape.embeddingUpNat)).v p q hpq = 0 := by
  erw [singularCochainToMappingCocone, lift_f_snd_v]
  rfl

/-- The comparison carries the connecting map of the pair to the mapping-cocone boundary. -/
@[reassoc]
lemma δ_comp_homologyMap_singularCochainToMappingCocone (n m : ℤ) (h : n + 1 = m) :
    (P.shortExact_singularCochainComplexShortComplexInt R k M).δ n m h ≫
        homologyMap (P.singularCochainToMappingCocone R k M) m =
      (homologyFunctor (ModuleCat.{v} k) (ComplexShape.up ℤ) 0).shiftMap
        (triangle (P.singularCochainComplexShortComplexInt R k M).g).mor₃ n m (by omega) :=
  δ_comp_homologyMap_lift (P.shortExact_singularCochainComplexShortComplexInt R k M) n m h

variable {P} {Q : TopPair.{w}}

/-- A map of pairs induces a map of the extended cochain short complexes. -/
def singularCochainComplexShortComplexIntMap (f : P ⟶ Q) :
    Q.singularCochainComplexShortComplexInt R k M ⟶
      P.singularCochainComplexShortComplexInt R k M :=
  (ComplexShape.embeddingUpNat.extendFunctor _).mapShortComplex.map
    (singularCochainComplexShortComplexMap (R := R) (k := k) (M := M) f)

@[simp]
lemma singularCochainComplexShortComplexIntMap_τ₁ (f : P ⟶ Q) :
    (singularCochainComplexShortComplexIntMap R k M f).τ₁ =
      extendMap (singularCochainComplexMap f) ComplexShape.embeddingUpNat := (rfl)

@[simp]
lemma singularCochainComplexShortComplexIntMap_τ₂ (f : P ⟶ Q) :
    (singularCochainComplexShortComplexIntMap R k M f).τ₂ =
      extendMap (TopCat.singularCochainComplexMap (Hom.fst f)) ComplexShape.embeddingUpNat := (rfl)

@[simp]
lemma singularCochainComplexShortComplexIntMap_τ₃ (f : P ⟶ Q) :
    (singularCochainComplexShortComplexIntMap R k M f).τ₃ =
      extendMap (TopCat.singularCochainComplexMap (Hom.snd f)) ComplexShape.embeddingUpNat := (rfl)

/-- The comparison to the mapping cocone is natural in maps of pairs. -/
@[reassoc]
lemma singularCochainToMappingCocone_naturality (f : P ⟶ Q) :
    Q.singularCochainToMappingCocone R k M ≫
        mappingCocone.map (Q.singularCochainComplexShortComplexInt R k M).g
          (P.singularCochainComplexShortComplexInt R k M).g
          (singularCochainComplexShortComplexIntMap R k M f).τ₂
          (singularCochainComplexShortComplexIntMap R k M f).τ₃
          (singularCochainComplexShortComplexIntMap R k M f).comm₂₃.symm =
      (singularCochainComplexShortComplexIntMap R k M f).τ₁ ≫
        P.singularCochainToMappingCocone R k M := by
  let a := singularCochainComplexShortComplexIntMap R k M f
  exact lift_comp_map (Q.singularCochainComplexShortComplexInt R k M).g
    (P.singularCochainComplexShortComplexInt R k M).g a.τ₂ a.τ₃ a.comm₂₃.symm
    (Q.singularCochainComplexShortComplexInt R k M).f
    (P.singularCochainComplexShortComplexInt R k M).f
    a.τ₁ a.comm₁₂.symm 0 0 (by simp) _ _

variable (P)

/-- Singular cohomology of a pair is the homology of the mapping cocone of restriction. -/
def singularCohomologyIsoMappingCoconeHomology (n : ℕ) :
    P.singularCohomology R k M n ≅
      (mappingCocone (P.singularCochainComplexShortComplexInt R k M).g).homology (n : ℤ) := by
  exact ((P.singularCochainComplex R k M).extendHomologyIso
    ComplexShape.embeddingUpNat (show _ = (n : ℤ) from rfl)).symm ≪≫
      asIso (homologyMap (P.singularCochainToMappingCocone R k M) (n : ℤ))

/-- The cohomology comparison is induced by the relative cochain comparison. -/
lemma singularCohomologyIsoMappingCoconeHomology_hom (n : ℕ) :
    (P.singularCohomologyIsoMappingCoconeHomology R k M n).hom =
      ((P.singularCochainComplex R k M).extendHomologyIso
        ComplexShape.embeddingUpNat (show _ = (n : ℤ) from rfl)).inv ≫
        homologyMap (P.singularCochainToMappingCocone R k M) (n : ℤ) := (rfl)

/-- Projection to ambient cochains agrees with the forgetful map on cohomology. -/
@[reassoc]
lemma singularCohomologyIsoMappingCoconeHomology_hom_comp_homologyMap_fst (n : ℕ) :
    (P.singularCohomologyIsoMappingCoconeHomology R k M n).hom ≫
        homologyMap (mappingCocone.fst (P.singularCochainComplexShortComplexInt R k M).g) (n : ℤ) =
      P.singularCohomologyπ R k M n ≫
        ((P.fst.singularCochainComplex R k M).extendHomologyIso
          ComplexShape.embeddingUpNat (show _ = (n : ℤ) from rfl)).inv := by
  erw [singularCohomologyIsoMappingCoconeHomology_hom, Category.assoc, ← homologyMap_comp,
    singularCochainToMappingCocone_fst]
  let e := (P.fst.singularCochainComplex R k M).extendHomologyIso
    ComplexShape.embeddingUpNat (show _ = (n : ℤ) from rfl)
  apply (cancel_mono e.hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, e]
  -- The map of the extended short complex is the extension of its first arrow.
  change _ ≫ homologyMap (extendMap (P.singularCochainComplexShortComplex R k M).f
    ComplexShape.embeddingUpNat) (n : ℤ) ≫ _ = _
  rw [extendHomologyIso_hom_naturality, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The cohomology comparison is natural in maps of pairs. -/
@[reassoc]
lemma singularCohomologyIsoMappingCoconeHomology_naturality (f : P ⟶ Q) (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) f n ≫
        (P.singularCohomologyIsoMappingCoconeHomology R k M n).hom =
      (Q.singularCohomologyIsoMappingCoconeHomology R k M n).hom ≫
        homologyMap (mappingCocone.map _ _
          (singularCochainComplexShortComplexIntMap R k M f).τ₂
          (singularCochainComplexShortComplexIntMap R k M f).τ₃
          (singularCochainComplexShortComplexIntMap R k M f).comm₂₃.symm) (n : ℤ) := by
  let eP := (P.singularCochainComplex R k M).extendHomologyIso
    ComplexShape.embeddingUpNat (show _ = (n : ℤ) from rfl)
  let eQ := (Q.singularCochainComplex R k M).extendHomologyIso
    ComplexShape.embeddingUpNat (show _ = (n : ℤ) from rfl)
  have he : TopPair.singularCohomologyMap (R := R) (k := k) (M := M) f n ≫ eP.inv =
      eQ.inv ≫ homologyMap
        (singularCochainComplexShortComplexIntMap R k M f).τ₁ (n : ℤ) := by
    apply (Iso.eq_inv_comp eQ).2
    rw [← Category.assoc, ← extendHomologyIso_hom_naturality, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    rfl
  have h := congrArg (fun t ↦ homologyMap t (n : ℤ))
    (singularCochainToMappingCocone_naturality R k M f)
  simp only [homologyMap_comp] at h
  rw [singularCohomologyIsoMappingCoconeHomology_hom,
    singularCohomologyIsoMappingCoconeHomology_hom, ← Category.assoc, he]
  simp only [Category.assoc]
  exact congrArg (eQ.inv ≫ ·) h.symm

/-- The cohomology isomorphism carries the singular connecting map to the triangle boundary. -/
@[reassoc]
lemma singularCohomologyδ_comp_singularCohomologyIsoMappingCoconeHomology_hom
    (n m : ℕ) (h : n + 1 = m) :
    P.singularCohomologyδ R k M n m h ≫
        (P.singularCohomologyIsoMappingCoconeHomology R k M m).hom =
      ((P.snd.singularCochainComplex R k M).extendHomologyIso
        ComplexShape.embeddingUpNat (show _ = (n : ℤ) from rfl)).inv ≫
        (homologyFunctor (ModuleCat.{v} k) (ComplexShape.up ℤ) 0).shiftMap
          (triangle (P.singularCochainComplexShortComplexInt R k M).g).mor₃
          (n : ℤ) (m : ℤ) (by omega) := by
  subst m
  let hS := P.shortExact_singularCochainComplexShortComplex R k M
  have hd := hS.extend_δ_comp_extendHomologyIso_hom ComplexShape.embeddingUpNat
    (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl)
    (show _ = (n : ℤ) from rfl) (show _ = ((n + 1 : ℕ) : ℤ) from rfl) (by simp)
  let e₁ := (P.singularCochainComplex R k M).extendHomologyIso
    ComplexShape.embeddingUpNat (show _ = ((n + 1 : ℕ) : ℤ) from rfl)
  let e₃ := (P.snd.singularCochainComplex R k M).extendHomologyIso
    ComplexShape.embeddingUpNat (show _ = (n : ℤ) from rfl)
  have hd' : P.singularCohomologyδ R k M n (n + 1) ≫ e₁.inv =
      e₃.inv ≫ (hS.extend ComplexShape.embeddingUpNat).δ (n : ℤ) ((n + 1 : ℕ) : ℤ) (by simp) := by
    apply (Iso.eq_inv_comp e₃).2
    -- The extended short-complex components reduce to the extended cochain complexes.
    rw [← Category.assoc, ← hd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [singularCohomologyIsoMappingCoconeHomology_hom, ← Category.assoc, hd', Category.assoc,
    P.δ_comp_homologyMap_singularCochainToMappingCocone]

end TopPair

end

end relativeComparison
