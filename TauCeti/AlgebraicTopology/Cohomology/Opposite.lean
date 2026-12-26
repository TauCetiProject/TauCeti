/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-!
# The opposite of the singular cochain complex

The total complexes of first-quadrant bicomplexes and their spectral sequences are developed for
homological differentials. To apply them to singular cochains, this file regards the singular
cochain complex of a space as a chain complex in the opposite of the category of modules. This
gives a covariant functor from spaces to chain complexes, whose homology is the opposite of singular
cohomology, and which sends homotopy equivalences to quasi-isomorphisms.

## Main definitions and results

* `TauCeti.singularCochainComplexOpFunctor`: the opposite of the singular cochain complex, as a
  functor.
* `TauCeti.cochainsOp`: the opposite of the module of cochains on a set, as a functor.
* `TauCeti.singularCochainComplexOpFunctorValueMap`, `TauCeti.cochainsOpValueMap`: the natural
  transformations of these functors induced by a morphism of values of cochains.
* `TopCat.singularCochainComplex_op_d`: the differential of the opposite singular cochain complex
  is the alternating sum of the maps of cochains induced by the faces.
* `TauCeti.singularCochainComplexOpFunctorHomologyIso`: its homology is the opposite of singular
  cohomology, compatibly with morphisms of values
  (`TauCeti.homologyMap_singularCochainComplexOpFunctorValueMap_app_comp_homologyOp_hom`).
* `ContinuousMap.HomotopyEquiv.quasiIso_singularCochainComplexOpFunctor_map`: a homotopy
  equivalence induces a quasi-isomorphism.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite

open scoped Simplicial

universe w v u

namespace TauCeti

section Preadditive

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- The functor sending a set `S` to the opposite of the module of cochains on `S`, that is, of
morphisms to `M` from the coproduct of copies of `R` indexed by `S`. -/
abbrev cochainsOp : Type w ⥤ (ModuleCat.{v} k)ᵒᵖ :=
  sigmaConst.obj R ⋙ ((linearYoneda k C).obj M).rightOp

variable {M} {M' : C}

/-- A morphism `ψ : M ⟶ M'` of values induces a map from the opposite of the cochains with values in
`M'` to the opposite of those with values in `M`: the opposite of postcomposition with `ψ`. -/
abbrev cochainsOpValueMap (ψ : M ⟶ M') : cochainsOp R k M' ⟶ cochainsOp R k M :=
  Functor.whiskerLeft (sigmaConst.obj R) (NatTrans.rightOp ((linearYoneda k C).map ψ))

end Preadditive

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- The functor sending a space to the opposite of its singular cochain complex, a chain complex in
the opposite of the category of modules. -/
@[expose, simps]
def singularCochainComplexOpFunctor : TopCat.{w} ⥤ ChainComplex (ModuleCat.{v} k)ᵒᵖ ℕ where
  obj X := (X.singularCochainComplex R k M).op
  map f := (HomologicalComplex.opFunctor _ (ComplexShape.up ℕ)).map
    (TopCat.singularCochainComplexMap f).op

/-- In degree `n`, the map of opposite singular cochain complexes induced by a continuous map is the
map of cochains induced by the map of sets of singular `n`-simplices. -/
lemma singularCochainComplexOpFunctor_map_f {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ) :
    ((singularCochainComplexOpFunctor R k M).map f).f n =
      (cochainsOp R k M).map ((TopCat.toSSet.map f).app (op ⦋n⦌)) :=
  (rfl)

/-- The homology of the opposite singular cochain complex is the opposite of singular cohomology,
naturally in the space. -/
def singularCochainComplexOpFunctorHomologyIso (n : ℕ) :
    singularCochainComplexOpFunctor R k M ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{v} k)ᵒᵖ (ComplexShape.down ℕ) n ≅
      (singularCohomologyFunctor R k M n).rightOp :=
  NatIso.ofComponents (fun X ↦ (X.singularCochainComplex R k M).homologyOp n)
    fun f ↦ HomologicalComplex.homologyOp_hom_naturality (TopCat.singularCochainComplexMap f) n

@[simp]
lemma singularCochainComplexOpFunctorHomologyIso_hom_app (X : TopCat.{w}) (n : ℕ) :
    (singularCochainComplexOpFunctorHomologyIso R k M n).hom.app X =
      ((X.singularCochainComplex R k M).homologyOp n).hom :=
  (rfl)

variable {M} {M' M'' : C}

/-- A morphism `ψ : M ⟶ M'` of values of cochains induces a map from the opposite singular cochain
complex with values in `M'` to the one with values in `M`, natural in the space: the opposite of
postcomposition of cochains with `ψ`. -/
def singularCochainComplexOpFunctorValueMap (ψ : M ⟶ M') :
    singularCochainComplexOpFunctor.{w} R k M' ⟶ singularCochainComplexOpFunctor R k M where
  app X := (HomologicalComplex.opFunctor _ (ComplexShape.up ℕ)).map
    (((TopCat.toSSet.obj X).chainComplex R).linearYonedaObjMap k ψ).op
  naturality X Y f := by
    -- the opposites of the two composites of the change of values with the restriction along `f`
    have h := ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map k
      (SSet.chainComplexMap (TopCat.toSSet.map f) R) ψ
    exact ((Functor.map_comp _ _ _).symm.trans
      (congrArg (fun φ ↦ (HomologicalComplex.opFunctor _ (ComplexShape.up ℕ)).map φ.op) h)).trans
      (Functor.map_comp _ _ _)

/-- On a space `X`, the change of values is the opposite of postcomposition of singular cochains
of `X`. -/
@[simp]
lemma singularCochainComplexOpFunctorValueMap_app (ψ : M ⟶ M') (X : TopCat.{w}) :
    (singularCochainComplexOpFunctorValueMap R k ψ).app X =
      (HomologicalComplex.opFunctor _ (ComplexShape.up ℕ)).map
        (((TopCat.toSSet.obj X).chainComplex R).linearYonedaObjMap k ψ).op :=
  (rfl)

/-- In degree `n`, the change of values of the opposite singular cochain complex is that of the
cochains on the set of singular `n`-simplices. -/
lemma singularCochainComplexOpFunctorValueMap_app_f (ψ : M ⟶ M') (X : TopCat.{w}) (n : ℕ) :
    ((singularCochainComplexOpFunctorValueMap R k ψ).app X).f n =
      (cochainsOpValueMap R k ψ).app ((TopCat.toSSet.obj X) _⦋n⦌) := by
  rw [singularCochainComplexOpFunctorValueMap_app]
  refine Quiver.Hom.unop_inj (ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_))
  -- The singular `n`-chains are by definition the coproduct `sigmaConst.obj R` of the set of
  -- singular `n`-simplices, so both sides are maps of the same module of cochains. The left side is
  -- the degree `n` part of `linearYonedaObjMap`, which `HomologicalComplex.opFunctor` leaves
  -- unchanged up to `op`, and it sends `a` to `a ≫ ψ` by `linearYonedaObjMap_f_hom_apply`. The
  -- right side is the component of `(linearYoneda k C).map ψ`, which is by definition `a ↦ a ≫ ψ`.
  exact ChainComplex.linearYonedaObjMap_f_hom_apply k ((TopCat.toSSet.obj X).chainComplex R) ψ n a

/-- The identity of the values induces the identity. -/
@[simp]
lemma singularCochainComplexOpFunctorValueMap_id :
    singularCochainComplexOpFunctorValueMap.{w} R k (𝟙 M) = 𝟙 _ := by
  ext X : 2
  rw [singularCochainComplexOpFunctorValueMap_app, ChainComplex.linearYonedaObjMap_id, op_id]
  exact CategoryTheory.Functor.map_id _ _

/-- The changes of values compose, contravariantly. -/
@[reassoc]
lemma singularCochainComplexOpFunctorValueMap_comp (ψ : M ⟶ M') (ψ' : M' ⟶ M'') :
    singularCochainComplexOpFunctorValueMap.{w} R k (ψ ≫ ψ') =
      singularCochainComplexOpFunctorValueMap R k ψ' ≫
        singularCochainComplexOpFunctorValueMap R k ψ := by
  ext X : 2
  rw [NatTrans.comp_app, singularCochainComplexOpFunctorValueMap_app,
    singularCochainComplexOpFunctorValueMap_app, singularCochainComplexOpFunctorValueMap_app,
    ChainComplex.linearYonedaObjMap_comp, op_comp]
  exact Functor.map_comp _ _ _

/-- On the homology of the opposite singular cochain complexes, the change of values is the opposite
of the change of values on singular cohomology. -/
@[reassoc]
lemma homologyMap_singularCochainComplexOpFunctorValueMap_app_comp_homologyOp_hom (ψ : M ⟶ M')
    (X : TopCat.{w}) (n : ℕ) :
    HomologicalComplex.homologyMap ((singularCochainComplexOpFunctorValueMap R k ψ).app X) n ≫
        ((X.singularCochainComplex R k M).homologyOp n).hom =
      ((X.singularCochainComplex R k M').homologyOp n).hom ≫
        (X.singularCohomologyValueMap (R := R) k ψ n).op := by
  rw [singularCochainComplexOpFunctorValueMap_app]
  exact HomologicalComplex.homologyOp_hom_naturality
    (((TopCat.toSSet.obj X).chainComplex R).linearYonedaObjMap k ψ) n

end TauCeti

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- The differential of the opposite singular cochain complex is the alternating sum of the maps of
cochains induced by the faces. -/
lemma singularCochainComplex_op_d (X : TopCat.{w}) (n : ℕ) :
    (X.singularCochainComplex R k M).op.d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (TauCeti.cochainsOp R k M).map ((toSSet.obj X).δ i) := by
  -- the differential is by definition the one induced by that of the singular chain complex
  refine (congrArg ((linearYoneda k C).obj M).rightOp.map
    (alternatingFaceMapComplex_obj_d _ n)).trans ?_
  rw [AlternatingFaceMapComplex.objD, Functor.map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Functor.map_zsmul _

end TopCat

namespace ContinuousMap.HomotopyEquiv

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- A homotopy equivalence induces a quasi-isomorphism of opposite singular cochain complexes. -/
lemma quasiIso_singularCochainComplexOpFunctor_map {X Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    QuasiIso ((TauCeti.singularCochainComplexOpFunctor R k M).map (TopCat.ofHom e.toFun)) := by
  have (n : ℕ) : IsIso (HomologicalComplex.homologyMap
      (TopCat.singularCochainComplexMap (R := R) (k := k) (M := M) (TopCat.ofHom e.toFun)) n) :=
    e.isIso_singularCohomologyMap R k M n
  have : QuasiIso
      (TopCat.singularCochainComplexMap (R := R) (k := k) (M := M) (TopCat.ofHom e.toFun)) :=
    (quasiIso_iff _).2 fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).2 (this n)
  exact (HomologicalComplex.quasiIso_opFunctor_map_iff _).2 this

end ContinuousMap.HomotopyEquiv
