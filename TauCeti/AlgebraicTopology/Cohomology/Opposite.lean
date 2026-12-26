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
* `TopCat.singularCochainComplex_op_d`: the differential of the opposite singular cochain complex
  is the alternating sum of the maps of cochains induced by the faces.
* `TauCeti.singularCochainComplexOpFunctorHomologyIso`: its homology is the opposite of singular
  cohomology.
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
