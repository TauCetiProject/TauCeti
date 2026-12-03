/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor
public import TauCeti.AlgebraicGeometry.Morphisms.Affine.BaseChange
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Equivalence

/-!
# The fibres of the stack of torsors under a group scheme

Let `G` be a group scheme over `S`, that is a group object of `Over S`, and let `h_G` be its sheaf
of points on the big fppf site `Over S`. The stack of torsors under `h_G`
(`CategoryTheory.Sheaf.torsorPseudofunctor`) has as fibre over a scheme `T` over `S` the groupoid
`Torsor (h_G.over T)` of torsors under the restriction of `h_G` to the slice site of `Over S` over
`T`. This file identifies this fibre with the groupoid of torsors under the base change
`G_T = G ×_S T`, a group scheme over `T`, for `G` affine over `S`: this is the fibre over `T` of
the classifying stack `BG` (Stacks, Lemma 78.24.1 (044X)).

The comparison has three steps.

* The slice of the big site `Over S` over `T` is equivalent to the big site `Over T.left` of `T`
  (Mathlib's `CategoryTheory.Over.iteratedSliceEquiv`), compatibly with the fppf topologies, so
  restriction along this equivalence is an equivalence of categories of torsors
  (`CategoryTheory.Sheaf.Torsor.isEquivalence_restrictFunctor_inverse`).
* Over `W : Over T.left`, the sections of the restriction of `h_G` are the morphisms
  `(Over.map T.hom).obj W ⟶ G` of schemes over `S`, which correspond to the morphisms
  `W ⟶ G_T` of schemes over `T` by the adjunction `Over.map T.hom ⊣ Over.pullback T.hom`,
  multiplicatively (`CategoryTheory.Over.mapPullbackAdjHomMulEquiv`). So the restriction of `h_G`
  is the sheaf of points of `G_T` (`TauCeti.GroupScheme.uliftYonedaGrpOverIso`).
* `G_T` is affine over `T`, so its torsors are the torsors under its sheaf of points
  (`TauCeti.GroupScheme.isEquivalence_toTorsorFunctor`).

## Main declarations

* `TauCeti.GroupScheme.uliftYonedaGrpOverIso`: the restriction of the sheaf of points of `G` to the
  slice over `T`, transported to the big site of `T`, is the sheaf of points of `G_T`.
* `TauCeti.GroupScheme.torsorOverEquivalence`: for `G` affine over `S`, the torsors under the
  restriction of the sheaf of points of `G` to the slice over `T` are equivalent to the
  `G_T`-torsors.

## References

* [Stacks Project, Lemma 78.24.1](https://stacks.math.columbia.edu/tag/044X)
-/

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj

universe w u

namespace TauCeti.GroupScheme

open GrothendieckTopology

variable {S : Scheme.{u}} (G : Grp (Over S)) (T : Over S)

/-- The sections of the sheaf of points of `G` over `(Over.map T.hom).obj W`, for a scheme `W` over
`T`, are the points of the base change `G_T` with values in `W`: the transposition of
`Over.mapPullbackAdjHomMulEquiv`, between the groups of sections of the sheaves of points. -/
noncomputable def uliftYonedaGrpOverMulEquiv (W : (Over T.left)ᵒᵖ) :
    ((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).obj.obj
        (op ((Over.map T.hom).obj W.unop)) ≃*
      ((Scheme.fppfTopology.over T.left).uliftYonedaGrp.{w}.obj
        ((Over.pullback T.hom).mapGrp.obj G)).obj.obj W :=
  (uliftYonedaGrpObjEquiv G _).trans ((Over.mapPullbackAdjHomMulEquiv T.hom G W.unop).trans
    (uliftYonedaGrpObjEquiv _ W).symm)

@[simp]
lemma uliftYonedaGrpObjEquiv_uliftYonedaGrpOverMulEquiv (W : (Over T.left)ᵒᵖ)
    (g : ((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).obj.obj
      (op ((Over.map T.hom).obj W.unop))) :
    uliftYonedaGrpObjEquiv _ W (uliftYonedaGrpOverMulEquiv G T W g) =
      (Over.mapPullbackAdj T.hom).homEquiv _ _ (uliftYonedaGrpObjEquiv G _ g) := by
  rw [uliftYonedaGrpOverMulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply]
  rfl

/-- **The sheaf of points of a base change.** The restriction of the sheaf of points of `G` to the
slice of the big fppf site of `S` over `T`, transported to the big fppf site of `T` along
`Over.iteratedSliceEquiv`, is the sheaf of points of the base change `G_T = G ×_S T`: over a
scheme `W` over `T`, a morphism `W ⟶ G` over `S` is a morphism `W ⟶ G_T` over `T`. -/
noncomputable def uliftYonedaGrpOverIso :
    (T.iteratedSliceEquiv.inverse.sheafPushforwardContinuous GrpCat.{max u w}
        (Scheme.fppfTopology.over T.left) ((Scheme.fppfTopology.over S).over T)).obj
          (((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).over T) ≅
      (Scheme.fppfTopology.over T.left).uliftYonedaGrp.{w}.obj
        ((Over.pullback T.hom).mapGrp.obj G) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun W ↦ (uliftYonedaGrpOverMulEquiv G T W).toGrpIso) fun {W W'} f ↦ by
      refine GrpCat.hom_ext (MonoidHom.ext fun g ↦ (uliftYonedaGrpObjEquiv _ W').injective ?_)
      let g' : ((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).obj.obj
        (op ((Over.map T.hom).obj W.unop)) := g
      -- `g` is a section of the sheaf of points of `G` over `(Over.map T.hom).obj W`, and the
      -- restriction maps of the restricted sheaf are those of this sheaf along the morphisms
      -- `(Over.map T.hom).map f.unop`; state this so that `uliftYonedaGrpObjEquiv_map` applies.
      -- Both restriction maps are precompositions, and transposition is natural.
      change uliftYonedaGrpObjEquiv _ W' (uliftYonedaGrpOverMulEquiv G T W'
          (((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).obj.map
            ((Over.map T.hom).map f.unop).op g')) =
        uliftYonedaGrpObjEquiv _ W' (((Scheme.fppfTopology.over T.left).uliftYonedaGrp.{w}.obj
          ((Over.pullback T.hom).mapGrp.obj G)).obj.map f (uliftYonedaGrpOverMulEquiv G T W g'))
      rw [uliftYonedaGrpObjEquiv_uliftYonedaGrpOverMulEquiv, uliftYonedaGrpObjEquiv_map,
        uliftYonedaGrpObjEquiv_map, uliftYonedaGrpObjEquiv_uliftYonedaGrpOverMulEquiv]
      exact Adjunction.homEquiv_naturality_left _ _ _)

@[simp]
lemma uliftYonedaGrpObjEquiv_uliftYonedaGrpOverIso_hom (W : (Over T.left)ᵒᵖ)
    (g : ((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).obj.obj
      (op ((Over.map T.hom).obj W.unop))) :
    uliftYonedaGrpObjEquiv _ W ((uliftYonedaGrpOverIso G T).hom.hom.app W g) =
      (Over.mapPullbackAdj T.hom).homEquiv _ _ (uliftYonedaGrpObjEquiv G _ g) :=
  uliftYonedaGrpObjEquiv_uliftYonedaGrpOverMulEquiv G T W g

variable [IsAffineHom G.X.hom]

/-- The base change of a group scheme affine over `S` is affine over the new base. -/
instance isAffineHom_pullback_mapGrp_obj_X_hom :
    IsAffineHom ((Over.pullback T.hom).mapGrp.obj G).X.hom :=
  inferInstanceAs (IsAffineHom ((Over.pullback T.hom).obj G.X).hom)

/-- **The fibres of the stack of torsors under an affine group scheme.** For a group scheme `G`
affine over `S` and a scheme `T` over `S`, the torsors under the restriction of the sheaf of points
of `G` to the slice of the big fppf site of `S` over `T`, which form the fibre over `T` of the
stack of torsors `CategoryTheory.Sheaf.torsorPseudofunctor`, are equivalent to the torsors under the
base change `G_T = G ×_S T` for the fppf topology of `T`. It restricts torsors along
`Over.iteratedSliceEquiv`, identifies the group through `uliftYonedaGrpOverIso`, and represents
the result by a `G_T`-torsor (`isEquivalence_toTorsorFunctor`). -/
noncomputable def torsorOverEquivalence :
    Sheaf.Torsor (((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).over T) ≌
      ((Scheme.fppfTopology.over T.left).torsorProperty
        ((Over.pullback T.hom).mapGrp.obj G)).FullSubcategory :=
  (Sheaf.Torsor.restrictFunctor (Scheme.fppfTopology.over T.left) T.iteratedSliceEquiv.inverse
    _).asEquivalence.trans ((Sheaf.Torsor.congr (uliftYonedaGrpOverIso G T)).trans
      ((Scheme.fppfTopology.over T.left).toTorsorFunctor.{w}
        ((Over.pullback T.hom).mapGrp.obj G)).asEquivalence.symm)

/-- The torsor of points of the `G_T`-torsor attached by `torsorOverEquivalence` to a torsor `P`
under the restriction of the sheaf of points of `G` is the restriction of `P` to the big site of
`T`, on which the sheaf of points of `G_T` acts through `uliftYonedaGrpOverIso`. -/
noncomputable def torsorOverEquivalenceFunctorCompIso :
    (torsorOverEquivalence G T).functor ⋙
        (Scheme.fppfTopology.over T.left).toTorsorFunctor.{w}
          ((Over.pullback T.hom).mapGrp.obj G) ≅
      Sheaf.Torsor.restrictFunctor (Scheme.fppfTopology.over T.left)
        T.iteratedSliceEquiv.inverse _ ⋙ (Sheaf.Torsor.congr (uliftYonedaGrpOverIso G T)).functor :=
  Functor.isoWhiskerLeft (Sheaf.Torsor.restrictFunctor _ T.iteratedSliceEquiv.inverse _ ⋙
    (Sheaf.Torsor.congr (uliftYonedaGrpOverIso G T)).functor)
      ((Scheme.fppfTopology.over T.left).toTorsorFunctor.{w}
        ((Over.pullback T.hom).mapGrp.obj G)).asEquivalence.counitIso

end TauCeti.GroupScheme
