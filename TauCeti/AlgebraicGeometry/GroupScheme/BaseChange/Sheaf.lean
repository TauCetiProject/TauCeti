/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import TauCeti.CategoryTheory.Comma.Over.IteratedSlice
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# The sheaf of points of a base change of a group scheme

Let `G` be a group scheme over `S` and `T` a scheme over `S`. Over a scheme `W` over `T`, the
morphisms `W ⟶ G` over `S` correspond to the morphisms `W ⟶ G_T` over `T`, where
`G_T = G ×_S T` is the base change, multiplicatively
(`CategoryTheory.Adjunction.homMulEquivOfMonObj`). This file states the comparison for sheaves of
points on the big fppf sites: the restriction of the sheaf of points of `G` to the slice of the big
fppf site of `S` over `T`, transported to the big fppf site of `T` along
`Over.iteratedSliceEquiv`, is the sheaf of points of `G_T`. For `g : T' ⟶ T` over `S`, the
restriction of the sheaf of points of `G_T` along `Over.map g.left` is the sheaf of points of
`G_{T'}`, compatibly with these comparisons.

## Main declarations

* `TauCeti.GroupScheme.uliftYonedaGrpOverIso`: the restriction of the sheaf of points of `G` to the
  slice over `T`, transported to the big site of `T`, is the sheaf of points of `G_T`.
* `TauCeti.GroupScheme.uliftYonedaGrpOverMapIso`: the restriction of the sheaf of points of `G_T`
  along `Over.map g.left` is the sheaf of points of `G_{T'}`, characterized by
  `TauCeti.GroupScheme.uliftYonedaGrpOverIso_inv_uliftYonedaGrpOverMapIso_inv`.
-/

public section

open scoped CategoryTheory.Obj

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj

universe w u

namespace TauCeti.GroupScheme

open GrothendieckTopology

variable {S : Scheme.{u}} (G : Grp (Over S)) (T : Over S)

/-- The sections of the sheaf of points of `G` over `(Over.map T.hom).obj W`, for a scheme `W` over
`T`, are the points of the base change `G_T` with values in `W`, by multiplicative transposition
under the pullback adjunction. -/
noncomputable def uliftYonedaGrpOverMulEquiv (W : (Over T.left)ᵒᵖ) :
    ((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).obj.obj
        (op ((Over.map T.hom).obj W.unop)) ≃*
      ((Scheme.fppfTopology.over T.left).uliftYonedaGrp.{w}.obj
        ((Over.pullback T.hom).mapGrp.obj G)).obj.obj W :=
  -- The adjunction gives points of `(Over.pullback T.hom).obj G.X`, and the last equivalence is
  -- stated for `((Over.pullback T.hom).mapGrp.obj G).X`. The two objects and their group structures
  -- agree by definition (`Functor.mapGrp_obj_X`, `Functor.mapGrp_obj_grp_mul`).
  (uliftYonedaGrpObjEquiv G _).trans <|
    ((Over.mapPullbackAdj T.hom).homMulEquivOfMonObj W.unop G.X).trans
      (uliftYonedaGrpObjEquiv ((Over.pullback T.hom).mapGrp.obj G) W).symm

/-- On underlying points the comparison of sections is forward transposition along the
pullback adjunction. -/
@[simp]
lemma uliftYonedaGrpObjEquiv_uliftYonedaGrpOverMulEquiv (W : (Over T.left)ᵒᵖ)
    (g : ((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).obj.obj
      (op ((Over.map T.hom).obj W.unop))) :
    uliftYonedaGrpObjEquiv _ W (uliftYonedaGrpOverMulEquiv G T W g) =
      (Over.mapPullbackAdj T.hom).homEquiv _ _ (uliftYonedaGrpObjEquiv G _ g) := by
  let e := uliftYonedaGrpObjEquiv ((Over.pullback T.hom).mapGrp.obj G) W
    (J := Scheme.fppfTopology.over T.left)
  rw [uliftYonedaGrpOverMulEquiv, MulEquiv.trans_apply]
  -- As above, the two forms of the pullback agree by `Functor.mapGrp_obj_X`, but not
  -- syntactically, so `rw` cannot cancel `e` with its inverse.
  refine (congrArg e (MulEquiv.trans_apply _ _ _)).trans ?_
  exact (e.apply_symm_apply _).trans
    ((Over.mapPullbackAdj T.hom).homMulEquivOfMonObj_apply (uliftYonedaGrpObjEquiv G _ g))

/-- **The sheaf of points of a base change.** The restriction of the sheaf of points of `G` to the
slice of the big fppf site of `S` over `T`, transported to the big fppf site of `T` along
`Over.iteratedSliceEquiv`, is the sheaf of points of the base change `G_T = G ×_S T`: over a
scheme `W` over `T`, a morphism `W ⟶ G` over `S` is a morphism `W ⟶ G_T` over `T`. -/
noncomputable def uliftYonedaGrpOverIso :
    (T.iteratedSliceBackward.sheafPushforwardContinuous GrpCat.{max u w}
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
      -- The two forms of the pullback agree as in `uliftYonedaGrpOverMulEquiv`.
      exact Adjunction.homEquiv_naturality_left _ _ _)

@[simp]
lemma uliftYonedaGrpObjEquiv_uliftYonedaGrpOverIso_hom (W : (Over T.left)ᵒᵖ)
    (g : ((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).obj.obj
      (op ((Over.map T.hom).obj W.unop))) :
    uliftYonedaGrpObjEquiv _ W ((uliftYonedaGrpOverIso G T).hom.hom.app W g) =
      (Over.mapPullbackAdj T.hom).homEquiv _ _ (uliftYonedaGrpObjEquiv G _ g) :=
  uliftYonedaGrpObjEquiv_uliftYonedaGrpOverMulEquiv G T W g

/-- The inverse of `uliftYonedaGrpOverIso` sends a point `W ⟶ G_T` over `T` to its transpose
`W ⟶ G` over `S`. -/
@[simp]
lemma uliftYonedaGrpObjEquiv_uliftYonedaGrpOverIso_inv (W : (Over T.left)ᵒᵖ)
    (h : ((Scheme.fppfTopology.over T.left).uliftYonedaGrp.{w}.obj
      ((Over.pullback T.hom).mapGrp.obj G)).obj.obj W) :
    uliftYonedaGrpObjEquiv G (op ((Over.map T.hom).obj W.unop))
        ((uliftYonedaGrpOverIso G T).inv.hom.app W h) =
      ((Over.mapPullbackAdj T.hom).homEquiv _ _).symm (uliftYonedaGrpObjEquiv _ W h) := by
  -- The hom of `uliftYonedaGrpOverIso` cancels its inverse.
  have hx : (uliftYonedaGrpOverIso G T).hom.hom.app W
      ((uliftYonedaGrpOverIso G T).inv.hom.app W h) = h :=
    congrArg (fun φ ↦ (φ.hom.app W).hom h) (uliftYonedaGrpOverIso G T).inv_hom_id
  -- The transpose is taken of a point of the bundled pullback, as in `uliftYonedaGrpOverMulEquiv`.
  refine (Equiv.eq_symm_apply _).2 ?_
  exact (uliftYonedaGrpObjEquiv_uliftYonedaGrpOverIso_hom G T W _).symm.trans
    (congrArg (uliftYonedaGrpObjEquiv _ W) hx)

section Naturality

variable {T} {T' : Over S} (g : T' ⟶ T)

/-- **The sheaf of points of a base change, along a base change.** For `g : T' ⟶ T` over `S`, the
sheaf of points of `G_T` restricted along `Over.map g.left` is the sheaf of points of `G_{T'}`.
Over a scheme `W` over `T'`, both groups of sections are, by `uliftYonedaGrpOverIso`, the morphisms
from `W` to `G` over `S`, through the identification `Over.map g.left ⋙ Over.map T.hom ≅
Over.map T'.hom`. -/
noncomputable def uliftYonedaGrpOverMapIso :
    ((Over.map g.left).sheafPushforwardContinuous GrpCat.{max u w}
        (Scheme.fppfTopology.over T'.left) (Scheme.fppfTopology.over T.left)).obj
          ((Scheme.fppfTopology.over T.left).uliftYonedaGrp.{w}.obj
            ((Over.pullback T.hom).mapGrp.obj G)) ≅
      (Scheme.fppfTopology.over T'.left).uliftYonedaGrp.{w}.obj
        ((Over.pullback T'.hom).mapGrp.obj G) :=
  letI := Functor.isContinuous_comp (Over.map g.left) (Over.map T.hom)
    (Scheme.fppfTopology.over T'.left) (Scheme.fppfTopology.over T.left)
    (Scheme.fppfTopology.over S)
  ((Over.map g.left).sheafPushforwardContinuous GrpCat.{max u w}
      (Scheme.fppfTopology.over T'.left) (Scheme.fppfTopology.over T.left)).mapIso
    (uliftYonedaGrpOverIso G T).symm ≪≫
  (Functor.sheafPushforwardContinuousIso
      ((Over.mapComp g.left T.hom).symm ≪≫ Over.mapCongr _ _ (Over.w g)) GrpCat.{max u w}
      (Scheme.fppfTopology.over T'.left) (Scheme.fppfTopology.over S)).app
    ((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G) ≪≫
  uliftYonedaGrpOverIso G T'

/-- The inverse of `uliftYonedaGrpOverMapIso`, followed by the inverse of `uliftYonedaGrpOverIso`
for `T`, is the inverse of `uliftYonedaGrpOverIso` for `T'` followed by the restriction along the
identification of `W` over `T'` with `W` over `T`. -/
lemma uliftYonedaGrpOverIso_inv_uliftYonedaGrpOverMapIso_inv (W : (Over T'.left)ᵒᵖ)
    (h : ((Scheme.fppfTopology.over T'.left).uliftYonedaGrp.{w}.obj
      ((Over.pullback T'.hom).mapGrp.obj G)).obj.obj W) :
    (uliftYonedaGrpOverIso G T).inv.hom.app (op ((Over.map g.left).obj W.unop))
        ((uliftYonedaGrpOverMapIso G g).inv.hom.app W h) =
      (((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).over T).obj.map
        ((Over.iteratedSliceBackwardNaturalityIso g).inv.app W.unop).op
          ((uliftYonedaGrpOverIso G T').inv.hom.app W h) := by
  -- The inverse of `uliftYonedaGrpOverMapIso` ends with the restriction of the hom of
  -- `uliftYonedaGrpOverIso` for `T`, which the inverse of the latter cancels.
  have hα (x) : (uliftYonedaGrpOverIso G T).inv.hom.app (op ((Over.map g.left).obj W.unop))
      ((uliftYonedaGrpOverIso G T).hom.hom.app (op ((Over.map g.left).obj W.unop)) x) = x :=
    congrArg (fun φ ↦ (φ.hom.app (op ((Over.map g.left).obj W.unop))).hom x)
      (uliftYonedaGrpOverIso G T).hom_inv_id
  -- Both remaining restrictions are along the identity of `W.left`, seen in `Over S`.
  have hc : ((Over.iteratedSliceBackwardNaturalityIso g).inv.app W.unop).left =
      ((Over.mapComp g.left T.hom).symm ≪≫ Over.mapCongr _ _ (Over.w g)).hom.app W.unop := by
    ext
    -- Both sides reduce to the identity of `W.left`, the second through `Over.mapComp`.
    simp
  -- The remaining sides are restrictions of the same section of the sheaf of points of `G`, by
  -- definition of the restriction maps of `h_G.over T` and of `sheafPushforwardContinuousIso`.
  refine (hα _).trans ?_
  exact congrArg (fun f : (Over.map T.hom).obj ((Over.map g.left).obj W.unop) ⟶
      (Over.map T'.hom).obj W.unop ↦ (((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj
    G).obj.map f.op).hom ((uliftYonedaGrpOverIso G T').inv.hom.app W h)) hc.symm

end Naturality

end TauCeti.GroupScheme
