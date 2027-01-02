/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Stack
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# The map on points of a morphism from a scheme to a stack

A morphism `a : h_U ⟶ X` from the stack of a scheme `U` to a stack `X` induces a map `U → |X|`,
which sends `u` to the point represented by `Spec κ(u) ⟶ U ⟶ X`. These maps describe the points of
`X`: every point is in the image of such a map, already for `U` the spectrum of a field. They are
used to define the topology of `|X|`.

The definition makes sense for every pseudofunctor `X` on schemes. For the stack of an fppf sheaf
it is the map `Spaces.pointSet.ofHom`.

## Main definitions

* `TauCeti.AlgebraicGeometry.SchPseudofunctor.pointSetOfHom a`: the map `U → |X|` induced by
  `a : h_U ⟶ X`.
* `TauCeti.AlgebraicGeometry.SchPseudofunctor.pointSetOfObj x`: the map `U → |X|` induced by an
  object `x` of `X` over `U`, which is that of the corresponding morphism `h_U ⟶ X`.

## Main results

* `TauCeti.AlgebraicGeometry.SchPseudofunctor.pointSetOfHom_apply_eq_toPoint`: the image of the
  point of a morphism `Spec K ⟶ U`.
* `TauCeti.AlgebraicGeometry.SchPseudofunctor.exists_pointSetOfHom_eq`: every point is in the image
  of the map induced by a morphism from a scheme.
* `TauCeti.AlgebraicGeometry.Spaces.pointSet.ofStackEquiv_pointSetOfHom`: comparison with the map on
  points of a morphism from a scheme to a sheaf.

## References

* [Stacks Project, Definition 100.4.2](https://stacks.math.columbia.edu/tag/04XG)
-/

public noncomputable section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.SchPseudofunctor

open _root_.AlgebraicGeometry StackInGroupoids

universe u

variable {X Y : SchPseudofunctor.{u}} {U V : Scheme.{u}}

/-- The map `U → |X|` induced by a morphism `a : h_U ⟶ X` from the stack of a scheme `U`: it sends
`u` to the point represented by `Spec κ(u) ⟶ U ⟶ X`. -/
def pointSetOfHom (a : (ofScheme U).toSchPseudofunctor ⟶ X) (u : U) : X.pointSet :=
  FieldValuedObject.toPoint ⟨U.residueField u,
    (a.app (.mk (op (Spec (.of (U.residueField u)))))).toFunctor.obj
      ((ofScheme.objEquiv U _).symm (U.fromSpecResidueField u))⟩

/-- The image of `u : U` is represented by `Spec κ(u) ⟶ U ⟶ X`. -/
theorem pointSetOfHom_eq_toPoint (a : (ofScheme U).toSchPseudofunctor ⟶ X) (u : U) :
    pointSetOfHom a u = FieldValuedObject.toPoint ⟨U.residueField u,
      (a.app (.mk (op (Spec (.of (U.residueField u)))))).toFunctor.obj
        ((ofScheme.objEquiv U _).symm (U.fromSpecResidueField u))⟩ :=
  (rfl)

@[simp]
theorem pointSetMap_pointSetOfHom (a : (ofScheme U).toSchPseudofunctor ⟶ X) (f : X ⟶ Y) (u : U) :
    pointSetMap f (pointSetOfHom a u) = pointSetOfHom (a ≫ f) u := by
  rw [pointSetOfHom_eq_toPoint, pointSetMap_toPoint, pointSetOfHom_eq_toPoint]
  -- The component of `a ≫ f` at `S` is the composite of the functors `a.app S` and `f.app S` by
  -- definition, so both sides are represented by the same object.
  rfl

/-- 2-isomorphic morphisms from a scheme induce the same map on points. -/
theorem pointSetOfHom_eq_of_iso {a b : (ofScheme U).toSchPseudofunctor ⟶ X} (e : a ≅ b) :
    pointSetOfHom a = pointSetOfHom b := by
  ext u
  rw [pointSetOfHom_eq_toPoint, pointSetOfHom_eq_toPoint]
  exact FieldValuedObject.toPoint_eq_of_iso
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e _)).app _)

end TauCeti.AlgebraicGeometry.SchPseudofunctor

namespace TauCeti.AlgebraicGeometry.Spaces.pointSet

open _root_.AlgebraicGeometry StackInGroupoids SchPseudofunctor

universe u

/-- For the stack of an fppf sheaf `F`, the map on points of a morphism from a scheme `U` is the map
`U → |F|` of the corresponding morphism of sheaves. -/
theorem ofStackEquiv_pointSetOfHom {F : Sheaf Scheme.fppfTopology.{u} (Type u)} {U : Scheme.{u}}
    (α : Scheme.fppfTopology.yoneda.obj U ⟶ F) (u : U) :
    ofStackEquiv F (pointSetOfHom (X := (ofSheaf F).toSchPseudofunctor) (U := U) (ofSheafMap α) u) =
      ofHom α.hom u := by
  refine (congrArg _ (pointSetOfHom_eq_toPoint _ u)).trans <| (ofStackEquiv_toPoint _).trans <|
    (congrArg mk ?_).trans (ofHom_eq_mk _ u).symm
  exact (ofSheaf.objEquiv_ofSheafMap_app_toFunctor_obj α _ _).trans
    (congrArg (α.hom.app _) (ofSheaf.objEquiv_ofScheme_objEquiv_symm _))

end TauCeti.AlgebraicGeometry.Spaces.pointSet

namespace TauCeti.AlgebraicGeometry.SchPseudofunctor

open _root_.AlgebraicGeometry StackInGroupoids

universe u

variable {X Y : SchPseudofunctor.{u}} {U V : Scheme.{u}}

/-- The points of a scheme `U` are the points of its stack. -/
def schemeEquivPointSet (U : Scheme.{u}) : U ≃ (ofScheme U).toSchPseudofunctor.pointSet :=
  (Equiv.ofBijective _ (Spaces.pointSet.ofHom_id_bijective U)).trans
    (Spaces.pointSet.ofStackEquiv (Scheme.fppfTopology.yoneda.obj U)).symm

/-- The stack of a nonempty scheme has a point. -/
instance nonempty_pointSet_ofScheme [Nonempty U] :
    Nonempty (ofScheme U).toSchPseudofunctor.pointSet :=
  (schemeEquivPointSet U).symm.nonempty

/-- The stack of a scheme with at most one point has at most one point. -/
instance subsingleton_pointSet_ofScheme [Subsingleton U] :
    Subsingleton (ofScheme U).toSchPseudofunctor.pointSet :=
  (schemeEquivPointSet U).symm.subsingleton

theorem ofStackEquiv_schemeEquivPointSet (u : U) :
    Spaces.pointSet.ofStackEquiv (Scheme.fppfTopology.yoneda.obj U) (schemeEquivPointSet U u) =
      Spaces.pointSet.ofHom (𝟙 (yoneda.obj U)) u :=
  Equiv.apply_symm_apply _ _

/-- The map on points of `𝟙 : h_U ⟶ h_U` is the identification of the points of `U` with those of
its stack. -/
theorem pointSetOfHom_id (u : U) :
    pointSetOfHom (𝟙 (ofScheme U).toSchPseudofunctor) u = schemeEquivPointSet U u := by
  apply (Spaces.pointSet.ofStackEquiv (Scheme.fppfTopology.yoneda.obj U)).injective
  refine .trans ?_ (ofStackEquiv_schemeEquivPointSet u).symm
  exact (congrArg _ (congrFun (pointSetOfHom_eq_of_iso
    (ofSheafMapId (Scheme.fppfTopology.yoneda.obj U)).symm) u)).trans
      (Spaces.pointSet.ofStackEquiv_pointSetOfHom (𝟙 _) u)

/-- The map `U → |X|` induced by `a` is the map `|h_U| → |X|`, under the identification of the
points of `U` with those of its stack. -/
@[simp]
theorem pointSetMap_schemeEquivPointSet (a : (ofScheme U).toSchPseudofunctor ⟶ X) (u : U) :
    pointSetMap a (schemeEquivPointSet U u) = pointSetOfHom a u := by
  rw [← pointSetOfHom_id, pointSetMap_pointSetOfHom, pointSetOfHom_eq_toPoint,
    pointSetOfHom_eq_toPoint]
  -- The components of `𝟙 ≫ a` are those of `a` by definition.
  rfl

/-- The map on points of a morphism of schemes `g` is `g`, under the identification of the points of
a scheme with those of its stack. -/
@[simp]
theorem pointSetOfHom_ofSheafMap_yoneda_map (g : V ⟶ U) (v : V) :
    pointSetOfHom (X := (ofScheme U).toSchPseudofunctor) (U := V)
      (ofSheafMap (Scheme.fppfTopology.yoneda.map g)) v = schemeEquivPointSet U (g v) := by
  apply (Spaces.pointSet.ofStackEquiv (Scheme.fppfTopology.yoneda.obj U)).injective
  exact (Spaces.pointSet.ofStackEquiv_pointSetOfHom _ v).trans <|
    (Spaces.pointSet.ofHom_yoneda_map g v).trans (ofStackEquiv_schemeEquivPointSet (g v)).symm

/-- The image of `v` in the points of the stack of `U` is the point `u` exactly when `g v = u`. -/
theorem pointSetOfHom_ofSheafMap_yoneda_map_eq_iff {g : V ⟶ U} {v : V} {u : U} :
    pointSetOfHom (X := (ofScheme U).toSchPseudofunctor) (U := V)
      (ofSheafMap (Scheme.fppfTopology.yoneda.map g)) v = schemeEquivPointSet U u ↔ g v = u := by
  rw [pointSetOfHom_ofSheafMap_yoneda_map, (schemeEquivPointSet U).apply_eq_iff_eq]

/-- The map on points of a morphism of schemes `g`, followed by a morphism to `X`. -/
@[simp]
theorem pointSetOfHom_ofSheafMap_yoneda_map_comp (g : V ⟶ U)
    (a : (ofScheme U).toSchPseudofunctor ⟶ X) (v : V) :
    pointSetOfHom (X := X) (U := V) ((show (ofScheme V).toSchPseudofunctor ⟶
      (ofScheme U).toSchPseudofunctor from ofSheafMap (Scheme.fppfTopology.yoneda.map g)) ≫ a) v =
        pointSetOfHom a (g v) := by
  rw [← pointSetMap_pointSetOfHom, ← pointSetMap_schemeEquivPointSet a]
  exact congrArg _ (pointSetOfHom_ofSheafMap_yoneda_map g v)

/-- For `p : Spec K ⟶ U`, the image of the point `p s` of `U` is represented by the composite
`Spec K ⟶ U ⟶ X`. Every point `s` of `Spec K` is allowed, though there is only one. -/
theorem pointSetOfHom_apply_eq_toPoint (a : (ofScheme U).toSchPseudofunctor ⟶ X) {K : Type u}
    [Field K] (p : Spec (.of K) ⟶ U) (s : Spec (.of K)) :
    pointSetOfHom a (p s) = FieldValuedObject.toPoint
      ⟨K, (a.app (.mk (op (Spec (.of K))))).toFunctor.obj ((ofScheme.objEquiv U _).symm p)⟩ := by
  rw [← pointSetMap_schemeEquivPointSet]
  refine (congrArg _ ?_).trans (pointSetMap_toPoint a ⟨K, (ofScheme.objEquiv U _).symm p⟩)
  apply (Spaces.pointSet.ofStackEquiv (Scheme.fppfTopology.yoneda.obj U)).injective
  rw [ofStackEquiv_schemeEquivPointSet, Spaces.pointSet.ofHom_apply_eq_mk]
  exact (congrArg Spaces.pointSet.mk (ofSheaf.objEquiv_ofScheme_objEquiv_symm p).symm).trans
    (Spaces.pointSet.ofStackEquiv_toPoint (F := Scheme.fppfTopology.yoneda.obj U)
      ⟨K, (ofScheme.objEquiv U _).symm p⟩).symm

/-- A point represented by an object `x` over `Spec K` is the image of the point of `Spec K` under
the morphism `h_{Spec K} ⟶ X` corresponding to `x`. -/
theorem pointSetOfHom_yonedaPullback_obj {K : Type u} [Field K]
    (x : X.obj (.mk (op (Spec (.of K))))) (s : Spec (.of K)) :
    pointSetOfHom (U := Spec (.of K)) ((Pseudofunctor.yonedaPullback.{u + 1} X _).obj x) s =
      FieldValuedObject.toPoint ⟨K, x⟩ := by
  refine (pointSetOfHom_apply_eq_toPoint _ (𝟙 _) s).trans (FieldValuedObject.toPoint_eq_of_iso ?_)
  rw [ofScheme.objEquiv_eq_ofPresheaf_objEquiv]
  exact (Pseudofunctor.yonedaCounitIso.{u + 1} X (Spec (.of K))).app x

/-- Every point of `X` is in the image of the map induced by a morphism from a scheme, for instance
the spectrum of a field. -/
theorem exists_pointSetOfHom_eq (p : X.pointSet) :
    ∃ (U : Scheme.{u}) (a : (ofScheme U).toSchPseudofunctor ⟶ X) (u : U),
      pointSetOfHom a u = p := by
  induction p using pointSetInductionOn with | _ x =>
  obtain ⟨s⟩ : Nonempty (Spec (.of x.K)) := inferInstance
  exact ⟨_, _, s, pointSetOfHom_yonedaPullback_obj x.obj s⟩

/-- A morphism from the stack of a scheme is surjective on points exactly when the map it induces on
the points of the scheme is surjective. -/
theorem pointSetOfHom_surjective_iff {a : (ofScheme U).toSchPseudofunctor ⟶ X} :
    Function.Surjective (pointSetOfHom a) ↔ Function.Surjective (pointSetMap a) := by
  rw [← (schemeEquivPointSet U).surjective.of_comp_iff]
  exact iff_of_eq (congrArg _ (funext fun u ↦ (pointSetMap_schemeEquivPointSet a u).symm))

/-! ### The map on points of an object over a scheme -/

/-- The map `U → |X|` induced by an object `x` of `X` over a scheme `U`: it sends `u` to the point
represented by the pullback of `x` to `Spec κ(u)`. It is the map on points of the morphism
`h_U ⟶ X` corresponding to `x`. -/
def pointSetOfObj (x : X.obj (.mk (op U))) : U → X.pointSet :=
  pointSetOfHom ((Pseudofunctor.yonedaPullback.{u + 1} X U).obj x)

theorem pointSetOfObj_def (x : X.obj (.mk (op U))) :
    pointSetOfObj x = pointSetOfHom ((Pseudofunctor.yonedaPullback.{u + 1} X U).obj x) :=
  (rfl)

/-- For `p : Spec K ⟶ U`, the image of the point `p s` of `U` is represented by the pullback of `x`
along `p`. -/
theorem pointSetOfObj_apply_eq_toPoint (x : X.obj (.mk (op U))) {K : Type u} [Field K]
    (p : Spec (.of K) ⟶ U) (s : Spec (.of K)) :
    pointSetOfObj x (p s) =
      FieldValuedObject.toPoint ⟨K, (X.map p.op.toLoc).toFunctor.obj x⟩ := by
  refine (pointSetOfHom_apply_eq_toPoint _ p s).trans ?_
  rw [ofScheme.objEquiv_eq_ofPresheaf_objEquiv]
  -- The morphism `yonedaPullback.obj x` sends the object `p` to the pullback `X.map p.op.toLoc x`
  -- by definition of `Pseudofunctor.yonedaPullback`.
  rfl

/-- The point represented by an object `x` over the spectrum of a field. -/
@[simp]
theorem pointSetOfObj_Spec {K : Type u} [Field K] (x : X.obj (.mk (op (Spec (.of K)))))
    (s : Spec (.of K)) : pointSetOfObj x s = FieldValuedObject.toPoint ⟨K, x⟩ :=
  pointSetOfHom_yonedaPullback_obj x s

/-- Isomorphic objects over a scheme induce the same map on points. -/
theorem pointSetOfObj_eq_of_iso {x y : X.obj (.mk (op U))} (e : x ≅ y) :
    pointSetOfObj x = pointSetOfObj y :=
  pointSetOfHom_eq_of_iso ((Pseudofunctor.yonedaPullback.{u + 1} X U).mapIso e)

/-- The map on points of the pullback of `x` along a morphism of schemes `g` is that of `x`
precomposed with `g`. -/
@[simp]
theorem pointSetOfObj_map_obj (g : V ⟶ U) (x : X.obj (.mk (op U))) (v : V) :
    pointSetOfObj ((X.map g.op.toLoc).toFunctor.obj x) v = pointSetOfObj x (g v) := by
  obtain ⟨K, _, p, s, rfl⟩ := Scheme.exists_specField_apply_eq v
  rw [← Scheme.Hom.comp_apply, pointSetOfObj_apply_eq_toPoint, pointSetOfObj_apply_eq_toPoint]
  exact FieldValuedObject.toPoint_eq_of_iso (X.compIso g.op p.op (p ≫ g).op rfl x).symm

@[simp]
theorem pointSetMap_pointSetOfObj (f : X ⟶ Y) (x : X.obj (.mk (op U))) (u : U) :
    pointSetMap f (pointSetOfObj x u) = pointSetOfObj ((f.app (.mk (op U))).toFunctor.obj x) u := by
  obtain ⟨K, _, p, s, rfl⟩ := Scheme.exists_specField_apply_eq u
  rw [pointSetOfObj_apply_eq_toPoint, pointSetOfObj_apply_eq_toPoint, pointSetMap_toPoint]
  exact FieldValuedObject.toPoint_eq_of_iso (f.naturalityObjIso p.op.toLoc x)

/-- The map on points of the object `g : V ⟶ U` of the stack of a scheme `U` is `g`. -/
theorem pointSetOfObj_ofScheme (M : (ofScheme U).toSchPseudofunctor.obj (.mk (op V))) (v : V) :
    pointSetOfObj M v = schemeEquivPointSet U (ofScheme.objEquiv U V M v) := by
  obtain ⟨K, _, p, s, rfl⟩ := Scheme.exists_specField_apply_eq v
  rw [pointSetOfObj_apply_eq_toPoint, ← Scheme.Hom.comp_apply, ← pointSetOfHom_id,
    pointSetOfHom_apply_eq_toPoint]
  refine congrArg (fun y ↦ FieldValuedObject.toPoint ⟨K, y⟩) ?_
  exact ((ofScheme.objEquiv U _).eq_symm_apply.2 (ofScheme.objEquiv_map_toFunctor_obj U p M))

/-- For a morphism `a : h_U ⟶ X` and an object of the stack of `U` over `V`, corresponding to
`g : V ⟶ U`, the map on points of its image in `X` is that of `a` precomposed with `g`. -/
theorem pointSetOfObj_app_obj (a : (ofScheme U).toSchPseudofunctor ⟶ X)
    (M : (ofScheme U).toSchPseudofunctor.obj (.mk (op V))) (v : V) :
    pointSetOfObj ((a.app (.mk (op V))).toFunctor.obj M) v =
      pointSetOfHom a (ofScheme.objEquiv U V M v) := by
  rw [← pointSetMap_pointSetOfObj, pointSetOfObj_ofScheme, pointSetMap_schemeEquivPointSet]

end TauCeti.AlgebraicGeometry.SchPseudofunctor

namespace TauCeti.AlgebraicGeometry.Spaces.pointSet

open _root_.AlgebraicGeometry StackInGroupoids SchPseudofunctor

universe u

/-- For the stack of an fppf sheaf `F`, the map on points of an object over a scheme `U` is the map
`U → |F|` of the corresponding section of `F`. -/
theorem ofStackEquiv_pointSetOfObj {F : Sheaf Scheme.fppfTopology.{u} (Type u)} {U : Scheme.{u}}
    (M : (ofSheaf F).toSchPseudofunctor.obj (.mk (op U))) (u : U) :
    ofStackEquiv F (pointSetOfObj M u) = ofHom (yonedaEquiv.symm (ofSheaf.objEquiv F U M)) u := by
  obtain ⟨K, _, p, s, rfl⟩ := Scheme.exists_specField_apply_eq u
  rw [pointSetOfObj_apply_eq_toPoint, ofStackEquiv_toPoint, ofHom_apply_eq_mk]
  exact congrArg mk ((ofSheaf.objEquiv_map_toFunctor_obj F p M).trans
    (yonedaEquiv_symm_app_apply _ _ p).symm)

end TauCeti.AlgebraicGeometry.Spaces.pointSet
