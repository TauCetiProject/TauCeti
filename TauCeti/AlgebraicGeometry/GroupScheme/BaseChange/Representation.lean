/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.Adjunction
public import TauCeti.CategoryTheory.Sites.Descent.Representation.Pullback

/-!
# Base change of a quasi-coherent representation of a group scheme

Let `G` be a group scheme over `X`, acting on a quasi-coherent module `V` on `X`, and let
`s : S ⟶ X` be a morphism of schemes. The base change of `G` to `S` acts on `s^* V`. This action is
`CategoryTheory.Pseudofunctor.Representation.pullback` for the comparison
`CategoryTheory.Adjunction.compYonedaGrpIso` between the points of the base change and the points
of `G`. This file computes it on the underlying modules.

There is no hypothesis on `G` or `V`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.representationPullback_obj_action_hom_hom` and
  `AlgebraicGeometry.Scheme.Hom.representationPullback_obj_action_inv_hom`: a point `g` of the base
  change of `G` over `q : Y ⟶ S` acts on `q^* s^* V ≅ (q ≫ s)^* V` as the point of `G` over
  `q ≫ s` given by `g`.
-/

public section

universe u

open CategoryTheory Opposite AlgebraicGeometry Pseudofunctor
open TauCeti.AlgebraicGeometry.Descent
open scoped MonObj

namespace AlgebraicGeometry.Scheme.Hom

variable {S X : Scheme.{u}} (s : S ⟶ X) {G : Grp (Over X)}
  (V : qcohPseudofunctor.{u}.Representation (yonedaGrp.obj G)) {Y : Scheme.{u}} (q : Y ⟶ S)
  (g : Over.mk q ⟶ ((Over.pullback s).mapGrp.obj G).X)

/-- A point `g` of the base change of `G` over `q : Y ⟶ S` acts on `q^* s^* V ≅ (q ≫ s)^* V` as the
point of `G` over `q ≫ s` given by `g`. -/
-- `simp↓` because otherwise `simp` rewrites the action by `Representation.pullback_obj_action_hom`
-- first.
@[simp↓]
theorem representationPullback_obj_action_hom_hom :
    (((Representation.pullback s ((Over.mapPullbackAdj s).compYonedaGrpIso.hom.app G)).obj V).action
        q g).hom.hom =
      (Scheme.Modules.pullbackComp q s).hom.app V.obj.obj ≫
        (V.action (q ≫ s) (((Over.mapPullbackAdj s).homEquiv (Over.mk q) G.X).symm g)).hom.hom ≫
          (Scheme.Modules.pullbackComp q s).inv.app V.obj.obj := by
  have h₁ := Representation.pullback_obj_action_hom s
    ((Over.mapPullbackAdj s).compYonedaGrpIso.hom.app G) V q g
  -- `g` is a point of `((Over.pullback s).mapGrp.obj G).X`, and the adjunction is about points of
  -- `(Over.pullback s).obj G.X`. The two agree by definition (`Functor.mapGrp_obj_X`).
  rw [(Over.mapPullbackAdj s).compYonedaGrpIso_hom_app_app_apply G (op (Over.mk q)) g] at h₁
  have h₂ := h₁.trans (overMapCompPresheafHomIso_hom_app _ _ _ _ _)
  -- On underlying modules, composition is `ObjectProperty.FullSubcategory.comp_hom` and
  -- the comparison is `Scheme.Modules.pullbackComp`.
  simp only [Over.map_obj_hom, op_comp, Quiver.Hom.comp_toLoc,
    Pseudofunctor.mapComp'_eq_mapComp] at h₂
  exact (congrArg InducedCategory.Hom.hom h₂).trans <| congrArg₂ (· ≫ ·)
    (qcohPseudofunctor_mapComp_inv_toNatTrans_app_hom s.op.toLoc q.op.toLoc V.obj)
    (congrArg (_ ≫ ·)
      (qcohPseudofunctor_mapComp_hom_toNatTrans_app_hom s.op.toLoc q.op.toLoc V.obj))

/-- The inverse of the action of a point `g` of the base change of `G` is the inverse of the action
of the point of `G` given by `g`. -/
-- `simp↓` as above.
@[simp↓]
theorem representationPullback_obj_action_inv_hom :
    (((Representation.pullback s ((Over.mapPullbackAdj s).compYonedaGrpIso.hom.app G)).obj V).action
        q g).inv.hom =
      (Scheme.Modules.pullbackComp q s).hom.app V.obj.obj ≫
        (V.action (q ≫ s) (((Over.mapPullbackAdj s).homEquiv (Over.mk q) G.X).symm g)).inv.hom ≫
          (Scheme.Modules.pullbackComp q s).inv.app V.obj.obj := by
  have h := congr(($(((Representation.pullback s
    ((Over.mapPullbackAdj s).compYonedaGrpIso.hom.app G)).obj V).action_inv q g)).hom.hom)
  refine h.symm.trans <| (representationPullback_obj_action_hom_hom s V q g⁻¹).trans ?_
  -- `g` is a point of `((Over.pullback s).mapGrp.obj G).X`, and `homEquiv_symm_inv` is about points
  -- of `(Over.pullback s).obj G.X`. The two agree by definition (`Functor.mapGrp_obj_X`,
  -- `Functor.mapGrp_obj_grp_inv`), but not syntactically, so `rw` and `simp` do not find the
  -- inverse of `g`.
  have h' := (congrArg (V.action (q ≫ s))
    ((Over.mapPullbackAdj s).homEquiv_symm_inv (G := G.X) g)).trans
      (V.action_inv (q ≫ s) (((Over.mapPullbackAdj s).homEquiv (Over.mk q) G.X).symm g))
  exact congr(_ ≫ ($h').hom.hom ≫ _)

end AlgebraicGeometry.Scheme.Hom
