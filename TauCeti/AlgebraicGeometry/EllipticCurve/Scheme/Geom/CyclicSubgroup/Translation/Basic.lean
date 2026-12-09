/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Basic
public import TauCeti.CategoryTheory.Monoidal.Grp.TranslationQuotient

/-!
# The translation relation of a cyclic subgroup

For a cyclic subgroup of an elliptic curve, translation and projection give a finite locally
free equivalence relation on the total space. Translation is `TauCeti.translationAlong` for the
inclusion of the subgroup, as a morphism over the base. Both arrows lie over multiplication by
the order of the subgroup.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) (I : E.carrier.IdealSheafData)

/-- The translation map `E ×ₛ C ⟶ E` sends `(x,c)` to `x+c`, where `C` is the closed
subscheme cut out by `I`. -/
noncomputable def subschemeTranslation :
    pullback E.structureMap (I.subschemeι ≫ E.structureMap) ⟶ E.carrier :=
  (translationAlong (Over.homMk I.subschemeι :
    Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap)).left

/-- The translation map is translation along the inclusion of the closed subscheme, as a morphism
over the base. -/
theorem subschemeTranslation_def :
    E.subschemeTranslation I = (translationAlong (Over.homMk I.subschemeι :
      Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap)).left :=
  (rfl)

/-- Translation is addition after including the second factor into the elliptic curve. -/
theorem subschemeTranslation_eq :
    E.subschemeTranslation I = pullback.lift
      (pullback.fst E.structureMap (I.subschemeι ≫ E.structureMap))
      (pullback.snd E.structureMap (I.subschemeι ≫ E.structureMap) ≫ I.subschemeι)
      (by simp [pullback.condition]) ≫ E.addition := by
  rw [subschemeTranslation_def, translationAlong_def, hom_mul_left]
  -- the projections of a product over `S` are the projections of the fibre product
  rfl

/-- The translation morphism and the first projection have the same map to the base. -/
@[reassoc (attr := simp)]
theorem subschemeTranslation_structureMap :
    E.subschemeTranslation I ≫ E.structureMap =
      pullback.fst E.structureMap (I.subschemeι ≫ E.structureMap) ≫ E.structureMap :=
  Over.w (translationAlong (Over.homMk I.subschemeι :
    Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap))

variable {E I} {N : ℕ}

/-- Projection and translation by an order-`N` cyclic subgroup form an equivalence
relation on the elliptic curve as a scheme. -/
theorem IsCyclicSubgroup.isEquivalenceRelation_translation (h : E.IsCyclicSubgroup I N) :
    IsEquivalenceRelation (pullback.fst E.structureMap (I.subschemeι ≫ E.structureMap))
      (E.subschemeTranslation I) := by
  obtain ⟨grp, hi⟩ := h.exists_grpObj_isMonHom
  let := grp
  let := hi
  exact Over.isEquivalenceRelation_left (h := isEquivalenceRelation_translationAlong
    (Over.homMk I.subschemeι rfl :
      Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap))

/-- Multiplication by `N` is constant along translations by an order-`N` cyclic subgroup.
Thus the translation relation lies over the target of the finite morphism `[N]`. -/
@[reassoc]
theorem IsCyclicSubgroup.subschemeTranslation_mulBy (h : E.IsCyclicSubgroup I N) :
    E.subschemeTranslation I ≫ (E.mulBy N).left =
      pullback.fst E.structureMap (I.subschemeι ≫ E.structureMap) ≫ (E.mulBy N).left := by
  let i : Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap :=
    Over.homMk I.subschemeι
  have hi : i ≫ E.mulBy N = 1 := Over.OverMorphism.ext h.subschemeι_comp_mulBy
  have key : translationAlong i ≫ E.mulBy N = fst _ _ ≫ E.mulBy N := by
    rw [translationAlong_def, MonObj.mul_comp, Category.assoc, hi, MonObj.comp_one, _root_.mul_one]
  simpa only [subschemeTranslation_def, Over.comp_left, Over.fst_left, Over.mk_hom] using
    congrArg Over.Hom.left key

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
