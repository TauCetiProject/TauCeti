/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum.Points

/-!
# Descent along automorphisms of the base

A descent datum on an object over `S'` moves a point to any fibre over the same point of `S`.
An automorphism of `S'` over `S` therefore acts on the total space. The isomorphism from the
pullback along this automorphism to the original object uses the inverse action.

## Main results

* `DescentDatum.baseAutAction` gives the action on the total space.
* `CategoryTheory.Over.baseAutAction_baseChange` computes this action for canonical descent.
* `DescentDatum.descentPullbackIso` identifies the pullback with the original space.
* `DescentDatum.descentPullbackIso_naturality` and `DescentDatum.descentPullbackIso_cocycle`
  give naturality and the cocycle for integer powers via `descentPullbackIso_mul`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), §IX.3.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.DescentDatum

noncomputable section

variable {C : Type*} [Category* C] [HasPullbacks C] {S S' : C} {p : S' ⟶ S}
  {X Y : Over S'} (D : DescentDatum p X)

/-- Endomorphisms of the base over `S` act by transport on the total space. -/
def baseEndAction : End (Over.mk p) →* End X.left where
  toFun a := End.of (D.smul (X.hom ≫ a.asHom.left) (𝟙 _) (by
    have h : a.asHom.left ≫ p = p := Over.w a.asHom
    rw [Category.assoc, h, Category.id_comp]))
  map_one' := by
    refine congrArg End.of (D.smul_eq_self ?_)
    simp
  map_mul' a b := by
    refine congrArg End.of ?_
    dsimp only [End.mul_asHom, Over.comp_left]
    rw [comp_smul]
    simp only [Category.comp_id, smul_smul, smul_hom_assoc, Category.assoc]

/-- Forward transport covers the specified endomorphism. -/
@[reassoc (attr := simp)]
theorem baseEndAction_hom (a : End (Over.mk p)) :
    (D.baseEndAction a).asHom ≫ X.hom = X.hom ≫ a.asHom.left :=
  D.smul_hom _

/-- Move a point to the fibre over the image of its base point under `a`. -/
def baseAutMap (a : Aut (Over.mk p)) : X.left ⟶ X.left :=
  (D.baseEndAction (Aut.toEnd a)).asHom

/-- The transport is the action of the pair consisting of the new base point and the old point. -/
theorem baseAutMap_def (a : Aut (Over.mk p)) :
    D.baseAutMap a = pullback.lift (X.hom ≫ a.asIso.hom.left) (𝟙 _) (by
      have h : a.asIso.hom.left ≫ p = p := Over.w a.asIso.hom
      rw [Category.assoc, h, Category.id_comp]) ≫ D.act :=
  D.smul_def _

/-- The action covers the specified automorphism. -/
@[reassoc (attr := simp)]
theorem baseAutMap_hom (a : Aut (Over.mk p)) :
    D.baseAutMap a ≫ X.hom = X.hom ≫ a.asIso.hom.left :=
  D.baseEndAction_hom (Aut.toEnd a)

/-- The identity fixes the total space. -/
@[simp]
theorem baseAutMap_one : D.baseAutMap 1 = 𝟙 _ := by
  simp [baseAutMap]

/-- The cocycle gives composition in the order of the automorphism group. -/
@[reassoc]
theorem baseAutMap_mul (a b : Aut (Over.mk p)) :
    D.baseAutMap (a * b) = D.baseAutMap b ≫ D.baseAutMap a := by
  simp only [baseAutMap, map_mul, End.mul_asHom]

/-- The action of automorphisms over `S` on the total space of a descent datum. -/
def baseAutAction : Aut (Over.mk p) →* Aut X.left :=
  (Aut.unitsEndEquivAut _).toMonoidHom.comp (D.baseEndAction.comp Aut.toEnd).toHomUnits

/-- The underlying morphism is forward transport. -/
@[simp]
theorem baseAutAction_hom (a : Aut (Over.mk p)) :
    (D.baseAutAction a).asIso.hom = D.baseAutMap a :=
  (rfl)

/-- The inverse morphism transports along the inverse base automorphism. -/
@[simp]
theorem baseAutAction_inv (a : Aut (Over.mk p)) :
    (D.baseAutAction a).asIso.inv = D.baseAutMap a⁻¹ :=
  (rfl)

/-- On a base change, transport preserves the original family coordinate. -/
theorem _root_.CategoryTheory.Over.baseEndAction_baseChange (Z : Over S)
    (a : End (Over.mk p)) :
    ((baseChange p Z).baseEndAction a).asHom =
      pullback.map Z.hom p Z.hom p (𝟙 _) a.asHom.left (𝟙 _) (by simp)
        (by rw [Category.comp_id]; exact (Over.w a.asHom).symm) := by
  apply pullback.hom_ext <;> simp [baseEndAction]

/-- On a base change the action is the identity on the original family and `a` on the base. -/
theorem _root_.CategoryTheory.Over.baseAutAction_baseChange (Z : Over S)
    (a : Aut (Over.mk p)) :
    ((baseChange p Z).baseAutAction a).asIso.hom =
      pullback.map Z.hom p Z.hom p (𝟙 _) a.asIso.hom.left (𝟙 _) (by simp)
        (by rw [Category.comp_id]; exact (Over.w a.asIso.hom).symm) :=
  Z.baseEndAction_baseChange (Aut.toEnd a)

variable {D} in
/-- Morphisms of descent data commute with forward transport. -/
@[reassoc]
theorem Hom.baseEndAction_comp {E : DescentDatum p Y} (f : Hom D E)
    (a : End (Over.mk p)) :
    (D.baseEndAction a).asHom ≫ f.hom.left = f.hom.left ≫ (E.baseEndAction a).asHom := by
  simp [baseEndAction, f.smul_comp, comp_smul]

variable {D} in
/-- Morphisms of descent data intertwine the base automorphism actions. -/
@[reassoc]
theorem Hom.baseAutMap_comp {E : DescentDatum p Y} (f : Hom D E)
    (a : Aut (Over.mk p)) :
    D.baseAutMap a ≫ f.hom.left = f.hom.left ≫ E.baseAutMap a :=
  f.baseEndAction_comp (Aut.toEnd a)

/-- Pulling back along `a` identifies the new fibre with the old one by inverse transport. -/
def descentPullbackIso (a : Aut (Over.mk p)) :
    pullback a.asIso.hom.left X.hom ≅ X.left :=
  haveI : IsIso a.asIso.hom.left := (Over.forget S).map_isIso a.asIso.hom
  asIso (pullback.snd a.asIso.hom.left X.hom) ≪≫ (D.baseAutAction a).asIso.symm

/-- The comparison projects to the total space and applies inverse transport. -/
theorem descentPullbackIso_hom (a : Aut (Over.mk p)) :
    (D.descentPullbackIso a).hom = pullback.snd _ _ ≫ D.baseAutMap a⁻¹ :=
  (rfl)

/-- The inverse comparison retains the original base point. -/
@[reassoc (attr := simp)]
theorem descentPullbackIso_inv_fst (a : Aut (Over.mk p)) :
    (D.descentPullbackIso a).inv ≫ pullback.fst _ _ = X.hom := by
  rw [Iso.inv_comp_eq, descentPullbackIso_hom, Category.assoc, baseAutMap_hom,
    ← pullback.condition_assoc, Aut.inv_asIso]
  simp [← Over.comp_left]

/-- The inverse comparison transports the original point forward. -/
@[reassoc (attr := simp)]
theorem descentPullbackIso_inv_snd (a : Aut (Over.mk p)) :
    (D.descentPullbackIso a).inv ≫ pullback.snd _ _ = D.baseAutMap a := by
  rw [Iso.inv_comp_eq, descentPullbackIso_hom, Category.assoc, ← baseAutMap_mul,
    mul_inv_cancel, baseAutMap_one, Category.comp_id]

/-- The comparison lies over the first projection of the pullback. -/
@[reassoc (attr := simp)]
theorem descentPullbackIso_hom_fst (a : Aut (Over.mk p)) :
    (D.descentPullbackIso a).hom ≫ X.hom = pullback.fst _ _ :=
  ((Iso.inv_comp_eq _).mp (D.descentPullbackIso_inv_fst a)).symm

/-- After projection, the comparison for the `n`th power is the inverse power of the
automorphism on the total space. -/
theorem descentPullbackIso_zpow (a : Aut (Over.mk p)) (n : ℤ) :
    (D.descentPullbackIso (a ^ n)).hom =
      pullback.snd _ _ ≫ ((D.baseAutAction a) ^ (-n)).asIso.hom := by
  rw [zpow_neg, ← map_zpow, ← map_inv, descentPullbackIso_hom, baseAutAction_hom]

/-- The comparison commutes with morphisms of descent data, in particular with maps of
families and their automorphisms. -/
theorem descentPullbackIso_naturality {E : DescentDatum p Y} (f : Hom D E)
    (a : Aut (Over.mk p)) :
    pullback.map a.asIso.hom.left X.hom a.asIso.hom.left Y.hom
        (𝟙 _) f.hom.left (𝟙 _) (by simp) (by simp) ≫ (E.descentPullbackIso a).hom =
      (D.descentPullbackIso a).hom ≫ f.hom.left := by
  simp [descentPullbackIso_hom, f.baseAutMap_comp]

/-- The outer pullback along `a` and the inner pullback along `b` combine to pullback
along `b * a`. The two automorphisms need not commute. -/
theorem descentPullbackIso_mul (a b : Aut (Over.mk p)) :
    pullback.map a.asIso.hom.left (pullback.fst b.asIso.hom.left X.hom)
        a.asIso.hom.left X.hom (𝟙 _) (D.descentPullbackIso b).hom (𝟙 _)
        (by simp) (by simp) ≫ (D.descentPullbackIso a).hom =
      (pullbackRightPullbackFstIso b.asIso.hom.left X.hom a.asIso.hom.left).hom ≫
      (pullback.congrHom (show a.asIso.hom.left ≫ b.asIso.hom.left =
        (b * a).asIso.hom.left by rw [Aut.mul_asIso, Iso.trans_hom, Over.comp_left]) rfl).hom ≫
      (D.descentPullbackIso (b * a)).hom := by
  simp [descentPullbackIso_hom, pullback.congrHom, ← baseAutMap_mul, mul_inv_rev]

/-- On the iterated pullback, applying the two comparisons in succession gives the comparison
for the sum of the exponents. -/
theorem descentPullbackIso_cocycle (a : Aut (Over.mk p)) (m n : ℤ) :
    pullback.map (a ^ m).asIso.hom.left (pullback.fst (a ^ n).asIso.hom.left X.hom)
        (a ^ m).asIso.hom.left X.hom (𝟙 _) (D.descentPullbackIso (a ^ n)).hom (𝟙 _)
        (by simp) (by simp) ≫ (D.descentPullbackIso (a ^ m)).hom =
      (pullbackRightPullbackFstIso (a ^ n).asIso.hom.left X.hom
        (a ^ m).asIso.hom.left).hom ≫
      (pullback.congrHom (show (a ^ m).asIso.hom.left ≫ (a ^ n).asIso.hom.left =
        (a ^ (m + n)).asIso.hom.left by
          rw [add_comm, zpow_add, Aut.mul_asIso, Iso.trans_hom, Over.comp_left]) rfl).hom ≫
      (D.descentPullbackIso (a ^ (m + n))).hom := by
  rw [D.descentPullbackIso_mul]
  simp [descentPullbackIso_hom, pullback.congrHom, zpow_add, mul_inv_rev,
    (Commute.zpow_zpow_self a m n).inv_inv.eq]

end

end TauCeti.DescentDatum
