/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum.Points

/-!
# Descent along endomorphisms of the base

A descent datum on an object over `S'` moves a point to any fibre over the same point of `S`.
An endomorphism of `S'` over `S` therefore acts on the total space. The pullback along it
is isomorphic to the original object. For automorphisms the comparison uses the inverse action.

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

/-- Forward transport acts on the identity point with the new base coordinate. -/
theorem baseEndAction_def (a : End (Over.mk p)) :
    (D.baseEndAction a).asHom = D.smul (X.hom ≫ a.asHom.left) (𝟙 _) (by
      have h : a.asHom.left ≫ p = p := Over.w a.asHom
      rw [Category.assoc, h, Category.id_comp]) :=
  (rfl)

/-- Forward transport covers the specified endomorphism. -/
@[reassoc (attr := simp)]
theorem baseEndAction_hom (a : End (Over.mk p)) :
    (D.baseEndAction a).asHom ≫ X.hom = X.hom ≫ a.asHom.left :=
  D.smul_hom _

/-- The action of automorphisms over `S` on the total space of a descent datum. -/
def baseAutAction : Aut (Over.mk p) →* Aut X.left :=
  (Aut.unitsEndEquivAut _).toMonoidHom.comp (D.baseEndAction.comp Aut.toEnd).toHomUnits

/-- The underlying morphism is forward transport. -/
@[simp]
theorem baseAutAction_hom (a : Aut (Over.mk p)) :
    (D.baseAutAction a).asIso.hom = (D.baseEndAction (Aut.toEnd a)).asHom :=
  (rfl)

/-- The inverse morphism transports along the inverse base automorphism. -/
@[simp]
theorem baseAutAction_inv (a : Aut (Over.mk p)) :
    (D.baseAutAction a).asIso.inv = (D.baseEndAction (Aut.toEnd a⁻¹)).asHom :=
  (rfl)

/-- On a base change, transport preserves the original family coordinate. -/
theorem _root_.CategoryTheory.Over.baseEndAction_baseChange (Z : Over S)
    (a : End (Over.mk p)) :
    ((baseChange p Z).baseEndAction a).asHom =
      pullback.map Z.hom p Z.hom p (𝟙 _) a.asHom.left (𝟙 _) (by simp)
        (by rw [Category.comp_id]; exact (Over.w a.asHom).symm) := by
  refine ((baseChange p Z).baseEndAction_def a).trans ?_
  apply pullback.hom_ext <;> simp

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
  simp [baseEndAction_def, f.smul_comp, comp_smul]

/-- Forward transport along a base endomorphism is Cartesian. -/
theorem isPullback_baseEndAction (a : End (Over.mk p)) :
    IsPullback X.hom (D.baseEndAction a).asHom a.asHom.left X.hom := by
  rw [baseEndAction_def]
  exact (D.isPullback_smul (IsPullback.of_id_fst (f := X.hom))
    (s' := a.asHom.left) ((Over.w a.asHom).trans (Category.id_comp p).symm)).flip

/-- Pullback along a base endomorphism recovers the original family by descent. -/
def descentPullbackIso (a : End (Over.mk p)) :
    pullback a.asHom.left X.hom ≅ X.left :=
  (D.isPullback_baseEndAction a).isoPullback.symm

/-- The inverse comparison retains the original base point. -/
@[reassoc (attr := simp)]
theorem descentPullbackIso_inv_fst (a : End (Over.mk p)) :
    (D.descentPullbackIso a).inv ≫ pullback.fst _ _ = X.hom :=
  (D.isPullback_baseEndAction a).isoPullback_hom_fst

/-- The inverse comparison transports the original point forward. -/
@[reassoc (attr := simp)]
theorem descentPullbackIso_inv_snd (a : End (Over.mk p)) :
    (D.descentPullbackIso a).inv ≫ pullback.snd _ _ = (D.baseEndAction a).asHom :=
  (D.isPullback_baseEndAction a).isoPullback_hom_snd

/-- The comparison lies over the first projection of the pullback. -/
@[reassoc (attr := simp)]
theorem descentPullbackIso_hom_fst (a : End (Over.mk p)) :
    (D.descentPullbackIso a).hom ≫ X.hom = pullback.fst _ _ :=
  ((Iso.inv_comp_eq _).mp (D.descentPullbackIso_inv_fst a)).symm

/-- The comparison transports the second projection to the fibre of the first. -/
theorem descentPullbackIso_hom_eq_smul (a : End (Over.mk p)) :
    (D.descentPullbackIso a).hom =
      D.smul (pullback.fst a.asHom.left X.hom) (pullback.snd _ _) (by
        have h : a.asHom.left ≫ p = p := Over.w a.asHom
        rw [← pullback.condition_assoc, h]) := by
  rw [← cancel_epi (D.descentPullbackIso a).inv, Iso.inv_hom_id, comp_smul,
    D.smul_congr (D.descentPullbackIso_inv_fst a) (D.descentPullbackIso_inv_snd a)]
  simp only [baseEndAction_def, smul_smul]
  exact (D.smul_eq_self (Category.id_comp _).symm).symm

/-- For an automorphism the comparison projects and applies inverse transport. -/
theorem descentPullbackIso_hom (a : Aut (Over.mk p)) :
    (D.descentPullbackIso (Aut.toEnd a)).hom =
      pullback.snd _ _ ≫ (D.baseAutAction a⁻¹).asIso.hom := by
  rw [← cancel_epi (D.descentPullbackIso (Aut.toEnd a)).inv, Iso.inv_hom_id,
    ← Category.assoc, descentPullbackIso_inv_snd, ← baseAutAction_hom, map_inv,
    Aut.inv_asIso, Iso.symm_hom, Iso.hom_inv_id]

/-- After projection, the comparison for the `n`th power is the inverse power of the
automorphism on the total space. -/
theorem descentPullbackIso_zpow (a : Aut (Over.mk p)) (n : ℤ) :
    (D.descentPullbackIso (Aut.toEnd (a ^ n))).hom =
      pullback.snd _ _ ≫ ((D.baseAutAction a) ^ (-n)).asIso.hom := by
  rw [zpow_neg, ← map_zpow, ← map_inv, descentPullbackIso_hom]

/-- The comparison commutes with morphisms of descent data, in particular with maps of
families and their automorphisms. -/
theorem descentPullbackIso_naturality {E : DescentDatum p Y} (f : Hom D E)
    (a : End (Over.mk p)) :
    pullback.map a.asHom.left X.hom a.asHom.left Y.hom
        (𝟙 _) f.hom.left (𝟙 _) (by simp) (by simp) ≫ (E.descentPullbackIso a).hom =
      (D.descentPullbackIso a).hom ≫ f.hom.left := by
  rw [descentPullbackIso_hom_eq_smul, descentPullbackIso_hom_eq_smul, comp_smul, f.smul_comp]
  apply E.smul_congr <;> simp

private theorem descentPullbackIso_comp (a b c : End (Over.mk p))
    (hc : a.asHom.left ≫ b.asHom.left = c.asHom.left) :
    pullback.map a.asHom.left (pullback.fst b.asHom.left X.hom)
        a.asHom.left X.hom (𝟙 _) (D.descentPullbackIso b).hom (𝟙 _)
        (by simp) (by simp) ≫ (D.descentPullbackIso a).hom =
      (pullbackRightPullbackFstIso b.asHom.left X.hom a.asHom.left).hom ≫
      (pullback.congrHom hc rfl).hom ≫ (D.descentPullbackIso c).hom := by
  simp [descentPullbackIso_hom_eq_smul, comp_smul, pullback.congrHom]

/-- The outer pullback along `a` and the inner pullback along `b` combine to pullback
along `b * a`. The two endomorphisms need not commute. -/
theorem descentPullbackIso_mul (a b : End (Over.mk p)) :
    pullback.map a.asHom.left (pullback.fst b.asHom.left X.hom)
        a.asHom.left X.hom (𝟙 _) (D.descentPullbackIso b).hom (𝟙 _)
        (by simp) (by simp) ≫ (D.descentPullbackIso a).hom =
      (pullbackRightPullbackFstIso b.asHom.left X.hom a.asHom.left).hom ≫
      (pullback.congrHom (show a.asHom.left ≫ b.asHom.left =
        (b * a).asHom.left by rw [End.mul_asHom, Over.comp_left]) rfl).hom ≫
      (D.descentPullbackIso (b * a)).hom :=
  D.descentPullbackIso_comp a b (b * a) (by rw [End.mul_asHom, Over.comp_left])

/-- On the iterated pullback, applying the two comparisons in succession gives the comparison
for the sum of the exponents. -/
theorem descentPullbackIso_cocycle (a : Aut (Over.mk p)) (m n : ℤ) :
    pullback.map (a ^ m).asIso.hom.left (pullback.fst (a ^ n).asIso.hom.left X.hom)
        (a ^ m).asIso.hom.left X.hom (𝟙 _) (D.descentPullbackIso (Aut.toEnd (a ^ n))).hom (𝟙 _)
        (by simp) (by
          rw [Category.comp_id]
          exact (D.descentPullbackIso_hom_fst (Aut.toEnd (a ^ n))).symm) ≫
      (D.descentPullbackIso (Aut.toEnd (a ^ m))).hom =
      (pullbackRightPullbackFstIso (a ^ n).asIso.hom.left X.hom
        (a ^ m).asIso.hom.left).hom ≫
      (pullback.congrHom (show (a ^ m).asIso.hom.left ≫ (a ^ n).asIso.hom.left =
        (a ^ (m + n)).asIso.hom.left by
          rw [add_comm, zpow_add, Aut.mul_asIso, Iso.trans_hom, Over.comp_left]) rfl).hom ≫
      (D.descentPullbackIso (Aut.toEnd (a ^ (m + n)))).hom := by
  -- The underlying map of `Aut.toEnd x` is definitionally `x.asIso.hom`.
  exact D.descentPullbackIso_comp (Aut.toEnd (a ^ m)) (Aut.toEnd (a ^ n))
    (Aut.toEnd (a ^ (m + n))) (by
      change (a ^ m).asIso.hom.left ≫ (a ^ n).asIso.hom.left = (a ^ (m + n)).asIso.hom.left
      rw [add_comm, zpow_add, Aut.mul_asIso, Iso.trans_hom, Over.comp_left])

end

end TauCeti.DescentDatum
