/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum

/-!
# Descent along automorphisms of the base

A descent datum on an object over `S'` moves a point to any fibre over the same point of `S`.
An automorphism of `S'` over `S` therefore acts on the total space. The isomorphism from the
pullback along this automorphism to the original object uses the inverse action.

## Main results

* `DescentDatum.baseAutAction` gives the action on the total space.
* `DescentDatum.baseAutAction_baseChange` computes this action for canonical descent.
* `DescentDatum.descentPullbackIso` identifies the pullback with the original space.
* `DescentDatum.descentPullbackIso_naturality` and `DescentDatum.descentPullbackIso_cocycle`
  give naturality and the cocycle for integer powers.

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

/-- Move a point to the fibre over the image of its base point under `a`. -/
def baseAutMap (a : Aut (Over.mk p)) : X.left ⟶ X.left :=
  pullback.lift (X.hom ≫ a.asIso.hom.left) (𝟙 _) (by
    have h : a.asIso.hom.left ≫ p = p := Over.w a.asIso.hom
    rw [Category.assoc, h, Category.id_comp]) ≫ D.act

/-- The action covers the specified automorphism. -/
@[reassoc (attr := simp)]
theorem baseAutMap_hom (a : Aut (Over.mk p)) :
    D.baseAutMap a ≫ X.hom = X.hom ≫ a.asIso.hom.left := by
  simp [baseAutMap]

/-- The identity fixes the total space. -/
@[simp]
theorem baseAutMap_one : D.baseAutMap 1 = 𝟙 _ := by
  simp [baseAutMap]

/-- The cocycle gives composition in the order of the automorphism group. -/
@[reassoc]
theorem baseAutMap_mul (a b : Aut (Over.mk p)) :
    D.baseAutMap (a * b) = D.baseAutMap b ≫ D.baseAutMap a := by
  symm
  unfold baseAutMap
  rw [← Category.assoc]
  let c := X.hom ≫ b.asIso.hom.left
  let d := c ≫ a.asIso.hom.left
  have hc : c ≫ p = 𝟙 X.left ≫ X.hom ≫ p := by
    have h : b.asIso.hom.left ≫ p = p := Over.w b.asIso.hom
    rw [Category.id_comp, Category.assoc, h]
  have hd : d ≫ p = (pullback.lift c (𝟙 _) hc ≫ D.act) ≫ X.hom ≫ p := by
    have h : a.asIso.hom.left ≫ p = p := Over.w a.asIso.hom
    rw [Category.assoc, h]
    simp
  have h := D.lift_lift_act_comp_act d c (𝟙 _) hc hd
  refine Eq.trans (congrArg (· ≫ D.act) (pullback.hom_ext ?_ ?_)) (h.trans ?_)
  · simp [d, c]
  · simp [c]
  · congr 1
    apply pullback.hom_ext <;> simp [d, c]

/-- The action of automorphisms over `S` on the total space of a descent datum. -/
def baseAutAction : Aut (Over.mk p) →* Aut X.left where
  toFun a := Aut.of {
    hom := D.baseAutMap a
    inv := D.baseAutMap a⁻¹
    hom_inv_id := by rw [← baseAutMap_mul, inv_mul_cancel, baseAutMap_one]
    inv_hom_id := by rw [← baseAutMap_mul, mul_inv_cancel, baseAutMap_one] }
  map_one' := by
    apply Aut.isoEquiv.injective
    exact Iso.ext D.baseAutMap_one
  map_mul' a b := by
    apply Aut.isoEquiv.injective
    exact Iso.ext (D.baseAutMap_mul a b)

/-- On a base change the action is the identity on the original family and `a` on the base. -/
theorem baseAutAction_baseChange (Z : Over S) (a : Aut (Over.mk p)) :
    ((baseChange p Z).baseAutAction a).asIso.hom =
      pullback.map Z.hom p Z.hom p (𝟙 _) a.asIso.hom.left (𝟙 _) (by simp)
        (by rw [Category.comp_id]; exact (Over.w a.asIso.hom).symm) := by
  apply pullback.hom_ext
  · simp [baseAutAction, baseAutMap]
  · simp [baseAutAction, baseAutMap]

/-- Pulling back along `a` identifies the new fibre with the old one by inverse transport. -/
def descentPullbackIso (a : Aut (Over.mk p)) :
    pullback a.asIso.hom.left X.hom ≅ X.left where
  hom := pullback.snd _ _ ≫ D.baseAutMap a⁻¹
  inv := pullback.lift X.hom (D.baseAutMap a) (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp, baseAutMap_hom]
      rw [← pullback.condition_assoc, Aut.inv_asIso]
      simp [← Over.comp_left]
    · simp [← baseAutMap_mul]
  inv_hom_id := by simp [← baseAutMap_mul]

/-- The comparison lies over the first projection of the pullback. -/
@[reassoc (attr := simp)]
theorem descentPullbackIso_hom_fst (a : Aut (Over.mk p)) :
    (D.descentPullbackIso a).hom ≫ X.hom = pullback.fst _ _ := by
  simp only [descentPullbackIso, Category.assoc, baseAutMap_hom, Aut.inv_asIso]
  rw [← pullback.condition_assoc]
  simp [← Over.comp_left]

/-- After projection, the comparison for the `n`th power is the inverse power of the
automorphism on the total space. -/
theorem descentPullbackIso_zpow (a : Aut (Over.mk p)) (n : ℤ) :
    (D.descentPullbackIso (a ^ n)).hom =
      pullback.snd _ _ ≫ ((D.baseAutAction a) ^ (-n)).asIso.hom := by
  rw [zpow_neg, ← map_zpow, ← map_inv]
  rfl

/-- The comparison commutes with morphisms of descent data, in particular with maps of
families and their automorphisms. -/
theorem descentPullbackIso_naturality {E : DescentDatum p Y} (f : Hom D E)
    (a : Aut (Over.mk p)) :
    pullback.map a.asIso.hom.left X.hom a.asIso.hom.left Y.hom
        (𝟙 _) f.hom.left (𝟙 _) (by simp) (by simp) ≫ (E.descentPullbackIso a).hom =
      (D.descentPullbackIso a).hom ≫ f.hom.left := by
  have h : f.hom.left ≫ E.baseAutMap a⁻¹ = D.baseAutMap a⁻¹ ≫ f.hom.left := by
    unfold baseAutMap
    rw [Category.assoc, ← f.map_act, ← Category.assoc, ← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp
  simp [descentPullbackIso, h]

/-- On the iterated pullback, applying the two comparisons in succession gives the comparison
for the sum of the exponents. -/
theorem descentPullbackIso_cocycle (a : Aut (Over.mk p)) (m n : ℤ) :
    pullback.map (a ^ m).asIso.hom.left (pullback.fst (a ^ n).asIso.hom.left X.hom)
        (a ^ m).asIso.hom.left X.hom (𝟙 _) (D.descentPullbackIso (a ^ n)).hom (𝟙 _)
        (by simp) (by simp) ≫ (D.descentPullbackIso (a ^ m)).hom =
      (pullbackRightPullbackFstIso (a ^ n).asIso.hom.left X.hom
        (a ^ m).asIso.hom.left).hom ≫
      (pullback.congrHom (show (a ^ m).asIso.hom.left ≫ (a ^ n).asIso.hom.left =
        (a ^ (m + n)).asIso.hom.left by rw [add_comm, zpow_add]; rfl) rfl).hom ≫
      (D.descentPullbackIso (a ^ (m + n))).hom := by
  simp [descentPullbackIso, pullback.congrHom, ← baseAutMap_mul, zpow_add, mul_inv_rev,
    show (a ^ m)⁻¹ * (a ^ n)⁻¹ = (a ^ n)⁻¹ * (a ^ m)⁻¹ by
      rw [← mul_inv_rev, ← mul_inv_rev, ← zpow_add, ← zpow_add, add_comm]]

end

end TauCeti.DescentDatum

