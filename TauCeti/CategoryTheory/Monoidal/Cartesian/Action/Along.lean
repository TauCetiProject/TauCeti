/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import TauCeti.CategoryTheory.Monoidal.Cartesian.SMulVAddDistrib

/-!
# Actions which are compatible along a functor

Let `P : D ⥤ C` be a functor between cartesian monoidal categories, let an additive monoid object
`E` of `C` act on `X`, and let an additive monoid object `E'` of `D` act on `X'`. Morphisms
`p : P.obj E' ⟶ E` and `q : P.obj X' ⟶ X` send a point `T ⟶ E'` to the point `P.obj T ⟶ E`, and
similarly for `X'`. This file defines what it means for them to be compatible with the additions and
the actions, without any assumption that `P` preserves products.

The main example is the functor `Over.map g : Over Y ⥤ Over X` for a morphism `g : Y ⟶ X`, which
does not preserve products, with `E'` and `X'` the base changes of `E` and `X`. There a point of
`E'` over `T ⟶ Y` is the same as a point of `E` over the composite `T ⟶ Y ⟶ X`. If the points of
`X'` over `T` inject in this way into the points of `X` over `P.obj T`, there is at most one action
of `E'` on `X'` which is compatible with that of `E`. If they are the points of `X` over `P.obj T`,
`E` is a group object and `p` is additive on points, then such an action exists: the pulled-back
action.

## Main declarations

* `TauCeti.CategoryTheory.AddModObj.IsCompatibleAlong`: the compatibility of `p` and `q` with the
  additions and the actions.
* `TauCeti.CategoryTheory.AddModObj.ofBijective`: the pulled-back action, with
  `TauCeti.CategoryTheory.AddModObj.isCompatibleAlong_ofBijective`, and its uniqueness
  `CategoryTheory.AddModObj.ext_of_isCompatibleAlong`.
* `TauCeti.CategoryTheory.AddModObj.IsCompatibleAlong.smulVAddDistribClass`: the pulled-back action
  distributes over the action of a monoid object if the given action does.
-/

public section

universe v₁ v u₁ u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AddMonObj

namespace TauCeti.CategoryTheory.AddModObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {D : Type u₁}
  [Category.{v₁} D] [CartesianMonoidalCategory D] {P : D ⥤ C} {E' X' : D} {E X : C}

/-- Morphisms `p : P.obj E' ⟶ E` and `q : P.obj X' ⟶ X` are compatible with the additions of `E`
and `E'` and their actions on `X` and `X'` if the induced maps from the points of `E'` and `X'` over
`T` to the points of `E` and `X` over `P.obj T` are. -/
structure IsCompatibleAlong [AddMonObj E'] [AddModObj E' X'] [AddMonObj E] [AddModObj E X]
    (p : P.obj E' ⟶ E) (q : P.obj X' ⟶ X) : Prop where
  /-- The map on points of `E'` is additive. -/
  map_add {T : D} (a b : T ⟶ E') : P.map (a + b) ≫ p = P.map a ≫ p + P.map b ≫ p
  /-- The maps on points are compatible with the actions. -/
  map_vadd {T : D} (a : T ⟶ E') (x : T ⟶ X') :
    P.map (a +ᵥ x) ≫ q = (P.map a ≫ p) +ᵥ (P.map x ≫ q)

/-- If the points of `X'` over `T` map injectively to the points of `X` over `P.obj T`, there is at
most one action of `E'` on `X'` which is compatible with the action of `E` on `X`. -/
lemma _root_.CategoryTheory.AddModObj.ext_of_isCompatibleAlong [AddMonObj E'] [AddMonObj E]
    [AddModObj E X] {p : P.obj E' ⟶ E} {q : P.obj X' ⟶ X}
    (hq : ∀ T : D, Function.Injective fun x : T ⟶ X' ↦ P.map x ≫ q)
    (m₁ m₂ : AddModObj E' X') (h₁ : @IsCompatibleAlong _ _ _ _ _ _ _ _ _ _ _ _ m₁ _ _ p q)
    (h₂ : @IsCompatibleAlong _ _ _ _ _ _ _ _ _ _ _ _ m₂ _ _ p q) : m₁ = m₂ := by
  -- compatibility at the universal point determines the action morphism
  have key (m : AddModObj E' X') (h : IsCompatibleAlong p q) :
      P.map m.vadd ≫ q = (P.map (fst E' X') ≫ p) +ᵥ (P.map (snd E' X') ≫ q) := by
    simpa only [Hom.vadd_def, lift_fst_snd, Category.id_comp] using
      h.map_vadd (fst E' X') (snd E' X')
  exact _root_.CategoryTheory.AddModObj.ext _ _ (hq _ ((key m₁ h₁).trans (key m₂ h₂).symm))

section OfBijective

variable [AddMonObj E'] [AddGrpObj E] [AddModObj E X] {p : P.obj E' ⟶ E} {q : P.obj X' ⟶ X}

/-- The action morphism of the pulled-back action `ofBijective`. -/
noncomputable def ofBijectiveVadd (p : P.obj E' ⟶ E)
    (hq : ∀ T : D, Function.Bijective fun x : T ⟶ X' ↦ P.map x ≫ q) : E' ⊗ X' ⟶ X' :=
  ((hq _).2 ((P.map (fst E' X') ≫ p) +ᵥ (P.map (snd E' X') ≫ q))).choose

omit [AddMonObj E'] in
/-- The action of `E` on the images of the components of a point `f` of `E' ⊗ X'` is the image of
`f` under the action morphism of the pulled-back action. -/
lemma map_comp_ofBijectiveVadd_comp (p : P.obj E' ⟶ E)
    (hq : ∀ T : D, Function.Bijective fun x : T ⟶ X' ↦ P.map x ≫ q) {T : D} (f : T ⟶ E' ⊗ X') :
    P.map (f ≫ ofBijectiveVadd p hq) ≫ q =
      (P.map (f ≫ fst E' X') ≫ p) +ᵥ (P.map (f ≫ snd E' X') ≫ q) := by
  have h : P.map (ofBijectiveVadd p hq) ≫ q = _ :=
    ((hq _).2 ((P.map (fst E' X') ≫ p) +ᵥ (P.map (snd E' X') ≫ q))).choose_spec
  simp [h, Hom.vadd_def, comp_lift_assoc]

/-- **The pulled-back action.** If `p : P.obj E' ⟶ E` is additive on points and the points of `X'`
over `T` are the points of `X` over `P.obj T`, through `q : P.obj X' ⟶ X`, then the action of `E` on
`X` induces an action of `E'` on `X'`. It is the unique action for which `p` and `q` are compatible
(`CategoryTheory.AddModObj.ext_of_isCompatibleAlong`). -/
@[implicit_reducible]
noncomputable def ofBijective
    (hp : ∀ {T : D} (a b : T ⟶ E'), P.map (a + b) ≫ p = P.map a ≫ p + P.map b ≫ p)
    (hq : ∀ T : D, Function.Bijective fun x : T ⟶ X' ↦ P.map x ≫ q) : AddModObj E' X' where
  vadd := ofBijectiveVadd p hq
  zero_vadd := by
    have hp₀ {T : D} : P.map (0 : T ⟶ E') ≫ p = 0 := by simpa using hp (0 : T ⟶ E') 0
    apply (hq _).1
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso]
    rw [map_comp_ofBijectiveVadd_comp, whiskerRight_fst, whiskerRight_snd, leftUnitor_hom,
      toUnit_unique (fst _ _) (toUnit _), ← Hom.zero_def, hp₀, zero_vadd]
  add_vadd := by
    apply (hq _).1
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionAssocIso, selfLeftAction_actionObj, ← Category.assoc,
      map_comp_ofBijectiveVadd_comp]
    have h : (α_ E' E' X').hom ≫ snd E' (E' ⊗ X') = lift (fst _ _ ≫ snd _ _) (snd _ _) := by
      ext <;> simp
    have h' : fst (E' ⊗ E') X' ≫ σ[E'] = fst _ _ ≫ fst _ _ + fst _ _ ≫ snd _ _ := by
      rw [Hom.add_def, ← comp_lift, lift_fst_snd, Category.comp_id]
    simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, whiskerLeft_fst,
      whiskerLeft_snd, h', hp, associator_hom_fst, reassoc_of% h, map_comp_ofBijectiveVadd_comp,
      lift_fst, lift_snd, add_vadd]

/-- The morphisms `p` and `q` are compatible with the action of `E` on `X` and the pulled-back
action `ofBijective hp hq` of `E'` on `X'`. -/
lemma isCompatibleAlong_ofBijective
    (hp : ∀ {T : D} (a b : T ⟶ E'), P.map (a + b) ≫ p = P.map a ≫ p + P.map b ≫ p)
    (hq : ∀ T : D, Function.Bijective fun x : T ⟶ X' ↦ P.map x ≫ q) :
    letI := ofBijective hp hq
    IsCompatibleAlong p q :=
  letI := ofBijective hp hq
  { map_add := hp
    map_vadd a x := by
      have h := map_comp_ofBijectiveVadd_comp p hq (lift a x)
      rwa [lift_fst, lift_snd] at h }

end OfBijective

/-- Let monoid objects `R` and `R'` act on `E` and `X` and on `E'` and `X'`, compatibly along `P`,
and suppose that the points of `X'` over `T` map injectively to the points of `X` over `P.obj T`. If
`c • (e +ᵥ x) = c • e +ᵥ c • x` holds for `R`, `E` and `X`, then it holds for `R'`, `E'` and
`X'`. -/
lemma IsCompatibleAlong.smulVAddDistribClass [AddMonObj E'] [AddModObj E' X'] [AddMonObj E]
    [AddModObj E X] {p : P.obj E' ⟶ E} {q : P.obj X' ⟶ X} (h : IsCompatibleAlong p q)
    (hq : ∀ T : D, Function.Injective fun x : T ⟶ X' ↦ P.map x ≫ q) {R' : D} {R : C} [MonObj R']
    [MonObj R] [ModObj R' E'] [ModObj R' X'] [ModObj R E] [ModObj R X] [SMulVAddDistribClass R E X]
    (r : P.obj R' ⟶ R)
    (hp : ∀ {T : D} (c : T ⟶ R') (e : T ⟶ E'),
      P.map (c • e) ≫ p = (P.map c ≫ r) • (P.map e ≫ p))
    (hr : ∀ {T : D} (c : T ⟶ R') (x : T ⟶ X'),
      P.map (c • x) ≫ q = (P.map c ≫ r) • (P.map x ≫ q)) :
    SMulVAddDistribClass R' E' X' where
  smul_vadd_distrib c e x := hq _ <| by
    dsimp only
    rw [hr, h.map_vadd, smul_vadd_distrib, h.map_vadd, hp, hr]

end TauCeti.CategoryTheory.AddModObj
