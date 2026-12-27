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

Let `P : D ⥤ C` be a functor between cartesian monoidal categories, let a monoid object `G` of `C`
act on `X`, and let a monoid object `G'` of `D` act on `X'`. Morphisms `p : P.obj G' ⟶ G` and
`q : P.obj X' ⟶ X` send a point `T ⟶ G'` to the point `P.obj T ⟶ G`, and similarly for `X'`. This
file defines what it means for them to be compatible with the multiplications and the actions,
without any assumption that `P` preserves products. Everything is stated for multiplicative and for
additive monoid objects.

The main example is the functor `Over.map g : Over Y ⥤ Over X` for a morphism `g : Y ⟶ X`, which
does not preserve products, with `G'` and `X'` the base changes of `G` and `X`. There a point of
`G'` over `T ⟶ Y` is the same as a point of `G` over the composite `T ⟶ Y ⟶ X`. If the points of
`X'` over `T` inject in this way into the points of `X` over `P.obj T`, there is at most one action
of `G'` on `X'` which is compatible with that of `G`. If they are the points of `X` over `P.obj T`,
`G` is a group object and `p` is multiplicative on points, then such an action exists: the
pulled-back action.

## Main declarations

* `TauCeti.CategoryTheory.ModObj.IsCompatibleAlong`,
  `TauCeti.CategoryTheory.AddModObj.IsCompatibleAlong`: the compatibility of `p` and `q` with the
  multiplications, or additions, and the actions.
* `TauCeti.CategoryTheory.ModObj.ofBijective`, `TauCeti.CategoryTheory.AddModObj.ofBijective`: the
  pulled-back action, with `TauCeti.CategoryTheory.ModObj.isCompatibleAlong_ofBijective`, and its
  uniqueness `CategoryTheory.ModObj.ext_of_isCompatibleAlong`.
* `TauCeti.CategoryTheory.AddModObj.IsCompatibleAlong.smulVAddDistribClass`: the pulled-back action
  of an additive monoid object distributes over the action of a monoid object if the given action
  does.
-/

public section

universe v₁ v u₁ u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AddMonObj

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {D : Type u₁}
  [Category.{v₁} D] [CartesianMonoidalCategory D] {P : D ⥤ C}

/-- Morphisms `p : P.obj G' ⟶ G` and `q : P.obj X' ⟶ X` are compatible with the additions of `G`
and `G'` and their actions on `X` and `X'` if the induced maps from the points of `G'` and `X'` over
`T` to the points of `G` and `X` over `P.obj T` are. -/
structure AddModObj.IsCompatibleAlong {G' X' : D} {G X : C} [AddMonObj G'] [AddModObj G' X']
    [AddMonObj G] [AddModObj G X] (p : P.obj G' ⟶ G) (q : P.obj X' ⟶ X) : Prop where
  /-- The map on points of `G'` is additive. -/
  map_add {T : D} (a b : T ⟶ G') : P.map (a + b) ≫ p = P.map a ≫ p + P.map b ≫ p
  /-- The maps on points are compatible with the actions. -/
  map_vadd {T : D} (a : T ⟶ G') (x : T ⟶ X') :
    P.map (a +ᵥ x) ≫ q = (P.map a ≫ p) +ᵥ (P.map x ≫ q)

namespace ModObj

variable {G' X' : D} {G X : C}

/-- Morphisms `p : P.obj G' ⟶ G` and `q : P.obj X' ⟶ X` are compatible with the multiplications of
`G` and `G'` and their actions on `X` and `X'` if the induced maps from the points of `G'` and `X'`
over `T` to the points of `G` and `X` over `P.obj T` are. -/
@[to_additive existing AddModObj.IsCompatibleAlong]
structure IsCompatibleAlong [MonObj G'] [ModObj G' X'] [MonObj G] [ModObj G X]
    (p : P.obj G' ⟶ G) (q : P.obj X' ⟶ X) : Prop where
  /-- The map on points of `G'` is multiplicative. -/
  map_mul {T : D} (a b : T ⟶ G') : P.map (a * b) ≫ p = (P.map a ≫ p) * (P.map b ≫ p)
  /-- The maps on points are compatible with the actions. -/
  map_smul {T : D} (a : T ⟶ G') (x : T ⟶ X') :
    P.map (a • x) ≫ q = (P.map a ≫ p) • (P.map x ≫ q)

/-- If the points of `X'` over `T` map injectively to the points of `X` over `P.obj T`, there is at
most one action of `G'` on `X'` which is compatible with the action of `G` on `X`. -/
@[to_additive
/-- If the points of `X'` over `T` map injectively to the points of `X` over `P.obj T`, there is at
most one action of `G'` on `X'` which is compatible with the action of `G` on `X`. -/]
lemma _root_.CategoryTheory.ModObj.ext_of_isCompatibleAlong [MonObj G'] [MonObj G]
    [ModObj G X] {p : P.obj G' ⟶ G} {q : P.obj X' ⟶ X}
    (hq : ∀ T : D, Function.Injective fun x : T ⟶ X' ↦ P.map x ≫ q)
    (m₁ m₂ : ModObj G' X') (h₁ : @IsCompatibleAlong _ _ _ _ _ _ _ _ _ _ _ _ m₁ _ _ p q)
    (h₂ : @IsCompatibleAlong _ _ _ _ _ _ _ _ _ _ _ _ m₂ _ _ p q) : m₁ = m₂ := by
  -- compatibility at the universal point determines the action morphism
  have key (m : ModObj G' X') (h : IsCompatibleAlong p q) :
      P.map m.smul ≫ q = (P.map (fst G' X') ≫ p) • (P.map (snd G' X') ≫ q) := by
    simpa only [Hom.smul_def, lift_fst_snd, Category.id_comp] using
      h.map_smul (fst G' X') (snd G' X')
  exact _root_.CategoryTheory.ModObj.ext _ _ (hq _ ((key m₁ h₁).trans (key m₂ h₂).symm))

/-- A morphism `p : P.obj G' ⟶ G` to a group object which is multiplicative on points sends the unit
point to the unit point. -/
@[to_additive AddModObj.map_zero_comp_of_map_add_comp
/-- A morphism `p : P.obj G' ⟶ G` to an additive group object which is additive on points sends the
zero point to the zero point. -/]
lemma map_one_comp_of_map_mul_comp [MonObj G'] [GrpObj G] {p : P.obj G' ⟶ G}
    (hp : ∀ {T : D} (a b : T ⟶ G'), P.map (a * b) ≫ p = (P.map a ≫ p) * (P.map b ≫ p)) {T : D} :
    P.map (1 : T ⟶ G') ≫ p = 1 := by
  simpa using hp (1 : T ⟶ G') 1

/-- Compatible morphisms to a group object and an object it acts on send the unit point to the unit
point. -/
@[to_additive
/-- Compatible morphisms to an additive group object and an object it acts on send the zero point to
the zero point. -/]
lemma IsCompatibleAlong.map_one [MonObj G'] [ModObj G' X'] [GrpObj G] [ModObj G X]
    {p : P.obj G' ⟶ G} {q : P.obj X' ⟶ X} (h : IsCompatibleAlong p q) {T : D} :
    P.map (1 : T ⟶ G') ≫ p = 1 :=
  map_one_comp_of_map_mul_comp h.map_mul

section OfBijective

variable [MonObj G'] [GrpObj G] [ModObj G X] {p : P.obj G' ⟶ G} {q : P.obj X' ⟶ X}

/-- The action morphism of the pulled-back action `ofBijective`. -/
@[to_additive AddModObj.ofBijectiveVAdd
/-- The action morphism of the pulled-back action `ofBijective`. -/]
private noncomputable def ofBijectiveSMul (p : P.obj G' ⟶ G)
    (hq : ∀ T : D, Function.Bijective fun x : T ⟶ X' ↦ P.map x ≫ q) : G' ⊗ X' ⟶ X' :=
  ((hq _).2 ((P.map (fst G' X') ≫ p) • (P.map (snd G' X') ≫ q))).choose

omit [MonObj G'] in
/-- The action of `G` on the images of the components of a point `f` of `G' ⊗ X'` is the image of
`f` under the action morphism of the pulled-back action. -/
@[to_additive AddModObj.map_comp_ofBijectiveVAdd_comp
/-- The action of `G` on the images of the components of a point `f` of `G' ⊗ X'` is the image of
`f` under the action morphism of the pulled-back action. -/]
private lemma map_comp_ofBijectiveSMul_comp (p : P.obj G' ⟶ G)
    (hq : ∀ T : D, Function.Bijective fun x : T ⟶ X' ↦ P.map x ≫ q) {T : D} (f : T ⟶ G' ⊗ X') :
    P.map (f ≫ ofBijectiveSMul p hq) ≫ q =
      (P.map (f ≫ fst G' X') ≫ p) • (P.map (f ≫ snd G' X') ≫ q) := by
  have h : P.map (ofBijectiveSMul p hq) ≫ q = _ :=
    ((hq _).2 ((P.map (fst G' X') ≫ p) • (P.map (snd G' X') ≫ q))).choose_spec
  simp [h, Hom.smul_def, comp_lift_assoc]

/-- **The pulled-back action.** If `p : P.obj G' ⟶ G` is multiplicative on points and the points of
`X'` over `T` are the points of `X` over `P.obj T`, through `q : P.obj X' ⟶ X`, then the action of
`G` on `X` induces an action of `G'` on `X'`. It is the unique action for which `p` and `q` are
compatible (`CategoryTheory.ModObj.ext_of_isCompatibleAlong`). -/
@[to_additive (attr := implicit_reducible) AddModObj.ofBijective
/-- **The pulled-back action.** If `p : P.obj G' ⟶ G` is additive on points and the points of `X'`
over `T` are the points of `X` over `P.obj T`, through `q : P.obj X' ⟶ X`, then the action of `G` on
`X` induces an action of `G'` on `X'`. It is the unique action for which `p` and `q` are compatible
(`CategoryTheory.AddModObj.ext_of_isCompatibleAlong`). -/]
noncomputable def ofBijective
    (hp : ∀ {T : D} (a b : T ⟶ G'), P.map (a * b) ≫ p = (P.map a ≫ p) * (P.map b ≫ p))
    (hq : ∀ T : D, Function.Bijective fun x : T ⟶ X' ↦ P.map x ≫ q) : ModObj G' X' where
  smul := ofBijectiveSMul p hq
  one_smul := by
    apply (hq _).1
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso]
    rw [map_comp_ofBijectiveSMul_comp, whiskerRight_fst, whiskerRight_snd, leftUnitor_hom,
      toUnit_unique (fst _ _) (toUnit _), ← Hom.one_def, map_one_comp_of_map_mul_comp hp, one_smul]
  mul_smul := by
    apply (hq _).1
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionAssocIso, selfLeftAction_actionObj, ← Category.assoc,
      map_comp_ofBijectiveSMul_comp]
    have h : (α_ G' G' X').hom ≫ snd G' (G' ⊗ X') = lift (fst _ _ ≫ snd _ _) (snd _ _) := by
      ext <;> simp
    have h' : fst (G' ⊗ G') X' ≫ μ[G'] = (fst _ _ ≫ fst _ _) * (fst _ _ ≫ snd _ _) := by
      rw [Hom.mul_def, ← comp_lift, lift_fst_snd, Category.comp_id]
    simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, whiskerLeft_fst,
      whiskerLeft_snd, h', hp, associator_hom_fst, reassoc_of% h, map_comp_ofBijectiveSMul_comp,
      lift_fst, lift_snd, mul_smul]

/-- The morphisms `p` and `q` are compatible with the action of `G` on `X` and the pulled-back
action `ofBijective hp hq` of `G'` on `X'`. -/
@[to_additive AddModObj.isCompatibleAlong_ofBijective
/-- The morphisms `p` and `q` are compatible with the action of `G` on `X` and the pulled-back
action `ofBijective hp hq` of `G'` on `X'`. -/]
lemma isCompatibleAlong_ofBijective
    (hp : ∀ {T : D} (a b : T ⟶ G'), P.map (a * b) ≫ p = (P.map a ≫ p) * (P.map b ≫ p))
    (hq : ∀ T : D, Function.Bijective fun x : T ⟶ X' ↦ P.map x ≫ q) :
    letI := ofBijective hp hq
    IsCompatibleAlong p q :=
  letI := ofBijective hp hq
  { map_mul := hp
    map_smul a x := by
      have h := map_comp_ofBijectiveSMul_comp p hq (lift a x)
      rwa [lift_fst, lift_snd] at h }

end OfBijective

end ModObj

/-- Let monoid objects `R` and `R'` act on `E` and `X` and on `E'` and `X'`, compatibly along `P`,
and suppose that the points of `X'` over `T` map injectively to the points of `X` over `P.obj T`. If
`c • (e +ᵥ x) = c • e +ᵥ c • x` holds for `R`, `E` and `X`, then it holds for `R'`, `E'` and
`X'`. -/
lemma AddModObj.IsCompatibleAlong.smulVAddDistribClass {E' X' : D} {E X : C} [AddMonObj E']
    [AddModObj E' X'] [AddMonObj E] [AddModObj E X] {p : P.obj E' ⟶ E} {q : P.obj X' ⟶ X}
    (h : AddModObj.IsCompatibleAlong p q)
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

end TauCeti.CategoryTheory
