/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.RepresentedBy
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Mod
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
of `G'` on `X'` which is compatible with that of `G`. If they are the points of `X` over `P.obj T`
and `p` is unital and multiplicative on points, then such an action exists: the pulled-back action.
If `G` is a group object, a morphism which is multiplicative on points is unital.

## Main declarations

* `TauCeti.CategoryTheory.ModObj.IsCompatibleAlong`,
  `TauCeti.CategoryTheory.AddModObj.IsCompatibleAlong`: the compatibility of `p` and `q` with the
  multiplications, or additions, and the actions.
* `TauCeti.CategoryTheory.ModObj.ofBijective`, `TauCeti.CategoryTheory.AddModObj.ofBijective`: the
  pulled-back action, with `TauCeti.CategoryTheory.ModObj.isCompatibleAlong_ofBijective`, and its
  uniqueness `TauCeti.CategoryTheory.ModObj.IsCompatibleAlong.modObj_unique`.
* `TauCeti.CategoryTheory.AddModObj.IsCompatibleAlong.smulVAddDistribClass`: the pulled-back action
  of an additive monoid object distributes over the action of a monoid object if the given action
  does.
-/

public section

universe v₁ v u₁ u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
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
lemma IsCompatibleAlong.modObj_unique [MonObj G'] [MonObj G] [ModObj G X] {p : P.obj G' ⟶ G}
    {q : P.obj X' ⟶ X} {m₁ m₂ : ModObj G' X'}
    (h₁ : @IsCompatibleAlong _ _ _ _ _ _ _ _ _ _ _ _ m₁ _ _ p q)
    (h₂ : @IsCompatibleAlong _ _ _ _ _ _ _ _ _ _ _ _ m₂ _ _ p q)
    (hq : ∀ T : D, Function.Injective fun x : T ⟶ X' ↦ P.map x ≫ q) : m₁ = m₂ := by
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

section OfBijective

variable [MonObj G'] [MonObj G] [ModObj G X] {p : P.obj G' ⟶ G} {q : P.obj X' ⟶ X}

omit [CartesianMonoidalCategory C] [CartesianMonoidalCategory D] in
/-- If the points of `X'` over `T` are the points of `X` over `P.obj T`, by `x ↦ P.map x ≫ q`, then
`X'` represents the restriction along `P` of the presheaf represented by `X`. -/
private lemma isRepresentedBy_of_bijective
    (hq : ∀ T : D, Function.Bijective fun x : T ⟶ X' ↦ P.map x ≫ q) :
    (P.op ⋙ yoneda.obj X).IsRepresentedBy (X := X') q where
  -- the presheaf `P.op ⋙ yoneda.obj X` sends `x` to precomposition with `P.map x` by definition
  map_bijective := hq _

/-- The homomorphism from the points of `G'` over `T` to the points of `G` over `P.obj T` given by a
morphism `p : P.obj G' ⟶ G` which is unital and multiplicative on points. -/
@[to_additive AddModObj.pointsHom
/-- The homomorphism from the points of `G'` over `T` to the points of `G` over `P.obj T` given by a
morphism `p : P.obj G' ⟶ G` which preserves zero and is additive on points. -/]
private def pointsHom (h1 : ∀ {T : D}, P.map (1 : T ⟶ G') ≫ p = 1)
    (hp : ∀ {T : D} (a b : T ⟶ G'), P.map (a * b) ≫ p = (P.map a ≫ p) * (P.map b ≫ p)) (T : D) :
    (T ⟶ G') →* (P.obj T ⟶ G) where
  toFun a := P.map a ≫ p
  map_one' := h1
  map_mul' := hp

/-- The points of `G'` over `T` act on the points of `X` over `P.obj T` through `pointsHom`. -/
@[to_additive (attr := implicit_reducible) AddModObj.pointsAddAction
/-- The points of `G'` over `T` act on the points of `X` over `P.obj T` through `pointsHom`. -/]
private def pointsMulAction (h1 : ∀ {T : D}, P.map (1 : T ⟶ G') ≫ p = 1)
    (hp : ∀ {T : D} (a b : T ⟶ G'), P.map (a * b) ≫ p = (P.map a ≫ p) * (P.map b ≫ p)) (T : D) :
    MulAction (T ⟶ G') ((P.op ⋙ yoneda.obj X).obj (op T)) :=
  -- the sections of `P.op ⋙ yoneda.obj X` over `T` are the morphisms `P.obj T ⟶ X` by definition
  MulAction.compHom (P.obj T ⟶ X) (pointsHom h1 hp T)

/-- A point `a` of `G'` acts by `pointsMulAction` as the point `P.map a ≫ p` of `G`, by unfolding
`MulAction.compHom` and `pointsHom`. -/
@[to_additive AddModObj.pointsAddAction_vadd
/-- A point `a` of `G'` acts by `pointsAddAction` as the point `P.map a ≫ p` of `G`, by unfolding
`AddAction.compHom` and `pointsHom`. -/]
private lemma pointsMulAction_smul (h1 : ∀ {T : D}, P.map (1 : T ⟶ G') ≫ p = 1)
    (hp : ∀ {T : D} (a b : T ⟶ G'), P.map (a * b) ≫ p = (P.map a ≫ p) * (P.map b ≫ p)) {T : D}
    (a : T ⟶ G') (x : (P.op ⋙ yoneda.obj X).obj (op T)) :
    letI := pointsMulAction (X := X) h1 hp T
    a • x = HSMul.hSMul (β := P.obj T ⟶ X) (P.map a ≫ p) x :=
  rfl

/-- The action `pointsMulAction` is natural in `T`. -/
@[to_additive AddModObj.map_pointsAddAction_vadd
/-- The action `pointsAddAction` is natural in `T`. -/]
private lemma map_pointsMulAction_smul (h1 : ∀ {T : D}, P.map (1 : T ⟶ G') ≫ p = 1)
    (hp : ∀ {T : D} (a b : T ⟶ G'), P.map (a * b) ≫ p = (P.map a ≫ p) * (P.map b ≫ p)) :
    letI (T : D) := pointsMulAction (X := X) h1 hp T
    ∀ ⦃T T' : D⦄ (f : T' ⟶ T) (a : T ⟶ G') (x : (P.op ⋙ yoneda.obj X).obj (op T)),
      (P.op ⋙ yoneda.obj X).map f.op (a • x) =
        (f ≫ a) • (P.op ⋙ yoneda.obj X).map f.op x := by
  intro T T' f a (x : P.obj T ⟶ X)
  rw [pointsMulAction_smul, pointsMulAction_smul]
  -- the presheaf `P.op ⋙ yoneda.obj X` sends `f` to precomposition with `P.map f` by definition
  change P.map f ≫ ((P.map a ≫ p) • x) = (P.map (f ≫ a) ≫ p) • (P.map f ≫ x)
  simp [Hom.smul_def, comp_lift_assoc]

/-- **The pulled-back action.** If `p : P.obj G' ⟶ G` is unital and multiplicative on points and the
points of `X'` over `T` are the points of `X` over `P.obj T`, through `q : P.obj X' ⟶ X`, then the
action of `G` on `X` induces an action of `G'` on `X'`. It is the unique action for which `p` and
`q` are compatible (`TauCeti.CategoryTheory.ModObj.IsCompatibleAlong.modObj_unique`). If `G` is a
group object, the first hypothesis follows from the second (`map_one_comp_of_map_mul_comp`). -/
@[to_additive (attr := implicit_reducible) AddModObj.ofBijective
/-- **The pulled-back action.** If `p : P.obj G' ⟶ G` preserves zero and is additive on points and
the points of `X'` over `T` are the points of `X` over `P.obj T`, through `q : P.obj X' ⟶ X`, then
the action of `G` on `X` induces an action of `G'` on `X'`. It is the unique action for which `p`
and `q` are compatible (`TauCeti.CategoryTheory.AddModObj.IsCompatibleAlong.addModObj_unique`). If
`G` is a group object, the first hypothesis follows from the second
(`map_zero_comp_of_map_add_comp`). -/]
noncomputable def ofBijective (h1 : ∀ {T : D}, P.map (1 : T ⟶ G') ≫ p = 1)
    (hp : ∀ {T : D} (a b : T ⟶ G'), P.map (a * b) ≫ p = (P.map a ≫ p) * (P.map b ≫ p))
    (hq : ∀ T : D, Function.Bijective fun x : T ⟶ X' ↦ P.map x ≫ q) : ModObj G' X' :=
  letI (T : D) := pointsMulAction (X := X) h1 hp T
  TauCeti.ModObj.ofRepresentableBy G' (map_pointsMulAction_smul h1 hp)
    (isRepresentedBy_of_bijective hq).representableBy

/-- The morphisms `p` and `q` are compatible with the action of `G` on `X` and the pulled-back
action `ofBijective h1 hp hq` of `G'` on `X'`. -/
@[to_additive AddModObj.isCompatibleAlong_ofBijective
/-- The morphisms `p` and `q` are compatible with the action of `G` on `X` and the pulled-back
action `ofBijective h1 hp hq` of `G'` on `X'`. -/]
lemma isCompatibleAlong_ofBijective (h1 : ∀ {T : D}, P.map (1 : T ⟶ G') ≫ p = 1)
    (hp : ∀ {T : D} (a b : T ⟶ G'), P.map (a * b) ≫ p = (P.map a ≫ p) * (P.map b ≫ p))
    (hq : ∀ T : D, Function.Bijective fun x : T ⟶ X' ↦ P.map x ≫ q) :
    letI := ofBijective h1 hp hq
    IsCompatibleAlong p q :=
  letI := ofBijective h1 hp hq
  { map_mul := hp
    map_smul a x := by
      let (T : D) := pointsMulAction (X := X) h1 hp T
      have h := TauCeti.ModObj.homEquiv_smul_ofRepresentableBy (map_pointsMulAction_smul h1 hp)
        (isRepresentedBy_of_bijective hq).representableBy a x
      rw [Functor.IsRepresentedBy.representableBy_homEquiv_apply,
        Functor.IsRepresentedBy.representableBy_homEquiv_apply] at h
      -- the presheaf `P.op ⋙ yoneda.obj X` sends `x` to precomposition with `P.map x` by definition
      exact h.trans (pointsMulAction_smul h1 hp a (P.map x ≫ q)) }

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
