/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.SMulVAddDistrib
public import TauCeti.CategoryTheory.Sites.GroupoidObject.MonoidAction

/-!
# The action groupoid of an additive group object

Let `C` be a cartesian monoidal category and `E` an additive group object of `C` acting on an object
`X`. The action groupoid of `E` on `X` is the groupoid object with objects the points of `X` and
arrows the points of `E ⊗ X`: a point `(e, x)` is an arrow from `x` to `e +ᵥ x`, and the composite
of `(e, x)` followed by `(e', e +ᵥ x)` is `(e' + e, x)`. The presheaves of objects and of arrows are
representable, so they are sheaves for every subcanonical topology.

An equivariant pair of a homomorphism `τ : E ⟶ E'` and a morphism `f : X ⟶ X'` induces a morphism of
action groupoids, compatibly with identities and composites. If a monoid object `R` acts on `E` by
additive maps and on `X`, and the action of `E` on `X` distributes over the actions of `R`
(`TauCeti.CategoryTheory.SMulVAddDistribClass`), then the presheaf of monoids of points of `R` acts
on the action groupoid by `c • (e, x) = (c • e, c • x)`.

The basic example is a vector bundle `E` acting on a cone `X` over a scheme, with `R` the affine
line; the quotient stack of the action groupoid is then the cone stack `[X/E]`.

## Main declarations

* `TauCeti.CategoryTheory.AddModObj.actionGroupoid E X`: the action groupoid.
* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.hom τ f h`: the morphism of action groupoids
  given by an equivariant pair.
* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.monoidAction E X R hE`: the action of the
  points of `R` on the action groupoid.
-/

public section

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

open scoped MonObj AddMonObj

namespace TauCeti.CategoryTheory.AddModObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The action groupoid of an additive group object `E` acting on `X`: objects are points of `X`,
arrows are points of `E ⊗ X`, a point `(e, x)` goes from `x` to `e +ᵥ x`, and `(e, x)` followed by
`(e', e +ᵥ x)` is `(e' + e, x)`. It is an abbreviation because its sections are, by definition,
morphisms to `X` and to `E ⊗ X`. -/
abbrev actionGroupoid (E X : C) [AddGrpObj E] [AddModObj E X] : GroupoidObject.{v} C where
  X := yoneda.obj X
  R := yoneda.obj (E ⊗ X)
  s := yoneda.map (snd E X)
  t := yoneda.map δ[E,X]
  e := yoneda.map (lift 0 (𝟙 X))
  i := yoneda.map (lift (-fst E X) δ[E,X])
  c U := fun (f g : unop U ⟶ E ⊗ X) _ ↦ lift (g ≫ fst E X + f ≫ fst E X) (f ≫ snd E X)
  -- In the proofs below, `show` unfolds the sections and the restriction maps of the presheaves
  -- `yoneda.obj X` and `yoneda.obj (E ⊗ X)` to morphisms and their composition, so that the lemmas
  -- on points of `E` and `X` apply.
  map_c U V φ := fun (f g : unop U ⟶ E ⊗ X) _ ↦
    show φ.unop ≫ lift (g ≫ fst E X + f ≫ fst E X) (f ≫ snd E X) =
      lift ((φ.unop ≫ g) ≫ fst E X + (φ.unop ≫ f) ≫ fst E X) ((φ.unop ≫ f) ≫ snd E X) by
    rw [comp_lift, AddMonObj.comp_add, Category.assoc, Category.assoc, Category.assoc]
  s_e U := fun (x : unop U ⟶ X) ↦ show (x ≫ lift 0 (𝟙 X)) ≫ snd E X = x by simp
  t_e U := fun (x : unop U ⟶ X) ↦ show (x ≫ lift 0 (𝟙 X)) ≫ δ[E,X] = x by
    rw [comp_vadd_eq_fst_vadd_snd, Category.assoc, Category.assoc, lift_fst, lift_snd,
      AddMonObj.comp_zero, zero_vadd, Category.comp_id]
  s_c U := fun (f g : unop U ⟶ E ⊗ X) _ ↦
    show lift (g ≫ fst E X + f ≫ fst E X) (f ≫ snd E X) ≫ snd E X = f ≫ snd E X by simp
  t_c U := fun (f g : unop U ⟶ E ⊗ X) (h : f ≫ δ[E,X] = g ≫ snd E X) ↦
    show lift (g ≫ fst E X + f ≫ fst E X) (f ≫ snd E X) ≫ δ[E,X] = g ≫ δ[E,X] by
    rw [comp_vadd_eq_fst_vadd_snd, comp_vadd_eq_fst_vadd_snd, lift_fst, lift_snd, add_vadd,
      ← comp_vadd_eq_fst_vadd_snd f, h]
  e_c U := fun (f : unop U ⟶ E ⊗ X) ↦
    show lift (f ≫ fst E X + ((f ≫ snd E X) ≫ lift 0 (𝟙 X)) ≫ fst E X)
      (((f ≫ snd E X) ≫ lift 0 (𝟙 X)) ≫ snd E X) = f by
    ext <;> simp [AddMonObj.comp_zero]
  c_e U := fun (f : unop U ⟶ E ⊗ X) ↦
    show lift (((f ≫ δ[E,X]) ≫ lift 0 (𝟙 X)) ≫ fst E X + f ≫ fst E X) (f ≫ snd E X) = f by
    ext <;> simp [AddMonObj.comp_zero]
  c_assoc U := fun (f g k : unop U ⟶ E ⊗ X) _ _ ↦
    show lift (k ≫ fst E X + lift (g ≫ fst E X + f ≫ fst E X) (f ≫ snd E X) ≫ fst E X)
        (lift (g ≫ fst E X + f ≫ fst E X) (f ≫ snd E X) ≫ snd E X) =
      lift (lift (k ≫ fst E X + g ≫ fst E X) (g ≫ snd E X) ≫ fst E X + f ≫ fst E X)
        (f ≫ snd E X) by
    simp only [lift_fst, lift_snd, add_assoc]
  s_i U := fun (f : unop U ⟶ E ⊗ X) ↦
    show (f ≫ lift (-fst E X) δ[E,X]) ≫ snd E X = f ≫ δ[E,X] by simp
  t_i U := fun (f : unop U ⟶ E ⊗ X) ↦
    show (f ≫ lift (-fst E X) δ[E,X]) ≫ δ[E,X] = f ≫ snd E X by
    rw [comp_vadd_eq_fst_vadd_snd, Category.assoc, Category.assoc, lift_fst, lift_snd,
      comp_vadd_eq_fst_vadd_snd f, AddGrpObj.comp_neg, neg_vadd_vadd]
  c_i U := fun (f : unop U ⟶ E ⊗ X) ↦
    show lift ((f ≫ lift (-fst E X) δ[E,X]) ≫ fst E X + f ≫ fst E X) (f ≫ snd E X) =
      (f ≫ snd E X) ≫ lift 0 (𝟙 X) by
    ext <;> simp [AddMonObj.comp_zero, AddGrpObj.comp_neg]
  i_c U := fun (f : unop U ⟶ E ⊗ X) ↦
    show lift (f ≫ fst E X + (f ≫ lift (-fst E X) δ[E,X]) ≫ fst E X)
        ((f ≫ lift (-fst E X) δ[E,X]) ≫ snd E X) = (f ≫ δ[E,X]) ≫ lift 0 (𝟙 X) by
    ext <;> simp [AddMonObj.comp_zero, AddGrpObj.comp_neg]

namespace actionGroupoid

variable {E E' E'' X X' X'' : C} [AddGrpObj E] [AddModObj E X] [AddGrpObj E'] [AddModObj E' X']
  [AddGrpObj E''] [AddModObj E'' X'']

/-- The morphism of action groupoids given by a homomorphism `τ : E ⟶ E'` and a morphism
`f : X ⟶ X'` with `f (e +ᵥ x) = τ e +ᵥ f x`: it is `f` on objects and `(e, x) ↦ (τ e, f x)` on
arrows. -/
def hom (τ : E ⟶ E') [IsAddMonHom τ] (f : X ⟶ X')
    (h : δ[E,X] ≫ f = (τ ⊗ₘ f) ≫ δ[E',X']) :
    GroupoidObject.Hom (actionGroupoid E X) (actionGroupoid E' X') where
  homX := yoneda.map f
  homR := yoneda.map (τ ⊗ₘ f)
  -- As for `actionGroupoid`, `show` unfolds sections of representable presheaves to morphisms.
  s_homR U := fun (r : unop U ⟶ E ⊗ X) ↦
    show (r ≫ (τ ⊗ₘ f)) ≫ snd E' X' = (r ≫ snd E X) ≫ f by simp
  t_homR U := fun (r : unop U ⟶ E ⊗ X) ↦
    show (r ≫ (τ ⊗ₘ f)) ≫ δ[E',X'] = (r ≫ δ[E,X]) ≫ f by simp [h]
  homR_c U := fun (r r' : unop U ⟶ E ⊗ X) _ ↦
    show lift (r' ≫ fst E X + r ≫ fst E X) (r ≫ snd E X) ≫ (τ ⊗ₘ f) =
      lift ((r' ≫ (τ ⊗ₘ f)) ≫ fst E' X' + (r ≫ (τ ⊗ₘ f)) ≫ fst E' X')
        ((r ≫ (τ ⊗ₘ f)) ≫ snd E' X') by
    ext <;> simp [AddMonObj.add_comp]

@[simp]
lemma hom_homX (τ : E ⟶ E') [IsAddMonHom τ] (f : X ⟶ X')
    (h : δ[E,X] ≫ f = (τ ⊗ₘ f) ≫ δ[E',X']) : (hom τ f h).homX = yoneda.map f :=
  (rfl)

@[simp]
lemma hom_homR (τ : E ⟶ E') [IsAddMonHom τ] (f : X ⟶ X')
    (h : δ[E,X] ≫ f = (τ ⊗ₘ f) ≫ δ[E',X']) : (hom τ f h).homR = yoneda.map (τ ⊗ₘ f) :=
  (rfl)

/-- The morphism of action groupoids given by identities is the identity. -/
@[simp]
lemma hom_id : hom (𝟙 E) (𝟙 X) (by simp) = GroupoidObject.Hom.id (actionGroupoid E X) := by
  ext1 <;> simp

/-- The morphism of action groupoids given by a composite is the composite. -/
lemma hom_comp (τ : E ⟶ E') [IsAddMonHom τ] (f : X ⟶ X')
    (h : δ[E,X] ≫ f = (τ ⊗ₘ f) ≫ δ[E',X']) (τ' : E' ⟶ E'') [IsAddMonHom τ'] (f' : X' ⟶ X'')
    (h' : δ[E',X'] ≫ f' = (τ' ⊗ₘ f') ≫ δ[E'',X'']) :
    hom (τ ≫ τ') (f ≫ f') (by simp [reassoc_of% h, h']) = (hom τ f h).comp (hom τ' f' h') := by
  ext1 <;> simp [← tensorHom_comp_tensorHom]

section Action

variable (E X) (R : C) [MonObj R] [ModObj R E] [ModObj R X] [SMulVAddDistribClass R E X]

/-- If a monoid object `R` acts on `E` by additive maps and on `X`, and
`c • (e +ᵥ x) = c • e +ᵥ c • x`, then the points of `R` act on the action groupoid of `E` on `X` by
`c • x` on objects and `c • (e, x) = (c • e, c • x)` on arrows. -/
@[expose, simps]
def monoidAction
    (hE : ∀ ⦃T : C⦄ (c : T ⟶ R) (e e' : T ⟶ E), c • (e + e') = c • e + c • e') :
    GroupoidObject.MonoidAction (yonedaMonObj R) (actionGroupoid E X) where
  smulX U := fun (c : unop U ⟶ R) (x : unop U ⟶ X) ↦ c • x
  smulR U := fun (c : unop U ⟶ R) (r : unop U ⟶ E ⊗ X) ↦
    lift (c • (r ≫ fst E X)) (c • (r ≫ snd E X))
  -- As for `actionGroupoid`, `show` unfolds sections of representable presheaves to morphisms.
  one_smulX U := fun (x : unop U ⟶ X) ↦ one_smul (unop U ⟶ R) x
  one_smulR U := fun (r : unop U ⟶ E ⊗ X) ↦
    show lift ((1 : unop U ⟶ R) • (r ≫ fst E X)) ((1 : unop U ⟶ R) • (r ≫ snd E X)) = r by
    rw [one_smul, one_smul, lift_comp_fst_snd]
  mul_smulX U := fun (a b : unop U ⟶ R) (x : unop U ⟶ X) ↦ mul_smul a b x
  mul_smulR U := fun (a b : unop U ⟶ R) (r : unop U ⟶ E ⊗ X) ↦
    show lift ((a * b) • (r ≫ fst E X)) ((a * b) • (r ≫ snd E X)) =
      lift (a • (lift (b • (r ≫ fst E X)) (b • (r ≫ snd E X)) ≫ fst E X))
        (a • (lift (b • (r ≫ fst E X)) (b • (r ≫ snd E X)) ≫ snd E X)) by
    rw [lift_fst, lift_snd, mul_smul, mul_smul]
  map_smulX U V φ := fun (c : unop U ⟶ R) (x : unop U ⟶ X) ↦ ModObj.comp_smul φ.unop c x
  map_smulR U V φ := fun (c : unop U ⟶ R) (r : unop U ⟶ E ⊗ X) ↦
    show φ.unop ≫ lift (c • (r ≫ fst E X)) (c • (r ≫ snd E X)) =
      lift ((φ.unop ≫ c) • ((φ.unop ≫ r) ≫ fst E X))
        ((φ.unop ≫ c) • ((φ.unop ≫ r) ≫ snd E X)) by
    rw [comp_lift, ModObj.comp_smul, ModObj.comp_smul, Category.assoc, Category.assoc]
  s_smulR U := fun (c : unop U ⟶ R) (r : unop U ⟶ E ⊗ X) ↦
    lift_snd (c • (r ≫ fst E X)) (c • (r ≫ snd E X))
  t_smulR U := fun (c : unop U ⟶ R) (r : unop U ⟶ E ⊗ X) ↦
    show lift (c • (r ≫ fst E X)) (c • (r ≫ snd E X)) ≫ δ[E,X] = c • (r ≫ δ[E,X]) by
    rw [comp_vadd_eq_fst_vadd_snd, comp_vadd_eq_fst_vadd_snd, lift_fst, lift_snd, smul_vadd_distrib]
  smulR_c U := fun (c : unop U ⟶ R) (r r' : unop U ⟶ E ⊗ X) _ ↦
    show lift (c • (lift (r' ≫ fst E X + r ≫ fst E X) (r ≫ snd E X) ≫ fst E X))
        (c • (lift (r' ≫ fst E X + r ≫ fst E X) (r ≫ snd E X) ≫ snd E X)) =
      lift (lift (c • (r' ≫ fst E X)) (c • (r' ≫ snd E X)) ≫ fst E X +
          lift (c • (r ≫ fst E X)) (c • (r ≫ snd E X)) ≫ fst E X)
        (lift (c • (r ≫ fst E X)) (c • (r ≫ snd E X)) ≫ snd E X) by
    simp only [lift_fst, lift_snd, hE]

end Action

end actionGroupoid

end TauCeti.CategoryTheory.AddModObj

end
