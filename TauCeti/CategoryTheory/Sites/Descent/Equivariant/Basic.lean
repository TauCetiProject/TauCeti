/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Fiber
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Equivariant objects over an object with an action, and pullback along an invariant morphism

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor and let a monoid `H` act on the right on an
object `X` of `C`, by a homomorphism `ρ : H →* End (op X)`. We write `x ↦ x h` for the endomorphism
`(ρ h).asHom.unop` of `X`; then `x (h h') = (x h) h'`. An equivariant object over `X` is an object
`A` of `F(X)` with isomorphisms `h^* A ≅ A`, where `h^*` is the pullback along `x ↦ x h`, which are
compatible with products (`TauCeti.EquivariantObject H (F.ActionFiber ρ)`).

For two points `a b : T ⟶ X` with `b = a h`, the pullback of the isomorphism at `h` along `a` is an
isomorphism `b^* A ≅ a^* A` (`TauCeti.EquivariantObject.translate`). This file shows that these
isomorphisms satisfy a cocycle condition and are compatible with restriction.

If `p : X ⟶ Y` is invariant, a descent datum along `p` is in particular an equivariant object over
`X`, since `x h` and `x` have the same image in `Y`. This is the functor
`CategoryTheory.Pseudofunctor.DescentData.toEquivariantObject`. So pullback along `p` is a functor
from `F(Y)` to equivariant objects over `X`. If `F` is a stack for a topology on `C` and `p` is a
torsor for this topology, then this functor is an equivalence; this is proved in
`TauCeti.CategoryTheory.Sites.Descent.Equivariant.Torsor`.

## Main definitions

* `TauCeti.EquivariantObject.translate`: the isomorphism `(a h)^* A ≅ a^* A`, with
  `TauCeti.EquivariantObject.translate_mul`, `TauCeti.EquivariantObject.translate_one` and
  `TauCeti.EquivariantObject.pullHom_translate`.
* `CategoryTheory.Pseudofunctor.DescentData.toEquivariantObject`: from descent data to equivariant
  objects.
* `CategoryTheory.Pseudofunctor.invariantPullback`: pullback along an invariant morphism.

## References

* [A. Vistoli, *Notes on Grothendieck topologies, fibered categories and descent
  theory*][vistoli2004], §3.8 and §4.4.
-/

public section

universe u v v' u' w

open CategoryTheory Bicategory Opposite Pseudofunctor.LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {H : Type w} [Monoid H] {X Y : C} {ρ : H →* End (op X)} {p : X ⟶ Y}

namespace TauCeti.EquivariantObject

variable (A : EquivariantObject H (F.ActionFiber ρ))

/-- **Translation.** For points `a` and `b = a h` of `X`, the isomorphism `b^* A ⟶ a^* A` which is
the pullback along `a` of the isomorphism `h^* A ≅ A` of the equivariant object `A`. -/
def translate (h : H) {T : C} (a b : T ⟶ X) (e : a ≫ (ρ h).asHom.unop = b) :
    (F.map b.op.toLoc).toFunctor.obj A.fiberObj ⟶ (F.map a.op.toLoc).toFunctor.obj A.fiberObj :=
  pullHom (f₁ := (ρ h).asHom.unop) (f₂ := 𝟙 X) ((A.fiberIso h).hom ≫ (F.idIso A.fiberObj).inv) a b a
    e (Category.comp_id a)

/-- The translation is the pullback along `a` of the isomorphism `h^* A ≅ A`, where `A` is
identified with its pullback along the identity. -/
lemma translate_def (h : H) {T : C} (a b : T ⟶ X) (e : a ≫ (ρ h).asHom.unop = b) :
    A.translate h a b e = pullHom (f₁ := (ρ h).asHom.unop) (f₂ := 𝟙 X)
      ((A.fiberIso h).hom ≫ (F.idIso A.fiberObj).inv) a b a e (Category.comp_id a) :=
  (rfl)

instance isIso_translate (h : H) {T : C} (a b : T ⟶ X) (e : a ≫ (ρ h).asHom.unop = b) :
    IsIso (A.translate h a b e) := by
  rw [translate_def]
  have : IsIso ((A.fiberIso h).hom ≫ (F.idIso A.fiberObj).inv) := inferInstance
  infer_instance

/-- The translation by `h` of the identity point of `X` is the isomorphism `h^* A ≅ A`, up to the
identification of `A` with its pullback along the identity. -/
@[reassoc]
lemma translate_id_comp_idIso_hom (h : H) :
    A.translate h (𝟙 X) (ρ h).asHom.unop (Category.id_comp _) ≫ (F.idIso A.fiberObj).hom =
      (A.fiberIso h).hom := by
  rw [translate_def, pullHom_id]
  -- `rw` does not cancel `idIso`: `(𝟙 X).op`, in the translation, and `𝟙 (op X)`, in `idIso`, are
  -- equal only by definition.
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (F.idIso _).inv_hom_id).trans
    (Category.comp_id _))

/-- Translations are compatible with restriction along `g : T' ⟶ T`. -/
@[simp]
lemma pullHom_translate (h : H) {T : C} (a b : T ⟶ X) (e : a ≫ (ρ h).asHom.unop = b) {T' : C}
    (g : T' ⟶ T) (a' b' : T' ⟶ X) (ha : g ≫ a = a') (hb : g ≫ b = b') :
    pullHom (A.translate h a b e) g b' a' hb ha =
      A.translate h a' b' (by rw [← ha, ← hb, ← e, Category.assoc]) := by
  subst ha
  rw [translate_def, translate_def]
  exact pullHom_pullHom _ _ _ _ _ _ _

/-- **The cocycle condition for translations.** Translation by `h * h'` from `c = a h h'` to `a` is
the composite of the translations from `c` to `b = a h` and from `b` to `a`. -/
@[reassoc]
lemma translate_mul (h h' : H) {T : C} (a b c : T ⟶ X) (e : a ≫ (ρ h).asHom.unop = b)
    (e' : b ≫ (ρ h').asHom.unop = c) :
    A.translate (h * h') a c (by simp [reassoc_of% e, e']) =
      A.translate h' b c e' ≫ A.translate h a b e := by
  have key : (A.fiberIso (h * h')).hom ≫ (F.idIso A.fiberObj).inv =
      A.translate h' (ρ h).asHom.unop (ρ (h * h')).asHom.unop (by simp) ≫
        (A.fiberIso h).hom ≫ (F.idIso A.fiberObj).inv := by
    rw [translate_def, Pseudofunctor.pullHom_comp_idIso_inv, A.fiberIso_mul_hom]
    simp only [Category.assoc]
    -- The two sides differ in `f.toLoc` against `f.unop.op.toLoc`, which are equal by definition.
    rfl
  have h₁ := Pseudofunctor.pullHom_comp (F := F) (f₂ := (ρ h).asHom.unop) (f₃ := 𝟙 X)
    (A.translate h' (ρ h).asHom.unop (ρ (h * h')).asHom.unop (by simp))
    ((A.fiberIso h).hom ≫ (F.idIso A.fiberObj).inv) a c b a
    (by simp [reassoc_of% e, e']) e (Category.comp_id a)
  rw [pullHom_translate _ _ _ _ _ _ b c e, ← translate_def, ← key, ← translate_def] at h₁
  exact h₁

/-- Translation by the unit is the identity. -/
@[simp]
lemma translate_one {T : C} (a : T ⟶ X) :
    A.translate 1 a a (by simp) = 𝟙 _ := by
  have h := A.translate_mul 1 1 a a a (by simp) (by simp)
  simp only [mul_one] at h
  exact (cancel_epi (A.translate 1 a a _)).1 (h.symm.trans (Category.comp_id _).symm)

variable {A} in
/-- Translation is natural in the equivariant object. -/
@[reassoc (attr := simp)]
lemma map_fiberHom_comp_translate {B : EquivariantObject H (F.ActionFiber ρ)} (f : A ⟶ B) (h : H)
    {T : C} (a b : T ⟶ X) (e : a ≫ (ρ h).asHom.unop = b) :
    (F.map b.op.toLoc).toFunctor.map (fiberHom f) ≫ B.translate h a b e =
      A.translate h a b e ≫ (F.map a.op.toLoc).toFunctor.map (fiberHom f) := by
  have key : (F.map (ρ h).asHom.unop.op.toLoc).toFunctor.map (fiberHom f) ≫
      (B.fiberIso h).hom ≫ (F.idIso B.fiberObj).inv =
        ((A.fiberIso h).hom ≫ (F.idIso A.fiberObj).inv) ≫
          (F.map (𝟙 X).op.toLoc).toFunctor.map (fiberHom f) := by
    -- `rw` does not apply here: `(ρ h).asHom.unop.op` and `(𝟙 X).op`, in the pullbacks, are equal
    -- to `(ρ h).asHom`, in `fiberIso`, and `𝟙 (op X)`, in `idIso`, only by definition.
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (map_fiberHom_comp_fiberIso_hom f h)).trans ?_)
    rw [Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (F.idIso_inv_naturality (fiberHom f)).symm
  rw [translate_def, translate_def, ← Pseudofunctor.pullHom_map_comp (f₁ := (ρ h).asHom.unop),
    ← Pseudofunctor.pullHom_comp_map (f₂ := 𝟙 X), key]

end TauCeti.EquivariantObject

namespace CategoryTheory.Pseudofunctor

open TauCeti

variable (hp : ∀ h, (ρ h).asHom.unop ≫ p = p)

namespace DescentData

/-- The isomorphism `h^* M ≅ M` given by a descent datum `M` along an invariant morphism. -/
def equivarianceIso (D : F.DescentData (fun _ : PUnit.{1} ↦ p)) (h : H) :
    (F.map (ρ h).asHom.toLoc).toFunctor.obj (D.obj ⟨⟩) ≅ D.obj ⟨⟩ :=
  D.iso (i₁ := ⟨⟩) (i₂ := ⟨⟩) p (ρ h).asHom.unop (𝟙 X) (hp h) (Category.id_comp p) ≪≫
    F.idIso (D.obj ⟨⟩)

/-- The isomorphism `equivarianceIso` at `h` is the transition morphism of the descent datum for the
points `x h` and `x` of `X`, followed by the identification of `M` with its pullback along the
identity. -/
lemma equivarianceIso_hom (D : F.DescentData (fun _ : PUnit.{1} ↦ p)) (h : H) :
    (D.equivarianceIso hp h).hom =
      D.hom p (ρ h).asHom.unop (𝟙 X) (hp h) (Category.id_comp p) ≫ (F.idIso (D.obj ⟨⟩)).hom :=
  (rfl)

/-- The transition morphism of a descent datum for the points `x h` and `x` of `X`, in terms of
`equivarianceIso`. -/
@[reassoc]
lemma equivarianceIso_hom_comp_idIso_inv (D : F.DescentData (fun _ : PUnit.{1} ↦ p)) (h : H) :
    (D.equivarianceIso hp h).hom ≫ (F.idIso (D.obj ⟨⟩)).inv =
      D.hom p (ρ h).asHom.unop (𝟙 X) (hp h) (Category.id_comp p) :=
  (Iso.comp_inv_eq _).2 (D.equivarianceIso_hom hp h)

/-- The isomorphisms `h^* M ≅ M` given by a descent datum are compatible with products. -/
lemma equivarianceIso_mul_hom (D : F.DescentData (fun _ : PUnit.{1} ↦ p)) (h h' : H) :
    (D.equivarianceIso hp (h * h')).hom =
      (F.mapComp' (ρ h').asHom.toLoc (ρ h).asHom.toLoc (ρ (h * h')).asHom.toLoc
        (by simp [← Quiver.Hom.comp_toLoc])).hom.toNatTrans.app (D.obj ⟨⟩) ≫
          (F.map (ρ h).asHom.toLoc).toFunctor.map (D.equivarianceIso hp h').hom ≫
            (D.equivarianceIso hp h).hom := by
  have key := D.pullHom_hom (ρ h).asHom.unop p p (hp h) (i₁ := ⟨⟩) (i₂ := ⟨⟩) (ρ h').asHom.unop
    (𝟙 X) (hp h') (Category.id_comp p) (ρ (h * h')).asHom.unop (ρ h).asHom.unop
    (by simp) (Category.comp_id _)
  rw [← D.equivarianceIso_hom_comp_idIso_inv hp h', pullHom_comp_idIso_inv] at key
  rw [← cancel_mono (F.idIso (D.obj ⟨⟩)).inv, D.equivarianceIso_hom_comp_idIso_inv hp (h * h'),
    ← D.hom_comp p (ρ (h * h')).asHom.unop (ρ h).asHom.unop (𝟙 X) (hp _) (hp h)
      (Category.id_comp p), ← key, ← D.equivarianceIso_hom_comp_idIso_inv hp h]
  simp only [Category.assoc]
  -- The two sides differ in `f.toLoc` against `f.unop.op.toLoc`, which are equal by definition.
  rfl

/-- The isomorphisms `h^* M ≅ M` given by descent data are natural. -/
@[reassoc (attr := simp)]
lemma map_hom_comp_equivarianceIso_hom {D D' : F.DescentData (fun _ : PUnit.{1} ↦ p)} (f : D ⟶ D')
    (h : H) : (F.map (ρ h).asHom.toLoc).toFunctor.map (f.hom ⟨⟩) ≫ (D'.equivarianceIso hp h).hom =
      (D.equivarianceIso hp h).hom ≫ f.hom ⟨⟩ := by
  have key := f.comm (i₁ := ⟨⟩) (i₂ := ⟨⟩) p (ρ h).asHom.unop (𝟙 X) (hp h) (Category.id_comp p)
  rw [← D'.equivarianceIso_hom_comp_idIso_inv hp, ← D.equivarianceIso_hom_comp_idIso_inv hp] at key
  rw [← cancel_mono (F.idIso (D'.obj ⟨⟩)).inv]
  -- `rw` does not apply `key` or the naturality of `idIso`: `(ρ h).asHom.unop.op` and `(𝟙 X).op`,
  -- in the descent datum, are equal to `(ρ h).asHom` and `𝟙 (op X)` only by definition.
  refine (Category.assoc _ _ _).trans (key.trans ?_)
  simp only [Category.assoc]
  exact congrArg (_ ≫ ·) (F.idIso_inv_naturality (f.hom ⟨⟩))

/-- **From descent data to equivariant objects.** A descent datum along an invariant morphism
`p : X ⟶ Y` gives an equivariant object over `X`: its isomorphism at `h` is the transition
isomorphism for the points `x h` and `x` of `X`. -/
@[expose]
def toEquivariantObject : F.DescentData (fun _ : PUnit.{1} ↦ p) ⥤
    EquivariantObject H (F.ActionFiber ρ) where
  obj D := .ofFiber (D.obj ⟨⟩) (D.equivarianceIso hp) (D.equivarianceIso_mul_hom hp)
  map f := EquivariantObject.homOfFiber (f.hom ⟨⟩) (map_hom_comp_equivarianceIso_hom hp f)
  map_id _ := EquivariantObject.homOfFiber_id _ _
  map_comp _ _ := by
    symm
    exact EquivariantObject.homOfFiber_comp _ _ _ _

@[simp]
lemma fiberObj_toEquivariantObject_obj (D : F.DescentData (fun _ : PUnit.{1} ↦ p)) :
    ((toEquivariantObject hp).obj D).fiberObj = D.obj ⟨⟩ :=
  rfl

@[simp]
lemma fiberIso_toEquivariantObject_obj (D : F.DescentData (fun _ : PUnit.{1} ↦ p)) (h : H) :
    ((toEquivariantObject hp).obj D).fiberIso h = D.equivarianceIso hp h :=
  rfl

@[simp]
lemma fiberHom_toEquivariantObject_map {D D' : F.DescentData (fun _ : PUnit.{1} ↦ p)}
    (f : D ⟶ D') : EquivariantObject.fiberHom ((toEquivariantObject hp).map f) = f.hom ⟨⟩ :=
  EquivariantObject.fiberHom_homOfFiber _ _

/-- The isomorphism `h^* M ≅ M` given by a descent datum is the unit comparison of `F` if `h` is the
unit. -/
@[simp]
lemma equivarianceIso_one (D : F.DescentData (fun _ : PUnit.{1} ↦ p)) :
    D.equivarianceIso hp 1 =
      (Cat.Hom.toNatIso (F.mapId' (ρ 1).asHom.toLoc (by simp))).app (D.obj ⟨⟩) :=
  ((toEquivariantObject hp).obj D).fiberIso_one

/-- The translations of the equivariant object of a descent datum are its transition morphisms. -/
lemma translate_toEquivariantObject_obj (D : F.DescentData (fun _ : PUnit.{1} ↦ p)) (h : H)
    {T : C} (a b : T ⟶ X) (e : a ≫ (ρ h).asHom.unop = b) (q : T ⟶ Y) (hb : b ≫ p = q)
    (ha : a ≫ p = q) :
    ((toEquivariantObject hp).obj D).translate h a b e =
      D.hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) q b a hb ha := by
  have key := D.pullHom_hom a p q ha (i₁ := ⟨⟩) (i₂ := ⟨⟩) _ _ (hp h) (Category.id_comp p) _ _ e
    (Category.comp_id a)
  rw [← D.equivarianceIso_hom_comp_idIso_inv hp h] at key
  rw [EquivariantObject.translate_def, fiberIso_toEquivariantObject_obj]
  -- `((toEquivariantObject hp).obj D).fiberObj`, in `idIso`, is `D.obj ⟨⟩` by definition.
  exact key

instance : (toEquivariantObject (F := F) hp).Faithful where
  map_injective {_ _ f g} h := hom_ext fun _ ↦ by
    rw [← fiberHom_toEquivariantObject_map hp f, h, fiberHom_toEquivariantObject_map]

end DescentData

variable (F) in
/-- **Pullback along an invariant morphism** `p : X ⟶ Y`, as a functor from `F(Y)` to equivariant
objects over `X`. -/
@[expose]
def invariantPullback : F.obj (.mk (op Y)) ⥤ EquivariantObject H (F.ActionFiber ρ) :=
  F.toDescentData (fun _ : PUnit.{1} ↦ p) ⋙ DescentData.toEquivariantObject hp

/-- Pullback along an invariant morphism is the functor to descent data followed by the functor from
descent data to equivariant objects. -/
lemma invariantPullback_eq_comp : invariantPullback F hp =
    F.toDescentData (fun _ : PUnit.{1} ↦ p) ⋙ DescentData.toEquivariantObject hp :=
  rfl

/-- The object underlying `(invariantPullback F hp).obj M` is the pullback `p^* M`. -/
@[simp]
lemma fiberObj_invariantPullback_obj (M : F.obj (.mk (op Y))) :
    ((invariantPullback F hp).obj M).fiberObj = (F.map p.op.toLoc).toFunctor.obj M :=
  rfl

/-- The isomorphism `h^* (p^* M) ≅ p^* M` of `(invariantPullback F hp).obj M` is the component at
`M` of the inverse of the composition comparison of `F` for `(ρ h).asHom.unop ≫ p = p`. -/
@[simp]
lemma fiberIso_invariantPullback_obj (M : F.obj (.mk (op Y))) (h : H) :
    ((invariantPullback F hp).obj M).fiberIso h =
      ((Cat.Hom.toNatIso (F.mapComp' p.op.toLoc (ρ h).asHom.toLoc p.op.toLoc
        (Quiver.Hom.op_toLoc_comp_op_toLoc (hp h)))).app M).symm := by
  refine Iso.ext ((cancel_mono (F.idIso ((F.map p.op.toLoc).toFunctor.obj M)).inv).1 ?_)
  -- The isomorphism is the one of the descent datum of `M`, whose transition morphisms are
  -- composites of two comparisons of `F`, both by definition. The second comparison is the inverse
  -- of `idIso`.
  exact (DescentData.equivarianceIso_hom_comp_idIso_inv hp _ h).trans
    (congrArg (_ ≫ ·) (F.mapComp'_comp_id_hom_app _ _))

/-- The morphism underlying `(invariantPullback F hp).map f` is the pullback `p^* f`. -/
@[simp]
lemma fiberHom_invariantPullback_map {M N : F.obj (.mk (op Y))} (f : M ⟶ N) :
    EquivariantObject.fiberHom ((invariantPullback F hp).map f) =
      (F.map p.op.toLoc).toFunctor.map f :=
  DescentData.fiberHom_toEquivariantObject_map hp _

end CategoryTheory.Pseudofunctor
