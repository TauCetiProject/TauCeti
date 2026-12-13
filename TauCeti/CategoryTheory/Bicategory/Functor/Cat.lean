/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor
public import TauCeti.CategoryTheory.Center.Basic
import TauCeti.CategoryTheory.Iso.HEq

/-!
# Components of the comparison isomorphisms of `Cat`-valued pseudofunctors

For a pseudofunctor `F` into `Cat`, the flexible composition comparison `F.mapComp' f g fg h`
depends on the chosen `1`-morphism `fg` equal to `f ≫ g`. This file records, on objects, how it
changes when `fg` is replaced by an equal `1`-morphism, and the right unit law for an arbitrary
`fg` equal to `f ≫ 𝟙 _` when the source bicategory is strict. These are the forms in which the
comparisons appear when `fg` is computed rather than written as a composite, as for the
transition maps of a discrete pseudofunctor. Conjugating by the composition comparison also
transports a formula identifying an endomorphism with a component of a central element
(`CatCenter`) from `F.map fg` to the iterated image under `F.map f` and `F.map g`.

For strict pseudofunctors, evaluating right whiskering agrees with applying the
interpreted functor to the cell component, and evaluating left whiskering agrees with the
cell component at the image of the point, up to boundary equalities.

## Main results

* `CategoryTheory.Pseudofunctor.mapComp'_hom_toNatTrans_app_of_eq`: replacing `fg` by an equal
  `1`-morphism composes the component with an `eqToHom`.
* `CategoryTheory.Pseudofunctor.mapComp'_comp_id_hom_app_mapId_hom_app`: the right unit law at an
  arbitrary `fg` equal to `f ≫ 𝟙 _`.
* `CategoryTheory.Pseudofunctor.map_map_eq_catCenter_app`: if `F.map fg` sends an endomorphism to
  the component of a central element, so does `F.map f` followed by `F.map g`.
* `CategoryTheory.Pseudofunctor.isoMapOfCommSq_hom_toNatTrans_app` and
  `CategoryTheory.Pseudofunctor.isoMapOfCommSq_inv_toNatTrans_app`: the object-level
  components of `F.isoMapOfCommSq sq` for a `Cat`-valued pseudofunctor `F` on a strict
  bicategory.
* `CategoryTheory.PrelaxFunctor.map₂_inv_toNatTrans_heq`: heterogeneous equality transport for
  the inverse of a `2`-isomorphism under a `Cat`-valued prelax functor.
-/

public section

universe w v' u' v u

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] (F : B ⥤ᵖ Cat.{v', u'})

/-- Replacing the `1`-morphism `fg` in `F.mapComp' f g fg h` by an equal `1`-morphism `fg'`
composes the component of the comparison with an `eqToHom`. -/
lemma mapComp'_hom_toNatTrans_app_of_eq {b₀ b₁ b₂ : B} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂)
    (fg fg' : b₀ ⟶ b₂) (h : f ≫ g = fg) (hfg : fg = fg') (x : F.obj b₀) :
    (F.mapComp' f g fg h).hom.toNatTrans.app x =
      eqToHom (by rw [hfg]) ≫ (F.mapComp' f g fg' (h.trans hfg)).hom.toNatTrans.app x := by
  subst hfg
  simp

/-- The right unit law of a pseudofunctor out of a strict bicategory into `Cat`, on objects, at
an arbitrary `1`-morphism `fg` equal to `f ≫ 𝟙 _`. -/
lemma mapComp'_comp_id_hom_app_mapId_hom_app [Strict B] {b₀ b₁ : B} (f fg : b₀ ⟶ b₁)
    (h : f ≫ 𝟙 b₁ = fg) (x : F.obj b₀) :
    (F.mapComp' f (𝟙 b₁) fg h).hom.toNatTrans.app x ≫
      (F.mapId b₁).hom.toNatTrans.app ((F.map f).toFunctor.obj x) =
        eqToHom (by rw [← h, Strict.comp_id]; rfl) := by
  obtain rfl : fg = f := h.symm.trans (Strict.comp_id f)
  simp [mapComp'_comp_id_hom_app]

/-- **Transport of a central formula along a composite.** If the image of an endomorphism `c` of
`x` under `F.map fg` is the component of a central element `z` at `(F.map fg) x`, then its
iterated image under `F.map f` and then `F.map g` is the component of `z` at
`(F.map g) ((F.map f) x)`, for any `fg` equal to `f ≫ g`. The composition isomorphism of `F` is
kept; the two image objects are not identified. -/
lemma map_map_eq_catCenter_app {b₀ b₁ b₂ : B} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (fg : b₀ ⟶ b₂)
    (h : f ≫ g = fg) {x : F.obj b₀} (c : x ⟶ x) (z : CatCenter (F.obj b₂))
    (hc : (F.map fg).toFunctor.map c = z.app ((F.map fg).toFunctor.obj x)) :
    (F.map g).toFunctor.map ((F.map f).toFunctor.map c) =
      z.app ((F.map g).toFunctor.obj ((F.map f).toFunctor.obj x)) := by
  rw [← F.mapComp'_naturality_1 f g fg h c, hc]
  exact z.inv_comp_app_comp_hom ((Cat.Hom.toNatIso (F.mapComp' f g fg h)).app x)

/-- On objects, the forward component of `F.isoMapOfCommSq sq` for a `Cat`-valued pseudofunctor
`F` on a strict bicategory factors as the inverse composition comparison along `t` and `r`, an
`eqToHom` along `sq.w`, and the forward composition comparison along `l` and `b`. -/
lemma isoMapOfCommSq_hom_toNatTrans_app [Strict B] {X₁ X₂ Y₁ Y₂ : B}
    {t : X₁ ⟶ Y₁} {l : X₁ ⟶ X₂} {r : Y₁ ⟶ Y₂} {b : X₂ ⟶ Y₂}
    (sq : CommSq t l r b) (x : F.obj X₁) :
    (F.isoMapOfCommSq sq).hom.toNatTrans.app x =
      (F.mapComp t r).inv.toNatTrans.app x ≫
        eqToHom (by rw [sq.w]) ≫
        (F.mapComp l b).hom.toNatTrans.app x := by
  dsimp only [Pseudofunctor.isoMapOfCommSq, Pseudofunctor.mapComp']
  rw [PrelaxFunctor.map₂Iso_eqToIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
    eqToIso.hom, Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app]

/-- On objects, the inverse component of `F.isoMapOfCommSq sq` for a `Cat`-valued pseudofunctor
`F` on a strict bicategory factors as the inverse composition comparison along `l` and `b`, an
`eqToHom` along `sq.w.symm`, and the forward composition comparison along `t` and `r`. -/
lemma isoMapOfCommSq_inv_toNatTrans_app [Strict B] {X₁ X₂ Y₁ Y₂ : B}
    {t : X₁ ⟶ Y₁} {l : X₁ ⟶ X₂} {r : Y₁ ⟶ Y₂} {b : X₂ ⟶ Y₂}
    (sq : CommSq t l r b) (x : F.obj X₁) :
    (F.isoMapOfCommSq sq).inv.toNatTrans.app x =
      (F.mapComp l b).inv.toNatTrans.app x ≫
        eqToHom (by rw [sq.w]) ≫
        (F.mapComp t r).hom.toNatTrans.app x := by
  dsimp only [Pseudofunctor.isoMapOfCommSq, Pseudofunctor.mapComp']
  rw [PrelaxFunctor.map₂Iso_eqToIso]
  simp only [Iso.trans_inv, Iso.symm_inv, Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
    eqToIso.inv, Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app, Category.assoc]

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.StrictPseudofunctor

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- Evaluation of right whiskering is the action of the interpreted functor on the
cell component, up to the strict pseudofunctor's boundary equalities. -/
theorem map₂_whiskerRight_app_heq (F : StrictPseudofunctor B Cat.{v', u'})
    {a b c : B} {p q : a ⟶ b} (α : p ⟶ q) (h : b ⟶ c)
    (G : F.obj b ⥤ F.obj c) (hG : (F.map h).toFunctor = G) (x : F.obj a) :
    HEq ((F.map₂ (α ▷ h)).toNatTrans.app x)
      (G.map ((F.map₂ α).toNatTrans.app x)) := by
  simp only [Pseudofunctor.map₂_whisker_right, mapComp_eq_eqToIso,
    eqToIso.hom, eqToIso.inv, Cat.Hom₂.comp_app, Cat.eqToHom_app, Cat.whiskerRight_app,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  subst G
  -- The transports are gone, and both sides are the same functor applied to the component.
  exact HEq.rfl

/-- Evaluation of left whiskering is the cell component at the image of the point, up to the
strict pseudofunctor's boundary equalities. -/
theorem map₂_whiskerLeft_app_heq (F : StrictPseudofunctor B Cat.{v', u'})
    {a b c : B} (h : a ⟶ b) {p q : b ⟶ c} (α : p ⟶ q) (x : F.obj a) :
    HEq ((F.map₂ (h ◁ α)).toNatTrans.app x)
      ((F.map₂ α).toNatTrans.app ((F.map h).toFunctor.obj x)) := by
  simp only [Pseudofunctor.map₂_whisker_left, mapComp_eq_eqToIso,
    eqToIso.hom, eqToIso.inv, Cat.Hom₂.comp_app, Cat.eqToHom_app, Cat.whiskerLeft_app,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  -- The transports are gone, and both sides are the component at the image of the point.
  rfl

end CategoryTheory.StrictPseudofunctor

namespace CategoryTheory.PrelaxFunctor

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- For a `Cat`-valued prelax functor `Φ`, if the image of a `2`-isomorphism's forward morphism
(identified heterogeneously with `τ`) agrees heterogeneously with `e.hom` across endpoint
functor equalities, then the image of its inverse agrees heterogeneously with `e.inv`. -/
theorem map₂_inv_toNatTrans_heq
    (Φ : PrelaxFunctor B Cat.{v', u'})
    {X Y : B} {a b a' b' : X ⟶ Y}
    (ha : a = a') (hb : b = b') (c : a ≅ b) (τ : a' ⟶ b') (hτ : HEq c.hom τ)
    {F₁ F₂ : Φ.obj X ⥤ Φ.obj Y}
    (hF₁ : (Φ.map a').toFunctor = F₁) (hF₂ : (Φ.map b').toFunctor = F₂)
    (e : F₁ ≅ F₂) (hf : HEq (Φ.map₂ τ).toNatTrans e.hom) :
    HEq (Φ.map₂ c.inv).toNatTrans e.inv := by
  subst ha hb
  obtain rfl := eq_of_heq hτ
  exact Iso.inv_heq_of_hom_heq (I := Unit) (D := fun _ => Φ.obj X ⥤ Φ.obj Y)
    (i := ()) (j := ())
    (Cat.Hom.toNatIso (Φ.map₂Iso c)) e rfl (heq_of_eq hF₁) (heq_of_eq hF₂) hf

end CategoryTheory.PrelaxFunctor
