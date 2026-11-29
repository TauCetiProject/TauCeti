/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.AddSub
public import TauCeti.CategoryTheory.Monoidal.Free.TensorSignature.Basic

/-!
# Coupon invariants and non-collapse on free monoidal categories

Because the monoidal-category axioms on `TauCeti.TensorSignature.FreeMonoidal S` only permute
coupons via the interchange law and never create or erase them, the multiset (list up to
permutation) of coupons occurring in a raw morphism is invariant under `FreeMonoidal.HomEquiv`.
Consequently, the total coupon count descends to an additive invariant `FreeMonoidal.couponCount`
on morphisms of `S.FreeMonoidal`, no coupon equals a structural transport `eqToHom`, and distinct
parallel coupons remain distinct in `S.FreeMonoidal`.

## Main definitions and results

* `TauCeti.TensorSignature.FreeMonoidal.Hom.coupons` and
  `TauCeti.TensorSignature.FreeMonoidal.HomEquiv.coupons_perm`: the list of coupons occurring in a
  formal morphism is invariant up to list permutation under the monoidal axioms.
* `TauCeti.TensorSignature.FreeMonoidal.coupons_perm_of_homMk_eq`: equal morphisms in
  `S.FreeMonoidal` have permuted coupon lists.
* `TauCeti.TensorSignature.FreeMonoidal.coupons` and
  `TauCeti.TensorSignature.FreeMonoidal.couponCount`: the multiset and number of coupons in a
  morphism of `S.FreeMonoidal`, additive under composition and tensor product and vanishing on
  identities, structural isomorphisms, and object-equality transports.
* `TauCeti.TensorSignature.FreeMonoidal.coupon_ne_eqToHom` and
  `TauCeti.TensorSignature.FreeMonoidal.coupon_eq_iff`: coupons never collapse to structural
  transports and parallel coupons are distinct whenever their labels are distinct.

## References

* A. Joyal and R. Street, *The geometry of tensor calculus I*, Adv. Math. 88 (1991), §1.
-/

public section

universe u v

open CategoryTheory MonoidalCategory FreeMonoidalCategory

namespace TauCeti.TensorSignature.FreeMonoidal

variable {S : TensorSignature.{u, v}}

/-- The list of coupons occurring in a raw morphism expression, read left-to-right across
compositions and tensor products. -/
def Hom.coupons : ∀ {X Y : FreeMonoidalCategory S.Obj}, Hom X Y → List S.Coupon
  | _, _, .id _ => []
  | _, _, .α_hom _ _ _ => []
  | _, _, .α_inv _ _ _ => []
  | _, _, .l_hom _ => []
  | _, _, .l_inv _ => []
  | _, _, .ρ_hom _ => []
  | _, _, .ρ_inv _ => []
  | _, _, .coupon g => [g]
  | _, _, .comp f g => f.coupons ++ g.coupons
  | _, _, .whiskerLeft _ f => f.coupons
  | _, _, .whiskerRight f _ => f.coupons
  | _, _, .tensor f g => f.coupons ++ g.coupons

@[simp] theorem Hom.coupons_id (X) : (Hom.id (S := S) X).coupons = [] := (rfl)
@[simp] theorem Hom.coupons_α_hom (X Y Z) : (Hom.α_hom (S := S) X Y Z).coupons = [] := (rfl)
@[simp] theorem Hom.coupons_α_inv (X Y Z) : (Hom.α_inv (S := S) X Y Z).coupons = [] := (rfl)
@[simp] theorem Hom.coupons_l_hom (X) : (Hom.l_hom (S := S) X).coupons = [] := (rfl)
@[simp] theorem Hom.coupons_l_inv (X) : (Hom.l_inv (S := S) X).coupons = [] := (rfl)
@[simp] theorem Hom.coupons_ρ_hom (X) : (Hom.ρ_hom (S := S) X).coupons = [] := (rfl)
@[simp] theorem Hom.coupons_ρ_inv (X) : (Hom.ρ_inv (S := S) X).coupons = [] := (rfl)
@[simp] theorem Hom.coupons_coupon (g : S.Coupon) : (Hom.coupon g).coupons = [g] := (rfl)

@[simp] theorem Hom.coupons_comp {X Y Z} (f : Hom (S := S) X Y) (g : Hom Y Z) :
    (f.comp g).coupons = f.coupons ++ g.coupons := (rfl)
@[simp] theorem Hom.coupons_whiskerLeft (X) {Y Z} (f : Hom (S := S) Y Z) :
    (f.whiskerLeft X).coupons = f.coupons := (rfl)
@[simp] theorem Hom.coupons_whiskerRight {X Y} (f : Hom (S := S) X Y) (Z) :
    (f.whiskerRight Z).coupons = f.coupons := (rfl)
@[simp] theorem Hom.coupons_tensor {W X Y Z} (f : Hom (S := S) W Y) (g : Hom X Z) :
    (f.tensor g).coupons = f.coupons ++ g.coupons := (rfl)
@[simp] theorem Hom.coupons_cast {X X' Y Y' : FreeMonoidalCategory S.Obj} (hX : X = X')
    (hY : Y = Y') (f : Hom (S := S) X Y) : (f.cast hX hY).coupons = f.coupons := by
  subst hX hY; simp

/-- Equivalent formal morphisms contain the same coupons up to list permutation: the interchange
law permutes coupon lists, and no monoidal axiom creates or erases coupons. -/
theorem HomEquiv.coupons_perm {X Y : FreeMonoidalCategory S.Obj} {f g : Hom X Y}
    (h : HomEquiv f g) : f.coupons.Perm g.coupons := by
  induction h with
  | refl => exact List.Perm.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => exact ih₁.append ih₂
  | whiskerLeft _ _ _ _ ih => exact ih
  | whiskerRight _ _ _ _ ih => exact ih
  | tensor _ _ ih₁ ih₂ => exact ih₁.append ih₂
  | tensorHom_def => exact List.Perm.refl _
  | comp_id | id_comp | assoc | id_tensorHom_id | whiskerLeft_id | id_whiskerRight
  | α_hom_inv | α_inv_hom | ρ_hom_inv | ρ_inv_hom | ρ_naturality | l_hom_inv | l_inv_hom
  | l_naturality | pentagon | triangle => simp
  | associator_naturality => simp [List.append_assoc]
  | tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ =>
    simp only [Hom.coupons_comp, Hom.coupons_tensor, List.append_assoc]
    exact List.Perm.append_left f₁.coupons (List.perm_append_comm_assoc f₂.coupons g₁.coupons _)

/-- Two formal morphisms representing the same morphism in `S.FreeMonoidal` have permuted coupon
lists. -/
theorem coupons_perm_of_homMk_eq {X Y : S.FreeMonoidal} {f g : Hom X.as Y.as}
    (h : homMk f = homMk g) : f.coupons.Perm g.coupons :=
  HomEquiv.coupons_perm (Quotient.exact (s := setoidHom X.as Y.as) h)

/-- The multiset of coupons occurring in a morphism of `S.FreeMonoidal`. -/
def coupons {X Y : S.FreeMonoidal} (f : X ⟶ Y) : Multiset S.Coupon :=
  Quotient.lift (fun r ↦ Multiset.ofList r.coupons)
    (fun _ _ h ↦ Quotient.sound (HomEquiv.coupons_perm h)) f

@[simp] theorem coupons_homMk {X Y : S.FreeMonoidal} (f : Hom X.as Y.as) :
    coupons (homMk f) = f.coupons := (rfl)
@[simp] theorem coupons_id (X : S.FreeMonoidal) : coupons (𝟙 X) = 0 := by simp [← homMk_id]
@[simp] theorem coupons_eqToHom {X Y : S.FreeMonoidal} (h : X = Y) :
    coupons (eqToHom h) = 0 := by subst h; simp
@[simp] theorem coupons_coupon (g : S.Coupon) : coupons (coupon g) = {g} := by
  simp [← homMk_coupon]
@[simp] theorem coupons_associator_hom (X Y Z : S.FreeMonoidal) :
    coupons (α_ X Y Z).hom = 0 := by simp [← homMk_α_hom]
@[simp] theorem coupons_associator_inv (X Y Z : S.FreeMonoidal) :
    coupons (α_ X Y Z).inv = 0 := by simp [← homMk_α_inv]
@[simp] theorem coupons_leftUnitor_hom (X : S.FreeMonoidal) :
    coupons (λ_ X).hom = 0 := by simp [← homMk_l_hom]
@[simp] theorem coupons_leftUnitor_inv (X : S.FreeMonoidal) :
    coupons (λ_ X).inv = 0 := by simp [← homMk_l_inv]
@[simp] theorem coupons_rightUnitor_hom (X : S.FreeMonoidal) :
    coupons (ρ_ X).hom = 0 := by simp [← homMk_ρ_hom]
@[simp] theorem coupons_rightUnitor_inv (X : S.FreeMonoidal) :
    coupons (ρ_ X).inv = 0 := by simp [← homMk_ρ_inv]

@[simp] theorem coupons_comp {X Y Z : S.FreeMonoidal} (f : X ⟶ Y) (g : Y ⟶ Z) :
    coupons (f ≫ g) = coupons f + coupons g := by
  obtain ⟨f, rfl⟩ := homMk_surjective f
  obtain ⟨g, rfl⟩ := homMk_surjective g
  simp [← homMk_comp]

@[simp] theorem coupons_whiskerLeft (X : S.FreeMonoidal) {Y Z : S.FreeMonoidal} (f : Y ⟶ Z) :
    coupons (X ◁ f) = coupons f := by
  obtain ⟨f, rfl⟩ := homMk_surjective f; simp [← homMk_whiskerLeft]

@[simp] theorem coupons_whiskerRight {X Y : S.FreeMonoidal} (f : X ⟶ Y) (Z : S.FreeMonoidal) :
    coupons (f ▷ Z) = coupons f := by
  obtain ⟨f, rfl⟩ := homMk_surjective f; simp [← homMk_whiskerRight]

@[simp] theorem coupons_tensorHom {W X Y Z : S.FreeMonoidal} (f : W ⟶ Y) (g : X ⟶ Z) :
    coupons (f ⊗ₘ g) = coupons f + coupons g := by
  obtain ⟨f, rfl⟩ := homMk_surjective f
  obtain ⟨g, rfl⟩ := homMk_surjective g
  simp [← homMk_tensor]

/-- The number of coupons occurring in a morphism of `S.FreeMonoidal`. -/
def couponCount {X Y : S.FreeMonoidal} (f : X ⟶ Y) : ℕ := (coupons f).card

@[simp] theorem couponCount_homMk {X Y : S.FreeMonoidal} (f : Hom X.as Y.as) :
    couponCount (homMk f) = f.coupons.length := (rfl)
@[simp] theorem couponCount_id (X : S.FreeMonoidal) : couponCount (𝟙 X) = 0 := by simp [couponCount]
@[simp] theorem couponCount_eqToHom {X Y : S.FreeMonoidal} (h : X = Y) :
    couponCount (eqToHom h) = 0 := by simp [couponCount]
@[simp] theorem couponCount_coupon (g : S.Coupon) : couponCount (coupon g) = 1 := by
  simp [couponCount]
@[simp] theorem couponCount_associator_hom (X Y Z : S.FreeMonoidal) :
    couponCount (α_ X Y Z).hom = 0 := by simp [couponCount]
@[simp] theorem couponCount_associator_inv (X Y Z : S.FreeMonoidal) :
    couponCount (α_ X Y Z).inv = 0 := by simp [couponCount]
@[simp] theorem couponCount_leftUnitor_hom (X : S.FreeMonoidal) :
    couponCount (λ_ X).hom = 0 := by simp [couponCount]
@[simp] theorem couponCount_leftUnitor_inv (X : S.FreeMonoidal) :
    couponCount (λ_ X).inv = 0 := by simp [couponCount]
@[simp] theorem couponCount_rightUnitor_hom (X : S.FreeMonoidal) :
    couponCount (ρ_ X).hom = 0 := by simp [couponCount]
@[simp] theorem couponCount_rightUnitor_inv (X : S.FreeMonoidal) :
    couponCount (ρ_ X).inv = 0 := by simp [couponCount]
@[simp] theorem couponCount_comp {X Y Z : S.FreeMonoidal} (f : X ⟶ Y) (g : Y ⟶ Z) :
    couponCount (f ≫ g) = couponCount f + couponCount g := by simp [couponCount]
@[simp] theorem couponCount_whiskerLeft (X : S.FreeMonoidal) {Y Z : S.FreeMonoidal} (f : Y ⟶ Z) :
    couponCount (X ◁ f) = couponCount f := by simp [couponCount]
@[simp] theorem couponCount_whiskerRight {X Y : S.FreeMonoidal} (f : X ⟶ Y) (Z : S.FreeMonoidal) :
    couponCount (f ▷ Z) = couponCount f := by simp [couponCount]
@[simp] theorem couponCount_tensorHom {W X Y Z : S.FreeMonoidal} (f : W ⟶ Y) (g : X ⟶ Z) :
    couponCount (f ⊗ₘ g) = couponCount f + couponCount g := by simp [couponCount]

/-- A coupon in `S.FreeMonoidal` is never equal to an object-equality transport `eqToHom`,
in particular an endomorphism coupon is never equal to the identity morphism. -/
theorem coupon_ne_eqToHom (g : S.Coupon) (h : (⟨S.src g⟩ : S.FreeMonoidal) = ⟨S.tgt g⟩) :
    coupon g ≠ eqToHom h := by
  intro hg
  have hc := congrArg couponCount hg
  simp at hc

/-- Two coupons with matching source and target words determine equal morphisms in `S.FreeMonoidal`
(up to the canonical endpoint transports) if and only if they are the same coupon. -/
theorem coupon_eq_iff {g₁ g₂ : S.Coupon} (hsrc : S.src g₁ = S.src g₂)
    (htgt : S.tgt g₁ = S.tgt g₂) :
    coupon g₁ = eqToHom (congrArg FreeMonoidal.mk hsrc) ≫ coupon g₂ ≫
        eqToHom (congrArg FreeMonoidal.mk htgt.symm) ↔ g₁ = g₂ := by
  constructor
  · intro h
    simpa using congrArg coupons h
  · rintro rfl
    simp

end TauCeti.TensorSignature.FreeMonoidal
