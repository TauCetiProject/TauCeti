/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Strict product sections at an object with normalized unit coherence

Mathlib's canonical sections of a product bicategory are strictly unitary
pseudofunctors. Their composition comparisons contain the inverse left or
right unitor of the fixed object's identity. Normalizing just that identity
composite and unitor makes the corresponding section a strict 2-functor.
Neither whole factor is required to be strict.

The constructors retain the canonical pseudofunctors and all their coherence.
They supply the coordinate restrictions used in the cubical tensor presentation
of a Gray monoid; the two comparison formulas keep the equality transports.
-/

public section

namespace CategoryTheory.Bicategory.Prod

open CategoryTheory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A normalized fixed right identity and left unitor make the left section's
composition comparison an equality transport. -/
theorem sectL_mapComp_eqToIso (c : C) (p : (𝟙 c : c ⟶ c) ≫ 𝟙 c = 𝟙 c)
    (h : (λ_ (𝟙 c)).hom = (eqToIso p).hom) {a b d : B}
    (f : a ⟶ b) (g : b ⟶ d) :
    (sectL B c).mapComp f g = eqToIso (by
      apply _root_.Prod.ext
      · rfl
      · exact p.symm) := by
  have hp : ((f ≫ g, 𝟙 c) : (a ⟶ d) × (c ⟶ c)) =
      (f ≫ g, 𝟙 c ≫ 𝟙 c) := _root_.Prod.ext rfl p.symm
  apply Iso.ext
  apply _root_.Prod.ext
  · change 𝟙 (f ≫ g) =
      (CategoryTheory.Prod.fst (a ⟶ d) (c ⟶ c)).map (eqToHom hp)
    rw [CategoryTheory.eqToHom_map]
    simp
  · change (λ_ (𝟙 c)).inv =
      (CategoryTheory.Prod.snd (a ⟶ d) (c ⟶ c)).map (eqToHom hp)
    rw [CategoryTheory.eqToHom_map]
    have unitor : (λ_ (𝟙 c)) = eqToIso p := Iso.ext h
    rw [unitor, eqToIso.inv]

/-- A normalized fixed left identity and right unitor make the right section's
composition comparison an equality transport. -/
theorem sectR_mapComp_eqToIso (a : B) (p : (𝟙 a : a ⟶ a) ≫ 𝟙 a = 𝟙 a)
    (h : (ρ_ (𝟙 a)).hom = (eqToIso p).hom) {b c d : C}
    (f : b ⟶ c) (g : c ⟶ d) :
    (sectR a C).mapComp f g = eqToIso (by
      apply _root_.Prod.ext
      · exact p.symm
      · rfl) := by
  have hp : ((𝟙 a, f ≫ g) : (a ⟶ a) × (b ⟶ d)) =
      (𝟙 a ≫ 𝟙 a, f ≫ g) := _root_.Prod.ext p.symm rfl
  apply Iso.ext
  apply _root_.Prod.ext
  · change (ρ_ (𝟙 a)).inv =
      (CategoryTheory.Prod.fst (a ⟶ a) (b ⟶ d)).map (eqToHom hp)
    rw [CategoryTheory.eqToHom_map]
    have unitor : (ρ_ (𝟙 a)) = eqToIso p := Iso.ext h
    rw [unitor, eqToIso.inv]
  · change 𝟙 (f ≫ g) =
      (CategoryTheory.Prod.snd (a ⟶ a) (b ⟶ d)).map (eqToHom hp)
    rw [CategoryTheory.eqToHom_map]
    simp

/-- The canonical left product section, strict when the fixed object's identity
composite and left unitor are equality transports. -/
def sectLStrict (c : C) (p : (𝟙 c : c ⟶ c) ≫ 𝟙 c = 𝟙 c)
    (h : (λ_ (𝟙 c)).hom = (eqToIso p).hom) : StrictPseudofunctor B (B × C) where
  toPseudofunctor := (sectL B c).toPseudofunctor
  map_id _ := rfl
  map_comp _ _ := _root_.Prod.ext rfl p.symm
  mapId_eq_eqToIso _ := rfl
  mapComp_eq_eqToIso f g := sectL_mapComp_eqToIso c p h f g

/-- The canonical right product section, strict when the fixed object's identity
composite and right unitor are equality transports. -/
def sectRStrict (a : B) (p : (𝟙 a : a ⟶ a) ≫ 𝟙 a = 𝟙 a)
    (h : (ρ_ (𝟙 a)).hom = (eqToIso p).hom) : StrictPseudofunctor C (B × C) where
  toPseudofunctor := (sectR a C).toPseudofunctor
  map_id _ := rfl
  map_comp _ _ := _root_.Prod.ext p.symm rfl
  mapId_eq_eqToIso _ := rfl
  mapComp_eq_eqToIso f g := sectR_mapComp_eqToIso a p h f g

/-- The strict left section retains Mathlib's entire canonical pseudofunctor. -/
@[simp]
theorem sectLStrict_toPseudofunctor (c : C) (p : (𝟙 c : c ⟶ c) ≫ 𝟙 c = 𝟙 c)
    (h : (λ_ (𝟙 c)).hom = (eqToIso p).hom) :
    (sectLStrict (B := B) c p h).toPseudofunctor = (sectL B c).toPseudofunctor := (rfl)

/-- The strict right section retains Mathlib's entire canonical pseudofunctor. -/
@[simp]
theorem sectRStrict_toPseudofunctor (a : B) (p : (𝟙 a : a ⟶ a) ≫ 𝟙 a = 𝟙 a)
    (h : (ρ_ (𝟙 a)).hom = (eqToIso p).hom) :
    (sectRStrict (C := C) a p h).toPseudofunctor = (sectR a C).toPseudofunctor := (rfl)

end CategoryTheory.Bicategory.Prod
