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

/-- If the fixed object's identity composed with itself equals the identity,
and its left unitor is the isomorphism induced by this equality, the left
section's compositor is the corresponding equality transport. -/
theorem sectL_mapComp_eqToIso (c : C) (p : (𝟙 c : c ⟶ c) ≫ 𝟙 c = 𝟙 c)
    (h : (λ_ (𝟙 c)).hom = (eqToIso p).hom) {a b d : B}
    (f : a ⟶ b) (g : b ⟶ d) :
    (sectL B c).mapComp f g = eqToIso (by
      apply _root_.Prod.ext
      · rfl
      · exact p.symm) := by
  apply Iso.ext
  rw [sectL_mapComp_hom, eqToIso.hom]
  apply CategoryTheory.Prod.hom_ext
  · rw [CategoryTheory.eqToHom_fst]
    rfl
  · rw [CategoryTheory.eqToHom_snd]
    -- The generated compositor formula normalizes the fixed left unitor to the
    -- right unitor. Specify the fixed hom-category before using their equality.
    change (ρ_ (𝟙 c)).inv = eqToHom p.symm
    rw [← unitors_inv_equal]
    have unitor : (λ_ (𝟙 c)) = eqToIso p := Iso.ext h
    rw [unitor, eqToIso.inv]

/-- If the fixed object's identity composed with itself equals the identity,
and its right unitor is the isomorphism induced by this equality, the right
section's compositor is the corresponding equality transport. -/
theorem sectR_mapComp_eqToIso (a : B) (p : (𝟙 a : a ⟶ a) ≫ 𝟙 a = 𝟙 a)
    (h : (ρ_ (𝟙 a)).hom = (eqToIso p).hom) {b c d : C}
    (f : b ⟶ c) (g : c ⟶ d) :
    (sectR a C).mapComp f g = eqToIso (by
      apply _root_.Prod.ext
      · exact p.symm
      · rfl) := by
  apply Iso.ext
  rw [sectR_mapComp_hom, eqToIso.hom]
  apply CategoryTheory.Prod.hom_ext
  · rw [CategoryTheory.eqToHom_fst]
    -- Normalize the projected canonical section endpoints to the fixed hom-category.
    change (ρ_ (𝟙 a)).inv = eqToHom p.symm
    have unitor : (ρ_ (𝟙 a)) = eqToIso p := Iso.ext h
    rw [unitor, eqToIso.inv]
  · rw [CategoryTheory.eqToHom_snd]
    rfl

/-- The canonical left section is strict when the fixed object's identity
composite equals its identity and its left unitor is the equality isomorphism
induced by this equality. -/
def sectLStrict (c : C) (p : (𝟙 c : c ⟶ c) ≫ 𝟙 c = 𝟙 c)
    (h : (λ_ (𝟙 c)).hom = (eqToIso p).hom) : StrictPseudofunctor B (B × C) where
  toStrictlyUnitaryPseudofunctor := sectL B c
  map_comp _ _ := _root_.Prod.ext rfl p.symm
  mapComp_eq_eqToIso f g := sectL_mapComp_eqToIso c p h f g

/-- The canonical right section is strict when the fixed object's identity
composite equals its identity and its right unitor is the equality isomorphism
induced by this equality. -/
def sectRStrict (a : B) (p : (𝟙 a : a ⟶ a) ≫ 𝟙 a = 𝟙 a)
    (h : (ρ_ (𝟙 a)).hom = (eqToIso p).hom) : StrictPseudofunctor C (B × C) where
  toStrictlyUnitaryPseudofunctor := sectR a C
  map_comp _ _ := _root_.Prod.ext p.symm rfl
  mapComp_eq_eqToIso f g := sectR_mapComp_eqToIso a p h f g

/-- The strict left section retains Mathlib's entire strictly unitary section. -/
@[simp]
theorem sectLStrict_toStrictlyUnitaryPseudofunctor
    (c : C) (p : (𝟙 c : c ⟶ c) ≫ 𝟙 c = 𝟙 c)
    (h : (λ_ (𝟙 c)).hom = (eqToIso p).hom) :
    (sectLStrict (B := B) c p h).toStrictlyUnitaryPseudofunctor = sectL B c := (rfl)

/-- Forgetting the strict left section also retains the canonical pseudofunctor. -/
theorem sectLStrict_toPseudofunctor (c : C) (p : (𝟙 c : c ⟶ c) ≫ 𝟙 c = 𝟙 c)
    (h : (λ_ (𝟙 c)).hom = (eqToIso p).hom) :
    (sectLStrict (B := B) c p h).toPseudofunctor = (sectL B c).toPseudofunctor :=
  congrArg StrictlyUnitaryPseudofunctor.toPseudofunctor
    (sectLStrict_toStrictlyUnitaryPseudofunctor c p h)

/-- The strict right section retains Mathlib's entire strictly unitary section. -/
@[simp]
theorem sectRStrict_toStrictlyUnitaryPseudofunctor
    (a : B) (p : (𝟙 a : a ⟶ a) ≫ 𝟙 a = 𝟙 a)
    (h : (ρ_ (𝟙 a)).hom = (eqToIso p).hom) :
    (sectRStrict (C := C) a p h).toStrictlyUnitaryPseudofunctor = sectR a C := (rfl)

/-- Forgetting the strict right section also retains the canonical pseudofunctor. -/
theorem sectRStrict_toPseudofunctor (a : B) (p : (𝟙 a : a ⟶ a) ≫ 𝟙 a = 𝟙 a)
    (h : (ρ_ (𝟙 a)).hom = (eqToIso p).hom) :
    (sectRStrict (C := C) a p h).toPseudofunctor = (sectR a C).toPseudofunctor :=
  congrArg StrictlyUnitaryPseudofunctor.toPseudofunctor
    (sectRStrict_toStrictlyUnitaryPseudofunctor a p h)

end CategoryTheory.Bicategory.Prod
