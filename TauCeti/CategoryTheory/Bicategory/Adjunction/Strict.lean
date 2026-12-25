/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Triangle identities and strict-inverse equivalences in strict bicategories

In a strict bicategory, the unitors are equality isomorphisms, so the left and right
zigzag composites of any specified adjunction equal equality morphisms (`eqToHom`) and
are heterogeneously equal to the identity `2`-cells on the left and right adjoints.

A pair of strictly mutually inverse `1`-morphisms (`f ≫ g = 𝟙 a`, `g ≫ f = 𝟙 b`) in a strict
bicategory induces an adjoint equivalence `CategoryTheory.Bicategory.Equivalence.ofEq` with
equality isomorphisms as unit and counit, commuting with `Equivalence.symm`.
-/

public section

universe w v u

namespace CategoryTheory.Bicategory.Adjunction

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g)

/-- In a strict bicategory, the left zigzag composite of an adjunction equals the equality
morphism between `𝟙 a ≫ f` and `f ≫ 𝟙 b`. -/
theorem leftZigzag_eq_eqToHom :
    leftZigzag adj.unit adj.counit =
      eqToHom ((Strict.id_comp f).trans (Strict.comp_id f).symm) := by
  rw [adj.left_triangle, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, eqToHom_trans]

/-- In a strict bicategory, the right zigzag composite of an adjunction equals the equality
morphism between `g ≫ 𝟙 a` and `𝟙 b ≫ g`. -/
theorem rightZigzag_eq_eqToHom :
    rightZigzag adj.unit adj.counit =
      eqToHom ((Strict.comp_id g).trans (Strict.id_comp g).symm) := by
  rw [adj.right_triangle, Strict.rightUnitor_eqToIso, Strict.leftUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, eqToHom_trans]

/-- In a strict bicategory, the left zigzag composite of an adjunction is heterogeneously
equal to the identity `2`-cell on the left adjoint. -/
theorem leftZigzag_heq_id :
    HEq (leftZigzag adj.unit adj.counit) (𝟙 f) := by
  rw [adj.leftZigzag_eq_eqToHom]
  have hf : 𝟙 a ≫ f = f := Strict.id_comp f
  exact (eqToHom_heq_id_dom (𝟙 a ≫ f) (f ≫ 𝟙 b) _).trans
    (congr_arg_heq (fun x : a ⟶ b ↦ 𝟙 x) hf)

/-- In a strict bicategory, the right zigzag composite of an adjunction is heterogeneously
equal to the identity `2`-cell on the right adjoint. -/
theorem rightZigzag_heq_id :
    HEq (rightZigzag adj.unit adj.counit) (𝟙 g) := by
  rw [adj.rightZigzag_eq_eqToHom]
  have hg : g ≫ 𝟙 a = g := Strict.comp_id g
  exact (eqToHom_heq_id_dom (g ≫ 𝟙 a) (𝟙 b ≫ g) _).trans
    (congr_arg_heq (fun x : b ⟶ a ↦ 𝟙 x) hg)

end CategoryTheory.Bicategory.Adjunction

namespace CategoryTheory.Bicategory.Equivalence

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {a b : B}

/-- Construct an adjoint equivalence from two strictly mutually inverse `1`-morphisms in a
strict bicategory, with equality isomorphisms as unit and counit. -/
-- Exposed so `hom` and `inv` reduce definitionally in adjunction types.
@[expose]
def ofEq (f : a ⟶ b) (g : b ⟶ a) (hfg : f ≫ g = 𝟙 a) (hgf : g ≫ f = 𝟙 b) : a ≌ b where
  hom := f
  inv := g
  unit := eqToIso hfg.symm
  counit := eqToIso hgf
  left_triangle := by
    ext
    simp [Bicategory.leftZigzag, bicategoricalComp, Bicategory.Strict.leftUnitor_eqToIso,
      Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.associator_eqToIso,
      Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight]

@[simp]
theorem ofEq_hom (f : a ⟶ b) (g : b ⟶ a) (hfg : f ≫ g = 𝟙 a) (hgf : g ≫ f = 𝟙 b) :
    (ofEq f g hfg hgf).hom = f :=
  (rfl)

@[simp]
theorem ofEq_inv (f : a ⟶ b) (g : b ⟶ a) (hfg : f ≫ g = 𝟙 a) (hgf : g ≫ f = 𝟙 b) :
    (ofEq f g hfg hgf).inv = g :=
  (rfl)

@[simp]
theorem ofEq_unit (f : a ⟶ b) (g : b ⟶ a) (hfg : f ≫ g = 𝟙 a) (hgf : g ≫ f = 𝟙 b) :
    (ofEq f g hfg hgf).unit = eqToIso hfg.symm :=
  (rfl)

@[simp]
theorem ofEq_counit (f : a ⟶ b) (g : b ⟶ a) (hfg : f ≫ g = 𝟙 a) (hgf : g ≫ f = 𝟙 b) :
    (ofEq f g hfg hgf).counit = eqToIso hgf :=
  (rfl)

@[simp]
theorem ofEq_symm (f : a ⟶ b) (g : b ⟶ a) (hfg : f ≫ g = 𝟙 a) (hgf : g ≫ f = 𝟙 b) :
    (ofEq f g hfg hgf).symm = ofEq g f hgf hfg := by
  apply Bicategory.Equivalence.ext (by simp) (by simp)
  · simp only [symm_unit, ofEq_unit, ofEq_counit]
    exact HEq.rfl
  · simp only [symm_counit, ofEq_unit, ofEq_counit]
    exact HEq.rfl

end CategoryTheory.Bicategory.Equivalence
