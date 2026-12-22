/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Multiplication by an integer in a preadditive category

In a preadditive category, multiplication by an integer `n` on an object `X` is the
morphism `n • 𝟙 X`, which is also the image of `n` in the endomorphism ring `End X`
(`CategoryTheory.End.intCast_asHom`, `CategoryTheory.End.natCast_asHom`). It commutes with every
morphism (`CategoryTheory.End.intCast_asHom_comp`, `CategoryTheory.End.natCast_asHom_comp`).
An endomorphism that an isomorphism conjugates to multiplication by an integer is itself
multiplication by that integer (`CategoryTheory.Iso.eq_zsmul_id_of_zsmul_id_comp_hom`), and two
endomorphisms that an isomorphism intertwines are multiplication by the same integers
(`CategoryTheory.Iso.eq_zsmul_id_iff_of_comp_hom_eq_hom_comp`).
Multiplication by an integer vanishes on isomorphic objects simultaneously
(`CategoryTheory.Iso.zsmul_id_eq_zero_iff`), and multiplication by `a` and by `b` are compatible
with an isomorphism exactly when `b − a` kills its target
(`CategoryTheory.Iso.zsmul_hom_eq_hom_comp_zsmul_id_iff`).

The inverse of a scalar multiple `r • 𝟙` and its preservation by linear functors are in
`TauCeti.CategoryTheory.Linear.Endomorphism`.
-/

public section

namespace CategoryTheory

variable {C : Type*} [Category C] [Preadditive C]

namespace End

/-- The integer `n` in the endomorphism ring of `X` is multiplication by `n`, the morphism
`n • 𝟙 X`. -/
theorem intCast_asHom (X : C) (n : ℤ) : (n : End X).asHom = n • 𝟙 X := by
  rw [← zsmul_one]
  exact map_zsmul (End.addEquiv (X := X)) n 1

/-- The natural number `n` in the endomorphism ring of `X` is multiplication by `n`, the morphism
`n • 𝟙 X`. -/
theorem natCast_asHom (X : C) (n : ℕ) : (n : End X).asHom = n • 𝟙 X := by
  rw [← nsmul_one]
  exact map_nsmul (End.addEquiv (X := X)) n 1

/-- Multiplication by an integer `n` commutes with every morphism. -/
@[reassoc]
theorem intCast_asHom_comp {X Y : C} (f : X ⟶ Y) (n : ℤ) :
    (n : End X).asHom ≫ f = f ≫ (n : End Y).asHom := by
  simp [intCast_asHom, Preadditive.zsmul_comp, Preadditive.comp_zsmul]

/-- Multiplication by a natural number `n` commutes with every morphism. -/
@[reassoc]
theorem natCast_asHom_comp {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    (n : End X).asHom ≫ f = f ≫ (n : End Y).asHom := by
  simpa using intCast_asHom_comp f n

end End

/-- An endomorphism that an isomorphism conjugates to multiplication by an integer `d` is itself
multiplication by `d`. -/
theorem Iso.eq_zsmul_id_of_zsmul_id_comp_hom {X Y : C} (e : X ≅ Y) (d : ℤ) {g : Y ⟶ Y}
    (h : (d • 𝟙 X) ≫ e.hom = e.hom ≫ g) : g = d • 𝟙 Y := by
  rw [← cancel_epi e.hom, ← h, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
    Category.comp_id]

/-- If an isomorphism `e` intertwines endomorphisms `f` and `g`, `f ≫ e = e ≫ g`, then `f` is
multiplication by an integer `c` exactly when `g` is. -/
theorem Iso.eq_zsmul_id_iff_of_comp_hom_eq_hom_comp {X Y : C} (e : X ≅ Y) {f : X ⟶ X}
    {g : Y ⟶ Y} (h : f ≫ e.hom = e.hom ≫ g) (c : ℤ) : f = c • 𝟙 X ↔ g = c • 𝟙 Y := by
  refine ⟨fun hf ↦ e.eq_zsmul_id_of_zsmul_id_comp_hom c (hf ▸ h), fun hg ↦
    e.symm.eq_zsmul_id_of_zsmul_id_comp_hom c ?_⟩
  rw [Iso.symm_hom, ← hg, Iso.eq_inv_comp, ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

/-- Multiplication by an integer `m` vanishes on isomorphic objects simultaneously. -/
theorem Iso.zsmul_id_eq_zero_iff {X Y : C} (e : X ≅ Y) (m : ℤ) : m • 𝟙 X = 0 ↔ m • 𝟙 Y = 0 := by
  have aux {X Y : C} (e : X ≅ Y) (h : m • 𝟙 X = 0) : m • 𝟙 Y = 0 := by
    rw [← cancel_epi e.hom]
    simpa [Preadditive.zsmul_comp, Preadditive.comp_zsmul] using h =≫ e.hom
  exact ⟨aux e, aux e.symm⟩

/-- Multiplication by `a` and by `b` are compatible with an isomorphism `e`, `a • e = e ≫ b`, if
and only if `b − a` kills the target of `e`. -/
theorem Iso.zsmul_hom_eq_hom_comp_zsmul_id_iff {X Y : C} (e : X ≅ Y) (a b : ℤ) :
    a • e.hom = e.hom ≫ (b • 𝟙 Y) ↔ (b - a) • 𝟙 Y = 0 := by
  rw [← cancel_epi e.hom]
  simp [Preadditive.comp_zsmul, sub_smul, sub_eq_zero, eq_comm]

end CategoryTheory
