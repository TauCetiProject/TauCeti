/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Triangular isomorphisms of binary biproducts

If there are no nonzero morphisms `Y ⟶ X'` and `Y' ⟶ X`, the matrix of an isomorphism
`X ⊞ Y ≅ X' ⊞ Y'` is triangular. Its diagonal entries are then isomorphisms `X ≅ X'` and `Y ≅ Y'`,
and the remaining entry `X ⟶ Y'` is arbitrary
(`CategoryTheory.Limits.biprod.isoEquivOfSubsingleton`). This is the situation of a splitting of an
object into its torsion-free part `X` and its torsion part `Y`. In particular the two parts are
determined up to isomorphism (`CategoryTheory.Limits.biprod.nonempty_iso_iff_of_subsingleton`), and
the automorphisms of `X ⊞ Y` are counted by those of `X`, those of `Y` and the morphisms `X ⟶ Y`.
-/

public section

universe v u

namespace CategoryTheory.Limits.biprod

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C] {X Y X' Y' : C}

/-- The components of a composite of morphisms through a biproduct. -/
private theorem comp_eq_fst_inl_add_snd_inr {Z W : C} (f : Z ⟶ X ⊞ Y) (g : X ⊞ Y ⟶ W) :
    f ≫ g = (f ≫ biprod.fst) ≫ biprod.inl ≫ g + (f ≫ biprod.snd) ≫ biprod.inr ≫ g := by
  simp only [Category.assoc, ← Preadditive.comp_add]
  simp only [← Category.assoc biprod.fst, ← Category.assoc biprod.snd,
    ← Preadditive.add_comp, biprod.total, Category.id_comp]

/-- When there are no nonzero morphisms `Y ⟶ X'` and `Y' ⟶ X`, an isomorphism `X ⊞ Y ≅ X' ⊞ Y'` is
the same as isomorphisms `X ≅ X'` and `Y ≅ Y'` together with any morphism `X ⟶ Y'`: the diagonal
entries and the entry above the diagonal of its matrix. -/
noncomputable def isoEquivOfSubsingleton (h : Subsingleton (Y ⟶ X')) (h' : Subsingleton (Y' ⟶ X)) :
    (X ⊞ Y ≅ X' ⊞ Y') ≃ (X ≅ X') × (Y ≅ Y') × (X ⟶ Y') where
  toFun e :=
    have he : biprod.inr ≫ e.hom ≫ biprod.fst = 0 := Subsingleton.elim _ _
    have he' : biprod.inr ≫ e.inv ≫ biprod.fst = 0 := Subsingleton.elim _ _
    ({ hom := biprod.inl ≫ e.hom ≫ biprod.fst
       inv := biprod.inl ≫ e.inv ≫ biprod.fst
       hom_inv_id := by
        have := comp_eq_fst_inl_add_snd_inr (biprod.inl ≫ e.hom) (e.inv ≫ biprod.fst)
        simpa [he'] using this.symm
       inv_hom_id := by
        have := comp_eq_fst_inl_add_snd_inr (biprod.inl ≫ e.inv) (e.hom ≫ biprod.fst)
        simpa [he] using this.symm },
     { hom := biprod.inr ≫ e.hom ≫ biprod.snd
       inv := biprod.inr ≫ e.inv ≫ biprod.snd
       hom_inv_id := by
        have := comp_eq_fst_inl_add_snd_inr (biprod.inr ≫ e.hom) (e.inv ≫ biprod.snd)
        simpa [reassoc_of% he] using this.symm
       inv_hom_id := by
        have := comp_eq_fst_inl_add_snd_inr (biprod.inr ≫ e.inv) (e.hom ≫ biprod.snd)
        simpa [reassoc_of% he'] using this.symm },
     biprod.inl ≫ e.hom ≫ biprod.snd)
  invFun p :=
    { hom := Biprod.ofComponents p.1.hom p.2.2 0 p.2.1.hom
      inv := Biprod.ofComponents p.1.inv (-p.1.inv ≫ p.2.2 ≫ p.2.1.inv) 0 p.2.1.inv }
  left_inv e := by
    ext <;> simp [Subsingleton.elim (biprod.inr ≫ e.hom ≫ biprod.fst) 0]
  right_inv p := by
    ext <;> simp

section

variable (h : Subsingleton (Y ⟶ X')) (h' : Subsingleton (Y' ⟶ X))

@[simp]
theorem isoEquivOfSubsingleton_apply_fst_hom (e : X ⊞ Y ≅ X' ⊞ Y') :
    (isoEquivOfSubsingleton h h' e).1.hom = biprod.inl ≫ e.hom ≫ biprod.fst := (rfl)

@[simp]
theorem isoEquivOfSubsingleton_apply_fst_inv (e : X ⊞ Y ≅ X' ⊞ Y') :
    (isoEquivOfSubsingleton h h' e).1.inv = biprod.inl ≫ e.inv ≫ biprod.fst := (rfl)

@[simp]
theorem isoEquivOfSubsingleton_apply_snd_fst_hom (e : X ⊞ Y ≅ X' ⊞ Y') :
    (isoEquivOfSubsingleton h h' e).2.1.hom = biprod.inr ≫ e.hom ≫ biprod.snd := (rfl)

@[simp]
theorem isoEquivOfSubsingleton_apply_snd_fst_inv (e : X ⊞ Y ≅ X' ⊞ Y') :
    (isoEquivOfSubsingleton h h' e).2.1.inv = biprod.inr ≫ e.inv ≫ biprod.snd := (rfl)

@[simp]
theorem isoEquivOfSubsingleton_apply_snd_snd (e : X ⊞ Y ≅ X' ⊞ Y') :
    (isoEquivOfSubsingleton h h' e).2.2 = biprod.inl ≫ e.hom ≫ biprod.snd := (rfl)

@[simp]
theorem isoEquivOfSubsingleton_symm_apply_hom (p : (X ≅ X') × (Y ≅ Y') × (X ⟶ Y')) :
    ((isoEquivOfSubsingleton h h').symm p).hom =
      Biprod.ofComponents p.1.hom p.2.2 0 p.2.1.hom := (rfl)

@[simp]
theorem isoEquivOfSubsingleton_symm_apply_inv (p : (X ≅ X') × (Y ≅ Y') × (X ⟶ Y')) :
    ((isoEquivOfSubsingleton h h').symm p).inv =
      Biprod.ofComponents p.1.inv (-p.1.inv ≫ p.2.2 ≫ p.2.1.inv) 0 p.2.1.inv := (rfl)

end

/-- When there are no nonzero morphisms `Y ⟶ X'` and `Y' ⟶ X`, the biproducts `X ⊞ Y` and `X' ⊞ Y'`
are isomorphic exactly when both summands are. -/
theorem nonempty_iso_iff_of_subsingleton (h : Subsingleton (Y ⟶ X'))
    (h' : Subsingleton (Y' ⟶ X)) :
    Nonempty (X ⊞ Y ≅ X' ⊞ Y') ↔ Nonempty (X ≅ X') ∧ Nonempty (Y ≅ Y') := by
  rw [(isoEquivOfSubsingleton h h').nonempty_congr, nonempty_prod, nonempty_prod,
    and_iff_left (⟨0⟩ : Nonempty (X ⟶ Y'))]

end CategoryTheory.Limits.biprod
