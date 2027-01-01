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

The entrywise form is `CategoryTheory.Limits.biprod.isoOfInrFstEqZero`: for one isomorphism
`X ⊞ Y ≅ X' ⊞ Y'` whose entry `Y ⟶ X'` is zero, and whose inverse has entry `Y' ⟶ X` zero, the
diagonal entry `X ⟶ X'` is an isomorphism.

If `A` is a summand on both sides, one of the two conditions is enough when one-sided inverses in
`End A` are two-sided: if there are no nonzero morphisms `A ⟶ Y`, then the diagonal entry `X ⟶ Y` of
an isomorphism `X ⊞ A ≅ Y ⊞ A` is an isomorphism
(`CategoryTheory.Limits.biprod.cancelRightOfSubsingleton`, and
`CategoryTheory.Limits.biprod.cancelLeftOfSubsingleton` for `A ⊞ X ≅ A ⊞ Y`). The entrywise
form and the cancellation need only zero morphisms, not a preadditive category.
-/

public section

universe v u

namespace CategoryTheory.Limits.biprod

section HasZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
  {X Y X' Y' A : C}

/-- If the entries `Y ⟶ X'` of `e` and `Y' ⟶ X` of its inverse vanish, the diagonal entry
`X ⟶ X'` of `e` is an isomorphism. -/
noncomputable def isoOfInrFstEqZero (e : X ⊞ Y ≅ X' ⊞ Y')
    (he : biprod.inr ≫ e.hom ≫ biprod.fst = 0) (he' : biprod.inr ≫ e.inv ≫ biprod.fst = 0) :
    X ≅ X' :=
  have hfst : biprod.fst ≫ biprod.inl ≫ e.hom ≫ biprod.fst = e.hom ≫ biprod.fst :=
    biprod.hom_ext' _ _ (by simp) (by simp [he])
  have hfst' : biprod.fst ≫ biprod.inl ≫ e.inv ≫ biprod.fst = e.inv ≫ biprod.fst :=
    biprod.hom_ext' _ _ (by simp) (by simp [he'])
  { hom := biprod.inl ≫ e.hom ≫ biprod.fst
    inv := biprod.inl ≫ e.inv ≫ biprod.fst
    hom_inv_id := by simp [hfst']
    inv_hom_id := by simp [hfst] }

@[simp]
theorem isoOfInrFstEqZero_hom (e : X ⊞ Y ≅ X' ⊞ Y')
    (he : biprod.inr ≫ e.hom ≫ biprod.fst = 0) (he' : biprod.inr ≫ e.inv ≫ biprod.fst = 0) :
    (isoOfInrFstEqZero e he he').hom = biprod.inl ≫ e.hom ≫ biprod.fst := (rfl)

@[simp]
theorem isoOfInrFstEqZero_inv (e : X ⊞ Y ≅ X' ⊞ Y')
    (he : biprod.inr ≫ e.hom ≫ biprod.fst = 0) (he' : biprod.inr ≫ e.inv ≫ biprod.fst = 0) :
    (isoOfInrFstEqZero e he he').inv = biprod.inl ≫ e.inv ≫ biprod.fst := (rfl)

/-- **Cancellation of a common summand**: if there are no nonzero morphisms `A ⟶ Y` and one-sided
inverses in `End A` are two-sided, the diagonal entry `X ⟶ Y` of the matrix of an isomorphism
`X ⊞ A ≅ Y ⊞ A` is an isomorphism, whose inverse is the corresponding entry of the inverse. -/
noncomputable def cancelRightOfSubsingleton [IsDedekindFiniteMonoid (End A)]
    (h : Subsingleton (A ⟶ Y)) (e : X ⊞ A ≅ Y ⊞ A) : X ≅ Y :=
  have he : biprod.inr ≫ e.hom ≫ biprod.fst = 0 := Subsingleton.elim _ _
  have hinr : (biprod.inr ≫ e.hom ≫ biprod.snd) ≫ biprod.inr = biprod.inr ≫ e.hom :=
    biprod.hom_ext _ _ (by simp [he]) (by simp)
  have hA' : (biprod.inr ≫ e.hom ≫ biprod.snd) ≫ biprod.inr ≫ e.inv ≫ biprod.snd = 𝟙 A := by
    have := hinr =≫ (e.inv ≫ biprod.snd)
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, biprod.inr_snd] using this
  have hA : (biprod.inr ≫ e.inv ≫ biprod.snd) ≫ biprod.inr ≫ e.hom ≫ biprod.snd = 𝟙 A :=
    -- Multiplication in `End A` is composition in the opposite order, by definition
    -- (`End.mul_asHom`).
    congrArg End.asHom (mul_eq_one_symm (a := End.of (biprod.inr ≫ e.inv ≫ biprod.snd))
      (b := End.of (biprod.inr ≫ e.hom ≫ biprod.snd)) (End.ext hA'))
  have hzero : (biprod.inr ≫ e.hom ≫ biprod.snd) ≫ biprod.inr ≫ e.inv ≫ biprod.fst = 0 := by
    have := hinr =≫ (e.inv ≫ biprod.fst)
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, biprod.inr_fst] using this
  isoOfInrFstEqZero e he <| by
    rw [← Category.id_comp (biprod.inr ≫ e.inv ≫ biprod.fst), ← hA, Category.assoc, hzero,
      comp_zero]

@[simp]
theorem cancelRightOfSubsingleton_hom [IsDedekindFiniteMonoid (End A)]
    (h : Subsingleton (A ⟶ Y)) (e : X ⊞ A ≅ Y ⊞ A) :
    (cancelRightOfSubsingleton h e).hom = biprod.inl ≫ e.hom ≫ biprod.fst := (rfl)

@[simp]
theorem cancelRightOfSubsingleton_inv [IsDedekindFiniteMonoid (End A)]
    (h : Subsingleton (A ⟶ Y)) (e : X ⊞ A ≅ Y ⊞ A) :
    (cancelRightOfSubsingleton h e).inv = biprod.inl ≫ e.inv ≫ biprod.fst := (rfl)

/-- The form of `cancelRightOfSubsingleton` for a common first summand: if there are no nonzero
morphisms `A ⟶ Y` and one-sided inverses in `End A` are two-sided, the diagonal entry `X ⟶ Y` of the
matrix of an isomorphism `A ⊞ X ≅ A ⊞ Y` is an isomorphism. -/
noncomputable def cancelLeftOfSubsingleton [IsDedekindFiniteMonoid (End A)]
    (h : Subsingleton (A ⟶ Y)) (e : A ⊞ X ≅ A ⊞ Y) : X ≅ Y :=
  cancelRightOfSubsingleton h (biprod.braiding X A ≪≫ e ≪≫ biprod.braiding A Y)

@[simp]
theorem cancelLeftOfSubsingleton_hom [IsDedekindFiniteMonoid (End A)]
    (h : Subsingleton (A ⟶ Y)) (e : A ⊞ X ≅ A ⊞ Y) :
    (cancelLeftOfSubsingleton h e).hom = biprod.inr ≫ e.hom ≫ biprod.snd := by
  have : biprod.inl ≫ biprod.lift biprod.snd biprod.fst = (biprod.inr : X ⟶ A ⊞ X) :=
    biprod.hom_ext _ _ (by simp) (by simp)
  simp [cancelLeftOfSubsingleton, reassoc_of% this]

@[simp]
theorem cancelLeftOfSubsingleton_inv [IsDedekindFiniteMonoid (End A)]
    (h : Subsingleton (A ⟶ Y)) (e : A ⊞ X ≅ A ⊞ Y) :
    (cancelLeftOfSubsingleton h e).inv = biprod.inr ≫ e.inv ≫ biprod.snd := by
  have : biprod.inl ≫ biprod.lift biprod.snd biprod.fst = (biprod.inr : Y ⟶ A ⊞ Y) :=
    biprod.hom_ext _ _ (by simp) (by simp)
  simp [cancelLeftOfSubsingleton, reassoc_of% this]

end HasZeroMorphisms

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C] {X Y X' Y' : C}

/-- When there are no nonzero morphisms `Y ⟶ X'` and `Y' ⟶ X`, an isomorphism `X ⊞ Y ≅ X' ⊞ Y'` is
the same as isomorphisms `X ≅ X'` and `Y ≅ Y'` together with any morphism `X ⟶ Y'`: the diagonal
entries and the entry above the diagonal of its matrix. -/
noncomputable def isoEquivOfSubsingleton (h : Subsingleton (Y ⟶ X')) (h' : Subsingleton (Y' ⟶ X)) :
    (X ⊞ Y ≅ X' ⊞ Y') ≃ (X ≅ X') × (Y ≅ Y') × (X ⟶ Y') where
  toFun e :=
    have he : biprod.inr ≫ e.hom ≫ biprod.fst = 0 := Subsingleton.elim _ _
    have he' : biprod.inr ≫ e.inv ≫ biprod.fst = 0 := Subsingleton.elim _ _
    have hinr : biprod.inr ≫ e.hom ≫ biprod.snd ≫ biprod.inr = biprod.inr ≫ e.hom :=
      biprod.hom_ext _ _ (by simp [he]) (by simp)
    have hinr' : biprod.inr ≫ e.inv ≫ biprod.snd ≫ biprod.inr = biprod.inr ≫ e.inv :=
      biprod.hom_ext _ _ (by simp [he']) (by simp)
    (isoOfInrFstEqZero e he he',
     { hom := biprod.inr ≫ e.hom ≫ biprod.snd
       inv := biprod.inr ≫ e.inv ≫ biprod.snd
       hom_inv_id := by simp [reassoc_of% hinr]
       inv_hom_id := by simp [reassoc_of% hinr'] },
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
