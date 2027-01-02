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

The entrywise forms concern one isomorphism `e : X ⊞ Y ≅ X' ⊞ Y'`. If the entry `Y ⟶ X'` of `e` and
the entry `Y' ⟶ X` of its inverse vanish, both diagonal entries are isomorphisms
(`CategoryTheory.Iso.isoOfInrFstEqZero` for `X ≅ X'` and `CategoryTheory.Iso.sndIsoOfInrFstEqZero`
for `Y ≅ Y'`). The same holds for the entries `X ⟶ Y'` and `X' ⟶ Y`
(`CategoryTheory.Iso.isoOfInlSndEqZero`, `CategoryTheory.Iso.sndIsoOfInlSndEqZero`).

If `A` is a summand on both sides, the vanishing of one entry of `e` is enough when one-sided
inverses in `End A` are two-sided: if the entry `A ⟶ Y` of an isomorphism `X ⊞ A ≅ Y ⊞ A` is zero,
then its diagonal entry `X ⟶ Y` is an isomorphism (`CategoryTheory.Iso.cancelRightOfInrFstEqZero`,
and `CategoryTheory.Iso.cancelLeftOfInlSndEqZero` for `A ⊞ X ≅ A ⊞ Y`). In particular this holds if
there are no nonzero morphisms `A ⟶ Y` (`CategoryTheory.Limits.biprod.cancelRightOfSubsingleton`,
`CategoryTheory.Limits.biprod.cancelLeftOfSubsingleton`).

The entrywise forms and the cancellation need only zero morphisms and the biproducts that occur in
them, not a preadditive category.
-/

public section

universe v u

namespace CategoryTheory

open Limits

namespace Iso

section Entrywise

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {X Y X' Y' : C}
  [HasBinaryBiproduct X Y] [HasBinaryBiproduct X' Y']

/-- If the entry `Y ⟶ X'` of `e` and the entry `Y' ⟶ X` of its inverse vanish, the diagonal entry
`X ⟶ X'` of `e` is an isomorphism. -/
noncomputable def isoOfInrFstEqZero (e : X ⊞ Y ≅ X' ⊞ Y')
    (he : biprod.inr ≫ e.hom ≫ biprod.fst = 0)
    (he' : biprod.inr ≫ e.inv ≫ biprod.fst = 0) : X ≅ X' :=
  have h : biprod.fst ≫ biprod.inl ≫ e.hom ≫ biprod.fst = e.hom ≫ biprod.fst :=
    biprod.hom_ext' _ _ (by simp) (by simp [he])
  have h' : biprod.fst ≫ biprod.inl ≫ e.inv ≫ biprod.fst = e.inv ≫ biprod.fst :=
    biprod.hom_ext' _ _ (by simp) (by simp [he'])
  { hom := biprod.inl ≫ e.hom ≫ biprod.fst
    inv := biprod.inl ≫ e.inv ≫ biprod.fst
    hom_inv_id := by simp [h']
    inv_hom_id := by simp [h] }

@[simp]
theorem isoOfInrFstEqZero_hom (e : X ⊞ Y ≅ X' ⊞ Y')
    (he : biprod.inr ≫ e.hom ≫ biprod.fst = 0)
    (he' : biprod.inr ≫ e.inv ≫ biprod.fst = 0) :
    (e.isoOfInrFstEqZero he he').hom = biprod.inl ≫ e.hom ≫ biprod.fst := (rfl)

@[simp]
theorem isoOfInrFstEqZero_inv (e : X ⊞ Y ≅ X' ⊞ Y')
    (he : biprod.inr ≫ e.hom ≫ biprod.fst = 0)
    (he' : biprod.inr ≫ e.inv ≫ biprod.fst = 0) :
    (e.isoOfInrFstEqZero he he').inv = biprod.inl ≫ e.inv ≫ biprod.fst := (rfl)

theorem isoOfInrFstEqZero_symm (e : X ⊞ Y ≅ X' ⊞ Y')
    (he : biprod.inr ≫ e.hom ≫ biprod.fst = 0)
    (he' : biprod.inr ≫ e.inv ≫ biprod.fst = 0) :
    (e.isoOfInrFstEqZero he he').symm = e.symm.isoOfInrFstEqZero he' he := (rfl)

/-- If the entry `Y ⟶ X'` of `e` and the entry `Y' ⟶ X` of its inverse vanish, the diagonal entry
`Y ⟶ Y'` of `e` is an isomorphism. -/
noncomputable def sndIsoOfInrFstEqZero (e : X ⊞ Y ≅ X' ⊞ Y')
    (he : biprod.inr ≫ e.hom ≫ biprod.fst = 0)
    (he' : biprod.inr ≫ e.inv ≫ biprod.fst = 0) : Y ≅ Y' :=
  have h : biprod.inr ≫ e.hom ≫ biprod.snd ≫ biprod.inr = biprod.inr ≫ e.hom :=
    biprod.hom_ext _ _ (by simp [he]) (by simp)
  have h' : biprod.inr ≫ e.inv ≫ biprod.snd ≫ biprod.inr = biprod.inr ≫ e.inv :=
    biprod.hom_ext _ _ (by simp [he']) (by simp)
  { hom := biprod.inr ≫ e.hom ≫ biprod.snd
    inv := biprod.inr ≫ e.inv ≫ biprod.snd
    hom_inv_id := by simp [reassoc_of% h]
    inv_hom_id := by simp [reassoc_of% h'] }

@[simp]
theorem sndIsoOfInrFstEqZero_hom (e : X ⊞ Y ≅ X' ⊞ Y')
    (he : biprod.inr ≫ e.hom ≫ biprod.fst = 0)
    (he' : biprod.inr ≫ e.inv ≫ biprod.fst = 0) :
    (e.sndIsoOfInrFstEqZero he he').hom = biprod.inr ≫ e.hom ≫ biprod.snd := (rfl)

@[simp]
theorem sndIsoOfInrFstEqZero_inv (e : X ⊞ Y ≅ X' ⊞ Y')
    (he : biprod.inr ≫ e.hom ≫ biprod.fst = 0)
    (he' : biprod.inr ≫ e.inv ≫ biprod.fst = 0) :
    (e.sndIsoOfInrFstEqZero he he').inv = biprod.inr ≫ e.inv ≫ biprod.snd := (rfl)

theorem sndIsoOfInrFstEqZero_symm (e : X ⊞ Y ≅ X' ⊞ Y')
    (he : biprod.inr ≫ e.hom ≫ biprod.fst = 0)
    (he' : biprod.inr ≫ e.inv ≫ biprod.fst = 0) :
    (e.sndIsoOfInrFstEqZero he he').symm = e.symm.sndIsoOfInrFstEqZero he' he := (rfl)

/-- If the entry `X ⟶ Y'` of `e` and the entry `X' ⟶ Y` of its inverse vanish, the diagonal entry
`X ⟶ X'` of `e` is an isomorphism. -/
noncomputable def isoOfInlSndEqZero (e : X ⊞ Y ≅ X' ⊞ Y')
    (he : biprod.inl ≫ e.hom ≫ biprod.snd = 0)
    (he' : biprod.inl ≫ e.inv ≫ biprod.snd = 0) : X ≅ X' :=
  have h : biprod.inl ≫ e.hom ≫ biprod.fst ≫ biprod.inl = biprod.inl ≫ e.hom :=
    biprod.hom_ext _ _ (by simp) (by simp [he])
  have h' : biprod.inl ≫ e.inv ≫ biprod.fst ≫ biprod.inl = biprod.inl ≫ e.inv :=
    biprod.hom_ext _ _ (by simp) (by simp [he'])
  { hom := biprod.inl ≫ e.hom ≫ biprod.fst
    inv := biprod.inl ≫ e.inv ≫ biprod.fst
    hom_inv_id := by simp [reassoc_of% h]
    inv_hom_id := by simp [reassoc_of% h'] }

@[simp]
theorem isoOfInlSndEqZero_hom (e : X ⊞ Y ≅ X' ⊞ Y')
    (he : biprod.inl ≫ e.hom ≫ biprod.snd = 0)
    (he' : biprod.inl ≫ e.inv ≫ biprod.snd = 0) :
    (e.isoOfInlSndEqZero he he').hom = biprod.inl ≫ e.hom ≫ biprod.fst := (rfl)

@[simp]
theorem isoOfInlSndEqZero_inv (e : X ⊞ Y ≅ X' ⊞ Y')
    (he : biprod.inl ≫ e.hom ≫ biprod.snd = 0)
    (he' : biprod.inl ≫ e.inv ≫ biprod.snd = 0) :
    (e.isoOfInlSndEqZero he he').inv = biprod.inl ≫ e.inv ≫ biprod.fst := (rfl)

theorem isoOfInlSndEqZero_symm (e : X ⊞ Y ≅ X' ⊞ Y')
    (he : biprod.inl ≫ e.hom ≫ biprod.snd = 0)
    (he' : biprod.inl ≫ e.inv ≫ biprod.snd = 0) :
    (e.isoOfInlSndEqZero he he').symm = e.symm.isoOfInlSndEqZero he' he := (rfl)

/-- If the entry `X ⟶ Y'` of `e` and the entry `X' ⟶ Y` of its inverse vanish, the diagonal entry
`Y ⟶ Y'` of `e` is an isomorphism. -/
noncomputable def sndIsoOfInlSndEqZero (e : X ⊞ Y ≅ X' ⊞ Y')
    (he : biprod.inl ≫ e.hom ≫ biprod.snd = 0)
    (he' : biprod.inl ≫ e.inv ≫ biprod.snd = 0) : Y ≅ Y' :=
  have h : biprod.snd ≫ biprod.inr ≫ e.hom ≫ biprod.snd = e.hom ≫ biprod.snd :=
    biprod.hom_ext' _ _ (by simp [he]) (by simp)
  have h' : biprod.snd ≫ biprod.inr ≫ e.inv ≫ biprod.snd = e.inv ≫ biprod.snd :=
    biprod.hom_ext' _ _ (by simp [he']) (by simp)
  { hom := biprod.inr ≫ e.hom ≫ biprod.snd
    inv := biprod.inr ≫ e.inv ≫ biprod.snd
    hom_inv_id := by simp [h']
    inv_hom_id := by simp [h] }

@[simp]
theorem sndIsoOfInlSndEqZero_hom (e : X ⊞ Y ≅ X' ⊞ Y')
    (he : biprod.inl ≫ e.hom ≫ biprod.snd = 0)
    (he' : biprod.inl ≫ e.inv ≫ biprod.snd = 0) :
    (e.sndIsoOfInlSndEqZero he he').hom = biprod.inr ≫ e.hom ≫ biprod.snd := (rfl)

@[simp]
theorem sndIsoOfInlSndEqZero_inv (e : X ⊞ Y ≅ X' ⊞ Y')
    (he : biprod.inl ≫ e.hom ≫ biprod.snd = 0)
    (he' : biprod.inl ≫ e.inv ≫ biprod.snd = 0) :
    (e.sndIsoOfInlSndEqZero he he').inv = biprod.inr ≫ e.inv ≫ biprod.snd := (rfl)

theorem sndIsoOfInlSndEqZero_symm (e : X ⊞ Y ≅ X' ⊞ Y')
    (he : biprod.inl ≫ e.hom ≫ biprod.snd = 0)
    (he' : biprod.inl ≫ e.inv ≫ biprod.snd = 0) :
    (e.sndIsoOfInlSndEqZero he he').symm = e.symm.sndIsoOfInlSndEqZero he' he := (rfl)

end Entrywise

section Cancel

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {X Y A : C}
  [IsDedekindFiniteMonoid (End A)]

/-- The step behind cancellation. Let `i`, `p` exhibit `A` as a retract of `P`, and let `q : P ⟶ X`
vanish on `A`. If `e : P ≅ Q` maps `A` into a copy `i' : A ⟶ Q` of `A` by an endomorphism of `A`,
then that endomorphism has a one-sided inverse, so it is invertible, and `e.inv ≫ q` vanishes on the
copy. -/
private theorem comp_inv_comp_eq_zero {P Q : C} (e : P ≅ Q) {i : A ⟶ P} {p : P ⟶ A} {i' : A ⟶ Q}
    {p' : Q ⟶ A} {q : P ⟶ X} (hp : i ≫ p = 𝟙 A) (hq : i ≫ q = 0)
    (h : (i ≫ e.hom ≫ p') ≫ i' = i ≫ e.hom) : i' ≫ e.inv ≫ q = 0 := by
  have hA' : (i ≫ e.hom ≫ p') ≫ i' ≫ e.inv ≫ p = 𝟙 A := by
    have := h =≫ (e.inv ≫ p)
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, hp] using this
  have hA : (i' ≫ e.inv ≫ p) ≫ i ≫ e.hom ≫ p' = 𝟙 A :=
    -- Multiplication in `End A` is composition in the opposite order, by definition
    -- (`End.mul_asHom`).
    congrArg End.asHom (mul_eq_one_symm (a := End.of (i' ≫ e.inv ≫ p))
      (b := End.of (i ≫ e.hom ≫ p')) (End.ext hA'))
  have hzero : (i ≫ e.hom ≫ p') ≫ i' ≫ e.inv ≫ q = 0 := by
    have := h =≫ (e.inv ≫ q)
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, hq] using this
  rw [← Category.id_comp (i' ≫ e.inv ≫ q), ← hA, Category.assoc, hzero, comp_zero]

/-- **Cancellation of a common second summand**: if the entry `A ⟶ Y` of the matrix of an
isomorphism `X ⊞ A ≅ Y ⊞ A` is zero and one-sided inverses in `End A` are two-sided, the diagonal
entry `X ⟶ Y` is an isomorphism, whose inverse is the corresponding entry of the inverse. -/
noncomputable def cancelRightOfInrFstEqZero [HasBinaryBiproduct X A] [HasBinaryBiproduct Y A]
    (e : X ⊞ A ≅ Y ⊞ A) (he : biprod.inr ≫ e.hom ≫ biprod.fst = 0) : X ≅ Y :=
  e.isoOfInrFstEqZero he <|
    comp_inv_comp_eq_zero e (p' := biprod.snd) biprod.inr_snd biprod.inr_fst <|
      biprod.hom_ext _ _ (by simp [he]) (by simp)

@[simp]
theorem cancelRightOfInrFstEqZero_hom [HasBinaryBiproduct X A] [HasBinaryBiproduct Y A]
    (e : X ⊞ A ≅ Y ⊞ A) (he : biprod.inr ≫ e.hom ≫ biprod.fst = 0) :
    (e.cancelRightOfInrFstEqZero he).hom = biprod.inl ≫ e.hom ≫ biprod.fst := (rfl)

@[simp]
theorem cancelRightOfInrFstEqZero_inv [HasBinaryBiproduct X A] [HasBinaryBiproduct Y A]
    (e : X ⊞ A ≅ Y ⊞ A) (he : biprod.inr ≫ e.hom ≫ biprod.fst = 0) :
    (e.cancelRightOfInrFstEqZero he).inv = biprod.inl ≫ e.inv ≫ biprod.fst := (rfl)

/-- **Cancellation of a common first summand**: if the entry `A ⟶ Y` of the matrix of an isomorphism
`A ⊞ X ≅ A ⊞ Y` is zero and one-sided inverses in `End A` are two-sided, the diagonal entry `X ⟶ Y`
is an isomorphism, whose inverse is the corresponding entry of the inverse. -/
noncomputable def cancelLeftOfInlSndEqZero [HasBinaryBiproduct A X] [HasBinaryBiproduct A Y]
    (e : A ⊞ X ≅ A ⊞ Y) (he : biprod.inl ≫ e.hom ≫ biprod.snd = 0) : X ≅ Y :=
  e.sndIsoOfInlSndEqZero he <|
    comp_inv_comp_eq_zero e (p' := biprod.fst) biprod.inl_fst biprod.inl_snd <|
      biprod.hom_ext _ _ (by simp) (by simp [he])

@[simp]
theorem cancelLeftOfInlSndEqZero_hom [HasBinaryBiproduct A X] [HasBinaryBiproduct A Y]
    (e : A ⊞ X ≅ A ⊞ Y) (he : biprod.inl ≫ e.hom ≫ biprod.snd = 0) :
    (e.cancelLeftOfInlSndEqZero he).hom = biprod.inr ≫ e.hom ≫ biprod.snd := (rfl)

@[simp]
theorem cancelLeftOfInlSndEqZero_inv [HasBinaryBiproduct A X] [HasBinaryBiproduct A Y]
    (e : A ⊞ X ≅ A ⊞ Y) (he : biprod.inl ≫ e.hom ≫ biprod.snd = 0) :
    (e.cancelLeftOfInlSndEqZero he).inv = biprod.inr ≫ e.inv ≫ biprod.snd := (rfl)

end Cancel

end Iso

namespace Limits.biprod

section Cancel

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {X Y A : C}
  [IsDedekindFiniteMonoid (End A)]

/-- **Cancellation of a common second summand**: if there are no nonzero morphisms `A ⟶ Y` and
one-sided inverses in `End A` are two-sided, the diagonal entry `X ⟶ Y` of the matrix of an
isomorphism `X ⊞ A ≅ Y ⊞ A` is an isomorphism. -/
noncomputable def cancelRightOfSubsingleton [HasBinaryBiproduct X A] [HasBinaryBiproduct Y A]
    (h : Subsingleton (A ⟶ Y)) (e : X ⊞ A ≅ Y ⊞ A) : X ≅ Y :=
  e.cancelRightOfInrFstEqZero (h.elim _ _)

@[simp]
theorem cancelRightOfSubsingleton_hom [HasBinaryBiproduct X A] [HasBinaryBiproduct Y A]
    (h : Subsingleton (A ⟶ Y)) (e : X ⊞ A ≅ Y ⊞ A) :
    (cancelRightOfSubsingleton h e).hom = biprod.inl ≫ e.hom ≫ biprod.fst := (rfl)

@[simp]
theorem cancelRightOfSubsingleton_inv [HasBinaryBiproduct X A] [HasBinaryBiproduct Y A]
    (h : Subsingleton (A ⟶ Y)) (e : X ⊞ A ≅ Y ⊞ A) :
    (cancelRightOfSubsingleton h e).inv = biprod.inl ≫ e.inv ≫ biprod.fst := (rfl)

/-- **Cancellation of a common first summand**: if there are no nonzero morphisms `A ⟶ Y` and
one-sided inverses in `End A` are two-sided, the diagonal entry `X ⟶ Y` of the matrix of an
isomorphism `A ⊞ X ≅ A ⊞ Y` is an isomorphism. -/
noncomputable def cancelLeftOfSubsingleton [HasBinaryBiproduct A X] [HasBinaryBiproduct A Y]
    (h : Subsingleton (A ⟶ Y)) (e : A ⊞ X ≅ A ⊞ Y) : X ≅ Y :=
  e.cancelLeftOfInlSndEqZero (h.elim _ _)

@[simp]
theorem cancelLeftOfSubsingleton_hom [HasBinaryBiproduct A X] [HasBinaryBiproduct A Y]
    (h : Subsingleton (A ⟶ Y)) (e : A ⊞ X ≅ A ⊞ Y) :
    (cancelLeftOfSubsingleton h e).hom = biprod.inr ≫ e.hom ≫ biprod.snd := (rfl)

@[simp]
theorem cancelLeftOfSubsingleton_inv [HasBinaryBiproduct A X] [HasBinaryBiproduct A Y]
    (h : Subsingleton (A ⟶ Y)) (e : A ⊞ X ≅ A ⊞ Y) :
    (cancelLeftOfSubsingleton h e).inv = biprod.inr ≫ e.inv ≫ biprod.snd := (rfl)

end Cancel

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C] {X Y X' Y' : C}

/-- When there are no nonzero morphisms `Y ⟶ X'` and `Y' ⟶ X`, an isomorphism `X ⊞ Y ≅ X' ⊞ Y'` is
the same as isomorphisms `X ≅ X'` and `Y ≅ Y'` together with any morphism `X ⟶ Y'`: the diagonal
entries and the entry above the diagonal of its matrix. -/
noncomputable def isoEquivOfSubsingleton (h : Subsingleton (Y ⟶ X')) (h' : Subsingleton (Y' ⟶ X)) :
    (X ⊞ Y ≅ X' ⊞ Y') ≃ (X ≅ X') × (Y ≅ Y') × (X ⟶ Y') where
  toFun e :=
    have he : biprod.inr ≫ e.hom ≫ biprod.fst = 0 := Subsingleton.elim _ _
    have he' : biprod.inr ≫ e.inv ≫ biprod.fst = 0 := Subsingleton.elim _ _
    (e.isoOfInrFstEqZero he he', e.sndIsoOfInrFstEqZero he he',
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

end Limits.biprod

end CategoryTheory
