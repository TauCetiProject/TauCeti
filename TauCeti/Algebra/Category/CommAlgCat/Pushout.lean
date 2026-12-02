/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.RingTheory.RingHomProperties
public import TauCeti.Algebra.Category.CommAlgCat.Basic

import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Pushouts of commutative algebras are tensor products

A pushout square `A ⟶ B`, `A ⟶ C`, `B ⟶ D`, `C ⟶ D` in `CommAlgCat k` is a tensor-product square
of rings: with the algebra structures induced by its four maps, `D` is the pushout
`C ⊗[A] B` in the sense of `Algebra.IsPushout`. Consequently a property of ring maps stable under
base change passes from `A ⟶ B` to `C ⟶ D`.

## Main statements

* `CommAlgCat.isPushout_toAlgebra`: a categorical pushout square is an `Algebra.IsPushout`.
* `CommAlgCat.ringHom_inr_of_isPushout`: properties of ring maps stable under base change are
  stable under cobase change in `CommAlgCat k`.
-/

public section

open CategoryTheory Limits

universe u

namespace CommAlgCat

variable {k : Type u} [CommRing k] {A B C D : CommAlgCat.{u} k}

/-- **A pushout square of commutative algebras is a tensor product.** For a pushout square
`f : A ⟶ B`, `g : A ⟶ C`, `inl : B ⟶ D`, `inr : C ⟶ D`, the algebra structures induced by the
maps make `D` the pushout `C ⊗[A] B` in the sense of `Algebra.IsPushout`. -/
theorem isPushout_toAlgebra {f : A ⟶ B} {g : A ⟶ C} {inl : B ⟶ D} {inr : C ⟶ D}
    (h : IsPushout f g inl inr) :
    letI := f.hom.toRingHom.toAlgebra
    letI := g.hom.toRingHom.toAlgebra
    letI := inl.hom.toRingHom.toAlgebra
    letI := inr.hom.toRingHom.toAlgebra
    letI := (f ≫ inl).hom.toRingHom.toAlgebra
    haveI := isScalarTower_toAlgebra_of_comp f inl _ rfl
    haveI := isScalarTower_toAlgebra_of_comp g inr _ h.w.symm
    Algebra.IsPushout A B C D := by
  let _ := f.hom.toRingHom.toAlgebra
  let _ := g.hom.toRingHom.toAlgebra
  let _ := inl.hom.toRingHom.toAlgebra
  let _ := inr.hom.toRingHom.toAlgebra
  let _ := (f ≫ inl).hom.toRingHom.toAlgebra
  have := isScalarTower_toAlgebra_of_comp f inl _ rfl
  have := isScalarTower_toAlgebra_of_comp g inr _ h.w.symm
  rw [← CommRingCat.isPushout_iff_isPushout]
  exact h.map (forget₂ (CommAlgCat.{u} k) CommRingCat.{u})

/-- **Cobase change in `CommAlgCat`.** If a property `Q` of ring maps is stable under base change
and `f : A ⟶ B` satisfies `Q`, then so does its cobase change `inr : C ⟶ D` along `g : A ⟶ C`. -/
theorem ringHom_inr_of_isPushout
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hQ : RingHom.IsStableUnderBaseChange Q) {f : A ⟶ B} {g : A ⟶ C} {inl : B ⟶ D}
    {inr : C ⟶ D} (h : IsPushout f g inl inr) (hf : Q f.hom.toRingHom) :
    Q inr.hom.toRingHom := by
  let _ := f.hom.toRingHom.toAlgebra
  let _ := g.hom.toRingHom.toAlgebra
  let _ := inl.hom.toRingHom.toAlgebra
  let _ := inr.hom.toRingHom.toAlgebra
  let _ := (f ≫ inl).hom.toRingHom.toAlgebra
  have := isScalarTower_toAlgebra_of_comp f inl _ rfl
  have := isScalarTower_toAlgebra_of_comp g inr _ h.w.symm
  have := isPushout_toAlgebra h
  exact hQ _ _ _ _ hf

end CommAlgCat
