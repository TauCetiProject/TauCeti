/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Quotient maps of bundled commutative algebras

For an ideal `I` of a commutative `R`-algebra `A`, the quotient map `A ⟶ A ⧸ I` in
`CommAlgCat R` is `CommAlgCat.quotientMk I`. It is an epimorphism, since algebra maps out of
`A ⧸ I` are determined by their composite with it (`Ideal.Quotient.algHom_ext`), and an algebra
map killing `I` factors through it as `CommAlgCat.quotientLift`. For ideals
`I ≤ J`, `CommAlgCat.quotientMk_comp_quotientMk_comp_hom` factors `quotientMk J` through
`quotientMk I` and Mathlib's third isomorphism theorem `DoubleQuot.quotQuotEquivQuotOfLEₐ`.
-/

public section

open CategoryTheory

universe u v

namespace CommAlgCat

variable {R : Type u} [CommRing R] {A : CommAlgCat.{v} R}

/-- The quotient map `A ⟶ A ⧸ I` in `CommAlgCat R`. -/
def quotientMk (I : Ideal A) : A ⟶ of R (A ⧸ I) :=
  ofHom (Ideal.Quotient.mkₐ R I)

/-- The underlying algebra map of `A ⟶ A ⧸ I` is `Ideal.Quotient.mkₐ`. -/
@[simp]
lemma hom_quotientMk (I : Ideal A) : (quotientMk I).hom = Ideal.Quotient.mkₐ R I := (rfl)

/-- The quotient map `A ⟶ A ⧸ I` sends `a` to its class. -/
lemma quotientMk_apply (I : Ideal A) (a : A) : (quotientMk I).hom a = Ideal.Quotient.mk I a :=
  (rfl)

/-- Morphisms out of `A ⧸ I` are determined by their composite with `A ⟶ A ⧸ I`. -/
instance (I : Ideal A) : Epi (quotientMk I) :=
  ⟨fun _ _ h ↦ hom_ext (Ideal.Quotient.algHom_ext R (by simpa using congrArg Hom.hom h))⟩

/-- Any morphism factoring through `quotientMk I` vanishes on `I`. -/
lemma le_ker_quotientMk_comp (I : Ideal A) {B : CommAlgCat.{v} R} (ψ : of R (A ⧸ I) ⟶ B) :
    I ≤ RingHom.ker (quotientMk I ≫ ψ).hom := fun a ha ↦ by
  simp only [RingHom.mem_ker, hom_comp, AlgHom.comp_apply, hom_quotientMk,
    Ideal.Quotient.mkₐ_eq_mk, (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr ha, map_zero]

/-- The map `A ⧸ I ⟶ B` induced by an algebra map `φ : A ⟶ B` killing `I`. -/
noncomputable def quotientLift {I : Ideal A} {B : CommAlgCat.{v} R} (φ : A ⟶ B)
    (hφ : ∀ a ∈ I, φ.hom a = 0) : of R (A ⧸ I) ⟶ B :=
  ofHom (Ideal.Quotient.liftₐ I φ.hom hφ)

/-- The underlying algebra map of `quotientLift φ hφ` is `Ideal.Quotient.liftₐ`. -/
@[simp]
lemma hom_quotientLift {I : Ideal A} {B : CommAlgCat.{v} R} (φ : A ⟶ B)
    (hφ : ∀ a ∈ I, φ.hom a = 0) : (quotientLift φ hφ).hom = Ideal.Quotient.liftₐ I φ.hom hφ :=
  (rfl)

/-- `quotientLift φ hφ` sends the class of `a` to `φ a`. Not `@[simp]`: `hom_quotientLift` and
`Ideal.Quotient.liftₐ_apply` already simplify its left-hand side. -/
lemma quotientLift_apply {I : Ideal A} {B : CommAlgCat.{v} R} (φ : A ⟶ B)
    (hφ : ∀ a ∈ I, φ.hom a = 0) (a : A) :
    (quotientLift φ hφ).hom (Ideal.Quotient.mk I a) = φ.hom a :=
  (rfl)

/-- `quotientLift φ hφ` extends `φ` along the quotient map. -/
@[reassoc (attr := simp)]
lemma quotientMk_comp_quotientLift {I : Ideal A} {B : CommAlgCat.{v} R} (φ : A ⟶ B)
    (hφ : ∀ a ∈ I, φ.hom a = 0) : quotientMk I ≫ quotientLift φ hφ = φ := by
  apply hom_ext
  rw [hom_comp, hom_quotientMk, hom_quotientLift, Ideal.Quotient.liftₐ_comp]

/-- For ideals `I ≤ J`, the quotient map by `J` is the quotient map by `I`, followed by the
quotient map by the image of `J`, followed by the third isomorphism theorem. -/
lemma quotientMk_comp_quotientMk_comp_hom {I J : Ideal A} (h : I ≤ J) :
    quotientMk I ≫ quotientMk (A := of R (A ⧸ I)) (J.map (Ideal.Quotient.mkₐ R I)) ≫
      (isoMk (DoubleQuot.quotQuotEquivQuotOfLEₐ R h)).hom = quotientMk J := by
  ext a
  simpa using
    AlgHom.congr_fun (DoubleQuot.quotQuotEquivQuotOfLEₐ_comp_mkₐ R h) (Ideal.Quotient.mk I a)

end CommAlgCat
