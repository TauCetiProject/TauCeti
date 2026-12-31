/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.CategoryTheory.Linear.Endomorphism
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Basic
import TauCeti.RingTheory.Ideal.Quotient.Ker.Equiv

/-!
# Endomorphism algebras in ideal quotients

Let `I` be a two-sided ideal of an `R`-linear category `C`. The quotient functor `C ⥤ C/I` induces
a surjective algebra homomorphism from `End X` to the endomorphism algebra of `X` in `C/I`, whose
kernel consists of the endomorphisms lying in `I`
(`TauCeti.MorphismIdeal.mem_ker_mapEndAlgHom_quotientFunctor_iff`). So any surjective algebra
homomorphism `φ : End X → A` with the same kernel identifies the endomorphism algebra of `X` in
`C/I` with `A` (`TauCeti.MorphismIdeal.endAlgEquivOfSurjective`).
-/

public section

universe v u

namespace TauCeti.MorphismIdeal

open CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] {R : Type*} [CommSemiring R] [Linear R C]
  (I : MorphismIdeal C) {X : C}

variable (R) in
/-- The kernel of the algebra homomorphism from `End X` to the endomorphisms of `X` in the quotient
by `I` consists of the endomorphisms lying in `I`. -/
theorem mem_ker_mapEndAlgHom_quotientFunctor_iff {f : End X} :
    f ∈ RingHom.ker (I.quotientFunctor.mapEndAlgHom R X :
      End X →+* End (I.quotientFunctor.obj X)) ↔ f.asHom ∈ I.hom X X := by
  rw [RingHom.mem_ker, RingHom.coe_coe, End.ext_iff, Functor.mapEndAlgHom_asHom, End.zero_asHom,
    quotientFunctor_map_eq_zero_iff]

variable {A : Type*} [Semiring A] [Algebra R A] (φ : End X →ₐ[R] A) (hφ : Function.Surjective φ)
  (h : ∀ f, φ f = 0 ↔ f.asHom ∈ I.hom X X)

/-- A surjective algebra homomorphism `φ : End X → A` whose kernel consists of the endomorphisms
lying in `I` identifies the endomorphism algebra of `X` in the quotient by `I` with `A`. -/
noncomputable def endAlgEquivOfSurjective : End (I.quotientFunctor.obj X) ≃ₐ[R] A :=
  (Ideal.quotientKerAlgEquivOfSurjective ((I.quotientFunctor.mapEndAlgHom_surjective_iff R X).2
    I.quotientFunctor.map_surjective)).symm.trans
      (TauCeti.Ideal.quotientAlgEquivOfKerEq hφ <| _root_.Ideal.ext fun f ↦
        (h f).trans (I.mem_ker_mapEndAlgHom_quotientFunctor_iff R).symm)

/-- The identification `endAlgEquivOfSurjective` sends the class of an endomorphism `f` to
`φ f`. -/
@[simp]
theorem endAlgEquivOfSurjective_of_map (f : X ⟶ X) :
    I.endAlgEquivOfSurjective φ hφ h (End.of (I.quotientFunctor.map f)) = φ (End.of f) := by
  have hf : End.of (I.quotientFunctor.map f) = I.quotientFunctor.mapEndAlgHom R X (End.of f) :=
    End.ext (I.quotientFunctor.mapEndAlgHom_asHom R X (End.of f)).symm
  rw [hf, endAlgEquivOfSurjective, AlgEquiv.trans_apply,
    _root_.Ideal.quotientKerAlgEquivOfSurjective_symm_apply,
    TauCeti.Ideal.quotientAlgEquivOfKerEq_mk]

/-- The inverse of `endAlgEquivOfSurjective` sends `φ f` to the class of `f`. -/
@[simp]
theorem endAlgEquivOfSurjective_symm_apply (f : End X) :
    (I.endAlgEquivOfSurjective φ hφ h).symm (φ f) = End.of (I.quotientFunctor.map f.asHom) :=
  (AlgEquiv.symm_apply_eq _).2 (I.endAlgEquivOfSurjective_of_map φ hφ h f.asHom).symm

end TauCeti.MorphismIdeal
