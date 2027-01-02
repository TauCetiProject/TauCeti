/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.Contraction.Contracted
public import TauCeti.Algebra.Category.Ring.Contraction.KZero
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.Polynomial.Laurent.PrincipalIdealRing

/-!
# Examples of contractions of functors on rings

* A constant functor on rings is contracted, with `NF = LF = 0`.
* For the functor `K₀` and a field `k`, both `NK₀(k)` and `K₋₁(k) = LK₀(k)` are zero.
-/

public section

noncomputable section

open CategoryTheory Limits RingCat

universe u v w

namespace TauCeti

open CategoryTheory.Functor

/-! ### Constant functors -/

section Const

variable {A : Type w} [Category.{v} A] [Abelian A] (X : A)

/-- For a constant functor, `NF = 0`. -/
theorem isZero_nilPart_const :
    IsZero ((nilPart A).obj ((Functor.const RingCat.{u}).obj X)) :=
  (isZero_nilPart_iff _).2 <| (NatTrans.isIso_iff_isIso_app _).2 fun _ ↦ by
    simp only [Functor.toPolynomial_app, Functor.const_obj_map, Functor.comp_obj,
      Functor.const_obj_obj]
    infer_instance

/-- For a constant functor, `LF = 0`. -/
theorem isZero_contraction_const :
    IsZero ((contraction A).obj ((Functor.const RingCat.{u}).obj X)) :=
  Functor.isZero _ fun R ↦
    have : Epi (((Functor.const RingCat.{u}).obj X).polynomialToLaurent.app R) := by
      simp only [Functor.whiskerRight_app, Functor.const_obj_map, Functor.comp_obj,
        Functor.const_obj_obj]
      infer_instance
    isZero_contraction_obj_of_epi _ R

/-- A constant functor is contracted. -/
def contractionDataConst : ContractionData ((Functor.const RingCat.{u}).obj X) :=
  .ofIsZero (Functor.isLaurentAcyclic_iff_forall_hom.2 fun H a b hab ↦ by
    -- All the maps of a constant functor are identities.
    have h : a = b := by
      ext R
      simpa using congr_app hab R
    exact ⟨a, by ext; simp [toPolynomial_app], by ext; simp [toPolynomial_app, h]⟩)
      (isZero_contraction_const X)

end Const

/-! ### `K₀` of a field -/

/-- **`K₋₁` of a field vanishes**, where `K₋₁ = LK₀` is the contraction of the functor `K₀`: the
ring `k[T;T⁻¹]` is a principal ideal domain. -/
theorem subsingleton_contraction_kZero_of_field (k : Type u) [Field k] :
    Subsingleton (((contraction _).obj KZero.functor.{u}).obj (.of k)) :=
  have : IsPrincipalIdealRing (LaurentPolynomial k)ᵐᵒᵖ :=
    .of_surjective (RingEquiv.toOpposite _) (RingEquiv.toOpposite _).surjective
  subsingleton_contraction_kZero_of_isStablyFree (.of k) fun _ ↦ inferInstance

/-- `NK₀` of a field vanishes: the ring `k[X]` is a principal ideal domain. -/
theorem subsingleton_nilPart_kZero_of_field (k : Type u) [Field k] :
    Subsingleton (((nilPart _).obj KZero.functor.{u}).obj (.of k)) :=
  have : IsPrincipalIdealRing (Polynomial k)ᵐᵒᵖ :=
    .of_surjective (RingEquiv.toOpposite _) (RingEquiv.toOpposite _).surjective
  subsingleton_nilPart_kZero_of_isStablyFree (.of k) fun _ ↦ inferInstance

end TauCeti
