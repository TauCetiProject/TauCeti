/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Functor
public import TauCeti.Algebra.Category.Ring.Contraction.Contracted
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
    IsZero ((contraction A).obj ((Functor.const RingCat.{u}).obj X)) := by
  have h : ((Functor.const RingCat.{u}).obj X).polynomialToLaurent = 𝟙 _ := by
    ext
    simp
  exact IsZero.of_epi_eq_zero (contractionπ _) <| by
    simpa [h] using polynomialToLaurent_contractionπ (F := (Functor.const RingCat.{u}).obj X)

/-- A constant functor is contracted. -/
def contractionDataConst : ContractionData ((Functor.const RingCat.{u}).obj X) :=
  .ofIsZero (Functor.isLaurentAcyclic_iff_forall_hom.2 fun H a b hab ↦ by
    -- All the maps of a constant functor are identities.
    have h : a = b := by
      ext R
      simpa using congr_app hab R
    exact ⟨a, by ext; simp, by ext; simp [h]⟩) (isZero_contraction_const X)

end Const

/-! ### `K₀` of a field -/

/-- If every finitely generated projective right `R[T;T⁻¹]`-module is stably free, then `LK₀(R)`
vanishes: `K₀(R[X])` already surjects onto `K₀(R[T;T⁻¹])`. -/
theorem subsingleton_contraction_kZero_obj (R : RingCat.{u})
    (h : ∀ P : FiniteProjectiveRight (LaurentPolynomial R),
      Module.IsStablyFree (LaurentPolynomial R)ᵐᵒᵖ P.obj) :
    Subsingleton (((contraction _).obj KZero.functor.{u}).obj R) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨y, rfl⟩ := contractionπ_app_surjective _ _ x
  obtain ⟨z, hz⟩ := KZero.map_surjective_of_isStablyFree
    (AddMonoidAlgebra.mapDomainRingHom R (Int.ofNatHom : ℕ →+ ℤ)) h y
  refine (contractionπ_app_eq_zero_iff _ _ _).2 ⟨z, 0, ?_⟩
  rw [map_zero, sub_zero, Functor.whiskerRight_app, KZero.functor_map, addMonoidAlgebraMap_app]
  -- By definition, `KZero.functor.obj S` is `KZero S`, and `polynomialFunctor.obj R` and
  -- `laurentPolynomialFunctor.obj R` are `R[X]` and `R[T;T⁻¹]`; the maps agree by
  -- `AddCommGrpCat.hom_ofHom` and `RingCat.hom_ofHom`. These do not rewrite here, because the
  -- domains and codomains are stated as values of the functors.
  exact hz

/-- **`K₋₁` of a field vanishes**, where `K₋₁ = LK₀` is the contraction of the functor `K₀`: the
ring `k[T;T⁻¹]` is a principal ideal domain. -/
theorem subsingleton_contraction_kZero_of_field (k : Type u) [Field k] :
    Subsingleton (((contraction _).obj KZero.functor.{u}).obj (.of k)) :=
  have : IsPrincipalIdealRing (LaurentPolynomial k)ᵐᵒᵖ :=
    .of_surjective (RingEquiv.toOpposite _) (RingEquiv.toOpposite _).surjective
  subsingleton_contraction_kZero_obj (.of k) fun _ ↦ inferInstance

/-- `NK₀` of a field vanishes: the ring `k[X]` is a principal ideal domain. -/
theorem subsingleton_nilPart_kZero_of_field (k : Type u) [Field k] :
    Subsingleton (((nilPart _).obj KZero.functor.{u}).obj (.of k)) := by
  have : IsPrincipalIdealRing (Polynomial k)ᵐᵒᵖ :=
    .of_surjective (RingEquiv.toOpposite _) (RingEquiv.toOpposite _).surjective
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨y, rfl⟩ := nilPartπ_app_surjective _ _ x
  obtain ⟨z, hz⟩ := KZero.map_surjective_of_isStablyFree (S := Polynomial k)
    AddMonoidAlgebra.singleZeroRingHom (fun _ ↦ inferInstance) y
  refine (nilPartπ_app_eq_zero_iff _ _ _).2 ⟨z, ?_⟩
  rw [Functor.toPolynomial_app, KZero.functor_map, addMonoidAlgebraC_app]
  -- The same definitional identification as in `subsingleton_contraction_kZero_obj`.
  exact hz

end TauCeti
