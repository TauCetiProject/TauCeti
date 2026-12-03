/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
public import TauCeti.Algebra.Group.Action.TwistedConj

/-!
# Twisted conjugacy classes for points of a Hopf algebra

For a Hopf algebra `H` over `R` and a commutative `R`-algebra `A` equipped with an `R`-algebra
endomorphism `σ : A →ₐ[R] A`, post-composition with `σ` defines a group endomorphism
`AlgHom.mapValue σ` of the convolution group `WithConv (H →ₐ[R] A)`. Its twisted conjugacy
classes `(AlgHom.mapValue σ).TwistedConjClasses` form the `σ`-conjugacy quotient of `A`-points,
with functoriality in both the coordinate Hopf algebra (via `BialgHom.mapDomain`) and the
equivariant value algebra `(A, σ)`.

Specializing `H` to the coordinate algebra `R[T;T⁻¹]` of the multiplicative group `𝔾ₘ`, the
Laurent evaluation isomorphism `TauCeti.MultiplicativeGroup.pointsMulEquiv` identifies the twisted
conjugacy classes of `WithConv (R[T;T⁻¹] →ₐ[R] A)` with those of `Aˣ` under `Units.map σ`.
-/

public section

open WithConv MonoidHom
open scoped LaurentPolynomial

section BialgebraHopf

variable {R : Type*} [CommSemiring R]
variable {H₁ H₂ H₃ : Type*} [Semiring H₁] [Semiring H₂] [Semiring H₃]
variable [_root_.HopfAlgebra R H₁] [_root_.HopfAlgebra R H₂] [_root_.HopfAlgebra R H₃]
variable {A : Type*} [CommSemiring A] [Algebra R A]

/-- Contravariant functoriality of `σ`-conjugacy classes of points in the coordinate Hopf
algebra: a bialgebra homomorphism `φ : H₁ →ₐc[R] H₂` induces a map on twisted conjugacy classes
of `A`-points via `BialgHom.mapDomain`. -/
noncomputable def BialgHom.twistedConjClassesMap (φ : H₁ →ₐc[R] H₂) (σ : A →ₐ[R] A) :
    (AlgHom.mapValue (H := H₂) σ).TwistedConjClasses →
      (AlgHom.mapValue (H := H₁) σ).TwistedConjClasses :=
  TwistedConjClasses.map (BialgHom.mapDomain (A := A) φ)
    fun g ↦ BialgHom.mapDomain_mapValue_apply φ σ g

@[simp]
theorem BialgHom.twistedConjClassesMap_mk (φ : H₁ →ₐc[R] H₂) (σ : A →ₐ[R] A)
    (f : WithConv (H₂ →ₐ[R] A)) :
    φ.twistedConjClassesMap σ (.mk _ f) = .mk _ (BialgHom.mapDomain φ f) :=
  TwistedConjClasses.map_mk _ _ f

@[simp]
theorem BialgHom.twistedConjClassesMap_id (σ : A →ₐ[R] A) :
    (BialgHom.id R H₁).twistedConjClassesMap σ = _root_.id := by
  ext q
  induction q with
  | h f => simp

/-- Functoriality of `BialgHom.twistedConjClassesMap` under composition of bialgebra
morphisms. -/
theorem BialgHom.twistedConjClassesMap_comp (ψ : H₂ →ₐc[R] H₃) (φ : H₁ →ₐc[R] H₂)
    (σ : A →ₐ[R] A) :
    (ψ.comp φ).twistedConjClassesMap σ =
      φ.twistedConjClassesMap σ ∘ ψ.twistedConjClassesMap σ := by
  ext q
  induction q with
  | h f => simp [BialgHom.mapDomain_comp]

/-- A bialgebra isomorphism induces an equivalence on `σ`-conjugacy classes of `A`-points. -/
noncomputable def BialgEquiv.twistedConjClassesCongr (e : H₁ ≃ₐc[R] H₂) (σ : A →ₐ[R] A) :
    (AlgHom.mapValue (H := H₂) σ).TwistedConjClasses ≃
      (AlgHom.mapValue (H := H₁) σ).TwistedConjClasses :=
  TwistedConjClasses.congr (BialgEquiv.mapDomainMulEquiv (A := A) e) fun g ↦ by
    simp only [BialgEquiv.mapDomainMulEquiv_apply]
    exact BialgHom.mapDomain_mapValue_apply (e : H₁ →ₐc[R] H₂) σ g

@[simp]
theorem BialgEquiv.twistedConjClassesCongr_mk (e : H₁ ≃ₐc[R] H₂) (σ : A →ₐ[R] A)
    (f : WithConv (H₂ →ₐ[R] A)) :
    e.twistedConjClassesCongr σ (.mk _ f) = .mk _ (BialgEquiv.mapDomainMulEquiv e f) :=
  TwistedConjClasses.congr_mk _ _ f

@[simp]
theorem BialgEquiv.twistedConjClassesCongr_symm_mk (e : H₁ ≃ₐc[R] H₂) (σ : A →ₐ[R] A)
    (f : WithConv (H₁ →ₐ[R] A)) :
    (e.twistedConjClassesCongr σ).symm (.mk _ f) =
      .mk _ ((BialgEquiv.mapDomainMulEquiv (A := A) e).symm f) :=
  TwistedConjClasses.congr_symm_mk _ _ f

end BialgebraHopf

section ValueAlgebra

variable {R H A B : Type*} [CommSemiring R] [Semiring H] [_root_.HopfAlgebra R H]
variable [CommSemiring A] [Algebra R A]
variable [CommSemiring B] [Algebra R B]

/-- Covariance of `σ`-conjugacy classes of points in an equivariant morphism of value algebras:
an `R`-algebra map `ψ : A →ₐ[R] B` intertwining `σ` and `τ` induces a map on twisted conjugacy
classes via `AlgHom.mapValue`. -/
noncomputable def AlgHom.twistedConjClassesMapValue (ψ : A →ₐ[R] B)
    {σ : A →ₐ[R] A} {τ : B →ₐ[R] B} (hψ : ∀ a, ψ (σ a) = τ (ψ a)) :
    (AlgHom.mapValue (H := H) σ).TwistedConjClasses →
      (AlgHom.mapValue (H := H) τ).TwistedConjClasses :=
  TwistedConjClasses.map (AlgHom.mapValue (H := H) ψ) fun g ↦ by
    rw [← MonoidHom.comp_apply, ← AlgHom.mapValue_comp, ← MonoidHom.comp_apply,
      ← AlgHom.mapValue_comp]
    congr 2
    exact AlgHom.ext hψ

@[simp]
theorem AlgHom.twistedConjClassesMapValue_mk (ψ : A →ₐ[R] B) {σ : A →ₐ[R] A} {τ : B →ₐ[R] B}
    (hψ : ∀ a, ψ (σ a) = τ (ψ a)) (f : WithConv (H →ₐ[R] A)) :
    ψ.twistedConjClassesMapValue hψ (.mk _ f) = .mk _ (AlgHom.mapValue ψ f) :=
  TwistedConjClasses.map_mk _ _ f

@[simp]
theorem AlgHom.twistedConjClassesMapValue_id (σ : A →ₐ[R] A)
    (h : ∀ a, (AlgHom.id R A) (σ a) = σ ((AlgHom.id R A) a) := fun _ ↦ rfl) :
    (AlgHom.id R A).twistedConjClassesMapValue (H := H) h = _root_.id := by
  ext q
  induction q with
  | h f => simp [AlgHom.mapValue_id]

/-- Composition of equivariant value-algebra maps induces the composite map on twisted conjugacy
classes. -/
theorem AlgHom.twistedConjClassesMapValue_comp {C : Type*} [CommSemiring C] [Algebra R C]
    (χ : B →ₐ[R] C) {σ : A →ₐ[R] A} {τ : B →ₐ[R] B} {υ : C →ₐ[R] C}
    (hχ : ∀ b, χ (τ b) = υ (χ b)) (ψ : A →ₐ[R] B) (hψ : ∀ a, ψ (σ a) = τ (ψ a)) :
    (χ.comp ψ).twistedConjClassesMapValue (H := H) (fun a ↦ by simp [hψ, hχ]) =
      χ.twistedConjClassesMapValue hχ ∘ ψ.twistedConjClassesMapValue hψ := by
  ext q
  induction q with
  | h f => simp [AlgHom.mapValue_comp]

/-- An equivariant isomorphism of value algebras induces an equivalence of `σ`-conjugacy classes
of points. -/
noncomputable def AlgEquiv.twistedConjClassesMapValueCongr (e : A ≃ₐ[R] B)
    {σ : A →ₐ[R] A} {τ : B →ₐ[R] B} (he : ∀ a, e (σ a) = τ (e a)) :
    (AlgHom.mapValue (H := H) σ).TwistedConjClasses ≃
      (AlgHom.mapValue (H := H) τ).TwistedConjClasses :=
  TwistedConjClasses.congr (e.mapValueMulEquiv (H := H)) fun g ↦ by
    simp only [AlgEquiv.mapValueMulEquiv_apply]
    rw [← MonoidHom.comp_apply, ← AlgHom.mapValue_comp, ← MonoidHom.comp_apply,
      ← AlgHom.mapValue_comp]
    congr 2
    exact AlgHom.ext he

@[simp]
theorem AlgEquiv.twistedConjClassesMapValueCongr_mk (e : A ≃ₐ[R] B)
    {σ : A →ₐ[R] A} {τ : B →ₐ[R] B} (he : ∀ a, e (σ a) = τ (e a))
    (f : WithConv (H →ₐ[R] A)) :
    e.twistedConjClassesMapValueCongr he (.mk _ f) = .mk _ (e.mapValueMulEquiv f) :=
  TwistedConjClasses.congr_mk _ _ f

@[simp]
theorem AlgEquiv.twistedConjClassesMapValueCongr_symm_mk (e : A ≃ₐ[R] B)
    {σ : A →ₐ[R] A} {τ : B →ₐ[R] B} (he : ∀ a, e (σ a) = τ (e a))
    (f : WithConv (H →ₐ[R] B)) :
    (e.twistedConjClassesMapValueCongr he).symm (.mk _ f) = .mk _ (e.mapValueMulEquiv.symm f) :=
  TwistedConjClasses.congr_symm_mk _ _ f

end ValueAlgebra

namespace TauCeti.MultiplicativeGroup

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The Laurent evaluation isomorphism `pointsMulEquiv` identifies the `σ`-conjugacy classes of
the split multiplicative group `Spec R[T;T⁻¹]` with the `σ`-conjugacy classes of `Aˣ`. -/
noncomputable def twistedConjClassesEquiv (σ : A →ₐ[R] A) :
    (AlgHom.mapValue (H := R[T;T⁻¹]) σ).TwistedConjClasses ≃
      (Units.map (σ : A →* A)).TwistedConjClasses :=
  TwistedConjClasses.congr (pointsMulEquiv (R := R) (A := A)) fun g ↦
    pointsMulEquiv_mapValue σ g

@[simp]
theorem twistedConjClassesEquiv_mk (σ : A →ₐ[R] A) (f : WithConv (R[T;T⁻¹] →ₐ[R] A)) :
    twistedConjClassesEquiv σ (.mk _ f) = .mk _ (pointsMulEquiv f) :=
  TwistedConjClasses.congr_mk _ _ f

@[simp]
theorem twistedConjClassesEquiv_symm_mk (σ : A →ₐ[R] A) (u : Aˣ) :
    (twistedConjClassesEquiv (R := R) σ).symm (.mk _ u) = .mk _ (pointsMulEquiv.symm u) :=
  TwistedConjClasses.congr_symm_mk _ _ u

/-- Evaluating `twistedConjClassesEquiv` on the class of a Laurent-polynomial point `laurentEval u`
returns the class of the unit `u`. -/
theorem twistedConjClassesEquiv_mk_toConv_laurentEval (σ : A →ₐ[R] A) (u : Aˣ) :
    twistedConjClassesEquiv (R := R) σ (.mk _ (toConv (laurentEval (R := R) u))) = .mk _ u := by
  rw [twistedConjClassesEquiv_mk, ← pointsMulEquiv_symm_apply, MulEquiv.apply_symm_apply]

end TauCeti.MultiplicativeGroup
