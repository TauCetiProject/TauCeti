/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
import TauCeti.Algebra.Bialgebra.Equiv

/-!
# Twisted endomorphisms of points

Let `G = Spec H` be an affine monoid scheme over `k`, and let `B` be a commutative `k`-algebra. An
endomorphism `φ` of `B` acts on `G(B)` by `x ↦ φ ∘ x`, and an automorphism `γ` of the bialgebra `H`
acts by `x ↦ x ∘ γ⁻¹`. The two actions commute. This file is about their composite
`x ↦ φ ∘ x ∘ γ⁻¹`, whose fixed points are the points `x` with `x ∘ γ = φ ∘ x`. For a Frobenius `φ`
it is the twisted Frobenius of a form of `G`.

## Main definitions

* `BialgEquiv.twistedMapValue`: the endomorphism `x ↦ φ ∘ x ∘ γ⁻¹` of `G(B)`.

## Main results

* `BialgEquiv.twistedMapValue_comp`: the composite of two twisted endomorphisms.
* `BialgEquiv.twistedMapValue_eq_self_iff`: the fixed points.
* `BialgEquiv.mapValue_comp_twistedMapValue`: naturality in `B`.
-/

public section

noncomputable section

open TauCeti

namespace BialgEquiv

variable {k H B : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H] [CommSemiring B]
  [Algebra k B]

/-- The endomorphism `x ↦ φ ∘ x ∘ γ⁻¹` of the points of `Spec H` with values in `B`, for an
endomorphism `φ` of `B` and an automorphism `γ` of the bialgebra `H`. -/
def twistedMapValue (γ : H ≃ₐc[k] H) (φ : B →ₐ[k] B) :
    WithConv (H →ₐ[k] B) →* WithConv (H →ₐ[k] B) :=
  (BialgHom.mapDomain γ.symm.toBialgHom).comp (AlgHom.mapValue φ)

/-- The twisted endomorphism is composition with `φ` followed by precomposition with `γ⁻¹`. -/
theorem twistedMapValue_def (γ : H ≃ₐc[k] H) (φ : B →ₐ[k] B) :
    γ.twistedMapValue φ = (BialgHom.mapDomain γ.symm.toBialgHom).comp (AlgHom.mapValue φ) :=
  (rfl)

@[simp]
theorem twistedMapValue_apply (γ : H ≃ₐc[k] H) (φ : B →ₐ[k] B) (x : WithConv (H →ₐ[k] B))
    (h : H) : (γ.twistedMapValue φ x).ofConv h = φ (x.ofConv (γ.symm h)) := by
  simp [twistedMapValue]

/-- Without a twist, `twistedMapValue` is composition with `φ`. -/
@[simp]
theorem twistedMapValue_refl (φ : B →ₐ[k] B) :
    (BialgEquiv.refl k H).twistedMapValue φ = AlgHom.mapValue φ := by
  ext x h
  simp

/-- The composite of two twisted endomorphisms. -/
theorem twistedMapValue_comp (γ δ : H ≃ₐc[k] H) (φ ψ : B →ₐ[k] B) :
    (γ.twistedMapValue φ).comp (δ.twistedMapValue ψ) =
      (δ.trans γ).twistedMapValue (φ.comp ψ) := by
  ext x h
  obtain ⟨h, rfl⟩ := EquivLike.surjective (δ.trans γ) h
  rw [twistedMapValue_apply (δ.trans γ), symm_apply_apply]
  simp only [MonoidHom.comp_apply, twistedMapValue_apply, trans_apply, symm_apply_apply,
    AlgHom.comp_apply]

/-- A point `x` is fixed by the twisted endomorphism exactly when `x ∘ γ = φ ∘ x`. -/
@[simp]
theorem twistedMapValue_eq_self_iff {γ : H ≃ₐc[k] H} {φ : B →ₐ[k] B} {x : WithConv (H →ₐ[k] B)} :
    γ.twistedMapValue φ x = x ↔ ∀ h, x.ofConv (γ h) = φ (x.ofConv h) := by
  rw [WithConv.ext_iff, AlgHom.ext_iff, (EquivLike.surjective γ).forall]
  simp [eq_comm]

/-- Twisted endomorphisms are natural in the values. -/
theorem mapValue_comp_twistedMapValue {C : Type*} [CommSemiring C] [Algebra k C]
    (γ : H ≃ₐc[k] H) {φ : B →ₐ[k] B} {ψ : C →ₐ[k] C} {f : B →ₐ[k] C} (hf : f.comp φ = ψ.comp f) :
    (AlgHom.mapValue f).comp (γ.twistedMapValue φ) =
      (γ.twistedMapValue ψ).comp (AlgHom.mapValue f) := by
  ext x h
  simpa using DFunLike.congr_fun hf _

end BialgEquiv
