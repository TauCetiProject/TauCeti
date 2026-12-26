/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.BaseChange

/-!
# Conjugation of algebra isomorphisms by scalar automorphisms

Let `K` be a commutative `k`-algebra, and let `A` and `B` be `k`-algebras. An automorphism `σ` of
`K` over `k` acts on the scalar extensions `K ⊗[k] A` and `K ⊗[k] B` through the scalar factor. For
an isomorphism `e : K ⊗[k] A ≃ₐ[K] K ⊗[k] B`, the conjugate `x ↦ σ • e (σ⁻¹ • x)` is again an
isomorphism of `K`-algebras. In particular the automorphisms of `K` act on the group
`K ⊗[k] A ≃ₐ[K] K ⊗[k] A` by group automorphisms.

The underlying morphism is `AlgHom.scalarConj`.

## Main definitions

* `AlgEquiv.scalarConj`: the conjugate of an isomorphism between scalar extensions.
* `AlgEquiv.scalarConjMulDistribMulAction`: the action by conjugation on the automorphism group of a
  scalar extension, a scoped instance.
-/

public section

open scoped TensorProduct

namespace TauCeti.ScalarAut

variable {k K A : Type*} [CommSemiring k] [Semiring K] [Algebra k K] [AddCommMonoid A] [Module k A]

/-! As for `TauCeti.ScalarAut.smul_add_tensor`, these are the laws of a group action, stated with
the `SMul` instance of the tensor product. -/

/-- The scalar-factor action of a product is the composite of the actions. -/
theorem mul_smul_tensor (σ τ : K ≃ₐ[k] K) (x : K ⊗[k] A) : (σ * τ) • x = σ • τ • x :=
  mul_smul σ τ x

/-- The scalar-factor action of `σ⁻¹` is a right inverse of the action of `σ`. -/
theorem smul_inv_smul_tensor (σ : K ≃ₐ[k] K) (x : K ⊗[k] A) : σ • σ⁻¹ • x = x :=
  smul_inv_smul σ x

/-- The scalar-factor action of `σ⁻¹` is a left inverse of the action of `σ`. -/
theorem inv_smul_smul_tensor (σ : K ≃ₐ[k] K) (x : K ⊗[k] A) : σ⁻¹ • σ • x = x :=
  inv_smul_smul σ x

end TauCeti.ScalarAut

namespace AlgEquiv

open TauCeti.ScalarAut

variable {k K A B C : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K] [Semiring A]
  [Semiring B] [Semiring C] [Algebra k A] [Algebra k B] [Algebra k C]

/-- The conjugate `x ↦ σ • e (σ⁻¹ • x)` of an isomorphism `e` between scalar extensions by a scalar
automorphism `σ`. -/
noncomputable def scalarConj (e : K ⊗[k] A ≃ₐ[K] K ⊗[k] B) (σ : K ≃ₐ[k] K) :
    K ⊗[k] A ≃ₐ[K] K ⊗[k] B :=
  .ofAlgHom ((e : K ⊗[k] A →ₐ[K] K ⊗[k] B).scalarConj σ)
    ((e.symm : K ⊗[k] B →ₐ[K] K ⊗[k] A).scalarConj σ)
    (AlgHom.ext fun x ↦ by
      simp [AlgHom.scalarConj_apply, smul_inv_smul_tensor, inv_smul_smul_tensor])
    (AlgHom.ext fun x ↦ by
      simp [AlgHom.scalarConj_apply, smul_inv_smul_tensor, inv_smul_smul_tensor])

/-- The conjugate `e.scalarConj σ` sends `x` to `σ • e (σ⁻¹ • x)`. -/
@[simp]
theorem scalarConj_apply (e : K ⊗[k] A ≃ₐ[K] K ⊗[k] B) (σ : K ≃ₐ[k] K) (x : K ⊗[k] A) :
    e.scalarConj σ x = σ • e (σ⁻¹ • x) :=
  AlgHom.scalarConj_apply _ σ x

/-- The morphism of the conjugate of `e` is the conjugate of the morphism of `e`. -/
@[simp]
theorem toAlgHom_scalarConj (e : K ⊗[k] A ≃ₐ[K] K ⊗[k] B) (σ : K ≃ₐ[k] K) :
    (e.scalarConj σ : K ⊗[k] A →ₐ[K] K ⊗[k] B) =
      (e : K ⊗[k] A →ₐ[K] K ⊗[k] B).scalarConj σ :=
  (rfl)

/-- The inverse of the conjugate of `e` is the conjugate of the inverse of `e`. -/
@[simp]
theorem symm_scalarConj (e : K ⊗[k] A ≃ₐ[K] K ⊗[k] B) (σ : K ≃ₐ[k] K) :
    (e.scalarConj σ).symm = e.symm.scalarConj σ :=
  (rfl)

/-- The identity scalar automorphism fixes each isomorphism. -/
@[simp]
theorem scalarConj_one (e : K ⊗[k] A ≃ₐ[K] K ⊗[k] B) : e.scalarConj 1 = e :=
  coe_toAlgHom_injective <| AlgHom.scalarConj_one _

/-- The product of scalar automorphisms acts by successive conjugation. -/
theorem scalarConj_mul (e : K ⊗[k] A ≃ₐ[K] K ⊗[k] B) (σ τ : K ≃ₐ[k] K) :
    e.scalarConj (σ * τ) = (e.scalarConj τ).scalarConj σ :=
  coe_toAlgHom_injective <| AlgHom.scalarConj_mul _ σ τ

/-- Conjugation commutes with composition. -/
theorem scalarConj_trans (e : K ⊗[k] A ≃ₐ[K] K ⊗[k] B) (f : K ⊗[k] B ≃ₐ[K] K ⊗[k] C)
    (σ : K ≃ₐ[k] K) : (e.trans f).scalarConj σ = (e.scalarConj σ).trans (f.scalarConj σ) :=
  ext fun x ↦ by simp [inv_smul_smul_tensor]

/-- The scalar automorphisms act on the automorphism group of a scalar extension by conjugation,
`σ • e = e.scalarConj σ`. -/
noncomputable scoped instance scalarConjMulDistribMulAction :
    MulDistribMulAction (K ≃ₐ[k] K) (K ⊗[k] A ≃ₐ[K] K ⊗[k] A) where
  smul σ e := e.scalarConj σ
  one_smul := scalarConj_one
  mul_smul σ τ e := scalarConj_mul e σ τ
  smul_mul σ e f := scalarConj_trans f e σ
  smul_one σ := ext fun x ↦ (scalarConj_apply 1 σ x).trans (smul_inv_smul_tensor σ x)

/-- The action of `σ` on `e` is the conjugate `e.scalarConj σ`. -/
theorem scalarConj_smul_def (σ : K ≃ₐ[k] K) (e : K ⊗[k] A ≃ₐ[K] K ⊗[k] A) :
    σ • e = e.scalarConj σ :=
  (rfl)

/-- The action by conjugation: `σ • e` sends `x` to `σ • e (σ⁻¹ • x)`. -/
@[simp]
theorem scalarConj_smul_apply (σ : K ≃ₐ[k] K) (e : K ⊗[k] A ≃ₐ[K] K ⊗[k] A) (x : K ⊗[k] A) :
    (σ • e) x = σ • e (σ⁻¹ • x) :=
  e.scalarConj_apply σ x

end AlgEquiv
