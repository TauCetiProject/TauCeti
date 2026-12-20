/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.DualNumber.Basic

/-!
# Base change of the dual numbers

For an `R`-algebra `A` that is also, compatibly, an algebra over a commutative `R`-algebra `S`,
the dual numbers commute with base change: `A ⊗[R] R[ε] ≃ₐ[S] A[ε]`, sending `a ⊗ (r + t ε)` to
`a • (r + t ε)` with `r` and `t` mapped into `A`. The algebra `A` need not be commutative; taking
`A = S` gives the `S`-algebra isomorphism `S ⊗[R] R[ε] ≃ₐ[S] S[ε]`.

The statement and naming are modelled on Mathlib's `MvPolynomial.algebraTensorAlgEquiv`
(in `Mathlib/RingTheory/TensorProduct/MvPolynomial.lean`); as in Mathlib's `polyEquivTensor`
(in `Mathlib/RingTheory/PolynomialAlgebra.lean`), the coefficient algebra may be noncommutative.
The construction here assembles the two directions from `Algebra.TensorProduct.lift` and
`DualNumber.lift`.

For an `R`-module `M` and a commutative `R`-algebra `B`, the last section splits an element of
`B[ε] ⊗[R] M` into its constant part and `ε` times its `ε`-coefficient, both in `B ⊗[R] M`
(`rTensor_inlAlgHom_fstHom_add_eps_smul_rTensor_inlAlgHom_sndHom`).
-/

public section

open TensorProduct DualNumber TrivSqZeroExt

namespace TauCeti

variable (R S A : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
  [Semiring A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

/-- The base change `A ⊗[R] R[ε] ≃ₐ[S] A[ε]` of the dual numbers. -/
noncomputable def dualNumberAlgebraTensorAlgEquiv : A ⊗[R] R[ε] ≃ₐ[S] A[ε] :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift (inlAlgHom S A A)
      (lift ⟨(Algebra.ofId R A[ε], ε), eps_mul_eps, fun _ => commute_eps_left _⟩)
      fun _ _ => by
        -- the image `r + t ε` of `R[ε]` is central, as scalars from `R` and `ε` both are
        simp only [lift_apply_apply, Algebra.ofId_apply]
        exact (Algebra.commute_algebraMap_right _ _).add_right <|
          (Algebra.commute_algebraMap_right _ _).mul_right (commute_eps_right _))
    (DualNumber.lift ⟨(Algebra.TensorProduct.includeLeft (S := S), 1 ⊗ₜ ε), by simp,
      fun _ => by simp [commute_iff_eq]⟩)
    (by ext <;> simp)
    (by ext <;> simp)

variable {R S A}

/-- The scalar part of the base change of `a ⊗ x`. -/
@[simp]
theorem dualNumberAlgebraTensorAlgEquiv_tmul_fst (a : A) (x : R[ε]) :
    (dualNumberAlgebraTensorAlgEquiv R S A (a ⊗ₜ x)).fst = a * algebraMap R A x.fst := by
  simp [dualNumberAlgebraTensorAlgEquiv, lift_apply_apply, algebraMap_eq_inl']

/-- The infinitesimal part of the base change of `a ⊗ x`. -/
@[simp]
theorem dualNumberAlgebraTensorAlgEquiv_tmul_snd (a : A) (x : R[ε]) :
    (dualNumberAlgebraTensorAlgEquiv R S A (a ⊗ₜ x)).snd = a * algebraMap R A x.snd := by
  simp [dualNumberAlgebraTensorAlgEquiv, lift_apply_apply, algebraMap_eq_inl']

/-- Base change sends `a ⊗ 1` to the constant `a`. -/
@[simp]
theorem dualNumberAlgebraTensorAlgEquiv_tmul_one (a : A) :
    dualNumberAlgebraTensorAlgEquiv R S A (a ⊗ₜ 1) = inl a := by
  simp [dualNumberAlgebraTensorAlgEquiv]

/-- Base change sends `a ⊗ ε` to `a • ε`. -/
@[simp]
theorem dualNumberAlgebraTensorAlgEquiv_tmul_eps (a : A) :
    dualNumberAlgebraTensorAlgEquiv R S A (a ⊗ₜ ε) = a • ε := by
  simp [dualNumberAlgebraTensorAlgEquiv, ← inl_mul_eq_smul]

/-- The inverse of base change sends `ε` to `1 ⊗ ε`. -/
@[simp]
theorem dualNumberAlgebraTensorAlgEquiv_symm_eps :
    (dualNumberAlgebraTensorAlgEquiv R S A).symm ε = 1 ⊗ₜ ε := by
  simp [dualNumberAlgebraTensorAlgEquiv, lift_apply_apply]

section Module

/-! ### Splitting elements of `B[ε] ⊗[R] M` -/

variable {B M : Type*} [CommSemiring B] [Algebra R B] [AddCommMonoid M] [Module R M]

/-- `ε` times the image of `z` under the inclusion `B ⊗[R] M → B[ε] ⊗[R] M` along `b ↦ b` is the
image of `z` along `b ↦ b ε`. -/
theorem eps_smul_rTensor_inlAlgHom (z : B ⊗[R] M) :
    (ε : B[ε]) • LinearMap.rTensor M (inlAlgHom R B B).toLinearMap z =
      LinearMap.rTensor M ((inrHom B B).restrictScalars R) z := by
  induction z using TensorProduct.inductionOn with
  | tmul b m =>
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, smul_tmul', smul_eq_mul]
    congr 1
    ext <;> simp
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

/-- An element of `B[ε] ⊗[R] M` is the sum of its constant part and `ε` times its
`ε`-coefficient. -/
theorem rTensor_inlAlgHom_fstHom_add_eps_smul_rTensor_inlAlgHom_sndHom (y : B[ε] ⊗[R] M) :
    LinearMap.rTensor M (inlAlgHom R B B).toLinearMap
        (LinearMap.rTensor M (fstHom R B B).toLinearMap y) +
      (ε : B[ε]) • LinearMap.rTensor M (inlAlgHom R B B).toLinearMap
        (LinearMap.rTensor M ((sndHom B B).restrictScalars R) y) = y := by
  have h : (inlAlgHom R B B).toLinearMap ∘ₗ (fstHom R B B).toLinearMap +
      (inrHom B B).restrictScalars R ∘ₗ (sndHom B B).restrictScalars R = LinearMap.id :=
    LinearMap.ext inl_fst_add_inr_snd_eq
  rw [eps_smul_rTensor_inlAlgHom, ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply,
    ← LinearMap.add_apply, ← LinearMap.rTensor_add, h, LinearMap.rTensor_id, LinearMap.id_apply]

/-- The `ε`-coefficient of the image of `B ⊗[R] M` in `B[ε] ⊗[R] M` vanishes. -/
@[simp]
theorem rTensor_sndHom_rTensor_inlAlgHom (z : B ⊗[R] M) :
    LinearMap.rTensor M ((sndHom B B).restrictScalars R)
        (LinearMap.rTensor M (inlAlgHom R B B).toLinearMap z) = 0 := by
  rw [← LinearMap.rTensor_comp_apply]
  convert LinearMap.congr_fun (LinearMap.rTensor_zero (R := R) (N := B) (P := B) M) z
  ext x
  simp

/-- The `ε`-coefficient of `ε` times the image of `z` is `z`. -/
@[simp]
theorem rTensor_sndHom_eps_smul_rTensor_inlAlgHom (z : B ⊗[R] M) :
    LinearMap.rTensor M ((sndHom B B).restrictScalars R)
        ((ε : B[ε]) • LinearMap.rTensor M (inlAlgHom R B B).toLinearMap z) = z := by
  rw [eps_smul_rTensor_inlAlgHom, ← LinearMap.rTensor_comp_apply]
  convert LinearMap.congr_fun (LinearMap.rTensor_id M B) z
  ext x
  simp

end Module

end TauCeti
