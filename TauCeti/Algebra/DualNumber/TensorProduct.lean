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

section AlgebraTensor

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

/-- The inverse of base change sends a constant `a` to `a ⊗ 1`. -/
@[simp]
theorem dualNumberAlgebraTensorAlgEquiv_symm_inl (a : A) :
    (dualNumberAlgebraTensorAlgEquiv R S A).symm (inl a) = a ⊗ₜ 1 :=
  (dualNumberAlgebraTensorAlgEquiv R S A).symm_apply_eq.mpr
    (dualNumberAlgebraTensorAlgEquiv_tmul_one a).symm

end AlgebraTensor

section TensorDualNumber

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Base change of the dual numbers, with `R[ε]` in the first tensor factor. -/
noncomputable def tensorDualNumberAlgEquiv : R[ε] ⊗[R] A ≃ₐ[R] A[ε] :=
  (Algebra.TensorProduct.comm R R[ε] A).trans (dualNumberAlgebraTensorAlgEquiv R R A)

/-- The scalar coefficient of the image of a pure tensor under swapped base change. -/
@[simp]
theorem tensorDualNumberAlgEquiv_tmul_fst (z : R[ε]) (a : A) :
    (tensorDualNumberAlgEquiv (z ⊗ₜ a)).fst = algebraMap R A z.fst * a := by
  simpa only [tensorDualNumberAlgEquiv, AlgEquiv.trans_apply,
    Algebra.TensorProduct.comm_tmul, dualNumberAlgebraTensorAlgEquiv_tmul_fst] using
    (Algebra.commute_algebraMap_right z.fst a).eq

/-- The infinitesimal coefficient of the image of a pure tensor under swapped base change. -/
@[simp]
theorem tensorDualNumberAlgEquiv_tmul_snd (z : R[ε]) (a : A) :
    (tensorDualNumberAlgEquiv (z ⊗ₜ a)).snd = algebraMap R A z.snd * a := by
  simpa only [tensorDualNumberAlgEquiv, AlgEquiv.trans_apply,
    Algebra.TensorProduct.comm_tmul, dualNumberAlgebraTensorAlgEquiv_tmul_snd] using
    (Algebra.commute_algebraMap_right z.snd a).eq

/-- The tensor equivalence sends the second tensor factor to constant dual numbers. -/
@[simp]
theorem tensorDualNumberAlgEquiv_one_tmul (a : A) :
    tensorDualNumberAlgEquiv (R := R) (A := A) (1 ⊗ₜ a) = inl a := by
  simp [tensorDualNumberAlgEquiv, dualNumberAlgebraTensorAlgEquiv_tmul_one]

/-- The inverse equivalence places a constant `a` in the second tensor factor. -/
@[simp]
theorem tensorDualNumberAlgEquiv_symm_inl (a : A) :
    (tensorDualNumberAlgEquiv (R := R) (A := A)).symm (inl a) = 1 ⊗ₜ a :=
  (tensorDualNumberAlgEquiv (R := R) (A := A)).symm_apply_eq.mpr
    (tensorDualNumberAlgEquiv_one_tmul (R := R) a).symm

/-- The tensor equivalence sends the first tensor factor to its coefficientwise image. -/
@[simp]
theorem tensorDualNumberAlgEquiv_tmul_one (z : R[ε]) :
    tensorDualNumberAlgEquiv (R := R) (A := A) (z ⊗ₜ 1) =
      inl (algebraMap R A z.fst) + inr (algebraMap R A z.snd) := by
  rw [tensorDualNumberAlgEquiv, AlgEquiv.trans_apply, Algebra.TensorProduct.comm_tmul]
  ext <;> simp [Algebra.smul_def]

/-- The inverse equivalence places the infinitesimal in the first tensor factor. -/
@[simp]
theorem tensorDualNumberAlgEquiv_symm_eps :
    (tensorDualNumberAlgEquiv (R := R) (A := A)).symm ε = ε ⊗ₜ 1 := by
  simp only [tensorDualNumberAlgEquiv, AlgEquiv.symm_trans_apply,
    dualNumberAlgebraTensorAlgEquiv_symm_eps,
    Algebra.TensorProduct.comm_symm_tmul]

end TensorDualNumber

variable {R : Type*} [CommSemiring R]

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
