/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.TensorProduct

/-!
# The determinant invariant of `SL₂` and the invariant tensor of the binary forms

Let `R` be a commutative ring. The group `SL₂` acts on the polynomial functions `R[x, y]` of its
standard representation (`TauCeti.SpecialLinear.polynomialComodule`), and diagonally on
`R[x, y] ⊗ R[x, y]`. The determinant `x ⊗ y - y ⊗ x` of two vectors is an invariant of this
diagonal action, and so are its powers, because the invariants of a comodule algebra form a
subalgebra. By the binomial theorem the `d`-th power is

`(x ⊗ y - y ⊗ x)ᵈ = ∑ i ≤ d, (-1)ⁱ (d choose i) xᵈ⁻ⁱ yⁱ ⊗ xⁱ yᵈ⁻ⁱ`,

a tensor of two binary forms of degree `d`. This file defines it as an element of `R_d ⊗ R_d`,
where `R_d = R[x, y]_d` is the comodule of binary forms of degree `d`
(`TauCeti.SpecialLinear.binaryForms`), and proves over a field that it is an invariant of
`R_d ⊗ R_d`.

## Main declarations

* `TauCeti.SpecialLinear.X_zero_tmul_X_one_sub_mem_fixedSubcomodule` and
  `TauCeti.SpecialLinear.X_zero_tmul_X_one_sub_pow_mem_fixedSubcomodule`: the determinant
  `x ⊗ y - y ⊗ x` and its powers are invariants of `SL₂`.
* `TauCeti.SpecialLinear.binaryFormsInvariantTensor`: the tensor
  `∑ i ≤ d, (-1)ⁱ (d choose i) xᵈ⁻ⁱ yⁱ ⊗ xⁱ yᵈ⁻ⁱ` of `R_d ⊗ R_d`.
* `TauCeti.SpecialLinear.tensorMap_subtype_binaryFormsInvariantTensor`: in `R[x, y] ⊗ R[x, y]` it
  is `(x ⊗ y - y ⊗ x)ᵈ`.
* `TauCeti.SpecialLinear.binaryFormsInvariantTensor_mem_fixedSubcomodule`: over a field, it is an
  invariant of `R_d ⊗ R_d`.
-/

public section

open scoped TensorProduct
open MvPolynomial (X)

namespace TauCeti.SpecialLinear

universe u

attribute [local instance] GeneralLinear.standardComodule standardComodule polynomialComodule
  Comodule.tensor

section CommRing

variable (R : Type u) [CommRing R]

/-! ### The invariant determinant -/

/-- **The determinant is an invariant of `SL₂`.** The tensor `x ⊗ y - y ⊗ x`, the determinant of
two vectors of the standard representation, is fixed by the diagonal coaction of `SL₂` on
`R[x, y] ⊗ R[x, y]`. -/
theorem X_zero_tmul_X_one_sub_mem_fixedSubcomodule :
    (X 0 : MvPolynomial (Fin 2) R) ⊗ₜ[R] (X 1 : MvPolynomial (Fin 2) R) - X 1 ⊗ₜ[R] X 0 ∈
      Comodule.fixedSubcomodule R (coordinateHopfAlgebra R 2)
        (MvPolynomial (Fin 2) R ⊗[R] MvPolynomial (Fin 2) R) := by
  have hdet := det_coefficientMatrix_basisFun R 2
  rw [Matrix.det_fin_two] at hdet
  rw [Comodule.mem_fixedSubcomodule, map_sub, Comodule.tensor_coact, Comodule.tensorCoact_tmul,
    Comodule.tensorCoact_tmul]
  simp only [Comodule.polynomial_coact_apply, Comodule.polynomialCoact_X, Fin.sum_univ_two,
    ← Comodule.coefficientMatrix_apply, TensorProduct.tmul_add, TensorProduct.add_tmul, map_add,
    Comodule.tensorCombine_tmul_tmul]
  rw [antipode_coefficientMatrix_zero_zero, antipode_coefficientMatrix_zero_one,
    antipode_coefficientMatrix_one_zero, antipode_coefficientMatrix_one_one, ← hdet]
  -- Name the four entries of the generic matrix; the claim is then an identity of tensors.
  generalize Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2)
    (Pi.basisFun R (Fin 2)) 0 0 = a
  generalize Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2)
    (Pi.basisFun R (Fin 2)) 0 1 = b
  generalize Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2)
    (Pi.basisFun R (Fin 2)) 1 0 = c
  generalize Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2)
    (Pi.basisFun R (Fin 2)) 1 1 = e
  simp only [TensorProduct.tmul_sub, TensorProduct.tmul_neg, TensorProduct.sub_tmul, mul_neg,
    neg_mul, neg_neg, mul_comm e a, mul_comm e c, mul_comm c b, mul_comm b a]
  abel

/-- **The powers of the determinant are invariants of `SL₂`.** The tensor `(x ⊗ y - y ⊗ x)ᵈ` is
fixed by the diagonal coaction of `SL₂` on `R[x, y] ⊗ R[x, y]`: the invariants of a comodule
algebra form a subalgebra. -/
theorem X_zero_tmul_X_one_sub_pow_mem_fixedSubcomodule (d : ℕ) :
    ((X 0 : MvPolynomial (Fin 2) R) ⊗ₜ[R] (X 1 : MvPolynomial (Fin 2) R) - X 1 ⊗ₜ[R] X 0) ^ d ∈
      Comodule.fixedSubcomodule R (coordinateHopfAlgebra R 2)
        (MvPolynomial (Fin 2) R ⊗[R] MvPolynomial (Fin 2) R) := by
  let _ := polynomialComoduleAlgebra R 2
  let _ := ComoduleAlgebra.tensor R (coordinateHopfAlgebra R 2) (MvPolynomial (Fin 2) R)
    (MvPolynomial (Fin 2) R)
  exact Comodule.mem_fixedSubcomodule.mpr (ComoduleAlgebra.mem_coinvariants.mp
    (pow_mem (ComoduleAlgebra.mem_coinvariants.mpr
      (Comodule.mem_fixedSubcomodule.mp (X_zero_tmul_X_one_sub_mem_fixedSubcomodule R))) d))

variable (d : ℕ)

/-! ### The invariant tensor of the binary forms -/

/-- **The invariant tensor of the binary forms of degree `d`**: the tensor
`∑ i ≤ d, (-1)ⁱ (d choose i) xᵈ⁻ⁱ yⁱ ⊗ xⁱ yᵈ⁻ⁱ` of `R_d ⊗ R_d`. In `R[x, y] ⊗ R[x, y]` it is the
`d`-th power of the determinant `x ⊗ y - y ⊗ x`
(`TauCeti.SpecialLinear.tensorMap_subtype_binaryFormsInvariantTensor`). -/
noncomputable def binaryFormsInvariantTensor : binaryForms R d ⊗[R] binaryForms R d :=
  ∑ i ∈ Finset.range (d + 1), ((-1) ^ i * (d.choose i : R)) •
    (binaryFormsMonomial R d i ⊗ₜ[R] binaryFormsMonomial R d (d - i))

/-- The invariant tensor of the binary forms of degree `d` is the sum
`∑ i ≤ d, (-1)ⁱ (d choose i) xᵈ⁻ⁱ yⁱ ⊗ xⁱ yᵈ⁻ⁱ`. -/
theorem binaryFormsInvariantTensor_def :
    binaryFormsInvariantTensor R d = ∑ i ∈ Finset.range (d + 1),
      ((-1) ^ i * (d.choose i : R)) •
        (binaryFormsMonomial R d i ⊗ₜ[R] binaryFormsMonomial R d (d - i)) :=
  (rfl)

/-- **The invariant tensor is a power of the determinant.** In `R[x, y] ⊗ R[x, y]` the invariant
tensor of the binary forms of degree `d` is `(x ⊗ y - y ⊗ x)ᵈ`, by the binomial theorem. -/
theorem tensorMap_subtype_binaryFormsInvariantTensor :
    Comodule.Hom.tensorMap (Subcomodule.subtype (binaryForms R d))
        (Subcomodule.subtype (binaryForms R d)) (binaryFormsInvariantTensor R d) =
      ((X 0 : MvPolynomial (Fin 2) R) ⊗ₜ[R] (X 1 : MvPolynomial (Fin 2) R) -
        X 1 ⊗ₜ[R] X 0) ^ d := by
  rw [← neg_add_eq_sub, add_pow, binaryFormsInvariantTensor_def, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h : ((X 0 ^ (d - i) * X 1 ^ i : MvPolynomial (Fin 2) R) ⊗ₜ[R]
      (X 0 ^ i * X 1 ^ (d - i) : MvPolynomial (Fin 2) R)) =
      (X 1 ⊗ₜ[R] X 0) ^ i * (X 0 ⊗ₜ[R] X 1) ^ (d - i) := by
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_mul_tmul, mul_comm (X 1 ^ i)]
  rw [map_smul, Comodule.Hom.tensorMap_tmul, Subcomodule.subtype_apply, Subcomodule.subtype_apply,
    coe_binaryFormsMonomial, coe_binaryFormsMonomial, polynomialMonomial_of_le hi',
    polynomialMonomial_of_le (Nat.sub_le d i), Nat.sub_sub_self hi', h]
  refine (Algebra.smul_def (A := MvPolynomial (Fin 2) R ⊗[R] MvPolynomial (Fin 2) R) _ _).trans ?_
  rw [map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

end CommRing

section Field

variable (k : Type u) [Field k] (d : ℕ)

/-- **The invariant tensor is invariant.** The invariant tensor of the binary forms of degree `d`
is fixed by the diagonal coaction of `SL₂` on `R_d ⊗ R_d`. -/
theorem binaryFormsInvariantTensor_mem_fixedSubcomodule :
    binaryFormsInvariantTensor k d ∈ Comodule.fixedSubcomodule k (coordinateHopfAlgebra k 2)
      (binaryForms k d ⊗[k] binaryForms k d) := by
  refine (Comodule.Hom.mem_fixedSubcomodule_iff_of_injective
    (Comodule.Hom.tensorMap (Subcomodule.subtype (binaryForms k d))
      (Subcomodule.subtype (binaryForms k d)))
    (TensorProduct.map_injective_of_flat_flat _ _ (Subcomodule.subtype_injective _)
      (Subcomodule.subtype_injective _)) _).mp ?_
  rw [tensorMap_subtype_binaryFormsInvariantTensor]
  exact X_zero_tmul_X_one_sub_pow_mem_fixedSubcomodule k d

end Field

end TauCeti.SpecialLinear
