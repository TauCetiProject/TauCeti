/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.GL2Coefficient.Basis
import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.MatrixCoefficient
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential

/-!
# The action of `𝔤𝔩₂(ℂ)` on the coefficients `V_(a,b)`

Let `a ≥ b` be integers and `d = a - b`. The differential of `V_(a,b) = Sym^d(Std) ⊗ det^b`
(`TauCeti.gl2CoefficientRep ℂ a b`) acts on the monomial basis `eᵢ = x^i y^{d-i} ⊗ 1`
(`TauCeti.gl2CoefficientBasis`) by the ladder formulas

`E₁₂ eᵢ = (d - i) eᵢ₊₁`, `E₂₁ eᵢ = i eᵢ₋₁`,

with zero endpoints, and the identity matrix acts by the scalar `a + b`.

## Main results

* `TauCeti.differential_single_zero_one_gl2CoefficientBasis`,
  `TauCeti.differential_single_one_zero_gl2CoefficientBasis`: the ladder formulas.
* `TauCeti.differential_one_gl2CoefficientRep`: the identity matrix acts by `a + b`.
-/

public section

open Matrix Module MvPolynomial
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {a b : ℤ}

/-- The off-diagonal matrix units act on `V_(a,b)` through the factor `Sym^{a-b}(Std)`. -/
private theorem differential_single_gl2CoefficientBasis
    (h : IsRationalRep (gl2CoefficientRep ℂ a b)) {p q : Fin 2} (hpq : p ≠ q)
    (i : Fin ((a - b).toNat + 1)) :
    h.differential (Matrix.single p q 1) (gl2CoefficientBasis ℂ a b i) =
      (isPolynomialRep_symPowerRep 2 (a - b).toNat).isRationalRep.differential
        (Matrix.single p q 1)
        ((Pi.basisFun ℂ (Fin 2)).symmetricPower _ ((symFinTwoEquiv _).symm i)) ⊗ₜ 1 := by
  have hdet : (isRationalRep_detPowerRep (n := 2) b).differential (Matrix.single p q 1) 1 = 0 :=
    IsRationalRep.differential_single_apply_eq_zero _ hpq fun c ↦ by simp
  rw [gl2CoefficientBasis_apply, IsRationalRep.differential_tprod_tmul
    (isPolynomialRep_symPowerRep 2 _).isRationalRep (isRationalRep_detPowerRep b), hdet,
    TensorProduct.tmul_zero, add_zero]

/-- **The raising operator on the monomial basis**: `E₁₂` sends `x^i y^{d-i} ⊗ 1` to
`(d - i) x^{i+1} y^{d-i-1} ⊗ 1`, where `d = a - b`. At `i = d` the coefficient vanishes. -/
theorem differential_single_zero_one_gl2CoefficientBasis
    (h : IsRationalRep (gl2CoefficientRep ℂ a b)) (i : Fin ((a - b).toNat + 1)) :
    h.differential (Matrix.single 0 1 1) (gl2CoefficientBasis ℂ a b i) =
      (((a - b).toNat - i : ℕ) : ℂ) • gl2CoefficientBasis ℂ a b (i + 1) := by
  rw [differential_single_gl2CoefficientBasis h (by decide), gl2CoefficientBasis_apply,
    TensorProduct.smul_tmul']
  congr 1
  apply EquivLike.injective (symPowerRepEquivPolynomialRep ℂ 2 (a - b).toNat)
  ext : 1
  rw [map_smul, Submodule.coe_smul, coe_symPowerRepEquivPolynomialRep_differential_single,
    coe_symPowerRepEquivPolynomialRep_basisFun_symFinTwoEquiv_symm,
    coe_symPowerRepEquivPolynomialRep_basisFun_symFinTwoEquiv_symm,
    polynomialOperator_zero_one_polynomialMonomial (Nat.sub_le _ _)]
  rcases i.is_le.eq_or_lt with hi | hi
  · simp [hi]
  · rw [Fin.val_add_one_of_lt (Fin.lt_def.2 hi), Nat.sub_sub]

/-- **The lowering operator on the monomial basis**: `E₂₁` sends `x^i y^{d-i} ⊗ 1` to
`i x^{i-1} y^{d-i+1} ⊗ 1`, where `d = a - b`. At `i = 0` the coefficient vanishes. -/
theorem differential_single_one_zero_gl2CoefficientBasis
    (h : IsRationalRep (gl2CoefficientRep ℂ a b)) (i : Fin ((a - b).toNat + 1)) :
    h.differential (Matrix.single 1 0 1) (gl2CoefficientBasis ℂ a b i) =
      ((i : ℕ) : ℂ) • gl2CoefficientBasis ℂ a b (i - 1) := by
  rw [differential_single_gl2CoefficientBasis h (by decide), gl2CoefficientBasis_apply,
    TensorProduct.smul_tmul']
  congr 1
  apply EquivLike.injective (symPowerRepEquivPolynomialRep ℂ 2 (a - b).toNat)
  ext : 1
  rw [map_smul, Submodule.coe_smul, coe_symPowerRepEquivPolynomialRep_differential_single,
    coe_symPowerRepEquivPolynomialRep_basisFun_symFinTwoEquiv_symm,
    coe_symPowerRepEquivPolynomialRep_basisFun_symFinTwoEquiv_symm,
    polynomialOperator_one_zero_polynomialMonomial, Nat.sub_sub_self i.is_le]
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · have hi' : (i : ℕ) ≠ 0 := Fin.val_ne_zero_iff.2 hi
    rw [Fin.val_sub_one_of_ne_zero hi, show (a - b).toNat - (i - 1 : ℕ) =
      (a - b).toNat - i + 1 by omega]

/-- **The identity matrix acts on `V_(a,b)` by the scalar `a + b`.** -/
theorem differential_one_gl2CoefficientRep (hab : b ≤ a)
    (h : IsRationalRep (gl2CoefficientRep ℂ a b)) (x : GL2CoefficientSpace ℂ a b) :
    h.differential 1 x = ((a : ℂ) + b) • x := by
  have hx : h.differential (W := GL2CoefficientSpace ℂ a b) 1 = ((a : ℂ) + b) • 1 := by
    refine Basis.ext (M := GL2CoefficientSpace ℂ a b) (gl2CoefficientBasis ℂ a b) fun i ↦ ?_
    rw [← Matrix.diagonal_one, h.differential_diagonal_apply_of_mem_weightSpace
      (gl2CoefficientBasis_mem_weightSpace hab i), LinearMap.smul_apply, one_apply_eq_self]
    congr 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  rw [hx, LinearMap.smul_apply, one_apply_eq_self]

end TauCeti
