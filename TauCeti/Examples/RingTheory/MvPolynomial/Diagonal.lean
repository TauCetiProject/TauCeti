/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import TauCeti.RingTheory.MvPolynomial.Diagonal

/-!
# The diagonal of a polynomial algebra: small cases

In no variables the multiplication map of the enveloping algebra is injective, and in one variable
`X ⊗ 1 - 1 ⊗ op X` is a nonzerodivisor. Smoothness matters: for the dual numbers `R[ε]` over a
nonzero ring the element `ε ⊗ 1 - 1 ⊗ op ε` is a zero divisor, since its product with the nonzero
element `ε ⊗ 1 + 1 ⊗ op ε` is `ε² ⊗ 1 - 1 ⊗ op ε² = 0`.
-/

public section

open MulOpposite TensorProduct

namespace TauCeti.Examples.PolynomialDiagonal

variable (R : Type*) [CommRing R]

/-- In no variables, the kernel of the multiplication map is zero. -/
example : RingHom.ker (Algebra.TensorProduct.lmulOp R (MvPolynomial (Fin 0) R) :
    MvPolynomial (Fin 0) R ⊗[R] (MvPolynomial (Fin 0) R)ᵐᵒᵖ →+* MvPolynomial (Fin 0) R) = ⊥ := by
  simp [MvPolynomial.ker_lmulOp_eq_span]

/-- In one variable, `X ⊗ 1 - 1 ⊗ op X` is a nonzerodivisor. -/
example : IsSMulRegular (MvPolynomial (Fin 1) R ⊗[R] (MvPolynomial (Fin 1) R)ᵐᵒᵖ)
    (MvPolynomial.X 0 ⊗ₜ[R] 1 - 1 ⊗ₜ[R] op (MvPolynomial.X 0) :
      MvPolynomial (Fin 1) R ⊗[R] (MvPolynomial (Fin 1) R)ᵐᵒᵖ) := by
  have h := MvPolynomial.isWeaklyRegular_ofFn_X_tmul_one_sub_one_tmul_op_X R 1
  rw [List.ofFn_succ, RingTheory.Sequence.isWeaklyRegular_cons_iff] at h
  exact h.1

/-- For an element `x` of square zero in a commutative algebra, the product of `x ⊗ 1 - 1 ⊗ op x`
and `x ⊗ 1 + 1 ⊗ op x` vanishes. -/
theorem sub_mul_add_eq_zero {S : Type*} [CommRing S] [Algebra R S] {x : S} (hx : x * x = 0) :
    (x ⊗ₜ[R] 1 - 1 ⊗ₜ[R] op x : S ⊗[R] Sᵐᵒᵖ) * (x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] op x) = 0 := by
  simp [sub_mul, mul_add, ← op_mul, hx]

/-- For the dual numbers, the product of `ε ⊗ 1 - 1 ⊗ op ε` and `ε ⊗ 1 + 1 ⊗ op ε` vanishes. -/
example : (DualNumber.eps ⊗ₜ[R] 1 - 1 ⊗ₜ[R] op DualNumber.eps :
      DualNumber R ⊗[R] (DualNumber R)ᵐᵒᵖ) *
    (DualNumber.eps ⊗ₜ[R] 1 + 1 ⊗ₜ[R] op DualNumber.eps) = 0 :=
  sub_mul_add_eq_zero R DualNumber.eps_mul_eps

/-- For the dual numbers over a nonzero ring, `ε ⊗ 1 + 1 ⊗ op ε` is not zero. -/
theorem eps_add_ne_zero [Nontrivial R] :
    (DualNumber.eps ⊗ₜ[R] 1 + 1 ⊗ₜ[R] op DualNumber.eps :
        DualNumber R ⊗[R] (DualNumber R)ᵐᵒᵖ) ≠ 0 := fun h ↦ by
  -- Apply `a ⊗ op b ↦ b₀ a`, where `b₀` is the constant term of `b`.
  have h' := congrArg ((TensorProduct.rid R (DualNumber R)).toLinearMap ∘ₗ
    LinearMap.lTensor (DualNumber R)
      ((TrivSqZeroExt.fstHom R R R).toLinearMap ∘ₗ (opLinearEquiv R).symm.toLinearMap)) h
  have h'' := congrArg TrivSqZeroExt.snd h'
  simp at h''

end TauCeti.Examples.PolynomialDiagonal
