/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
public import TauCeti.RingTheory.MvPolynomial.PolynomialOperator
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The derivative of the substitution of standard vectors

A square matrix `g` acts on polynomials by the substitution `TauCeti.polynomialAction g`, sending
`X j` to `∑ᵢ gᵢⱼ X i`. This file differentiates the substitution by `1 + cX` at `c = 0`: the
derivative is the derivation `∑ᵢⱼ Xᵢⱼ X i ∂ⱼ`, a combination of the operators
`TauCeti.polynomialOperator`.

## Main results

* `TauCeti.hasDerivAt_coeff_polynomialAction`: each coefficient of the substitution by `1 + cX` has
  derivative at `c = 0` that of `∑ᵢⱼ Xᵢⱼ X i ∂ⱼ`.
-/

public section

open MvPolynomial

namespace TauCeti

/-- **The derivative of the substitution of standard vectors**: each coefficient of the image of `p`
under the substitution by `1 + cX` has, at `c = 0`, the derivative given by the derivation
`∑ᵢⱼ Xᵢⱼ X i ∂ⱼ`. -/
theorem hasDerivAt_coeff_polynomialAction {σ 𝕜 : Type*} [Fintype σ] [DecidableEq σ]
    [NontriviallyNormedField 𝕜] (X : Matrix σ σ 𝕜) (p : MvPolynomial σ 𝕜) (s : σ →₀ ℕ) :
    HasDerivAt (fun c : 𝕜 ↦ (polynomialAction (1 + c • X) p).coeff s)
      ((∑ i, ∑ j, X i j • polynomialOperator 𝕜 i j p).coeff s) 0 := by
  classical
  induction p using MvPolynomial.induction_on generalizing s with
  | C r => simpa using hasDerivAt_const (0 : 𝕜) ((C r : MvPolynomial σ 𝕜).coeff s)
  | add p q hp hq => simpa [Finset.sum_add_distrib] using (hp s).fun_add (hq s)
  | mul_X p k hp =>
    have hX (t : σ →₀ ℕ) : HasDerivAt
        (fun c : 𝕜 ↦ (polynomialAction (1 + c • X) (MvPolynomial.X k)).coeff t)
        ((∑ i, ∑ j, X i j • polynomialOperator 𝕜 i j (MvPolynomial.X k)).coeff t) 0 := by
      simp only [polynomialAction_X, polynomialOperator_X, coeff_sum, coeff_C_mul, smul_ite,
        smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, AddMonoidAlgebra.coeff_smul,
        smul_eq_mul, Matrix.add_apply, Matrix.smul_apply]
      refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.mul_const ?_ _
      simpa using ((hasDerivAt_id (0 : 𝕜)).mul_const (X i k)).const_add ((1 : Matrix σ σ 𝕜) i k)
    have hmul : ∑ i, ∑ j, X i j • polynomialOperator 𝕜 i j (p * MvPolynomial.X k) =
        (∑ i, ∑ j, X i j • polynomialOperator 𝕜 i j p) * MvPolynomial.X k +
          p * ∑ i, ∑ j, X i j • polynomialOperator 𝕜 i j (MvPolynomial.X k) := by
      simp only [polynomialOperator_mul, smul_add, Finset.sum_add_distrib, Finset.sum_mul,
        Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    have h := HasDerivAt.fun_sum (u := Finset.antidiagonal s)
      fun (t : (σ →₀ ℕ) × (σ →₀ ℕ)) _ ↦ (hp t.1).mul (hX t.2)
    simp only [map_mul, coeff_mul]
    rw [hmul, AddMonoidAlgebra.coeff_add, _root_.add_apply, coeff_mul, coeff_mul,
      ← Finset.sum_add_distrib]
    simpa using h

end TauCeti
