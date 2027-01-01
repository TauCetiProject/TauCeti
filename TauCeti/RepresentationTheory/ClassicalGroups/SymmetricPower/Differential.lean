/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Polynomial
public import TauCeti.RingTheory.MvPolynomial.PolynomialOperator
import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Analytic

/-!
# The differential of a symmetric power of the standard representation

On the forms of degree `d` in `n` variables, the model `TauCeti.symPowerRepEquivPolynomialRep` of
`Symᵈ(ℂⁿ)`, a matrix `g ∈ GLₙ(ℂ)` acts by the substitution `X j ↦ ∑ᵢ gᵢⱼ X i`. Its differential is
therefore the action of `𝔤𝔩ₙ(ℂ)` by derivations in which the matrix unit `Eᵢⱼ` acts by `X i ∂ⱼ`
(`TauCeti.polynomialOperator`).

## Main results

* `TauCeti.hasDerivAt_coeff_polynomialAction`: each coefficient of the substitution by `1 + cX` has
  derivative at `c = 0` that of `∑ᵢⱼ Xᵢⱼ X i ∂ⱼ`.
* `TauCeti.coe_symPowerRepEquivPolynomialRep_differential`: a matrix `X` acts on the forms of degree
  `d` through the differential of `Symᵈ(ℂⁿ)` by `∑ᵢⱼ Xᵢⱼ X i ∂ⱼ`.
* `TauCeti.coe_symPowerRepEquivPolynomialRep_differential_single`: the matrix unit `Eᵢⱼ` acts by
  `X i ∂ⱼ`.
-/

public section

open MvPolynomial Matrix
open scoped TensorProduct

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

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n d : ℕ}

/-- **The differential of `Symᵈ(ℂⁿ)` on forms**: in the polynomial model, a matrix `X` acts through
the differential of the `d`-th symmetric power of the standard representation by the derivation
`∑ᵢⱼ Xᵢⱼ X i ∂ⱼ`. -/
theorem coe_symPowerRepEquivPolynomialRep_differential (h : IsRationalRep (symPowerRep ℂ n d))
    (X : Matrix (Fin n) (Fin n) ℂ) (x : Sym[ℂ]^d(Fin n → ℂ)) :
    (symPowerRepEquivPolynomialRep ℂ n d (h.differential X x) : MvPolynomial (Fin n) ℂ) =
      ∑ i, ∑ j, X i j •
        polynomialOperator ℂ i j
          (symPowerRepEquivPolynomialRep ℂ n d x : MvPolynomial (Fin n) ℂ) := by
  ext s
  refine h.apply_differential_eq_of_hasDerivAt
    (lcoeff ℂ s ∘ₗ (homogeneousSubmodule (Fin n) ℂ d).subtype ∘ₗ
      (symPowerRepEquivPolynomialRep ℂ n d).toLinearEquiv.toLinearMap) x (fun c g hg ↦ ?_)
    (hasDerivAt_coeff_polynomialAction X _ s)
  rw [← hg, ← coe_symPowerRepEquivPolynomialRep_symPowerRep]
  simp only [LinearMap.comp_apply, lcoeff_apply, Submodule.subtype_apply]
  -- What remains is the coercion of an equivalence of representations to a linear map.
  rfl

/-- **The matrix unit `Eᵢⱼ` acts on forms by `X i ∂ⱼ`** through the differential of the `d`-th
symmetric power of the standard representation. -/
@[simp]
theorem coe_symPowerRepEquivPolynomialRep_differential_single
    (h : IsRationalRep (symPowerRep ℂ n d)) (i j : Fin n) (x : Sym[ℂ]^d(Fin n → ℂ)) :
    (symPowerRepEquivPolynomialRep ℂ n d (h.differential (Matrix.single i j 1) x) :
        MvPolynomial (Fin n) ℂ) =
      polynomialOperator ℂ i j
        (symPowerRepEquivPolynomialRep ℂ n d x : MvPolynomial (Fin n) ℂ) := by
  rw [coe_symPowerRepEquivPolynomialRep_differential, Finset.sum_eq_single i,
    Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Matrix.single_apply_of_col_ne _ _ hk.symm]
  · simp
  · intro k _ hk
    simp [Matrix.single_apply_of_row_ne hk.symm]
  · simp

end TauCeti
