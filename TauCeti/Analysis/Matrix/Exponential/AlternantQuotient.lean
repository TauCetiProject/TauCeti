/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Enumeration
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.Exponential.ContDiff
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Exponential alternant quotients

For distinct `b₁, …, bₙ` the quotient of alternants

`det [exp (aᵢ bⱼ)] / det [bᵢ ^ j]`

is symmetric in the `bⱼ`, so it is a function of the monic polynomial `∏ⱼ (X - bⱼ)`. This file
extends it to an entire function of the coefficients of that polynomial, read as a function of a
square matrix `Z` through its characteristic polynomial. The value at a matrix with eigenvalues
`b₁, …, bₙ`, repeated or not, satisfies the **bialternant formula**

`det (vandermonde b) * expAlternantQuotient a Z = det [exp (aᵢ bⱼ)]`.

The definition avoids division. Let `C` be the companion matrix of the characteristic polynomial of
`Z` (`Matrix.charpolyCompanion`), and `e₀` the first basis vector. If `z` is a root, then
`(1, z, …, z^(n-1))` is a left eigenvector of `C`, so `∑ₖ z^k (exp (c C) e₀)ₖ = exp (c z)`. In other
words, the vector `exp (c C) e₀` lists the coefficients of a polynomial of degree less than `n` that
interpolates `z ↦ exp (c z)` at the roots. The quotient is the determinant of the matrix whose
columns are these vectors for `c = a₁, …, aₙ`.

`TauCeti.monicAlternantQuotient` is the analogous construction with powers `z ^ lᵢ` in place of the
exponentials `exp (aᵢ z)`; it is a polynomial in the coefficients.

## Main definitions

* `Matrix.expAlternantQuotient`: the exponential alternant quotient at a square matrix;
  `Matrix.expAlternantQuotient_def` is its defining formula.

## Main results

* `Matrix.det_vandermonde_mul_expAlternantQuotient`: the bialternant formula.
* `Matrix.expAlternantQuotient_congr_charpoly`: the quotient depends only on the characteristic
  polynomial of the matrix.
* `Matrix.differentiable_expAlternantQuotient`: the quotient is differentiable in the entries of the
  matrix, so it is entire over `ℂ`; `Matrix.continuous_expAlternantQuotient`: it is continuous.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, second edition, Oxford University
  Press (1995), §I.3, for quotients of alternants.
-/

public section

noncomputable section

open Matrix Polynomial

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The **exponential alternant quotient** at an `n × n` matrix `Z` with parameters `a₁, …, aₙ`: the
determinant of the matrix whose `i`-th column is `exp (aᵢ C) e₀`, for `C` the companion matrix of
the characteristic polynomial of `Z`. If `Z` has distinct eigenvalues `bⱼ`, it is
`det [exp (aᵢ bⱼ)] / det (vandermonde b)`; see `Matrix.det_vandermonde_mul_expAlternantQuotient`. -/
def expAlternantQuotient (a : Fin n → 𝕜) (Z : Matrix (Fin n) (Fin n) 𝕜) : 𝕜 :=
  det (of fun k i : Fin n ↦
    (NormedSpace.exp (a i • Z.charpolyCompanion) *ᵥ fun l ↦ if (l : ℕ) = 0 then 1 else 0) k)

/-- The defining formula of the exponential alternant quotient. -/
theorem expAlternantQuotient_def (a : Fin n → 𝕜) (Z : Matrix (Fin n) (Fin n) 𝕜) :
    expAlternantQuotient a Z = det (of fun k i : Fin n ↦
      (NormedSpace.exp (a i • Z.charpolyCompanion) *ᵥ fun l ↦ if (l : ℕ) = 0 then 1 else 0) k) :=
  (rfl)

/-- The exponential alternant quotient depends only on the characteristic polynomial. -/
theorem expAlternantQuotient_congr_charpoly (a : Fin n → 𝕜) {Z W : Matrix (Fin n) (Fin n) 𝕜}
    (h : Z.charpoly = W.charpoly) : expAlternantQuotient a Z = expAlternantQuotient a W := by
  rw [expAlternantQuotient_def, expAlternantQuotient_def, charpolyCompanion_congr h]

/-- At a root `z` of the characteristic polynomial, the polynomial with coefficients
`exp (c C) e₀` takes the value `exp (c z)`. -/
private theorem sum_pow_mul_exp_smul_charpolyCompanion {Z : Matrix (Fin n) (Fin n) 𝕜} {z : 𝕜}
    (hz : Z.charpoly.IsRoot z) (c : 𝕜) :
    ∑ k : Fin n, z ^ (k : ℕ) * (NormedSpace.exp (c • Z.charpolyCompanion) *ᵥ
      fun l ↦ if (l : ℕ) = 0 then 1 else 0) k = NormedSpace.exp (c * z) := by
  have : NeZero n := ⟨by rintro rfl; simp at hz⟩
  let v : Fin n → 𝕜 := fun i ↦ z ^ (i : ℕ)
  have hv : (c • Z.charpolyCompanion)ᵀ *ᵥ v = (c * z) • v := by
    rw [mulVec_transpose, vecMul_smul, vecMul_charpolyCompanion_of_isRoot hz, smul_smul]
  have hexp : v ᵥ* NormedSpace.exp (c • Z.charpolyCompanion) = NormedSpace.exp (c * z) • v := by
    rw [← mulVec_transpose, ← exp_transpose, exp_mulVec_of_mulVec_eq_smul hv]
  have he : (fun l : Fin n ↦ if (l : ℕ) = 0 then (1 : 𝕜) else 0) = Pi.single 0 1 := by
    refine funext fun l ↦ ?_
    simp only [Pi.single_apply, Fin.val_eq_zero_iff]
  calc _ = v ⬝ᵥ (NormedSpace.exp (c • Z.charpolyCompanion) *ᵥ Pi.single 0 1) := by
        rw [he, dotProduct]
    _ = NormedSpace.exp (c * z) := by
        rw [dotProduct_mulVec, hexp, dotProduct_single_one]
        simp [v]

/-- **The bialternant formula** for the exponential alternant quotient: if `b` enumerates the
eigenvalues of `Z`, then `det (vandermonde b)` times the quotient at `Z` is `det [exp (aᵢ bⱼ)]`. -/
theorem det_vandermonde_mul_expAlternantQuotient (a : Fin n → 𝕜) {Z : Matrix (Fin n) (Fin n) 𝕜}
    {b : Fin n → 𝕜} (hb : Z.IsEigenvalueEnumeration b) :
    (vandermonde b).det * expAlternantQuotient a Z =
      det (of fun i j ↦ NormedSpace.exp (a i * b j)) := by
  rw [expAlternantQuotient_def, ← det_mul, ← det_transpose (of fun i j ↦ NormedSpace.exp _)]
  congr 1
  ext j i
  simpa only [transpose_apply, Matrix.mul_apply, vandermonde_apply, of_apply] using
    sum_pow_mul_exp_smul_charpolyCompanion (hb.eval_charpoly j) (a i)

open scoped Matrix.Norms.Elementwise in
/-- The exponential alternant quotient is differentiable along every family of matrices with
differentiable entries. -/
theorem differentiable_expAlternantQuotient (a : Fin n → 𝕜) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] {Z : V → Matrix (Fin n) (Fin n) 𝕜}
    (hZ : ∀ i j, Differentiable 𝕜 fun v ↦ Z v i j) :
    Differentiable 𝕜 fun v ↦ expAlternantQuotient a (Z v) := by
  have hcoeff := differentiable_charpoly_coeff hZ
  have hC : Differentiable 𝕜 fun v ↦ (Z v).charpolyCompanion := by
    refine differentiable_pi'' fun i ↦ differentiable_pi'' fun j ↦ ?_
    simp only [charpolyCompanion_apply]
    split_ifs <;> fun_prop
  have hE (i k l : Fin n) : Differentiable 𝕜 fun v ↦
      NormedSpace.exp (a i • (Z v).charpolyCompanion) k l := by
    have h := (TauCeti.contDiff_matrix_exp (𝕜 := 𝕜) (R := 𝕜) (k := 1)).differentiable one_ne_zero
      |>.comp (hC.const_smul (a i))
    exact fun v ↦ differentiableAt_pi.1 (differentiableAt_pi.1 (h v) k) l
  refine differentiable_det.comp (differentiable_pi'' fun k ↦ differentiable_pi'' fun i ↦ ?_)
  simp only [of_apply, mulVec, dotProduct]
  exact .fun_sum fun l _ ↦ (hE i k l).mul_const _

/-- The exponential alternant quotient is a continuous function of the matrix. -/
@[fun_prop]
theorem continuous_expAlternantQuotient (a : Fin n → 𝕜) : Continuous (expAlternantQuotient a) :=
  (differentiable_expAlternantQuotient a (V := Fin n → Fin n → 𝕜) (Z := of)
    fun i j ↦ by simp only [of_apply]; fun_prop).continuous

end Matrix
