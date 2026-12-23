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
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Enumeration
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.Exponential.ContDiff
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion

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
`Z`, and `e₀` the first basis vector. If `z` is a root, then `(1, z, …, z^(n-1))` is a left
eigenvector of `C`, so `∑ₖ z^k (exp (c C) e₀)ₖ = exp (c z)`. In other words, the vector
`exp (c C) e₀` lists the coefficients of a polynomial of degree less than `n` that interpolates
`z ↦ exp (c z)` at the roots. The quotient is the determinant of the matrix whose columns are these
vectors for `c = a₁, …, aₙ`.

`TauCeti.monicAlternantQuotient` is the analogous construction with powers `z ^ lᵢ` in place of the
exponentials `exp (aᵢ z)`; it is a polynomial in the coefficients.

## Main definitions

* `Matrix.expAlternantQuotient`: the exponential alternant quotient at a square matrix.

## Main results

* `Matrix.det_vandermonde_mul_expAlternantQuotient`: the bialternant formula.
* `Matrix.expAlternantQuotient_congr_charpoly`: the quotient depends only on the characteristic
  polynomial of the matrix.
* `Matrix.differentiable_expAlternantQuotient`: the quotient is differentiable in the entries of the
  matrix, so it is entire over `ℂ`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, second edition, Oxford University
  Press (1995), §I.3, for quotients of alternants.
-/

public section

noncomputable section

open Matrix Polynomial

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The companion matrix of the characteristic polynomial of `Z`, indexed by `Fin n`. -/
private def charpolyCompanion (Z : Matrix (Fin n) (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  Z.charpoly.companion.reindex (finCongr (by simp [charpoly_natDegree_eq_dim]))
    (finCongr (by simp [charpoly_natDegree_eq_dim]))

/-- The entries of the companion matrix, in terms of the characteristic polynomial. -/
private theorem charpolyCompanion_apply (Z : Matrix (Fin n) (Fin n) 𝕜) (i j : Fin n) :
    charpolyCompanion Z i j =
      if (i : ℕ) = j + 1 then 1 else if (j : ℕ) + 1 = n then -Z.charpoly.coeff i else 0 := by
  simp [charpolyCompanion, charpoly_natDegree_eq_dim]

/-- The powers of a characteristic root form a left eigenvector of the companion matrix. -/
private theorem pow_vecMul_charpolyCompanion {Z : Matrix (Fin n) (Fin n) 𝕜} {z : 𝕜}
    (hz : Z.charpoly.eval z = 0) :
    (fun i : Fin n ↦ z ^ (i : ℕ)) ᵥ* charpolyCompanion Z = z • fun i : Fin n ↦ z ^ (i : ℕ) := by
  have hn : Z.charpoly.natDegree = n := by simp [charpoly_natDegree_eq_dim]
  ext j
  have h := congrFun (vecMul_companion_of_isRoot Z.charpoly_monic hz) ((finCongr hn).symm j)
  simp only [vecMul, dotProduct, Pi.smul_apply, charpolyCompanion, reindex_apply,
    submatrix_apply] at h ⊢
  rw [← (finCongr hn).sum_comp]
  simpa using h

/-- The **exponential alternant quotient** at an `n × n` matrix `Z` with parameters `a₁, …, aₙ`: the
determinant of the matrix whose `i`-th column is `exp (aᵢ C) e₀`, for `C` the companion matrix of
the characteristic polynomial of `Z`. If `Z` has distinct eigenvalues `bⱼ`, it is
`det [exp (aᵢ bⱼ)] / det (vandermonde b)`; see `Matrix.det_vandermonde_mul_expAlternantQuotient`. -/
def expAlternantQuotient (a : Fin n → 𝕜) (Z : Matrix (Fin n) (Fin n) 𝕜) : 𝕜 :=
  det (of fun k i : Fin n ↦
    (NormedSpace.exp (a i • charpolyCompanion Z) *ᵥ fun l ↦ if (l : ℕ) = 0 then 1 else 0) k)

/-- The exponential alternant quotient depends only on the characteristic polynomial. -/
theorem expAlternantQuotient_congr_charpoly (a : Fin n → 𝕜) {Z W : Matrix (Fin n) (Fin n) 𝕜}
    (h : Z.charpoly = W.charpoly) : expAlternantQuotient a Z = expAlternantQuotient a W := by
  have hC : charpolyCompanion Z = charpolyCompanion W := by
    ext i j
    simp [charpolyCompanion_apply, h]
  rw [expAlternantQuotient, expAlternantQuotient, hC]

/-- At a root `z` of the characteristic polynomial, the polynomial with coefficients
`exp (c C) e₀` takes the value `exp (c z)`. -/
private theorem sum_pow_mul_exp_smul_charpolyCompanion {Z : Matrix (Fin n) (Fin n) 𝕜} {z : 𝕜}
    (hz : Z.charpoly.eval z = 0) (hn : n ≠ 0) (c : 𝕜) :
    ∑ k : Fin n, z ^ (k : ℕ) * (NormedSpace.exp (c • charpolyCompanion Z) *ᵥ
      fun l ↦ if (l : ℕ) = 0 then 1 else 0) k = NormedSpace.exp (c * z) := by
  have : NeZero n := ⟨hn⟩
  let v : Fin n → 𝕜 := fun i ↦ z ^ (i : ℕ)
  have hv : (c • charpolyCompanion Z)ᵀ *ᵥ v = (c * z) • v := by
    rw [mulVec_transpose, vecMul_smul, pow_vecMul_charpolyCompanion hz, smul_smul]
  have hexp : v ᵥ* NormedSpace.exp (c • charpolyCompanion Z) = NormedSpace.exp (c * z) • v := by
    rw [← mulVec_transpose, ← exp_transpose, exp_mulVec_of_mulVec_eq_smul hv]
  have he : (fun l : Fin n ↦ if (l : ℕ) = 0 then (1 : 𝕜) else 0) = Pi.single 0 1 := by
    refine funext fun l ↦ ?_
    simp only [Pi.single_apply, Fin.val_eq_zero_iff]
  calc _ = v ⬝ᵥ (NormedSpace.exp (c • charpolyCompanion Z) *ᵥ Pi.single 0 1) := by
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
  rw [expAlternantQuotient, ← det_mul, ← det_transpose (of fun i j ↦ NormedSpace.exp _)]
  congr 1
  ext j i
  simpa only [transpose_apply, Matrix.mul_apply, vandermonde_apply, of_apply] using
    sum_pow_mul_exp_smul_charpolyCompanion (hb.eval_charpoly j) i.pos.ne' (a i)

open scoped Matrix.Norms.Elementwise in
/-- The exponential alternant quotient is differentiable along every family of matrices with
differentiable entries. -/
theorem differentiable_expAlternantQuotient (a : Fin n → 𝕜) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] {Z : V → Matrix (Fin n) (Fin n) 𝕜}
    (hZ : ∀ i j, Differentiable 𝕜 fun v ↦ Z v i j) :
    Differentiable 𝕜 fun v ↦ expAlternantQuotient a (Z v) := by
  have hcoeff (k : ℕ) : Differentiable 𝕜 fun v ↦ (Z v).charpoly.coeff k := by
    have hp : Differentiable 𝕜 fun x : Fin n × Fin n → 𝕜 ↦
        MvPolynomial.eval x ((charpoly.univ 𝕜 (Fin n)).coeff k) := fun x ↦
      (AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id 𝕜 (Fin n × Fin n → 𝕜))
        ((charpoly.univ 𝕜 (Fin n)).coeff k) x (Set.mem_univ x)).differentiableAt
    have h := hp.comp (differentiable_pi.2 fun p : Fin n × Fin n ↦ hZ p.1 p.2)
    rwa [show (fun v ↦ (Z v).charpoly.coeff k) = _ from funext fun v ↦
      (charpoly.univ_coeff_eval₂Hom (Fin n) (RingHom.id 𝕜) (fun p ↦ Z v p.1 p.2) k).symm]
  have hC : Differentiable 𝕜 fun v ↦ charpolyCompanion (Z v) := by
    refine differentiable_pi'' fun i ↦ differentiable_pi'' fun j ↦ ?_
    simp only [charpolyCompanion_apply]
    split_ifs <;> fun_prop
  have hE (i k l : Fin n) : Differentiable 𝕜 fun v ↦
      NormedSpace.exp (a i • charpolyCompanion (Z v)) k l := by
    have h := (TauCeti.contDiff_matrix_exp (𝕜 := 𝕜) (R := 𝕜) (k := 1)).differentiable one_ne_zero
      |>.comp (hC.const_smul (a i))
    exact fun v ↦ differentiableAt_pi.1 (differentiableAt_pi.1 (h v) k) l
  refine differentiable_det.comp (differentiable_pi'' fun k ↦ differentiable_pi'' fun i ↦ ?_)
  simp only [of_apply, mulVec, dotProduct]
  exact .fun_sum fun l _ ↦ (hE i k l).mul_const _

end Matrix
