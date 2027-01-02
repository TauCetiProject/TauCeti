/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Enumeration
public import TauCeti.Probability.RandomMatrices.CircularUnitary.OrbitalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.LinearAlgebra.Lagrange.Vandermonde
import TauCeti.LinearAlgebra.Matrix.Trace.Hermitian
import TauCeti.Probability.RandomMatrices.CircularUnitary.OrbitalIntegral.HarishChandraItzyksonZuber

/-!
# The rank-one Harish-Chandra–Itzykson–Zuber integral

Let `A` be an `(n + 1) × (n + 1)` complex matrix with eigenvalues `a₀, …, aₙ`, and let `B` have
the eigenvalues `b, 0, …, 0`, for instance a rank-one matrix `B = u vᵀ` with `b = u ⬝ᵥ v`. Then
the Harish-Chandra–Itzykson–Zuber integral over the unitary group with its Haar probability measure
is a divided difference of the exponential: for `t b ≠ 0` and distinct `aᵢ`,

`∫ exp (t tr (A U B U⋆)) dU = n! ∑ᵢ exp (t aᵢ b) / ((t b)ⁿ ∏_{j ≠ i} (aᵢ - aⱼ))`.

For a unit vector `u` and `B = u u⋆` the integrand is `exp (t ⟨U u, A U u⟩)`, so the integral is
the rank-one spherical integral studied by Guionnet and Maïda.

The general Harish-Chandra–Itzykson–Zuber formula divides by the Vandermonde determinant of the
eigenvalues of `B`, which vanishes here as soon as `n ≥ 2`. Instead, `Δ(a) I(A, B)` is a multiple
of the exponential alternant quotient at `B`
(`Matrix.det_vandermonde_mul_unitaryOrbitalIntegral`), which is evaluated at a matrix with
eigenvalues `b, 0, …, 0` by `Matrix.pow_mul_prod_factorial_mul_expAlternantQuotient`; the resulting
determinant is a divided difference by `Matrix.det_updateCol_vandermonde_last`.

## Main results

* `Matrix.pow_mul_det_vandermonde_mul_unitaryOrbitalIntegral`: the formula without division,
  `bⁿ Δ(a) I(A, B) = n! det V`, where `V` is the Vandermonde matrix of `a` with its last column
  replaced by `(exp (aᵢ b))ᵢ`. It holds for all `a` and `b`.
* `Matrix.integral_exp_mul_trace_eq_sum`: the rank-one formula as a sum, for `t b ≠ 0` and
  distinct eigenvalues of `A`.
* `Matrix.IsHermitian.integral_exp_mul_trace_eq_sum`: its real form for Hermitian matrices.
* `Matrix.integral_exp_mul_trace_vecMulVec_eq_sum`: the formula for the rank-one matrix `u vᵀ`.

## References

* Harish-Chandra, *Differential operators on a semisimple Lie algebra*, Amer. J. Math. 79 (1957),
  87–120.
* C. Itzykson and J.-B. Zuber, *The planar approximation. II*, J. Math. Phys. 21 (1980), 411–421.
* A. Guionnet and M. Maïda, *A Fourier view on the R-transform and related asymptotics of spherical
  integrals*, J. Funct. Anal. 222 (2005), 435–490.
-/

public section

noncomputable section

open Complex Finset MeasureTheory Polynomial TauCeti
open scoped Nat

namespace Matrix

variable {n : ℕ}

/-- **The rank-one Harish-Chandra–Itzykson–Zuber formula**, without division. If `a` enumerates the
eigenvalues of `A` and `B` has the eigenvalues `b, 0, …, 0`, then `bⁿ Δ(a) I(A, B)` is `n!` times
the determinant of the Vandermonde matrix of `a` with its last column `(aᵢ ⁿ)ᵢ` replaced by
`(exp (aᵢ b))ᵢ`. -/
theorem pow_mul_det_vandermonde_mul_unitaryOrbitalIntegral
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {a : Fin (n + 1) → ℂ} {b : ℂ}
    (ha : A.IsEigenvalueEnumeration a) (hb : B.IsEigenvalueEnumeration (Fin.cons b 0)) :
    b ^ n * (vandermonde a).det * unitaryOrbitalIntegral A B =
      n ! * ((vandermonde a).updateCol (Fin.last n) fun i ↦ exp (a i * b)).det := by
  have h := det_vandermonde_mul_unitaryOrbitalIntegral ha B
  have hS := pow_mul_prod_factorial_mul_expAlternantQuotient a hb
  simp only [← Complex.exp_eq_exp_ℂ] at hS
  rw [prod_range_succ] at h
  linear_combination b ^ n * h + (n ! : ℂ) * hS

/-- **The rank-one Harish-Chandra–Itzykson–Zuber integral.** If the eigenvalues `a` of `A` are
distinct, `B` has the eigenvalues `b, 0, …, 0` and `t b ≠ 0`, then
`∫ exp (t tr (A U B U⋆)) dU = n! ∑ᵢ exp (t aᵢ b) / ((t b)ⁿ ∏_{j ≠ i} (aᵢ - aⱼ))`. -/
theorem integral_exp_mul_trace_eq_sum {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    {a : Fin (n + 1) → ℂ} {b : ℂ} (ha : A.IsEigenvalueEnumeration a) (ha' : Function.Injective a)
    (hb : B.IsEigenvalueEnumeration (Fin.cons b 0)) {t : ℂ} (htb : t * b ≠ 0) :
    ∫ U : unitaryGroup (Fin (n + 1)) ℂ, exp (t * (A * U.val * B * star U.val).trace)
        ∂haarProb (unitaryGroup (Fin (n + 1)) ℂ) =
      n ! * ∑ i, exp (t * (a i * b)) / ((t * b) ^ n * ∏ j ∈ univ.erase i, (a i - a j)) := by
  have htB : (t • B).IsEigenvalueEnumeration (Fin.cons (t * b) 0) := by
    convert hb.smul t using 1
    ext i
    cases i using Fin.cases <;> simp
  have h := pow_mul_det_vandermonde_mul_unitaryOrbitalIntegral ha htB
  rw [det_updateCol_vandermonde_last ha', ← unitaryOrbitalIntegral_smul_left,
    unitaryOrbitalIntegral_smul_left_eq_integral] at h
  have hΔ : (vandermonde a).det ≠ 0 := det_vandermonde_ne_zero_iff.2 ha'
  have hprod (i : Fin (n + 1)) : ∏ j ∈ univ.erase i, (a i - a j) ≠ 0 :=
    prod_ne_zero_iff.2 fun j hj ↦ sub_ne_zero.2 (ha'.ne (ne_of_mem_erase hj).symm)
  have htbn : (t * b) ^ n ≠ 0 := pow_ne_zero n htb
  refine mul_left_cancel₀ (mul_ne_zero htbn hΔ) ?_
  rw [h, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [show a i * (t * b) = t * (a i * b) by ring]
  field_simp [hprod i]

/-- **The rank-one Harish-Chandra–Itzykson–Zuber integral** of Hermitian matrices. If `A` has
distinct real eigenvalues `a`, `B` has the real eigenvalues `b, 0, …, 0` and `t b ≠ 0` with `t`
real, then `∫ exp (t tr (A U B U⋆)) dU = n! ∑ᵢ exp (t aᵢ b) / ((t b)ⁿ ∏_{j ≠ i} (aᵢ - aⱼ))`. The
trace is real, so it is written as its real part. -/
theorem IsHermitian.integral_exp_mul_trace_eq_sum {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {a : Fin (n + 1) → ℝ} {b : ℝ}
    (ha : A.IsEigenvalueEnumeration fun i ↦ (a i : ℂ)) (ha' : Function.Injective a)
    (hb : B.IsEigenvalueEnumeration (Fin.cons (b : ℂ) 0)) {t : ℝ} (htb : t * b ≠ 0) :
    ∫ U : unitaryGroup (Fin (n + 1)) ℂ, Real.exp (t * (A * U.val * B * star U.val).trace.re)
        ∂haarProb (unitaryGroup (Fin (n + 1)) ℂ) =
      n ! * ∑ i, Real.exp (t * (a i * b)) / ((t * b) ^ n * ∏ j ∈ univ.erase i, (a i - a j)) := by
  -- The trace is real, being the trace of the product of two Hermitian matrices.
  have htr (U : unitaryGroup (Fin (n + 1)) ℂ) : ((A * U.val * B * star U.val).trace.re : ℂ) =
      (A * U.val * B * star U.val).trace := by
    have h := hA.im_trace_mul_eq_zero (isHermitian_mul_mul_conjTranspose U.val hB)
    rw [RCLike.im_to_complex, ← star_eq_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at h
    exact Complex.ext (ofReal_re _) (by rw [ofReal_im, h])
  apply ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast
  simp only [htr]
  exact Matrix.integral_exp_mul_trace_eq_sum ha (ofReal_injective.comp ha') hb
    (by exact_mod_cast htb)

/-- **The Harish-Chandra–Itzykson–Zuber integral against a rank-one matrix** `u vᵀ`. If the
eigenvalues `a` of `A` are distinct and `s = t (u ⬝ᵥ v) ≠ 0`, then
`∫ exp (t tr (A U (u vᵀ) U⋆)) dU = n! ∑ᵢ exp (s aᵢ) / (sⁿ ∏_{j ≠ i} (aᵢ - aⱼ))`. -/
theorem integral_exp_mul_trace_vecMulVec_eq_sum {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    {a : Fin (n + 1) → ℂ} (ha : A.IsEigenvalueEnumeration a) (ha' : Function.Injective a)
    (u v : Fin (n + 1) → ℂ) {t : ℂ} (htuv : t * (u ⬝ᵥ v) ≠ 0) :
    ∫ U : unitaryGroup (Fin (n + 1)) ℂ, exp (t * (A * U.val * vecMulVec u v * star U.val).trace)
        ∂haarProb (unitaryGroup (Fin (n + 1)) ℂ) =
      n ! * ∑ i, exp (t * (u ⬝ᵥ v) * a i) /
        ((t * (u ⬝ᵥ v)) ^ n * ∏ j ∈ univ.erase i, (a i - a j)) := by
  rw [integral_exp_mul_trace_eq_sum ha ha' (isEigenvalueEnumeration_vecMulVec u v) htuv]
  simp only [mul_comm (a _), mul_assoc]

end Matrix
