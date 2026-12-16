/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Fourier.ZMod.Matrix
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# The Fourier matrix of the discrete torus `ZMod n × ZMod n'`

The two-dimensional Fourier matrix `TauCeti.fourierMatrix2 n n'` has, as its column at the
frequency `(u, v)`, the character `(r, t) ↦ e(u r / n) e(v t / n')` of the torus, where
`e(t) = exp(2πi t)`. It is the Kronecker product of the conjugate transposes of the
one-dimensional Fourier matrices `TauCeti.dftMatrix`, so its rows and its columns are orthogonal
of squared norm `n n'`. The same holds for the Kronecker product `1 ⊗ F` with the identity on any
finite index type of channels, and dividing `1 ⊗ F` by `√(n n')` gives a unitary matrix.

## Main definitions

* `TauCeti.fourierMatrix2 n n'`: the two-dimensional Fourier matrix.

## Main results

* `TauCeti.conjTranspose_fourierMatrix2_mul_fourierMatrix2`,
  `TauCeti.fourierMatrix2_mul_conjTranspose_fourierMatrix2`: `Fᴴ F = F Fᴴ = n n' • 1`.
* `TauCeti.conjTranspose_one_kronecker_fourierMatrix2_mul_one_kronecker_fourierMatrix2`,
  `TauCeti.one_kronecker_fourierMatrix2_mul_conjTranspose_one_kronecker_fourierMatrix2`: the same
  for `1 ⊗ F`.
* `TauCeti.inv_sqrt_smul_one_kronecker_fourierMatrix2_mem_unitaryGroup`: `(1 ⊗ F) / √(n n')` is
  unitary.
-/

public section

open Matrix
open scoped Kronecker

namespace TauCeti

variable {n n' : ℕ} [NeZero n] [NeZero n']

variable (n n') in
/-- The two-dimensional Fourier matrix on the torus `ZMod n × ZMod n'`: its column at the
frequency `(u, v)` is the character `(r, t) ↦ e(u r / n) e(v t / n')`. It is the Kronecker
product of the conjugate transposes of the one-dimensional Fourier matrices `TauCeti.dftMatrix`. -/
noncomputable def fourierMatrix2 : Matrix (ZMod n × ZMod n') (ZMod n × ZMod n') ℂ :=
  (dftMatrix n)ᴴ ⊗ₖ (dftMatrix n')ᴴ

/-- The entry of the two-dimensional Fourier matrix at the point `(r, t)` and the frequency
`(u, v)` is `e(u r / n) e(v t / n')`. -/
@[simp]
theorem fourierMatrix2_apply (r u : ZMod n) (t v : ZMod n') :
    fourierMatrix2 n n' (r, t) (u, v) = ZMod.stdAddChar (u * r) * ZMod.stdAddChar (v * t) := by
  simp only [fourierMatrix2, kroneckerMap_apply, conjTranspose_dftMatrix_apply]

/-- The scalar `n n'` is a nonzero complex number. -/
private theorem natCast_mul_ne_zero : ((n * n' : ℕ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 (mul_ne_zero (NeZero.ne n) (NeZero.ne n'))

/-- The columns of the two-dimensional Fourier matrix are orthogonal, each of squared norm
`n n'`. -/
@[simp]
theorem conjTranspose_fourierMatrix2_mul_fourierMatrix2 :
    (fourierMatrix2 n n')ᴴ * fourierMatrix2 n n' = ((n * n' : ℕ) : ℂ) • 1 := by
  rw [fourierMatrix2, conjTranspose_kronecker, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, ← mul_kronecker_mul, dftMatrix_mul_conjTranspose_dftMatrix,
    dftMatrix_mul_conjTranspose_dftMatrix, smul_kronecker, kronecker_smul, one_kronecker_one,
    smul_smul, Nat.cast_mul]

/-- The rows of the two-dimensional Fourier matrix are orthogonal, each of squared norm
`n n'`. -/
@[simp]
theorem fourierMatrix2_mul_conjTranspose_fourierMatrix2 :
    fourierMatrix2 n n' * (fourierMatrix2 n n')ᴴ = ((n * n' : ℕ) : ℂ) • 1 :=
  (mul_eq_smul_one_comm (mem_nonZeroDivisors_of_ne_zero natCast_mul_ne_zero)).mp
    conjTranspose_fourierMatrix2_mul_fourierMatrix2

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The columns of the channelwise two-dimensional Fourier matrix `1 ⊗ F`, for any finite type
`ι` of channels, are orthogonal, each of squared norm `n n'`. -/
@[simp]
theorem conjTranspose_one_kronecker_fourierMatrix2_mul_one_kronecker_fourierMatrix2 :
    ((1 : Matrix ι ι ℂ) ⊗ₖ fourierMatrix2 n n')ᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ fourierMatrix2 n n') =
      ((n * n' : ℕ) : ℂ) • 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul,
    conjTranspose_fourierMatrix2_mul_fourierMatrix2, kronecker_smul, one_kronecker_one]

/-- The rows of the channelwise two-dimensional Fourier matrix `1 ⊗ F`, for any finite type `ι`
of channels, are orthogonal, each of squared norm `n n'`. -/
@[simp]
theorem one_kronecker_fourierMatrix2_mul_conjTranspose_one_kronecker_fourierMatrix2 :
    ((1 : Matrix ι ι ℂ) ⊗ₖ fourierMatrix2 n n') * ((1 : Matrix ι ι ℂ) ⊗ₖ fourierMatrix2 n n')ᴴ =
      ((n * n' : ℕ) : ℂ) • 1 :=
  (mul_eq_smul_one_comm (mem_nonZeroDivisors_of_ne_zero natCast_mul_ne_zero)).mp
    (conjTranspose_one_kronecker_fourierMatrix2_mul_one_kronecker_fourierMatrix2 ι)

/-- The channelwise two-dimensional Fourier matrix `1 ⊗ F`, for any finite type `ι` of channels,
divided by `√(n n')` is unitary. -/
theorem inv_sqrt_smul_one_kronecker_fourierMatrix2_mem_unitaryGroup :
    ((√(n * n' : ℕ) : ℝ) : ℂ)⁻¹ • ((1 : Matrix ι ι ℂ) ⊗ₖ fourierMatrix2 n n') ∈
      unitaryGroup (ι × (ZMod n × ZMod n')) ℂ := by
  have h : ((√(n * n' : ℕ) : ℝ) : ℂ) ^ 2 = ((n * n' : ℕ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (n * n' : ℕ).cast_nonneg
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, smul_mul_smul_comm,
    one_kronecker_fourierMatrix2_mul_conjTranspose_one_kronecker_fourierMatrix2, smul_smul]
  convert one_smul ℂ (1 : Matrix (ι × (ZMod n × ZMod n')) (ι × (ZMod n × ZMod n')) ℂ)
  simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← sq, inv_pow, h]
  exact inv_mul_cancel₀ natCast_mul_ne_zero

end TauCeti
