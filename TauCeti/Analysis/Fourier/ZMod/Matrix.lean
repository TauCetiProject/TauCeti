/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# The discrete Fourier matrix and circulant matrices

The coordinate matrix of `ZMod.dft` has rows indexed by frequencies and columns indexed by
sample positions. The transform is unnormalized. Its matrix simultaneously diagonalizes
all circulant matrices, with each diagonal given by the transform of the first column.

The Fourier matrix `F` is symmetric, and its conjugate transpose acts by `N` times the inverse
transform. Hence `Fᴴ F = F Fᴴ = N • 1`, the inverse of `F` is `N⁻¹ • Fᴴ`, and `F / √N` is unitary.
These identities are what turn a factorization of `F` into a factorization of its inverse.

## Main results

* `TauCeti.dftMatrix_mulVec`: the Fourier matrix acts by `ZMod.dft`.
* `TauCeti.transpose_dftMatrix`: the Fourier matrix is symmetric.
* `TauCeti.conjTranspose_dftMatrix_mulVec`: its conjugate transpose acts by `N` times the
  inverse transform.
* `TauCeti.conjTranspose_dftMatrix_mul_dftMatrix`, `TauCeti.dftMatrix_mul_conjTranspose_dftMatrix`:
  `Fᴴ F = F Fᴴ = N • 1`.
* `TauCeti.inv_dftMatrix`: `F⁻¹ = N⁻¹ • Fᴴ`.
* `TauCeti.inv_sqrt_smul_dftMatrix_mem_unitaryGroup`: the normalized Fourier matrix is unitary.
* `TauCeti.dftMatrix_unitary`: the Fourier matrix is symmetric, its adjoint is its
  inverse up to a scalar, and normalization gives an element of `Matrix.unitaryGroup`.
* `TauCeti.dftMatrix_mul_circulant`: the Fourier matrix intertwines a circulant matrix with
  the diagonal matrix of the discrete Fourier transform of its first column.
* `TauCeti.circulant_eq_inv_dftMatrix_mul_diagonal_mul`: the resulting similarity formula.
* `TauCeti.dftMatrix_mul_shift`: specializing circulant diagonalization gives the Fourier phase
  of a cyclic shift.
* `TauCeti.dft_mul_eq_addRingConvolution`: circulant diagonalization and `ZMod.dft_dft` give the
  product formula.

## References

* M. Vetterli, J. Kovačević and V. K. Goyal, *Foundations of Signal Processing*,
  §3.6.3, equations (3.181a) and (3.181b), p. 259 of version 1.1.
* G. Plonka, D. Potts, G. Steidl and M. Tasche, *Numerical Fourier Analysis*, Birkhäuser, 2018,
  §3.2, (3.28), pp. 119–120, and Theorem 3.16, p. 124.
-/

public section

open Matrix
open scoped DiscreteConvolution ZMod

namespace TauCeti

/-- The matrix of the unnormalized discrete Fourier transform in the standard basis of
`ZMod N → ℂ`, with frequency `k` in row `k` and sample position `j` in column `j`. -/
noncomputable def dftMatrix (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  LinearMap.toMatrix' (ZMod.dft : (ZMod N → ℂ) ≃ₗ[ℂ] (ZMod N → ℂ)).toLinearMap

variable {N : ℕ} [NeZero N]

/-- The entry at frequency `k` and position `j` is the character at `-(j * k)`. -/
@[simp]
theorem dftMatrix_apply (k j : ZMod N) : dftMatrix N k j = ZMod.stdAddChar (-(j * k)) := by
  simp [dftMatrix, ZMod.dft_apply, Pi.single_apply]

/-- Left multiplication of a vector by the Fourier matrix is the discrete Fourier transform. -/
@[simp]
theorem dftMatrix_mulVec (v : ZMod N → ℂ) : dftMatrix N *ᵥ v = ZMod.dft v := by
  simp [dftMatrix]

/-- The discrete Fourier matrix is a unit. -/
theorem isUnit_dftMatrix (N : ℕ) [NeZero N] : IsUnit (dftMatrix N) := by
  rw [dftMatrix, LinearMap.isUnit_toMatrix'_iff, Module.End.isUnit_iff]
  exact ZMod.dft.bijective

/-- The Fourier matrix intertwines the circulant with first column `v` and the diagonal
matrix with entries `ZMod.dft v`. -/
theorem dftMatrix_mul_circulant (v : ZMod N → ℂ) :
    dftMatrix N * circulant v = diagonal (ZMod.dft v) * dftMatrix N := by
  ext k j
  rw [diagonal_mul]
  simp only [Matrix.mul_apply, circulant_apply, dftMatrix_apply, ZMod.dft_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.subRight j) _ _ fun l ↦ ?_
  simp only [Equiv.subRight_apply]
  have h : ZMod.stdAddChar (-(l * k)) =
      ZMod.stdAddChar (-((l - j) * k)) * ZMod.stdAddChar (-(j * k)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [h, mul_right_comm]

/-- The cyclic shift by `s` moves the input at `j` to `j + s` and is diagonalized by the
Fourier matrix with multiplier `ZMod.stdAddChar (-(s * k))` at frequency `k`. In particular,
for `s = 1` this is the negative-exponent Fourier phase of Plonka et al., equation (3.43). -/
theorem dftMatrix_mul_shift (s : ZMod N) :
    dftMatrix N * circulant (Pi.single s (1 : ℂ)) =
      diagonal (fun k ↦ ZMod.stdAddChar (-(s * k))) * dftMatrix N := by
  have h : ZMod.dft (Pi.single s (1 : ℂ)) = fun k ↦ ZMod.stdAddChar (-(s * k)) := by
    rw [← dftMatrix_mulVec, Matrix.mulVec_single_one]
    funext k
    exact dftMatrix_apply k s
  rw [dftMatrix_mul_circulant, h]

/-- Multiplication by a circulant matrix is right additive convolution by its first column.
This follows directly from the definitions and holds for arbitrary vectors. -/
theorem circulant_mulVec_eq_addRingConvolution (f g : ZMod N → ℂ) :
    circulant g *ᵥ f = f ⋆ᵣ₊ g := by
  funext k
  rw [DiscreteConvolution.addRingConvolution_eq_tsum_neg_add, tsum_fintype]
  simp only [Matrix.mulVec, dotProduct, circulant_apply, sub_eq_neg_add, mul_comm]

/-- The additive convolution of two discrete Fourier transforms is `N` times the
discrete Fourier transform of the pointwise product (Plonka et al., Theorem 3.26, property 5). -/
theorem dft_mul_eq_addRingConvolution (a b : ZMod N → ℂ) :
    (N : ℂ) • ZMod.dft (a * b) = ZMod.dft a ⋆ᵣ₊ ZMod.dft b := by
  have hconv := circulant_mulVec_eq_addRingConvolution (ZMod.dft a) (ZMod.dft b)
  have hdiag : ZMod.dft (ZMod.dft a ⋆ᵣ₊ ZMod.dft b) =
      diagonal (ZMod.dft (ZMod.dft b)) *ᵥ ZMod.dft (ZMod.dft a) := by
    rw [← hconv]
    simpa only [← Matrix.mulVec_mulVec, dftMatrix_mulVec] using
      congrArg (fun M ↦ M *ᵥ ZMod.dft a) (dftMatrix_mul_circulant (ZMod.dft b))
  apply ZMod.dft.injective
  rw [hdiag, ZMod.dft_const_smul]
  simp only [ZMod.dft_dft]
  funext k
  rw [Matrix.mulVec_diagonal]
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  ring

/-- Conjugating the diagonal of Fourier coefficients by the Fourier matrix gives the circulant
with the original vector as first column. -/
theorem circulant_eq_inv_dftMatrix_mul_diagonal_mul (v : ZMod N → ℂ) :
    circulant v = (dftMatrix N)⁻¹ * diagonal (ZMod.dft v) * dftMatrix N := by
  rw [Matrix.mul_assoc, ← dftMatrix_mul_circulant]
  exact (Matrix.nonsing_inv_mul_cancel_left _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dftMatrix N))).symm

/-- The Fourier matrix is symmetric. -/
@[simp]
theorem transpose_dftMatrix : (dftMatrix N)ᵀ = dftMatrix N := by
  ext k j
  simp [mul_comm]

/-- The Fourier matrix is symmetric, as a `Matrix.IsSymm` statement. -/
theorem isSymm_dftMatrix : (dftMatrix N).IsSymm :=
  transpose_dftMatrix

/-- The entry of the conjugate transpose at position `k` and frequency `j` is the character at
`j * k`. -/
theorem conjTranspose_dftMatrix_apply (k j : ZMod N) :
    (dftMatrix N)ᴴ k j = ZMod.stdAddChar (j * k) := by
  rw [conjTranspose_apply, dftMatrix_apply, RCLike.star_def, ← AddChar.map_neg_eq_conj, neg_neg,
    mul_comm]

/-- Left multiplication of a vector by the conjugate transpose of the Fourier matrix is `N` times
the inverse discrete Fourier transform. -/
@[simp]
theorem conjTranspose_dftMatrix_mulVec (v : ZMod N → ℂ) :
    (dftMatrix N)ᴴ *ᵥ v = (N : ℂ) • 𝓕⁻ v := by
  ext k
  simp only [mulVec, dotProduct, conjTranspose_dftMatrix_apply, Pi.smul_apply, ZMod.invDFT_apply,
    smul_eq_mul, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 (NeZero.ne N) : (N : ℂ) ≠ 0)]

/-- The columns of the Fourier matrix are orthogonal, each of squared norm `N`:
`Fᴴ F = N • 1`. -/
@[simp]
theorem conjTranspose_dftMatrix_mul_dftMatrix :
    (dftMatrix N)ᴴ * dftMatrix N = (N : ℂ) • 1 := by
  refine ext_iff_mulVec.2 fun v ↦ ?_
  rw [← mulVec_mulVec, dftMatrix_mulVec, conjTranspose_dftMatrix_mulVec,
    LinearEquiv.symm_apply_apply, smul_mulVec, one_mulVec]

/-- The rows of the Fourier matrix are orthogonal, each of squared norm `N`: `F Fᴴ = N • 1`. -/
@[simp]
theorem dftMatrix_mul_conjTranspose_dftMatrix :
    dftMatrix N * (dftMatrix N)ᴴ = (N : ℂ) • 1 := by
  refine ext_iff_mulVec.2 fun v ↦ ?_
  rw [← mulVec_mulVec, conjTranspose_dftMatrix_mulVec, mulVec_smul, dftMatrix_mulVec,
    LinearEquiv.apply_symm_apply, smul_mulVec, one_mulVec]

/-- The inverse of the Fourier matrix is `N⁻¹` times its conjugate transpose. -/
theorem inv_dftMatrix : (dftMatrix N)⁻¹ = (N : ℂ)⁻¹ • (dftMatrix N)ᴴ := by
  refine inv_eq_left_inv ?_
  rw [smul_mul_assoc, conjTranspose_dftMatrix_mul_dftMatrix, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne N)), one_smul]

/-- The Fourier matrix divided by `√N` is unitary. -/
theorem inv_sqrt_smul_dftMatrix_mem_unitaryGroup :
    ((√N : ℝ) : ℂ)⁻¹ • dftMatrix N ∈ unitaryGroup (ZMod N) ℂ := by
  have h : ((√N : ℝ) : ℂ) ^ 2 = N := by exact_mod_cast Real.sq_sqrt N.cast_nonneg
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, smul_mul_smul_comm,
    dftMatrix_mul_conjTranspose_dftMatrix, smul_smul]
  convert one_smul ℂ (1 : Matrix (ZMod N) (ZMod N) ℂ)
  simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← sq, inv_pow, h]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne N))

/-- The Fourier matrix is symmetric, both adjoint products are `N • 1`, its inverse is
`(N : ℂ)⁻¹` times its adjoint, and dividing by `Real.sqrt N` gives a unitary matrix.
See Plonka, Potts, Steidl and Tasche, *Numerical Fourier Analysis*, §3.2. -/
theorem dftMatrix_unitary :
    (dftMatrix N)ᵀ = dftMatrix N ∧
      (dftMatrix N)ᴴ * dftMatrix N = (N : ℂ) • 1 ∧
      dftMatrix N * (dftMatrix N)ᴴ = (N : ℂ) • 1 ∧
      (dftMatrix N)⁻¹ = (N : ℂ)⁻¹ • (dftMatrix N)ᴴ ∧
      ((Real.sqrt N : ℂ)⁻¹ • dftMatrix N) ∈ Matrix.unitaryGroup (ZMod N) ℂ :=
  ⟨transpose_dftMatrix, conjTranspose_dftMatrix_mul_dftMatrix,
    dftMatrix_mul_conjTranspose_dftMatrix, inv_dftMatrix, inv_sqrt_smul_dftMatrix_mem_unitaryGroup⟩

end TauCeti
