/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The discrete Fourier matrix and circulant matrices

The coordinate matrix of `ZMod.dft` has rows indexed by frequencies and columns indexed by
sample positions. The transform is unnormalized. Its matrix simultaneously diagonalizes
all circulant matrices, with each diagonal given by the transform of the first column.

## Main results

* `TauCeti.dftMatrix_mulVec`: the Fourier matrix acts by `ZMod.dft`.
* `TauCeti.dftMatrix_mul_circulant`: the Fourier matrix intertwines a circulant matrix with
  the diagonal matrix of the discrete Fourier transform of its first column.
* `TauCeti.circulant_eq_inv_dftMatrix_mul_diagonal_mul`: the resulting similarity formula.

## References

* M. Vetterli, J. Kovačević and V. K. Goyal, *Foundations of Signal Processing*,
  §3.6.3, equations (3.181a) and (3.181b), p. 259 of version 1.1.
-/

public section

open Matrix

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

/-- Conjugating the diagonal of Fourier coefficients by the Fourier matrix gives the circulant
with the original vector as first column. -/
theorem circulant_eq_inv_dftMatrix_mul_diagonal_mul (v : ZMod N → ℂ) :
    circulant v = (dftMatrix N)⁻¹ * diagonal (ZMod.dft v) * dftMatrix N := by
  rw [Matrix.mul_assoc, ← dftMatrix_mul_circulant]
  exact (Matrix.nonsing_inv_mul_cancel_left _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dftMatrix N))).symm

end TauCeti
