/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Fourier.ZMod.Matrix
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import TauCeti.Analysis.Normed.Group.Pi

/-!
# The `ℓ²` operator norm of circulant matrices

The normalized Fourier matrix `U = N^(-1/2) F` on `ZMod N` is unitary, and it conjugates every
circulant matrix to a diagonal one: `circulant v = Uᴴ diagonal (𝓕 v) U`, where `𝓕 v` is the
discrete Fourier transform of the first column `v`. Conjugation by a unitary preserves the `ℓ²`
operator norm, and the `ℓ²` operator norm of a diagonal matrix is the largest modulus of its
entries. Hence the `ℓ²` operator norm of a power of `(circulant w)⁻¹ * circulant v` is the power
of the largest modulus of `𝓕 v / 𝓕 w`, as soon as `𝓕 w` has no zero.

This is the computation behind von Neumann's stability analysis of constant-coefficient
finite difference schemes on periodic grids.

## Main results

* `TauCeti.circulant_eq_conjTranspose_mul_diagonal_mul`: the unitary diagonalization
  `circulant v = Uᴴ diagonal (𝓕 v) U`.
* `TauCeti.norm_toEuclideanCLM_inv_circulant_mul_circulant_pow`: if `𝓕 w` has no zero, the
  `ℓ²` operator norm of `((circulant w)⁻¹ * circulant v) ^ n` is `‖𝓕 v / 𝓕 w‖ ^ n`, with the sup
  norm on `ZMod N → ℂ`.
* `TauCeti.norm_toEuclideanCLM_circulant_pow`: the `ℓ²` operator norm of `circulant v ^ n` is
  `‖𝓕 v‖ ^ n`.

## References

* L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential
  Equations*, unpublished text, 1996, Theorems 3.3 and 3.4, pp. 138 and 141 (the same
  computation on `ℓ²(hℤ)`).
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TauCeti

variable {N : ℕ} [NeZero N]

/-- The normalized Fourier matrix `U = N^(-1/2) F` diagonalizes every circulant matrix:
`circulant v = Uᴴ diagonal (ZMod.dft v) U`. -/
theorem circulant_eq_conjTranspose_mul_diagonal_mul (v : ZMod N → ℂ) :
    circulant v = (((√N : ℝ) : ℂ)⁻¹ • dftMatrix N)ᴴ * diagonal (ZMod.dft v) *
      (((√N : ℝ) : ℂ)⁻¹ • dftMatrix N) := by
  have hU := inv_sqrt_smul_dftMatrix_mem_unitaryGroup (N := N)
  rw [Matrix.mul_assoc, mul_smul_comm, ← dftMatrix_mul_circulant, ← smul_mul_assoc,
    ← Matrix.mul_assoc, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hU, Matrix.one_mul]

/-- **The `ℓ²` norm of the powers of a quotient of circulant matrices.** If the discrete Fourier
transform of `w` has no zero, the `ℓ²` operator norm of `((circulant w)⁻¹ * circulant v) ^ n` is
the `n`-th power of the largest modulus of `ZMod.dft v / ZMod.dft w`. -/
theorem norm_toEuclideanCLM_inv_circulant_mul_circulant_pow (v w : ZMod N → ℂ)
    (hw : ∀ k, ZMod.dft w k ≠ 0) (n : ℕ) :
    ‖toEuclideanCLM (n := ZMod N) (𝕜 := ℂ) (((circulant w)⁻¹ * circulant v) ^ n)‖ =
      ‖ZMod.dft v / ZMod.dft w‖ ^ n := by
  let U : unitary (Matrix (ZMod N) (ZMod N) ℂ) := ⟨_, inv_sqrt_smul_dftMatrix_mem_unitaryGroup⟩
  -- `φ X = Uᴴ X U` is a star algebra automorphism that carries diagonals to circulants.
  let φ := Unitary.conjStarAlgAut ℂ (Matrix (ZMod N) (ZMod N) ℂ) (star U)
  have hφ (u : ZMod N → ℂ) : circulant u = φ (diagonal (ZMod.dft u)) := by
    rw [Unitary.conjStarAlgAut_star_apply, circulant_eq_conjTranspose_mul_diagonal_mul,
      star_eq_conjTranspose]
  have hinv : (circulant w)⁻¹ = φ (diagonal (ZMod.dft w)⁻¹) := by
    refine inv_eq_left_inv ?_
    rw [hφ w, ← map_mul, diagonal_mul_diagonal, ← map_one φ, ← diagonal_one]
    congr 2
    funext k
    exact inv_mul_cancel₀ (hw k)
  have hpow : ((circulant w)⁻¹ * circulant v) ^ n =
      φ (diagonal ((ZMod.dft v / ZMod.dft w) ^ n)) := by
    rw [hinv, hφ v, ← map_mul, diagonal_mul_diagonal, ← map_pow, diagonal_pow, div_eq_inv_mul,
      Pi.mul_def]
  rw [l2_opNorm_toEuclideanCLM, hpow, Unitary.conjStarAlgAut_star_apply,
    CStarRing.norm_mul_coe_unitary, ← Unitary.coe_star, CStarRing.norm_coe_unitary_mul,
    l2_opNorm_diagonal, Pi.norm_pow]

/-- The `ℓ²` operator norm of the `n`-th power of the circulant matrix with first column `v` is
the `n`-th power of the largest modulus of the discrete Fourier transform of `v`. -/
theorem norm_toEuclideanCLM_circulant_pow (v : ZMod N → ℂ) (n : ℕ) :
    ‖toEuclideanCLM (n := ZMod N) (𝕜 := ℂ) (circulant v ^ n)‖ = ‖ZMod.dft v‖ ^ n := by
  have hdft : ZMod.dft (Pi.single 0 1 : ZMod N → ℂ) = 1 := by
    funext k
    simp [ZMod.dft_apply, Pi.single_apply]
  simpa [circulant_single_one, hdft] using
    norm_toEuclideanCLM_inv_circulant_mul_circulant_pow v (Pi.single 0 1) (by simp [hdft]) n

end TauCeti
