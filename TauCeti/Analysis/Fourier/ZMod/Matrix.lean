/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution
import TauCeti.LinearAlgebra.Matrix.Circulant
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.RingTheory.RootsOfUnity.Chebotarev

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
* `TauCeti.norm_toEuclideanCLM_circulant`: the `ℓ²` operator norm of a circulant matrix is the
  sup norm of the discrete Fourier transform of its first column.
* `TauCeti.dftMatrix_mul_circulant`: the Fourier matrix intertwines a circulant matrix with
  the diagonal matrix of the discrete Fourier transform of its first column.
* `TauCeti.circulant_eq_inv_dftMatrix_mul_diagonal_mul`: the resulting similarity formula.
* `TauCeti.charpoly_circulant`, `TauCeti.roots_charpoly_circulant`, `TauCeti.spectrum_circulant`:
  the eigenvalues of a circulant matrix, with multiplicity, are the values of the discrete Fourier
  transform of its first column.
* `TauCeti.circulant_mulVec_stdAddChar_mul`, `TauCeti.hasEigenvector_circulant`: the character
  `j ↦ ZMod.stdAddChar (j * k)`, the `k`-th column of `Fᴴ`, is an eigenvector of the circulant
  with first column `a`, with eigenvalue `ZMod.dft a k`.
* `TauCeti.det_circulant`, `TauCeti.isUnit_circulant_iff`: its determinant is the product of
  those values, so it is invertible exactly when the transform of its first column has no zero.
* `TauCeti.dftMatrix_mul_shift`: the Fourier matrix intertwines the cyclic shift by `s` with
  the diagonal matrix whose entry at frequency `k` is `ZMod.stdAddChar (-(s * k))`.
* `TauCeti.dft_mul_eq_addRingConvolution`: `N • dft (a * b) = dft a ⋆ᵣ₊ dft b`.
* `TauCeti.det_submatrix_dftMatrix_ne_zero`: for a prime `p`, every square submatrix
  `(dftMatrix p).submatrix a b` with injective `a, b : ι → ZMod p` has nonzero determinant
  (Chebotarëv's theorem).

## References

* M. Vetterli, J. Kovačević and V. K. Goyal, *Foundations of Signal Processing*,
  §3.6.3, equations (3.181a) and (3.181b), p. 259 of version 1.1.
* G. Plonka, D. Potts, G. Steidl and M. Tasche, *Numerical Fourier Analysis*, Birkhäuser, 2018,
  §3.2, (3.28), pp. 119–120, and Theorem 3.16, p. 124; §3.3, Corollary 3.33, (3.48),
  pp. 138–139.
* N. G. Chebotarëv (1926), as presented in P. Stevenhagen and H. W. Lenstra, Jr., *Chebotarëv and
  his density theorem*, Math. Intelligencer 18 (1996), no. 2, pp. 26–37.
* T. Tao, *An uncertainty principle for cyclic groups of prime order*, Math. Res. Lett. 12 (2005),
  121–127 (arXiv:math/0308286), Lemma 1.3.
-/

public section

open Matrix Polynomial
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
    rw [Matrix.col_apply, dftMatrix_apply]
  rw [dftMatrix_mul_circulant, h]

/-- The additive convolution of two discrete Fourier transforms is `N` times the
discrete Fourier transform of the pointwise product (Plonka et al., Theorem 3.26, property 5). -/
theorem dft_mul_eq_addRingConvolution (a b : ZMod N → ℂ) :
    (N : ℂ) • ZMod.dft (a * b) = ZMod.dft a ⋆ᵣ₊ ZMod.dft b := by
  have hdiag : ZMod.dft (ZMod.dft a ⋆ᵣ₊ ZMod.dft b) =
      diagonal (ZMod.dft (ZMod.dft a)) *ᵥ ZMod.dft (ZMod.dft b) := by
    rw [← Matrix.circulant_mulVec_eq_addRingConvolution]
    simpa only [← Matrix.mulVec_mulVec, dftMatrix_mulVec] using
      congrArg (fun M ↦ M *ᵥ ZMod.dft b) (dftMatrix_mul_circulant (ZMod.dft a))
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

/-- The characteristic polynomial of the circulant with first column `v` is the product of the
linear factors `X - C (𝓕 v k)`: the Fourier matrix conjugates it to the diagonal matrix of
`ZMod.dft v`. -/
theorem charpoly_circulant (v : ZMod N → ℂ) :
    (circulant v).charpoly = ∏ k, (X - C (ZMod.dft v k)) := by
  rw [circulant_eq_inv_dftMatrix_mul_diagonal_mul, ← (isUnit_dftMatrix N).unit_spec,
    charpoly_units_conj', charpoly_diagonal]

/-- The eigenvalues of the circulant with first column `v`, counted with multiplicity as the
roots of its characteristic polynomial, are the values of the discrete Fourier transform of `v`. -/
theorem roots_charpoly_circulant (v : ZMod N → ℂ) :
    (circulant v).charpoly.roots = Finset.univ.val.map (ZMod.dft v) := by
  have h : Finset.univ.val.map (fun k ↦ X - C (ZMod.dft v k)) =
      (Finset.univ.val.map (ZMod.dft v)).map fun a ↦ X - C a :=
    (Multiset.map_map (fun a ↦ X - C a) (ZMod.dft v) _).symm
  rw [charpoly_circulant, Finset.prod_eq_multiset_prod, h, roots_multiset_prod_X_sub_C]

/-- The spectrum of the circulant with first column `v` is the set of values of the discrete
Fourier transform of `v`. -/
theorem spectrum_circulant (v : ZMod N → ℂ) :
    spectrum ℂ (circulant v) = Set.range (ZMod.dft v) := by
  ext r
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_circulant, IsRoot.def, eval_prod,
    Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm (a := r)]

/-- The circulant with first column `a` multiplies the character `j ↦ ZMod.stdAddChar (j * k)`,
the `k`-th column of the conjugate transpose of the Fourier matrix, by `ZMod.dft a k`. -/
theorem circulant_mulVec_stdAddChar_mul (a : ZMod N → ℂ) (k : ZMod N) :
    circulant a *ᵥ (fun j ↦ (ZMod.stdAddChar (j * k) : ℂ)) =
      ZMod.dft a k • fun j ↦ (ZMod.stdAddChar (j * k) : ℂ) := by
  have hψ : ⇑((ZMod.stdAddChar (N := N)).mulShift k) = fun j ↦ ZMod.stdAddChar (j * k) := by
    funext j
    rw [AddChar.mulShift_apply, mul_comm]
  have hdft : ∑ m, a m * (ZMod.stdAddChar (N := N)).mulShift k (-m) = ZMod.dft a k := by
    rw [ZMod.dft_apply]
    refine Fintype.sum_congr _ _ fun m ↦ ?_
    rw [AddChar.mulShift_apply, smul_eq_mul, mul_comm, mul_neg, mul_comm k]
  rw [← hψ, Matrix.circulant_mulVec_addChar, hdft]

/-- **The characters are eigenvectors of every circulant matrix.** The character
`j ↦ ZMod.stdAddChar (j * k)`, the `k`-th column of the conjugate transpose of the Fourier matrix,
is an eigenvector of the circulant with first column `a`, with eigenvalue `ZMod.dft a k`. See
Plonka, Potts, Steidl and Tasche, *Numerical Fourier Analysis*, Corollary 3.33, (3.48). -/
theorem hasEigenvector_circulant (a : ZMod N → ℂ) (k : ZMod N) :
    Module.End.HasEigenvector (circulant a).mulVecLin (ZMod.dft a k)
      (fun j ↦ (ZMod.stdAddChar (j * k) : ℂ)) := by
  refine ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h ↦ ?_⟩
  · rw [Matrix.mulVecLin_apply, circulant_mulVec_stdAddChar_mul]
  · simpa using congrFun h 0

/-- The determinant of the circulant with first column `v` is the product of the values of the
discrete Fourier transform of `v`. -/
theorem det_circulant (v : ZMod N → ℂ) : (circulant v).det = ∏ k, ZMod.dft v k := by
  rw [circulant_eq_inv_dftMatrix_mul_diagonal_mul, det_conj' (isUnit_dftMatrix N), det_diagonal]

/-- The circulant with first column `v` is invertible exactly when the discrete Fourier transform
of `v` has no zero. -/
theorem isUnit_circulant_iff (v : ZMod N → ℂ) :
    IsUnit (circulant v) ↔ ∀ k, ZMod.dft v k ≠ 0 := by
  simp [isUnit_iff_isUnit_det, det_circulant, Finset.prod_ne_zero_iff]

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

open scoped Matrix.Norms.L2Operator in
/-- The `ℓ²` operator norm of the circulant with first column `v` is the sup norm of the
discrete Fourier transform of `v`. In the scope `Matrix.Norms.L2Operator` this is
`‖circulant v‖ = ‖ZMod.dft v‖`, by `Matrix.l2_opNorm_toEuclideanCLM`. -/
theorem norm_toEuclideanCLM_circulant (v : ZMod N → ℂ) :
    ‖toEuclideanCLM (𝕜 := ℂ) (circulant v)‖ = ‖ZMod.dft v‖ := by
  have hU := inv_sqrt_smul_dftMatrix_mem_unitaryGroup (N := N)
  have hc : ((√N : ℝ) : ℂ)⁻¹ * star ((√N : ℝ) : ℂ)⁻¹ = (N : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt N.cast_nonneg, Complex.ofReal_natCast]
  have hconj : circulant v = star (((√N : ℝ) : ℂ)⁻¹ • dftMatrix N) *
      diagonal (ZMod.dft v) * (((√N : ℝ) : ℂ)⁻¹ • dftMatrix N) := by
    rw [circulant_eq_inv_dftMatrix_mul_diagonal_mul, inv_dftMatrix, star_smul,
      star_eq_conjTranspose]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc]
  rw [l2_opNorm_toEuclideanCLM, hconj, CStarRing.norm_mul_mem_unitary _ hU,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hU), l2_opNorm_diagonal]

end TauCeti

namespace TauCeti

/-- **Chebotarëv's theorem for square minors of the prime-modulus discrete Fourier matrix**
(Chebotarëv 1926; Stevenhagen–Lenstra 1996; Tao 2005, Lemma 1.3), specializing
`Polynomial.IsRoot.det_pow_mul_ne_zero_of_cyclotomic`. For a prime `p`, a finite index type `ι`,
and injective maps `a, b : ι → ZMod p`, the square submatrix `(dftMatrix p).submatrix a b` has
nonzero determinant. -/
theorem det_submatrix_dftMatrix_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    [Fact p.Prime] {a b : ι → ZMod p} (ha : Function.Injective a) (hb : Function.Injective b) :
    ((dftMatrix p).submatrix a b).det ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hζ : (Polynomial.cyclotomic (p ^ (0 + 1)) ℂ).IsRoot (ZMod.stdAddChar (1 : ZMod p)) := by
    simpa only [zero_add, pow_one] using
      (ZMod.isPrimitiveRoot_stdAddChar_one p).isRoot_cyclotomic hp.pos
  have hmat : (dftMatrix p).submatrix a b =
      Matrix.of fun i j ↦ (ZMod.stdAddChar (1 : ZMod p)) ^ ((-a i).val * (b j).val) := by
    ext i j
    simp only [Matrix.submatrix_apply, dftMatrix_apply, Matrix.of_apply,
      ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, Nat.cast_mul, ZMod.natCast_zmod_val,
      neg_mul]
    rw [mul_comm]
  rw [hmat]
  exact hζ.det_pow_mul_ne_zero_of_cyclotomic hp
    (by simpa only [ZMod.natCast_zmod_val, Function.comp_def] using neg_injective.comp ha)
    (by simpa only [ZMod.natCast_zmod_val] using hb)

end TauCeti
