/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.CompNegX
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.SesquilinearForm.IsotropicKernel
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# The zero eigenvalue of a skew-symmetric matrix

A skew-symmetric matrix `x`, `xᵀ = -x`, of size `n` has `χ(-X) = (-1)ⁿ χ(X)` for its
characteristic polynomial `χ` (`Matrix.charpoly_comp_neg_X_of_transpose_eq_neg`), so when `2 ≠ 0`
the multiplicity of `0` as a root of `χ` has the parity of `n`
(`Matrix.even_rootMultiplicity_zero_charpoly_iff_of_transpose_eq_neg`). In odd size `0` is
therefore always an eigenvalue, and it is the eigenvalues beyond this forced one that matter for
the orthogonal Gan–Gross–Prasad pairs.

The dot product makes `x` skew-adjoint (`Matrix.isSkewAdjoint_mulVecLin_of_transpose_eq_neg`),
so `v ⬝ᵥ x v = 0` and an eigenvector for a nonzero eigenvalue is isotropic
(`Matrix.dotProduct_self_eq_zero_of_transpose_eq_neg_of_mulVec_eq_smul`, in
`TauCeti.Data.Matrix.DotProduct`). For the eigenvalue `0` the relevant condition is a double root:
over an algebraically closed field, `X²` divides `χ` exactly when the kernel of `x` contains a
nonzero isotropic vector
(`Matrix.X_sq_dvd_charpoly_iff_exists_mulVec_eq_zero_and_dotProduct_self_eq_zero`). This is the
dot-product case of the criterion for skew-adjoint endomorphisms of a bilinear form in
`TauCeti.LinearAlgebra.SesquilinearForm.IsotropicKernel`.

## Main results

* `Matrix.charpoly_comp_neg_X_of_transpose_eq_neg`: `χ(-X) = (-1)ⁿ χ(X)`.
* `Matrix.even_rootMultiplicity_zero_charpoly_iff_of_transpose_eq_neg`: the multiplicity of the
  eigenvalue `0` has the parity of the size.
* `Matrix.isSkewAdjoint_mulVecLin_of_transpose_eq_neg`: `x` is skew-adjoint for the dot product.
* `Matrix.X_sq_dvd_charpoly_iff_exists_mulVec_eq_zero_and_dotProduct_self_eq_zero`: `0` is at
  least a double eigenvalue exactly when the kernel contains a nonzero isotropic vector.
-/

public section

open Module Polynomial

namespace Matrix

variable {n R K : Type*} [Fintype n]

section CommRing

variable [CommRing R] {x : Matrix n n R}

/-- The characteristic polynomial of a skew-symmetric matrix of size `n` satisfies
`χ(-X) = (-1)ⁿ χ(X)`. -/
theorem charpoly_comp_neg_X_of_transpose_eq_neg [DecidableEq n] (hx : xᵀ = -x) :
    x.charpoly.comp (-X) = (-1) ^ Fintype.card n * x.charpoly := by
  have h := charpoly_neg x
  rw [← hx, charpoly_transpose] at h
  conv_rhs => rw [h]
  rw [← mul_assoc, ← mul_pow]
  simp

/-- For a skew-symmetric `x` over a domain, `(-1) ^ m = (-1) ^ n`, where `m` is the multiplicity
of `0` as a root of the characteristic polynomial and `n` is the size of `x`. -/
theorem neg_one_pow_rootMultiplicity_zero_charpoly_of_transpose_eq_neg [DecidableEq n] [IsDomain R]
    (hx : xᵀ = -x) :
    (-1 : R) ^ x.charpoly.rootMultiplicity 0 = (-1) ^ Fintype.card n :=
  neg_one_pow_rootMultiplicity_zero_of_comp_neg_X_eq (charpoly_monic x).ne_zero
    (by simp [charpoly_comp_neg_X_of_transpose_eq_neg hx])

/-- For a skew-symmetric `x` over a domain in which `2 ≠ 0`, the multiplicity of `0` as a root of
the characteristic polynomial has the parity of the size of `x`. -/
theorem even_rootMultiplicity_zero_charpoly_iff_of_transpose_eq_neg [DecidableEq n] [IsDomain R]
    [NeZero (2 : R)] (hx : xᵀ = -x) :
    Even (x.charpoly.rootMultiplicity 0) ↔ Even (Fintype.card n) := by
  have h1 : (-1 : R) ≠ 1 := fun h => (two_ne_zero : (2 : R) ≠ 0) (by linear_combination -h)
  rw [← neg_one_pow_eq_one_iff_even h1, ← neg_one_pow_eq_one_iff_even h1,
    neg_one_pow_rootMultiplicity_zero_charpoly_of_transpose_eq_neg hx]

/-- A skew-symmetric matrix `x` acts on column vectors by an endomorphism skew-adjoint for the dot
product. -/
theorem isSkewAdjoint_mulVecLin_of_transpose_eq_neg (hx : xᵀ = -x) :
    (dotProductBilin R R : (n → R) →ₗ[R] (n → R) →ₗ[R] R).IsSkewAdjoint x.mulVecLin :=
  fun a b ↦ by simp [dotProduct_mulVec_of_transpose_eq_neg hx]

end CommRing

section Field

variable [DecidableEq n] [Field K] {x : Matrix n n K}

/-- If a skew-symmetric matrix has a nonzero isotropic vector in its kernel, then `X²` divides its
characteristic polynomial: `0` is not a simple eigenvalue. -/
theorem X_sq_dvd_charpoly_of_mulVec_eq_zero_of_dotProduct_self_eq_zero (hx : xᵀ = -x)
    {v : n → K} (hv₀ : v ≠ 0) (hv : x *ᵥ v = 0) (hvv : v ⬝ᵥ v = 0) : X ^ 2 ∣ x.charpoly := by
  rw [← charpoly_mulVecLin]
  exact (isSkewAdjoint_mulVecLin_of_transpose_eq_neg hx)
    |>.X_sq_dvd_charpoly_of_apply_eq_zero_of_apply_self_eq_zero
      (fun u hu ↦ _root_.funext fun i ↦ by simpa using hu (Pi.single i 1)) hv₀ (by simpa using hv)
      (by simpa using hvv)

/-- **Double zero eigenvalues of skew-symmetric matrices.** Over an algebraically closed field,
`X²` divides the characteristic polynomial of a skew-symmetric matrix `x` exactly when the kernel
of `x` contains a nonzero vector `v` isotropic for the dot product, `v ⬝ᵥ v = 0`. -/
theorem X_sq_dvd_charpoly_iff_exists_mulVec_eq_zero_and_dotProduct_self_eq_zero [IsAlgClosed K]
    (hx : xᵀ = -x) : X ^ 2 ∣ x.charpoly ↔ ∃ v, v ≠ 0 ∧ x *ᵥ v = 0 ∧ v ⬝ᵥ v = 0 := by
  rw [← charpoly_mulVecLin, (isSkewAdjoint_mulVecLin_of_transpose_eq_neg hx)
    |>.X_sq_dvd_charpoly_iff_exists_apply_eq_zero_and_apply_self_eq_zero
      fun u hu ↦ _root_.funext fun i ↦ by simpa using hu (Pi.single i 1)]
  simp

end Field

end Matrix
