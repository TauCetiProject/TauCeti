/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.CompNegX
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair
import TauCeti.LinearAlgebra.QuadraticForm.Complex
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.LinearAlgebra.Eigenspace.KernelChain
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# The zero eigenvalue of a skew-symmetric matrix

A skew-symmetric matrix `x`, `xᵀ = -x`, of size `n` has `χ(-X) = (-1)ⁿ χ(X)` for its
characteristic polynomial `χ` (`Matrix.charpoly_comp_neg_X_of_transpose_eq_neg`), so when `2 ≠ 0`
the multiplicity of `0` as a root of `χ` has the parity of `n`
(`Matrix.even_rootMultiplicity_zero_charpoly_iff_of_transpose_eq_neg`). In odd size `0` is
therefore always an eigenvalue, and it is the eigenvalues beyond this forced one that matter for
the orthogonal Gan–Gross–Prasad pairs.

The dot product makes `x` skew-adjoint, so `v ⬝ᵥ x v = 0` and an eigenvector for a nonzero
eigenvalue is isotropic (`Matrix.dotProduct_self_eq_zero_of_mulVec_eq_smul`, in
`TauCeti.Data.Matrix.DotProduct`). For the eigenvalue
`0` the relevant condition is a double root: over an algebraically closed field, `X²` divides `χ`
exactly when the kernel of `x` contains a nonzero isotropic vector
(`Matrix.X_sq_dvd_charpoly_iff_exists_mulVec_eq_zero`). One direction uses that the dot product
restricts to a nondegenerate form on the generalized `0`-eigenspace, which therefore is not the
line through an isotropic vector. For the other, if the kernel has no isotropic vector then a
vector killed by `x²` is killed by `x`, since its image is an isotropic kernel vector; so the
generalized `0`-eigenspace is the kernel, an anisotropic space, hence at most a line.

## Main results

* `Matrix.charpoly_comp_neg_X_of_transpose_eq_neg`: `χ(-X) = (-1)ⁿ χ(X)`.
* `Matrix.even_rootMultiplicity_zero_charpoly_iff_of_transpose_eq_neg`: the multiplicity of the
  eigenvalue `0` has the parity of the size.
* `Matrix.X_sq_dvd_charpoly_iff_exists_mulVec_eq_zero`: `0` is at least a double eigenvalue exactly
  when the kernel contains a nonzero isotropic vector.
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

end CommRing

section Field

variable [DecidableEq n] [Field K] {x : Matrix n n K}

/-- If a skew-symmetric matrix has a nonzero isotropic vector in its kernel, then `X²` divides its
characteristic polynomial: `0` is not a simple eigenvalue. -/
theorem X_sq_dvd_charpoly_of_mulVec_eq_zero (hx : xᵀ = -x) {v : n → K} (hv₀ : v ≠ 0)
    (hv : x *ᵥ v = 0) (hvv : v ⬝ᵥ v = 0) : X ^ 2 ∣ x.charpoly := by
  suffices h : (X - C 0) ^ 2 ∣ x.charpoly by simpa using h
  rw [X_sub_C_pow_dvd_charpoly_iff_le_finrank_maxGenEigenspace]
  -- The dot product pairs the generalized `0`-eigenspace with itself nondegenerately; if that
  -- space were the line through `v`, the isotropic `v` would pair to zero with all of it.
  set f : Module.End K (n → K) := x.mulVecLin
  set B : (n → K) →ₗ[K] (n → K) →ₗ[K] K := toLinearMap₂' K (1 : Matrix n n K)
  have hB : B.Nondegenerate :=
    nondegenerate_toLinearMap₂'_iff.2 (Nondegenerate.of_det_ne_zero (by simp))
  have hf : B.IsSkewAdjoint f := by
    have h : Matrix.IsAdjointPair 1 1 x (-x) := by simp [Matrix.IsAdjointPair, hx]
    rw [← isAdjointPair_toLinearMap₂'] at h
    simpa [LinearMap.IsSkewAdjoint] using h
  have hpair := hf.nondegenerate_domRestrict₁₂_maxGenEigenspace hB 0
  rw [neg_zero] at hpair
  have hv0 : v ∈ f.maxGenEigenspace 0 :=
    (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp [f, hv]⟩
  have hne : (⟨v, hv0⟩ : f.maxGenEigenspace 0) ≠ 0 := by simpa using hv₀
  by_contra hlt
  have h1 : finrank K (f.maxGenEigenspace 0) = 1 := by
    have := Submodule.one_le_finrank_iff.2 ((Submodule.ne_bot_iff _).2 ⟨v, hv0, hv₀⟩)
    omega
  obtain h := (finrank_eq_one_iff_of_ne_zero' _ hne).1 h1
  apply hne
  refine hpair.1 _ fun w => ?_
  obtain ⟨c, rfl⟩ := h w
  simp [B, LinearMap.domRestrict₁₂_apply, toLinearMap₂'_apply', hvv]

/-- **Double zero eigenvalues of skew-symmetric matrices.** Over an algebraically closed field,
`X²` divides the characteristic polynomial of a skew-symmetric matrix `x` exactly when the kernel
of `x` contains a nonzero vector `v` isotropic for the dot product, `v ⬝ᵥ v = 0`. -/
theorem X_sq_dvd_charpoly_iff_exists_mulVec_eq_zero [IsAlgClosed K] (hx : xᵀ = -x) :
    X ^ 2 ∣ x.charpoly ↔ ∃ v, v ≠ 0 ∧ x *ᵥ v = 0 ∧ v ⬝ᵥ v = 0 := by
  refine ⟨fun h => ?_, fun ⟨v, hv₀, hv, hvv⟩ => X_sq_dvd_charpoly_of_mulVec_eq_zero hx hv₀ hv hvv⟩
  by_contra! hne
  replace h :=
    (X_sub_C_pow_dvd_charpoly_iff_le_finrank_maxGenEigenspace x 0 2).1 (by simpa using h)
  set f : Module.End K (n → K) := x.mulVecLin
  -- A vector killed by `x²` is killed by `x`: its image under `x` is an isotropic kernel vector.
  have hsq (w : n → K) (hw : x *ᵥ (x *ᵥ w) = 0) : x *ᵥ w = 0 := by
    by_contra hw₀
    refine hne _ hw₀ hw ?_
    rw [dotProduct_mulVec_of_transpose_eq_neg hx, hw, zero_dotProduct, neg_zero]
  -- So the generalized `0`-eigenspace is the kernel, which is anisotropic, hence at most a line.
  have hker : LinearMap.ker (f ^ 2) = LinearMap.ker f := by
    refine le_antisymm (fun w hw => hsq w ?_) (by rw [sq]; exact LinearMap.ker_le_ker_comp f f)
    simpa only [LinearMap.mem_ker, sq, mul_apply_eq_comp, f, mulVecLin_apply] using hw
  have hV := (f.maxGenEigenspace_zero_eq_ker_of_ker_sq_eq hker).le
  have hK : finrank K (LinearMap.ker f) ≤ 1 := by
    by_contra! h2
    refine QuadraticForm.not_anisotropic_of_isAlgClosed (LinearMap.BilinMap.toQuadraticMap
      ((toLinearMap₂' K (1 : Matrix n n K) : (n → K) →ₗ[K] (n → K) →ₗ[K] K).domRestrict₁₂
        (LinearMap.ker f) (LinearMap.ker f))) h2 fun w hw => ?_
    by_contra hw₀
    exact hne w (by simpa using hw₀)
      (by simpa only [f, LinearMap.mem_ker, mulVecLin_apply] using w.property)
      (by simpa [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.domRestrict₁₂_apply,
        toLinearMap₂'_apply'] using hw)
  have := Submodule.finrank_mono hV
  omega

end Field

end Matrix
