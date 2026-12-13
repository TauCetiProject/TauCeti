/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.CompNegX
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair
import TauCeti.LinearAlgebra.QuadraticForm.Complex
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.Data.Matrix.Block

/-!
# The zero eigenvalue of a skew-symmetric matrix

A skew-symmetric matrix `x`, `xᵀ = -x`, of size `n` has `χ(-X) = (-1)ⁿ χ(X)` for its
characteristic polynomial `χ` (`Matrix.charpoly_comp_neg_X_of_transpose_eq_neg`), so when `2 ≠ 0`
the multiplicity of `0` as a root of `χ` has the parity of `n`
(`Matrix.even_rootMultiplicity_zero_charpoly_iff_of_transpose_eq_neg`). In odd size `0` is
therefore always an eigenvalue, and it is the eigenvalues beyond this forced one that matter for
the orthogonal Gan–Gross–Prasad pairs.

The dot product makes `x` skew-adjoint, so `v ⬝ᵥ x v = 0` and an eigenvector for a nonzero
eigenvalue is isotropic (`Matrix.dotProduct_self_eq_zero_of_mulVec_eq_smul`). For the eigenvalue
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
* `Matrix.dotProduct_self_eq_zero_of_mulVec_eq_smul`: eigenvectors for nonzero eigenvalues are
  isotropic.
* `Matrix.transpose_toBlocks₁₁_of_transpose_eq_neg`: the leading block of a skew-symmetric block
  matrix is skew-symmetric.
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

/-- A skew-symmetric matrix `x` over a domain in which `2 ≠ 0` satisfies `v ⬝ᵥ x v = 0`. -/
theorem dotProduct_mulVec_self_eq_zero_of_transpose_eq_neg [IsDomain R] [NeZero (2 : R)]
    (hx : xᵀ = -x) (v : n → R) : v ⬝ᵥ (x *ᵥ v) = 0 := by
  have h : v ⬝ᵥ (x *ᵥ v) = -(v ⬝ᵥ (x *ᵥ v)) := by
    conv_lhs =>
      rw [dotProduct_mulVec, ← mulVec_transpose, hx, neg_mulVec, neg_dotProduct, dotProduct_comm]
  have h2 : (2 : R) * (v ⬝ᵥ (x *ᵥ v)) = 0 := by linear_combination h
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- An eigenvector of a skew-symmetric matrix for a nonzero eigenvalue is isotropic for the dot
product, over a domain in which `2 ≠ 0`. -/
theorem dotProduct_self_eq_zero_of_mulVec_eq_smul [IsDomain R] [NeZero (2 : R)]
    (hx : xᵀ = -x) {c : R} (hc : c ≠ 0) {v : n → R} (hv : x *ᵥ v = c • v) : v ⬝ᵥ v = 0 := by
  have h := dotProduct_mulVec_self_eq_zero_of_transpose_eq_neg hx v
  rw [hv, dotProduct_smul, smul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left hc

end CommRing

/-- The leading block of a skew-symmetric block matrix is skew-symmetric. -/
theorem transpose_toBlocks₁₁_of_transpose_eq_neg {ι κ : Type*} [Neg R]
    {x : Matrix (ι ⊕ κ) (ι ⊕ κ) R} (hx : xᵀ = -x) : x.toBlocks₁₁ᵀ = -x.toBlocks₁₁ := by
  ext i j
  simpa [toBlocks₁₁] using congrFun (congrFun hx (Sum.inl i)) (Sum.inl j)

section Field

variable [DecidableEq n] [Field K] {x : Matrix n n K}

/-- `X²` divides the characteristic polynomial exactly when the generalized `0`-eigenspace of `x`
acting on column vectors has dimension at least two. -/
private theorem X_sq_dvd_charpoly_iff_two_le_finrank (x : Matrix n n K) :
    X ^ 2 ∣ x.charpoly ↔
      2 ≤ finrank K (Module.End.maxGenEigenspace x.mulVecLin 0) := by
  rw [LinearMap.finrank_maxGenEigenspace_eq, charpoly_mulVecLin,
    le_rootMultiplicity_iff (charpoly_monic x).ne_zero, map_zero, sub_zero]

/-- If a skew-symmetric matrix has a nonzero isotropic vector in its kernel, then `X²` divides its
characteristic polynomial: `0` is not a simple eigenvalue. -/
theorem X_sq_dvd_charpoly_of_mulVec_eq_zero (hx : xᵀ = -x) {v : n → K} (hv₀ : v ≠ 0)
    (hv : x *ᵥ v = 0) (hvv : v ⬝ᵥ v = 0) : X ^ 2 ∣ x.charpoly := by
  rw [X_sq_dvd_charpoly_iff_two_le_finrank]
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
  rw [X_sq_dvd_charpoly_iff_two_le_finrank] at h
  set f : Module.End K (n → K) := x.mulVecLin
  -- A vector killed by `x²` is killed by `x`: its image under `x` is an isotropic kernel vector.
  have hsq (w : n → K) (hw : x *ᵥ (x *ᵥ w) = 0) : x *ᵥ w = 0 := by
    by_contra hw₀
    refine hne _ hw₀ hw ?_
    rw [dotProduct_mulVec, ← mulVec_transpose, hx, neg_mulVec, hw, neg_zero, zero_dotProduct]
  have hpow (k : ℕ) (w : n → K) (hw : (f ^ k) w = 0) : f w = 0 := by
    induction k generalizing w with
    | zero => simp_all
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp] at hw
      exact hsq w (ih (f w) hw)
  -- So the generalized `0`-eigenspace is the kernel, which is anisotropic, hence at most a line.
  have hV : f.maxGenEigenspace 0 ≤ LinearMap.ker f := fun w hw => by
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hw
    simp only [zero_smul, sub_zero] at hk
    exact hpow k w hk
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
