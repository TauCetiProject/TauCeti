/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.DotProduct
import TauCeti.Analysis.RCLike.Basic
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Householder

/-!
# Householder reflectors

Over `𝕜 = ℝ` or `ℂ`, the Householder reflector in a vector `v` is the matrix
`H = I - 2 v vᴴ / (vᴴ v)`; it is `I` for `v = 0`, by the junk value `2 / 0 = 0`. It fixes the
vectors orthogonal to `v` and sends `v` to `-v`. A reflector is a Hermitian involution, hence
unitary.

Reflectors introduce zeros: for every vector `x` and index `i₀`, let `r = ‖x‖₂`, and let `ω` be a
phase, `|ω| = 1`, with `conj ω * x i₀ = |x i₀|` (any phase when `x i₀ = 0`). The reflector in
`v = x + ω r e_{i₀}` sends `x` to `-ω r e_{i₀}`, a multiple `γ` of the coordinate vector with
`|γ| = ‖x‖₂`. The phase makes `vᴴ x = r² + r |x i₀|` real, which a real choice of the multiple
does not achieve over `ℂ`.

## Main definitions

* `Matrix.householder v`: the Householder reflector `I - 2 v vᴴ / (vᴴ v)`.

## Main results

* `Matrix.householder_mulVec`: the reflector sends `x` to `x - (2 vᴴ x / vᴴ v) v`.
* `Matrix.householder_mulVec_self`, `Matrix.householder_mulVec_of_star_dotProduct_eq_zero`: the
  reflector sends `v` to `-v` and fixes the vectors orthogonal to `v`.
* `Matrix.conjTranspose_householder`, `Matrix.householder_mul_self`,
  `Matrix.householder_mem_unitary`: a reflector is Hermitian, is its own inverse, and is unitary;
  `Matrix.householder_conjTranspose_and_mul_self` collects the three.
* `Matrix.householder_add_smul_single_mulVec`: the reflector in `x + ω ‖x‖₂ e_{i₀}` sends `x` to
  `-ω ‖x‖₂ e_{i₀}`.
* `Matrix.exists_householder_mulVec_eq`: some reflector maps `x` to a multiple `γ` of the
  `i₀`-th coordinate vector, with `|γ|² = ‖x‖₂²`.

## References

* G. H. Golub, C. F. Van Loan, *Matrix Computations*, 4th ed., §5.1.2.
* L. N. Trefethen, D. Bau, *Numerical Linear Algebra*, Lecture 10.
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The **Householder reflector** `I - 2 v vᴴ / (vᴴ v)` in the vector `v`. It is `I` for
`v = 0`, by the junk value `2 / 0 = 0`. -/
noncomputable def householder (v : n → 𝕜) : Matrix n n 𝕜 :=
  1 - (2 / (star v ⬝ᵥ v)) • vecMulVec v (star v)

/-- The defining formula of the Householder reflector. -/
theorem householder_def (v : n → 𝕜) :
    householder v = 1 - (2 / (star v ⬝ᵥ v)) • vecMulVec v (star v) :=
  (rfl)

/-- The Householder reflector in the zero vector is the identity. -/
@[simp]
theorem householder_zero : householder (0 : n → 𝕜) = 1 := by
  simp [householder_def]

/-- The Householder reflector in `v` sends `x` to `x - (2 vᴴ x / vᴴ v) v`. -/
theorem householder_mulVec (v x : n → 𝕜) :
    householder v *ᵥ x = x - (2 / (star v ⬝ᵥ v) * (star v ⬝ᵥ x)) • v := by
  rw [householder_def, one_sub_smul_vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

/-- The Householder reflector in `v` sends `v` to `-v`. -/
@[simp]
theorem householder_mulVec_self (v : n → 𝕜) : householder v *ᵥ v = -v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [householder_mulVec, div_mul_cancel₀ _ (dotProduct_star_self_eq_zero.not.2 hv),
      two_smul, sub_add_cancel_left]

/-- The Householder reflector in `v` fixes every vector `x` orthogonal to `v`. -/
theorem householder_mulVec_of_star_dotProduct_eq_zero {v x : n → 𝕜} (h : star v ⬝ᵥ x = 0) :
    householder v *ᵥ x = x := by
  rw [householder_mulVec, h, mul_zero, zero_smul, sub_zero]

/-- A Householder reflector is Hermitian. -/
@[simp]
theorem conjTranspose_householder (v : n → 𝕜) : (householder v)ᴴ = householder v := by
  have h : star (star v ⬝ᵥ v) = star v ⬝ᵥ v := (star_dotProduct (v := v) (w := v)).symm
  rw [householder_def, conjTranspose_sub, conjTranspose_one, conjTranspose_smul,
    conjTranspose_vecMulVec, star_star, star_div₀, star_ofNat, h]

/-- A Householder reflector is unitary. -/
theorem householder_mem_unitary (v : n → 𝕜) : householder v ∈ unitary (Matrix n n 𝕜) := by
  set s : ℝ := ∑ i, ‖v i‖ ^ 2
  have hvv : star v ⬝ᵥ v = algebraMap ℝ 𝕜 s := by
    simp [s, dotProduct, RCLike.conj_mul]
  rw [householder_def, hvv, ← map_ofNat (algebraMap ℝ 𝕜) 2, ← map_div₀, algebraMap_smul]
  refine one_sub_smul_vecMulVec_mem_unitary hvv ?_
  rcases eq_or_ne s 0 with hs | hs
  · simp [hs]
  · field_simp

/-- A Householder reflector is its own inverse. -/
@[simp]
theorem householder_mul_self (v : n → 𝕜) : householder v * householder v = 1 := by
  have h := Unitary.star_mul_self_of_mem (householder_mem_unitary v)
  rwa [star_eq_conjTranspose, conjTranspose_householder] at h

/-- A Householder reflector is Hermitian, is its own inverse, and is unitary. -/
theorem householder_conjTranspose_and_mul_self (v : n → 𝕜) :
    (householder v)ᴴ = householder v ∧ householder v * householder v = 1 ∧
      householder v ∈ unitary (Matrix n n 𝕜) :=
  ⟨conjTranspose_householder v, householder_mul_self v, householder_mem_unitary v⟩

/-- **Householder reflectors introduce zeros.** Let `r = ‖x‖₂` and let `ω` be a phase with
`conj ω * x i₀ = |x i₀|`. The reflector in `x + ω r e_{i₀}` sends `x` to `-ω r e_{i₀}`. -/
theorem householder_add_smul_single_mulVec {x : n → 𝕜} {i₀ : n} {ω : 𝕜}
    (hω : star ω * ω = 1) (hωx : star ω * x i₀ = ‖x i₀‖) :
    householder (x + (ω * Real.sqrt (∑ i, ‖x i‖ ^ 2)) • Pi.single i₀ 1) *ᵥ x =
      Pi.single i₀ (-(ω * Real.sqrt (∑ i, ‖x i‖ ^ 2))) := by
  set r := Real.sqrt (∑ i, ‖x i‖ ^ 2) with hr
  have hS : star x ⬝ᵥ x = (r : 𝕜) ^ 2 := by
    rw [hr, ← RCLike.ofReal_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity)]
    simp [dotProduct, RCLike.conj_mul]
  rcases eq_or_ne r 0 with h0 | h0
  · have hx : x = 0 := dotProduct_star_self_eq_zero.1 (by rw [hS, h0]; simp)
    simp [hx, h0]
  have hωx' : ω * star (x i₀) = ‖x i₀‖ := by
    simpa using congrArg star hωx
  have hω' : ω * star ω = 1 := by rw [mul_comm, hω]
  rw [RCLike.star_def] at hωx hωx' hω'
  have hD : ((r ^ 2 + r * ‖x i₀‖ : ℝ) : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.2 (by positivity)
  set v := x + (ω * r) • Pi.single i₀ (1 : 𝕜)
  have hvx : star v ⬝ᵥ x = ((r ^ 2 + r * ‖x i₀‖ : ℝ) : 𝕜) := by
    simp only [v, star_add, star_smul, Pi.star_single, star_one, add_dotProduct,
      smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul, hS, star_mul',
      RCLike.star_def, RCLike.conj_ofReal]
    push_cast
    linear_combination (r : 𝕜) * hωx
  have hvv : star v ⬝ᵥ v = 2 * ((r ^ 2 + r * ‖x i₀‖ : ℝ) : 𝕜) := by
    rw [show v = x + (ω * r) • Pi.single i₀ (1 : 𝕜) from rfl, dotProduct_add, ← hvx,
      dotProduct_smul, dotProduct_single, hvx]
    simp only [star_add, Pi.add_apply, Pi.smul_apply, Pi.star_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one, star_mul', RCLike.star_def, RCLike.conj_ofReal]
    push_cast
    linear_combination (r : 𝕜) * hωx' + (r : 𝕜) ^ 2 * hω'
  rw [householder_mulVec, hvv, hvx, div_mul_eq_mul_div, mul_comm (2 : 𝕜),
    mul_div_mul_right _ _ two_ne_zero, div_self hD, one_smul]
  ext k
  rcases eq_or_ne k i₀ with rfl | hk
  · simp [v]
  · simp [v, hk]

/-- **Householder reflectors introduce zeros.** For every vector `x` and index `i₀`, some
Householder reflector maps `x` to a multiple `γ` of the `i₀`-th coordinate vector, with
`|γ|² = ‖x‖₂²`. -/
theorem exists_householder_mulVec_eq (x : n → 𝕜) (i₀ : n) :
    ∃ (v : n → 𝕜) (γ : 𝕜),
      householder v *ᵥ x = Pi.single i₀ γ ∧ ‖γ‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  obtain ⟨ω, hω, hωx⟩ : ∃ ω : 𝕜, star ω * ω = 1 ∧ star ω * x i₀ = ‖x i₀‖ := by
    rcases eq_or_ne (x i₀) 0 with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨‖x i₀‖⁻¹ • x i₀, RCLike.star_inv_norm_smul_mul_self h,
        RCLike.star_inv_norm_smul_mul h⟩
  refine ⟨_, _, householder_add_smul_single_mulVec hω hωx, ?_⟩
  have hω1 : ‖ω‖ = 1 := by
    have h : ((‖ω‖ ^ 2 : ℝ) : 𝕜) = 1 := by
      rw [← hω, RCLike.star_def, RCLike.conj_mul]
      push_cast
      ring
    have h' : ‖ω‖ ^ 2 = 1 := by exact_mod_cast h
    nlinarith [norm_nonneg ω]
  rw [norm_neg, norm_mul, hω1, one_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity)]

end Matrix
