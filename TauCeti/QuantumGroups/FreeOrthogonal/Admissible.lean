/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Frobenius.Transpose
import TauCeti.Algebra.Order.Ring.Abs

/-!
# The Hilbert–Schmidt bound for matrices with `F * F.map star = c • 1`

The free orthogonal quantum group `O_F^+` is defined for an invertible square matrix `F` whose
product with its entrywise conjugate `F.map star` is a real scalar, `F * F.map star = c • 1`. Its
fundamental representation has the conjugate solution `E(1) = ∑ᵢⱼ F_ji eᵢ ⊗ eⱼ`, of squared norm
`∑ᵢⱼ ‖F_ij‖²`, whose zigzag is `c` times the identity. Normalizing by `√|c|`, the norm product of
this solution is `∑ᵢⱼ ‖F_ij‖² / |c|`, an upper bound for the intrinsic dimension of the fundamental
representation.

This file proves the arithmetic-geometric mean bound for that quantity: if `F * F.map star = c • 1`
for an `n × n` matrix `F`, then `n |c| ≤ ∑ᵢⱼ ‖F_ij‖²`, with equality exactly when `F` is a scalar
multiple of a unitary matrix. The proof rests on the identity
`∑ᵢⱼ ‖F_ji - ε F_ij‖² = 2 (∑ᵢⱼ ‖F_ij‖² - ε re tr (F * F.map star))` for a sign `ε`
(`Matrix.sum_norm_sub_mul_sq`, from `TauCeti.Analysis.Matrix.Frobenius.Transpose`):
taking `ε = 1` for `c ≥ 0` and `ε = -1` otherwise, where `tr (F * F.map star) = n c`,
the left side vanishes exactly when `Fᵀ = ε F`,
which turns `F * F.map star = c • 1` into `F Fᴴ = |c| • 1`.

## Main statements

* `Matrix.card_mul_abs_le_sum_norm_sq`: `n |c| ≤ ∑ᵢⱼ ‖F_ij‖²` when `F * F.map star = c • 1`.
* `Matrix.sum_norm_sq_eq_card_mul_abs_iff`: equality holds exactly when `F` is a scalar multiple
  of a unitary matrix. The intermediate identity `F Fᴴ = |c| • 1` from
  `Matrix.mul_conjTranspose_eq_of_sum_norm_sq_eq` is used to establish the forward direction;
  `Matrix.sum_norm_sq_smul_eq_card_mul_abs` proves the reverse direction.

## References

* T. Banica, *Théorie des représentations du groupe quantique compact libre O(n)*,
  C. R. Acad. Sci. Paris Sér. I Math. 322 (1996), 241–244, Proposition 1 and Lemma 1.
* S. Malacarne, *Woronowicz's Tannaka–Krein duality and free orthogonal quantum groups*,
  Math. Scand. 122 (2018), 151–160, §2 and Lemma 2.1.
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]

variable [DecidableEq n] {c : ℝ}

/-- The real part of `tr (F * F.map star)` is `c n` when `F * F.map star = c • 1`. -/
private theorem re_trace_mul_map_star {F : Matrix n n 𝕜} (hF : F * F.map star = (c : 𝕜) • 1) :
    RCLike.re (F * F.map star).trace = c * Fintype.card n := by
  rw [hF, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, ← RCLike.ofReal_natCast,
    ← RCLike.ofReal_mul, RCLike.ofReal_re]

/-- If `F * F.map star = c • 1` for an `n × n` matrix `F`, then `n |c|` is at most the squared
Hilbert–Schmidt norm `∑ᵢⱼ ‖F_ij‖²` of `F`. -/
theorem card_mul_abs_le_sum_norm_sq (F : Matrix n n 𝕜) (hF : F * F.map star = (c : 𝕜) • 1) :
    (Fintype.card n : ℝ) * |c| ≤ ∑ i, ∑ j, ‖F i j‖ ^ 2 := by
  have h := norm_trace_mul_le_frobenius_norm F (F.map star)
  rw [hF, trace_smul, trace_one, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
    RCLike.norm_natCast, frobenius_norm_map_eq F star norm_star, ← sq,
    frobenius_norm_sq_eq_sum_norm_sq] at h
  simpa only [mul_comm] using h

/-- If `F * F.map star = c • 1` and the squared Hilbert–Schmidt norm of `F` is `n |c|`, then
`F Fᴴ = |c| • 1`. -/
theorem mul_conjTranspose_eq_of_sum_norm_sq_eq (F : Matrix n n 𝕜)
    (hF : F * F.map star = (c : 𝕜) • 1) (heq : ∑ i, ∑ j, ‖F i j‖ ^ 2 = Fintype.card n * |c|) :
    F * Fᴴ = ((|c| : ℝ) : 𝕜) • 1 := by
  obtain ⟨ε, hε, hεc⟩ := TauCeti.exists_sq_eq_one_mul_eq_abs c
  -- Equality forces `Fᵀ = ε F`.
  have h : ∑ i, ∑ j, ‖F j i - (ε : 𝕜) * F i j‖ ^ 2 = 0 := by
    rw [F.sum_norm_sub_mul_sq hε, re_trace_mul_map_star hF, ← mul_assoc, hεc, heq]
    ring
  have hT : Fᵀ = (ε : 𝕜) • F := by
    have : ‖Fᵀ - (ε : 𝕜) • F‖ ^ 2 = 0 := by
      simpa only [frobenius_norm_sq_eq_sum_norm_sq, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, transpose_apply] using h
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 this))
  -- So the entrywise conjugate of `F` is `ε • Fᴴ`.
  have hbar : F.map star = (ε : 𝕜) • Fᴴ := by
    rw [← transpose_conjTranspose, hT, conjTranspose_smul, RCLike.star_def,
      RCLike.conj_ofReal]
  have h2 := congrArg ((ε : 𝕜) • ·) hF
  simp only [hbar, Matrix.mul_smul, smul_smul, ← RCLike.ofReal_mul, hεc] at h2
  rwa [← sq, hε, RCLike.ofReal_one, one_smul] at h2

/-- If a scalar multiple `r • U` of a unitary matrix satisfies `F * F.map star = c • 1`, then its
squared Hilbert–Schmidt norm is `n |c|`. -/
theorem sum_norm_sq_smul_eq_card_mul_abs {r : 𝕜} {U : Matrix n n 𝕜}
    (hU : U ∈ Matrix.unitaryGroup n 𝕜) (hF : r • U * (r • U).map star = (c : 𝕜) • 1) :
    ∑ i, ∑ j, ‖(r • U) i j‖ ^ 2 = Fintype.card n * |c| := by
  have hV : U * U.map star ∈ Matrix.unitaryGroup n 𝕜 :=
    mul_mem hU (Matrix.map_star_mem_unitaryGroup_iff.2 hU)
  -- Taking norms in `hF`, with `U * U.map star` unitary, gives `‖r‖² √n = |c| √n`.
  have h := congrArg norm hF
  rw [Matrix.map_smul' star r U star_mul', Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, norm_smul, norm_mul, norm_star, norm_smul, RCLike.norm_ofReal,
    frobenius_norm_of_mem_unitaryGroup _ hV,
    frobenius_norm_of_mem_unitaryGroup _ (one_mem _)] at h
  have hn := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card n))
  -- Multiplying by `√n`, the squared Hilbert–Schmidt norm `‖r‖² n` of `r • U` is `n |c|`.
  rw [← frobenius_norm_sq_eq_sum_norm_sq, norm_smul, mul_pow,
    frobenius_norm_sq_of_mem_unitaryGroup U hU]
  calc ‖r‖ ^ 2 * Fintype.card n = ‖r‖ * ‖r‖ * √(Fintype.card n) * √(Fintype.card n) := by
        rw [mul_assoc _ √_, hn, sq]
    _ = Fintype.card n * |c| := by rw [h, mul_assoc, hn, mul_comm]

open scoped ComplexOrder in
/-- If `F * F.map star = c • 1` for an `n × n` matrix `F`, then the squared Hilbert–Schmidt norm of
`F` equals `n |c|` exactly when `F` is a scalar multiple of a unitary matrix. -/
theorem sum_norm_sq_eq_card_mul_abs_iff (F : Matrix n n 𝕜) (hF : F * F.map star = (c : 𝕜) • 1) :
    ∑ i, ∑ j, ‖F i j‖ ^ 2 = Fintype.card n * |c| ↔
      ∃ r : 𝕜, ∃ U ∈ Matrix.unitaryGroup n 𝕜, F = r • U := by
  refine ⟨fun heq ↦ ?_, fun ⟨r, U, hU, hrU⟩ ↦ hrU ▸ sum_norm_sq_smul_eq_card_mul_abs hU (hrU ▸ hF)⟩
  have hFF := F.mul_conjTranspose_eq_of_sum_norm_sq_eq hF heq
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨0, 1, one_mem _, ?_⟩
    simpa using Matrix.self_mul_conjTranspose_eq_zero.1 (by simpa using hFF)
  -- Otherwise `F / √|c|` is unitary.
  have hs : (0 : ℝ) < Real.sqrt |c| := Real.sqrt_pos.2 (abs_pos.2 hc)
  refine ⟨(Real.sqrt |c| : 𝕜), ((Real.sqrt |c| : 𝕜)⁻¹) • F, ?_, ?_⟩
  · have hscalar : ((Real.sqrt |c| : 𝕜)⁻¹ * star (Real.sqrt |c| : 𝕜)⁻¹) *
        ((|c| : ℝ) : 𝕜) = 1 := by
      rw [star_inv₀, RCLike.star_def, RCLike.conj_ofReal, ← mul_inv,
        ← RCLike.ofReal_mul, Real.mul_self_sqrt (abs_nonneg c)]
      exact inv_mul_cancel₀ (by exact_mod_cast abs_ne_zero.2 hc)
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      smul_mul_smul_comm, hFF, smul_smul, hscalar, one_smul]
  · rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hs.ne'), one_smul]

end Matrix
