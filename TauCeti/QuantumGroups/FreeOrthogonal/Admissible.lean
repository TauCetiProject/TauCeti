/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.RowOrthogonal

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
`∑ᵢⱼ ‖F_ji - ε F_ij‖² = 2 (∑ᵢⱼ ‖F_ij‖² - ε re tr (F * F.map star))` for a sign `ε`: taking `ε` the
sign of `c`, where `tr (F * F.map star) = n c`, the left side vanishes exactly when `Fᵀ = ε F`,
which turns `F * F.map star = c • 1` into `F Fᴴ = |c| • 1`.

## Main statements

* `Matrix.sum_norm_sub_mul_sq`: the identity above.
* `Matrix.card_mul_abs_le_sum_norm_sq`: `n |c| ≤ ∑ᵢⱼ ‖F_ij‖²` when `F * F.map star = c • 1`.
* `Matrix.sum_norm_sq_eq_card_mul_abs_iff`: equality holds exactly when `F` is a scalar multiple
  of a unitary matrix; `Matrix.mul_conjTranspose_eq_of_sum_norm_sq_eq` and
  `Matrix.sum_norm_sq_smul_eq_card_mul_abs` are its two directions.

## References

* T. Banica, *Théorie des représentations du groupe quantique compact libre O(n)*,
  C. R. Acad. Sci. Paris Sér. I Math. 322 (1996), 241–244, Proposition 1 and Lemma 1.
* S. Malacarne, *Woronowicz's Tannaka–Krein duality and free orthogonal quantum groups*,
  Math. Scand. 122 (2018), 151–160, §2 and Lemma 2.1.
-/

public section

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]

/-- For a real sign `ε`, the entries of `Fᵀ - ε F` measure the gap between the squared
Hilbert–Schmidt norm of `F` and `ε` times the real part of `tr (F * F.map star)`. -/
theorem sum_norm_sub_mul_sq (F : Matrix n n 𝕜) {ε : ℝ} (hε : ε ^ 2 = 1) :
    ∑ i, ∑ j, ‖F j i - (ε : 𝕜) * F i j‖ ^ 2 =
      2 * (∑ i, ∑ j, ‖F i j‖ ^ 2 - ε * RCLike.re (F * F.map star).trace) := by
  have h (i j : n) : ‖F j i - (ε : 𝕜) * F i j‖ ^ 2 =
      ‖F j i‖ ^ 2 + ‖F i j‖ ^ 2 - 2 * ε * RCLike.re (F i j * star (F j i)) := by
    simp only [RCLike.norm_sq_eq_def, map_sub, RCLike.mul_re, RCLike.mul_im, RCLike.ofReal_re,
      RCLike.ofReal_im, RCLike.star_def, RCLike.conj_re, RCLike.conj_im]
    linear_combination (RCLike.re (F i j) ^ 2 + RCLike.im (F i j) ^ 2) * hε
  have htr : (F * F.map star).trace = ∑ i, ∑ j, F i j * star (F j i) := by
    simp [Matrix.trace, Matrix.mul_apply]
  simp_rw [h, htr, map_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j ↦ ‖F j i‖ ^ 2)]
  ring_nf
  simp only [Finset.sum_mul]

variable [DecidableEq n] {c : ℝ}

/-- The real part of `tr (F * F.map star)` is `c n` when `F * F.map star = c • 1`. -/
private theorem re_trace_mul_map_star {F : Matrix n n 𝕜} (hF : F * F.map star = (c : 𝕜) • 1) :
    RCLike.re (F * F.map star).trace = c * Fintype.card n := by
  rw [hF, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, ← RCLike.ofReal_natCast,
    ← RCLike.ofReal_mul, RCLike.ofReal_re]

/-- Every real number is `ε |c|` for a sign `ε`. -/
private theorem exists_sq_eq_one_mul_eq_abs (c : ℝ) : ∃ ε : ℝ, ε ^ 2 = 1 ∧ ε * c = |c| := by
  rcases le_or_gt 0 c with h | h
  · exact ⟨1, by norm_num, by simp [abs_of_nonneg h]⟩
  · exact ⟨-1, by norm_num, by simp [abs_of_neg h]⟩

/-- If `F * F.map star = c • 1` for an `n × n` matrix `F`, then `n |c|` is at most the squared
Hilbert–Schmidt norm `∑ᵢⱼ ‖F_ij‖²` of `F`. -/
theorem card_mul_abs_le_sum_norm_sq (F : Matrix n n 𝕜) (hF : F * F.map star = (c : 𝕜) • 1) :
    (Fintype.card n : ℝ) * |c| ≤ ∑ i, ∑ j, ‖F i j‖ ^ 2 := by
  obtain ⟨ε, hε, hεc⟩ := exists_sq_eq_one_mul_eq_abs c
  have h := F.sum_norm_sub_mul_sq hε
  rw [re_trace_mul_map_star hF, ← mul_assoc, hεc] at h
  have : 0 ≤ ∑ i, ∑ j, ‖F j i - (ε : 𝕜) * F i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- If `F * F.map star = c • 1` and the squared Hilbert–Schmidt norm of `F` is `n |c|`, then
`F Fᴴ = |c| • 1`: in this case `Fᵀ = ε F` for the sign `ε` of `c`. -/
theorem mul_conjTranspose_eq_of_sum_norm_sq_eq (F : Matrix n n 𝕜)
    (hF : F * F.map star = (c : 𝕜) • 1) (heq : ∑ i, ∑ j, ‖F i j‖ ^ 2 = Fintype.card n * |c|) :
    F * Fᴴ = ((|c| : ℝ) : 𝕜) • 1 := by
  obtain ⟨ε, hε, hεc⟩ := exists_sq_eq_one_mul_eq_abs c
  -- Equality forces `Fᵀ = ε F`.
  have h : ∑ i, ∑ j, ‖F j i - (ε : 𝕜) * F i j‖ ^ 2 = 0 := by
    rw [F.sum_norm_sub_mul_sq hε, re_trace_mul_map_star hF, ← mul_assoc, hεc, heq]
    ring
  have hT (i j : n) : F j i = (ε : 𝕜) * F i j := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).1 h i (Finset.mem_univ _)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1 h0 j
      (Finset.mem_univ _)
    simpa [sub_eq_zero] using h1
  -- So the entrywise conjugate of `F` is `ε • Fᴴ`.
  have hbar : F.map star = (ε : 𝕜) • Fᴴ := by
    ext i j
    simp [hT j i, Matrix.conjTranspose_apply]
  have h2 := congrArg ((ε : 𝕜) • ·) hF
  simp only [hbar, Matrix.mul_smul, smul_smul, ← RCLike.ofReal_mul, hεc] at h2
  rwa [← sq, hε, RCLike.ofReal_one, one_smul] at h2

/-- If a scalar multiple `r • U` of a unitary matrix satisfies `F * F.map star = c • 1`, then its
squared Hilbert–Schmidt norm is `n |c|`. -/
theorem sum_norm_sq_smul_eq_card_mul_abs {r : 𝕜} {U : Matrix n n 𝕜}
    (hU : U ∈ Matrix.unitaryGroup n 𝕜) (hF : r • U * (r • U).map star = (c : 𝕜) • 1) :
    ∑ i, ∑ j, ‖(r • U) i j‖ ^ 2 = Fintype.card n * |c| := by
  -- The rows of a unitary matrix are unit vectors.
  have hrow (W : Matrix n n 𝕜) (hW : W ∈ Matrix.unitaryGroup n 𝕜) (i : n) :
      ∑ j, ‖W i j‖ ^ 2 = 1 := by
    have hW' : W * Wᴴ = (1 : 𝕜) • 1 := by
      rw [one_smul, ← Matrix.star_eq_conjTranspose, ← Matrix.mem_unitaryGroup_iff.1 hW]
    exact_mod_cast ofReal_sum_norm_sq_eq_of_mul_conjTranspose_eq_smul_one hW' i
  have hsum : ∑ i, ∑ j, ‖(r • U) i j‖ ^ 2 = Fintype.card n * ‖r‖ ^ 2 := by
    simp [norm_mul, mul_pow, ← Finset.mul_sum, hrow U hU]
  rw [hsum]
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i⟩⟩
  · simp
  congr 1
  -- Since `V = U * U.map star` is unitary and `‖r‖ ^ 2 • V = c • 1`, `‖r‖ ^ 4 = c ^ 2`.
  have hV : U * U.map star ∈ Matrix.unitaryGroup n 𝕜 :=
    mul_mem hU (Matrix.map_star_mem_unitaryGroup_iff.2 hU)
  have hF' (j : n) : ‖r‖ ^ 2 * ‖(U * U.map star) i j‖ = |c| * ‖(1 : Matrix n n 𝕜) i j‖ := by
    have e : (r • U * (r • U).map star) i j = (r * star r) * (U * U.map star) i j := by
      simp only [Matrix.mul_apply, Finset.mul_sum, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul, star_mul']
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h := congrArg norm (congrFun₂ hF i j)
    rwa [e, norm_mul, norm_mul, norm_star, Matrix.smul_apply, norm_smul, RCLike.norm_ofReal,
      ← sq] at h
  have h4 : (‖r‖ ^ 2) ^ 2 = |c| ^ 2 := by
    have h := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ congrArg (· ^ 2) (hF' j)
    simp only [mul_pow, ← Finset.mul_sum, hrow _ hV, hrow 1 (one_mem _)] at h
    simpa using h
  exact (pow_left_inj₀ (by positivity) (abs_nonneg c) two_ne_zero).1 h4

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
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, hFF, smul_smul, smul_smul, star_inv₀,
      RCLike.star_def, RCLike.conj_ofReal, ← mul_inv, ← RCLike.ofReal_mul,
      Real.mul_self_sqrt (abs_nonneg c), ← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
      inv_mul_cancel₀ (abs_ne_zero.2 hc), RCLike.ofReal_one, one_smul]
  · rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hs.ne'), one_smul]

end Matrix
