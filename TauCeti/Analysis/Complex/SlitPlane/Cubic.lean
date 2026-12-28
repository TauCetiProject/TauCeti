/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Slit-plane bounds for cubic transformations

The phase of a quotient of powers controls its membership in the slit plane. We apply this
to the rational map of DLMF 15.8.31 and to the sector corresponding to Ramanujan's lens
in DLMF 15.8.33. See <https://dlmf.nist.gov/15.8.v>.

The argument estimate for the first map is adapted from B. Braams, `lean-DLMF`,
<https://github.com/bjbraams/lean-DLMF>, `DLMF/Hypergeometric/FurtherTransformations/Cubic.lean`
(`cubic_map_mem_cutPlane`).
-/

public section

namespace Complex

open scoped ComplexConjugate Real

/-- A quotient of powers lies in the slit plane if the difference of the scaled principal
arguments lies strictly between `-π` and `π`. -/
theorem pow_div_pow_mem_slitPlane_of_abs_arg_sub_lt {p q : ℂ} {m n : ℕ} (hp : p ≠ 0)
    (hq : q ≠ 0) (h : |m * p.arg - n * q.arg| < π) : p ^ m / q ^ n ∈ slitPlane := by
  have he : exp (m • log p - n • log q) = p ^ m / q ^ n := by
    simp only [exp_sub, exp_nsmul, exp_log hp, exp_log hq]
  rw [← he]
  exact exp_mem_slitPlane_of_abs_im_lt (by simpa [log_im] using h)

/-- The open sector of half-angle `π/3` excludes the origin. -/
theorem abs_im_lt_sqrt_three_mul_re_iff {t : ℂ} :
    |t.im| < √3 * t.re ↔ t ≠ 0 ∧ |t.arg| < π / 3 := by
  by_cases hre : 0 < t.re
  · simp only [and_iff_right (ne_zero_of_re_pos hre), arg_eq_arctan_of_re_pos hre,
      ← Real.arctan_sqrt_three, abs_lt, ← Real.arctan_neg,
      Real.arctan_lt_arctan_iff, lt_div_iff₀ hre,
      div_lt_iff₀ hre, neg_mul]
  · constructor
    · exact fun h => (hre (pos_of_mul_pos_right ((abs_nonneg _).trans_lt h)
        (Real.sqrt_nonneg 3))).elim
    · rintro ⟨ht, h⟩
      exact (hre ((abs_arg_lt_pi_div_two_iff.mp
        (h.trans (by linarith [Real.pi_pos]))).resolve_right ht)).elim

/-- If `|Im t| < √3 Re t`, that is `|arg t| < π/3` and `t ≠ 0`, then `t³` lies in the slit plane. -/
theorem pow_three_mem_slitPlane_of_abs_im_lt {t : ℂ} (h : |t.im| < √3 * t.re) :
    t ^ 3 ∈ slitPlane := by
  obtain ⟨ht, ha⟩ := abs_im_lt_sqrt_three_mul_re_iff.mp h
  have hb : |(3 : ℕ) * t.arg - (0 : ℕ) * (1 : ℂ).arg| < π := by
    norm_num [abs_mul]
    linarith
  simpa using pow_div_pow_mem_slitPlane_of_abs_arg_sub_lt ht one_ne_zero hb

/-- The cubic map `ζ(z) = 27z²(z − 1)/(9z − 8)²` sends the half-plane `Re z < 8/9` into the cut
plane: `1 − ζ(z) = (4 − 3z)³/(8 − 9z)²` lies in the slit plane. -/
theorem one_sub_twenty_seven_mul_sq_mul_div_mem_slitPlane {z : ℂ} (hz : z.re < 8 / 9) :
    1 - 27 * z ^ 2 * (z - 1) / (9 * z - 8) ^ 2 ∈ slitPlane := by
  -- By symmetry under conjugation we may assume `Im z ≤ 0`.
  wlog hy : z.im ≤ 0 generalizing z
  · rw [← conj_mem_slitPlane]
    convert this (z := conj z) (by simpa using hz) (by rw [conj_im]; linarith) using 1
    simp [map_ofNat]
  set p : ℂ := 4 / 3 - z with hp
  set q : ℂ := 8 / 9 - z with hq
  have hqre : 0 < q.re := by simpa [hq] using (by linarith : z.re < 8 / 9)
  have hpre : 0 < p.re := by simpa [hp] using (by linarith : z.re < 4 / 3)
  have hq0 := ne_zero_of_re_pos hqre
  have hden : 9 * z - 8 = -(9 * q) := by rw [hq]; ring
  have hval : 1 - 27 * z ^ 2 * (z - 1) / (9 * z - 8) ^ 2 =
      ((3⁻¹ : ℝ) : ℂ) * (p ^ 3 / q ^ 2) := by
    rw [hden]
    push_cast
    field_simp
    rw [hp, hq]
    ring
  -- `Im z ≤ 0`, so `0 ≤ arg p ≤ arg q < π/2`, because `p = q + 4/9` lies further right.
  have hpim : p.im = q.im := by simp [hp, hq]
  have hqim : 0 ≤ q.im := by simpa [hq] using hy
  have hpq : 0 ≤ arg p ∧ arg p ≤ arg q := by
    refine ⟨arg_nonneg_iff.2 (hpim ▸ hqim), ?_⟩
    rw [arg_eq_arctan_of_re_pos hpre, arg_eq_arctan_of_re_pos hqre, hpim]
    exact Real.arctan_mono (div_le_div_of_nonneg_left hqim hqre (by norm_num [hp, hq]))
  have hq2 : arg q < π / 2 := (abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hqre))).2
  rw [hval]
  refine TauCeti.ofReal_mul_mem_slitPlane (by norm_num)
    (pow_div_pow_mem_slitPlane_of_abs_arg_sub_lt (ne_zero_of_re_pos hpre) hq0 ?_)
  norm_num [abs_lt]
  constructor <;> linarith

/-- The lens `|z − 1/4 ∓ (√3/4) i| < √3/2` is the set of `z` with `2|z|² + √3 |Im z| < 1 + Re z`. -/
theorem mem_ramanujanLens_iff {z : ℂ} :
    (‖z - (1 / 4 + √3 / 4 * I)‖ < √3 / 2 ∧ ‖z - (1 / 4 - √3 / 4 * I)‖ < √3 / 2) ↔
      2 * (z.re ^ 2 + z.im ^ 2) + √3 * |z.im| < 1 + z.re := by
  have hd := norm_sub_add_mul_I_lt_and_norm_sub_sub_mul_I_lt_iff
    (z := z) (a := 1 / 4) (b := √3 / 4) (r := √3 / 2) (by positivity)
  push_cast at hd
  rw [hd, abs_of_nonneg (by positivity : 0 ≤ √3 / 4), add_sq |z.im|, sq_abs]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor <;> intro h <;> linarith

/-- Ramanujan's lens lies in the open unit disk. -/
theorem norm_lt_one_of_mem_ramanujanLens {z : ℂ}
    (hz : ‖z - (1 / 4 + √3 / 4 * I)‖ < √3 / 2 ∧ ‖z - (1 / 4 - √3 / 4 * I)‖ < √3 / 2) :
    ‖z‖ < 1 := by
  have h := mem_ramanujanLens_iff.mp hz
  have hy := mul_nonneg (Real.sqrt_nonneg 3) (abs_nonneg z.im)
  have hx : z.re < 1 := by nlinarith [sq_nonneg z.im]
  rw [← sq_lt_one_iff₀ (norm_nonneg _), ← normSq_eq_norm_sq, normSq_apply]
  nlinarith

/-- The denominator of Ramanujan's fractional linear map is nonzero throughout the lens. -/
theorem one_add_two_mul_ne_zero_of_mem_ramanujanLens {z : ℂ}
    (hz : ‖z - (1 / 4 + √3 / 4 * I)‖ < √3 / 2 ∧ ‖z - (1 / 4 - √3 / 4 * I)‖ < √3 / 2) :
    1 + 2 * z ≠ 0 := by
  have h := mem_ramanujanLens_iff.mp hz
  have hy := mul_nonneg (Real.sqrt_nonneg 3) (abs_nonneg z.im)
  apply ne_zero_of_re_pos
  simp only [add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
  nlinarith [sq_nonneg z.im]

/-- Ramanujan's lens is the preimage of the punctured sector of half-angle `π/3`.
The nonzero condition excludes both the zero and the pole of the fractional linear map. -/
theorem mem_ramanujanLens_iff_ne_zero_and_abs_arg_lt {z : ℂ} :
    (‖z - (1 / 4 + √3 / 4 * I)‖ < √3 / 2 ∧ ‖z - (1 / 4 - √3 / 4 * I)‖ < √3 / 2) ↔
      (1 - z) / (1 + 2 * z) ≠ 0 ∧ |arg ((1 - z) / (1 + 2 * z))| < π / 3 := by
  by_cases hd : 1 + 2 * z = 0
  · exact iff_of_false (fun h => one_add_two_mul_ne_zero_of_mem_ramanujanLens h hd)
      (by simp [hd])
  have hn := normSq_pos.mpr hd
  rw [mem_ramanujanLens_iff, ← abs_im_lt_sqrt_three_mul_re_iff, div_im, div_re,
    ← sub_div, ← add_div, abs_div, abs_of_pos hn, ← mul_div_assoc, div_lt_div_iff_of_pos_right hn]
  simp only [sub_im, sub_re, add_re, add_im, mul_re, mul_im, one_re, one_im, re_ofNat,
    im_ofNat, zero_mul, sub_zero, add_zero, zero_add, zero_sub]
  rw [show -z.im * (1 + 2 * z.re) - (1 - z.re) * (2 * z.im) = -(3 * z.im) by ring,
    abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hs : 0 < √3 := by positivity
  rw [← mul_lt_mul_iff_right₀ hs,
    mul_add, ← mul_assoc √3 √3, Real.mul_self_sqrt (by norm_num)]
  constructor <;> intro h <;> linarith

/-- Cubing the image of Ramanujan's lens gives a point of the slit plane. -/
theorem one_sub_div_one_add_two_mul_pow_three_mem_slitPlane_of_mem_ramanujanLens {z : ℂ}
    (hz : ‖z - (1 / 4 + √3 / 4 * I)‖ < √3 / 2 ∧ ‖z - (1 / 4 - √3 / 4 * I)‖ < √3 / 2) :
    ((1 - z) / (1 + 2 * z)) ^ 3 ∈ slitPlane :=
  pow_three_mem_slitPlane_of_abs_im_lt (abs_im_lt_sqrt_three_mul_re_iff.mpr
    (mem_ramanujanLens_iff_ne_zero_and_abs_arg_lt.mp hz))

end Complex
