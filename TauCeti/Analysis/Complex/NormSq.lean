/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import TauCeti.Algebra.Ring.Hom
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Circles centred on the real line

For two real points `c₁`, `c₂` of the complex plane, the difference of the two power functions
`|z - c|² - |C - c|²` is affine in the real part of `z` and vanishes when `z.re = C.re`
(`Complex.normSq_sub_ofReal_sub_normSq_sub_ofReal`). Hence the radical axis of two circles centred
on the real line, the set of points with the same power with respect to both, is a vertical line
when the centres are distinct, and it contains every intersection point of the two circles. This
file also records on which side of a second circle the points of such a circle lie, and that a
real point of a circle centred at a real point `m` lies on the sphere of the same centre and
radius in `ℝ` (`Real.mem_sphere_of_normSq_sub_eq`). Finally, it expresses the square of the
extended norm `‖w‖ₑ` through `normSq` (`Complex.eNorm_sq_eq_ofReal_normSq`), and its fourth power
as the square of that (`Complex.eNorm_pow_four_eq_ofReal_normSq_sq`), and records that a
nonnegative real number `r` has extended norm `ENNReal.ofReal r` in `ℂ` (`Complex.eNorm_of_nonneg`).
It also writes the inverse of `x ± y i` in coordinates, with denominator
`normSq (x ± y i) = x² + y²` (`Complex.inv_ofReal_add_ofReal_mul_I`,
`Complex.inv_ofReal_sub_ofReal_mul_I`), and the distance from `i` to a real point `r` is
`√(1 + r²)` (`Complex.norm_I_sub_ofReal`). Under a ring homomorphism to `ℂ`, a square root of an
integer `D` has norm `√|D|` (`RingHom.norm_apply_eq_sqrt_abs_of_sq_eq_intCast`).

## Main results

* `Complex.abs_re_mul_sq_add_norm_sq_le` bounds the norm of `x ^ 2 + a ^ 2` from below for real
  `x` and complex `a`. By `TauCeti.ofReal_sq_add_sq_ne_zero`, it cannot vanish when `a.re ≠ 0`.
* `RingHom.norm_apply_eq_sqrt_abs_of_sq_eq_intCast`: under a ring homomorphism to `ℂ`, a square
  root of an integer `D` has norm `√|D|`.
* `Complex.sq_norm_add_mul_conj`: the squared norm of `z + μ * conj z` in real coordinates.
* `Complex.nonneg_of_forall_norm_sub_le`: a complex number in all closed balls with centres
  `s + t * I`, for a fixed `s ≥ 0`, and with `0` on their boundary is a nonnegative real number.
* `Complex.norm_add_ofReal_sq`: the squared norm of a real translate, from `Complex.normSq_add`.
* `Complex.norm_one_add_ofReal_mul_sq`: `‖1 + t z‖ ^ 2 = 1 + 2 t Re z + t ^ 2 ‖z‖ ^ 2` for real `t`.
* `Complex.norm_ofReal_sq_add_one`: `‖t ^ 2 + 1‖ = 1 + t ^ 2` for real `t`.
* `Complex.normSq_sub_ofReal`: the squared distance to a real point, in coordinates.
* `Complex.sub_mul_sub_conj`: the monic quadratic with roots `r` and `conj r` is
  `w ^ 2 - 2 (re r) w + normSq r`, with real coefficients.
* `Complex.sq_norm_eq_of_sub_ofReal_sq_eq`: if `(z - m) ^ 2 = r` with `m` real and `r ≤ 0`,
  then `‖z‖ ^ 2 = m ^ 2 - r`.
* `Complex.inv_ofReal_add_ofReal_mul_I`, `Complex.inv_ofReal_sub_ofReal_mul_I`: the inverse of
  `x ± y i` in coordinates, `x / (x² + y²) ∓ (y / (x² + y²)) i`.
* `Complex.one_lt_norm_div_sub_one_iff`: the modulus of `z / (z - 1)` exceeds one precisely
  to the right of the line `re z = 1 / 2`, except at the pole.
* `Complex.one_lt_norm_add_one_div_sub_one_iff`: the modulus of the Cayley transform
  `(z + 1) / (z - 1)` exceeds one precisely on the open right half-plane, except at the pole.
* `TauCeti.setOf_norm_lt_and_norm_div_sub_one_lt`: a disc intersected with a bound on
  `‖z / (z - 1)‖` is a disc intersected with an Apollonius region.
* `Complex.norm_div_sub_one_lt_one_of_re_lt_half`: the corresponding bound in the left half-plane.
* `Real.norm_div_sub_one_lt_one_of_lt_half`: the same bound for a real argument.
* `Complex.re_inv_one_sub_sub_one_half`, `Complex.one_half_le_re_inv_one_sub_iff`,
  `Complex.re_inv_one_sub_eq_one_half_iff`, `Complex.one_half_lt_re_inv_one_sub_iff`: for `z ≠ 1`,
  the point `(1 - z)⁻¹` lies in the half-plane `re w ≥ 1 / 2` exactly when `‖z‖ ≤ 1`, on its
  boundary line exactly when `‖z‖ = 1`, and in its interior exactly when `‖z‖ < 1`.
* `Complex.one_add_sub_one_mul_ne_zero`: the function `1 + (z - 1) ν = z ν + (1 - ν)` does not
  vanish for `‖z‖ ≤ 1` and `re ν < 1 / 2`.
* `Complex.card_div_two_le_sum_re_inv_one_sub`: summed over `k` points `z ≠ 1` of the closed unit
  disc, `re (1 - z)⁻¹` is at least `k / 2`.
* `Complex.normSq_sub_ofReal_sub_normSq_sub_ofReal`: the radical-line identity.
* `Complex.norm_sq_add_I_mul_div_sqrt_two`: the squared norm of a normalized complex pair.
* `Complex.lt_normSq_sub_of_le_normSq_sub`: if the second of two circles has its centre to the
  right of the first, and the power of `a` with respect to the first is at most that with respect
  to the second, the points on or outside the first circle to the left of `a` lie strictly outside
  the second.
* `Complex.lt_normSq_sub_of_le_normSq_sub_of_sub_lt_sub`: the same, with the order of the centres
  witnessed by a point to the left of `a` at which the power with respect to the second circle
  minus that with respect to the first is larger than at `a`.
* `Complex.le_normSq_sub_of_le_normSq_sub`: points on or outside one circle, between two of its
  points that lie on or outside a second circle, lie on or outside the second circle.
* `Complex.norm_one_add_sq_div_sq_of_norm_eq`: on the circle `‖z‖ = R`, `‖1 + z² / R²‖` is
  `2 |re z| / R`.
* `Complex.sqrt_sq_add_sq_le_norm_add_mul_I`: a lower bound from a nonnegative real-coordinate
  margin at a fixed imaginary height.
* `Complex.norm_le_norm_of_im_eq_of_abs_re_le`: at a fixed imaginary part, the norm increases
  with the absolute value of the real part.
* `Complex.eNorm_sq_eq_ofReal_normSq`: `‖w‖ₑ ^ 2 = ENNReal.ofReal (normSq w)`.
* `Complex.eNorm_pow_four_eq_ofReal_normSq_sq`: `‖w‖ₑ ^ 4 = ENNReal.ofReal (normSq w) ^ 2`.
* `Complex.eNorm_of_nonneg`: `‖(r : ℂ)‖ₑ = ENNReal.ofReal r` for `0 ≤ r`.
-/

public section

namespace Complex

/-- The squared norm of a complex number with real part `x` and imaginary part `y`, divided by
`√2`, is `(x ^ 2 + y ^ 2) / 2`. -/
theorem norm_sq_add_I_mul_div_sqrt_two (x y : ℝ) :
    ‖((x : ℂ) + I * y) / (Real.sqrt 2 : ℝ)‖ ^ 2 = (x ^ 2 + y ^ 2) / 2 := by
  rw [Complex.sq_norm, map_div₀, normSq_ofReal, mul_comm I,
    normSq_add_mul_I, Real.mul_self_sqrt (by norm_num)]

open scoped ComplexOrder in
/-- For `s ≥ 0`, a complex number which lies in the closed ball with centre `s + t * I` and with `0`
on its boundary, for every real `t`, is a nonnegative real number. -/
theorem nonneg_of_forall_norm_sub_le {z : ℂ} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ t : ℝ, ‖z - (s + t * I)‖ ≤ √(s ^ 2 + t ^ 2)) : 0 ≤ z := by
  have key (t : ℝ) : z.re ^ 2 + z.im ^ 2 ≤ 2 * s * z.re + 2 * t * z.im := by
    have := (Real.le_sqrt (norm_nonneg _) (by positivity)).1 (h t)
    rw [← normSq_eq_norm_sq, normSq_apply] at this
    simp at this
    linarith
  have him : z.im = 0 := by
    by_contra hne
    have := key (-(2 * s * z.re + 1) / (2 * z.im))
    have h2 : 2 * (-(2 * s * z.re + 1) / (2 * z.im)) * z.im = -(2 * s * z.re + 1) := by
      field_simp
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  refine nonneg_iff.2 ⟨?_, him.symm⟩
  have := key 0
  rw [him] at this
  by_contra! hre
  nlinarith

open scoped ComplexConjugate in
/-- Expand the squared norm of `z + μ * conj z` in real coordinates. -/
theorem sq_norm_add_mul_conj (μ z : ℂ) :
    ‖z + μ * conj z‖ ^ 2 =
      (1 + ‖μ‖ ^ 2 + 2 * μ.re) * z.re ^ 2 + 4 * μ.im * z.re * z.im +
        (1 + ‖μ‖ ^ 2 - 2 * μ.re) * z.im ^ 2 := by
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im]
  ring

/-- The squared norm of `z + t` for a complex number `z` and real `t`. -/
theorem norm_add_ofReal_sq (z : ℂ) (t : ℝ) :
    ‖z + (t : ℂ)‖ ^ 2 = ‖z‖ ^ 2 + t ^ 2 + 2 * t * z.re := by
  calc
    ‖z + (t : ℂ)‖ ^ 2 = normSq ((t : ℂ) + z) := by rw [add_comm z, Complex.sq_norm]
    _ = _ := by
      rw [normSq_add, normSq_ofReal, re_ofReal_mul, conj_re, normSq_eq_norm_sq]
      ring

/-- The squared norm of `1 + t z` for a complex number `z` and real `t`, a real translate of the
real multiple `t z`. -/
theorem norm_one_add_ofReal_mul_sq (z : ℂ) (t : ℝ) :
    ‖1 + (t : ℂ) * z‖ ^ 2 = 1 + 2 * t * z.re + t ^ 2 * ‖z‖ ^ 2 := by
  rw [add_comm, ← ofReal_one, norm_add_ofReal_sq, norm_mul, norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, re_ofReal_mul]
  ring

/-- The norm of `z ^ 2 + 1` on the real axis. -/
theorem norm_ofReal_sq_add_one (t : ℝ) : ‖(t : ℂ) ^ 2 + 1‖ = 1 + t ^ 2 := by
  rw [show (t : ℂ) ^ 2 + 1 = ((1 + t ^ 2 : ℝ) : ℂ) by push_cast; ring, norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- The squared distance from `z` to a real point `c`, in coordinates. -/
theorem normSq_sub_ofReal (z : ℂ) (c : ℝ) : normSq (z - c) = (z.re - c) ^ 2 + z.im ^ 2 := by
  simp [normSq_apply, sq]

/-- The squared distance from `z` to a natural-number point on the real axis, in coordinates. -/
theorem normSq_sub_natCast (z : ℂ) (c : ℕ) :
    normSq (z - c) = (z.re - c) ^ 2 + z.im ^ 2 := by
  rw [← ofReal_natCast, normSq_sub_ofReal]

/-- The monic quadratic with roots `r` and `conj r` has real coefficients:
`(w - r) (w - conj r) = w ^ 2 - 2 (re r) w + normSq r`. -/
theorem sub_mul_sub_conj (w r : ℂ) :
    (w - r) * (w - (starRingEnd ℂ) r) = w ^ 2 - 2 * (r.re : ℂ) * w + (normSq r : ℂ) := by
  have h := add_conj r
  push_cast at h
  linear_combination (-w) * h + mul_conj r

/-- If `(z - m) ^ 2 = r` for real `m` and `r ≤ 0`, then `z` lies on the vertical line through
`m`, so `‖z‖ ^ 2 = m ^ 2 - r`. -/
theorem sq_norm_eq_of_sub_ofReal_sq_eq {z : ℂ} {m r : ℝ} (hr : r ≤ 0)
    (h : (z - m) ^ 2 = r) : ‖z‖ ^ 2 = m ^ 2 - r := by
  have hre := congrArg re h
  have him := congrArg im h
  simp only [sq, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero] at hre him
  -- `z - m` is purely imaginary, since its square is a nonpositive real number.
  have h0 : z.re - m = 0 := by
    by_contra hne
    have : z.im = 0 := (mul_eq_zero.mp (by linarith : (z.re - m) * z.im = 0)).resolve_left hne
    rw [this] at hre
    nlinarith [lt_of_le_of_ne (sq_nonneg (z.re - m)) (pow_ne_zero 2 hne).symm]
  rw [Complex.sq_norm, normSq_apply, show z.re = m by linarith]
  rw [show z.re = m by linarith] at hre
  nlinarith

/-- The inverse of `x + y i` in coordinates: `(x + y i)⁻¹ = x / (x² + y²) - (y / (x² + y²)) i`. -/
theorem inv_ofReal_add_ofReal_mul_I (x y : ℝ) :
    ((x : ℂ) + y * I)⁻¹ =
      ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) - ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I := by
  rw [inv_def, normSq_add_mul_I]
  simp only [map_add, conj_ofReal, map_mul, conj_I]
  push_cast
  ring

/-- The inverse of `x - y i` in coordinates: `(x - y i)⁻¹ = x / (x² + y²) + (y / (x² + y²)) i`. -/
theorem inv_ofReal_sub_ofReal_mul_I (x y : ℝ) :
    ((x : ℂ) - y * I)⁻¹ =
      ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I := by
  simpa [sub_eq_add_neg, neg_div] using inv_ofReal_add_ofReal_mul_I x (-y)

/-- The distance from `i` to a real point `r` is `√(1 + r²)`. -/
theorem norm_I_sub_ofReal (r : ℝ) : ‖I - r‖ = √(1 + r ^ 2) := by
  rw [norm_def, normSq_apply]
  congr 1
  simp
  ring

/-- The transformation `z ↦ z / (z - 1)` has modulus greater than one precisely to the right of
the line `re z = 1 / 2`, except at `1`, where Lean's division by zero gives zero. -/
theorem one_lt_norm_div_sub_one_iff (z : ℂ) : 1 < ‖z / (z - 1)‖ ↔ z ≠ 1 ∧ 1 / 2 < z.re := by
  by_cases hz : z = 1
  · subst z
    simp
  have hnorm : 1 < ‖z / (z - 1)‖ ↔ ‖z - 1‖ < ‖z‖ := by
    rw [norm_div, lt_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz)), one_mul]
  rw [and_iff_right hz, hnorm, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm]
  rw [← ofReal_one, normSq_sub_ofReal, normSq_apply z]
  constructor <;> intro h <;> nlinarith only [h]

/-- The Cayley transformation `z ↦ (z + 1) / (z - 1)` has modulus greater than one precisely on the
open right half-plane, except at `1`, where Lean's division by zero gives zero. -/
theorem one_lt_norm_add_one_div_sub_one_iff (z : ℂ) :
    1 < ‖(z + 1) / (z - 1)‖ ↔ z ≠ 1 ∧ 0 < z.re := by
  by_cases hz : z = 1
  · subst z
    simp
  rw [and_iff_right hz, norm_div, one_lt_div (norm_pos_iff.mpr (sub_ne_zero.mpr hz)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, normSq_apply,
    normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im, add_re, add_im]
  constructor <;> intro h <;> nlinarith only [h]

/-- The modulus of `z / (z - 1)` is less than one to the left of `re z = 1 / 2`. -/
theorem norm_div_sub_one_lt_one_of_re_lt_half {z : ℂ} (hz : z.re < 1 / 2) : ‖z / (z - 1)‖ < 1 := by
  have hne : z ≠ 1 := by rintro rfl; norm_num at hz
  have hsq : normSq z < normSq (z - 1) := by
    rw [← ofReal_one, normSq_sub_ofReal, normSq_apply z]
    linarith
  have hnorm : ‖z‖ < ‖z - 1‖ := by
    simpa only [← Complex.sq_norm, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)] using hsq
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
  exact hnorm

/-- The real part of `(1 - z)⁻¹` exceeds `1 / 2` by `(1 - ‖z‖ ^ 2) / (2 ‖1 - z‖ ^ 2)`, away from
the pole `z = 1`. -/
theorem re_inv_one_sub_sub_one_half {z : ℂ} (hz : z ≠ 1) :
    ((1 - z)⁻¹).re - 1 / 2 = (1 - ‖z‖ ^ 2) / (2 * ‖1 - z‖ ^ 2) := by
  have hN : normSq (1 - z) ≠ 0 := (normSq_pos.2 (sub_ne_zero.2 (Ne.symm hz))).ne'
  rw [inv_re, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  field_simp
  simp only [normSq_apply, sub_re, one_re, sub_im, one_im]
  ring

/-- The points `z ≠ 1` that `z ↦ (1 - z)⁻¹` sends into the closed half-plane `re w ≥ 1 / 2` are
exactly those of the closed unit disc: `1 / 2 ≤ re (1 - z)⁻¹` if and only if `‖z‖ ≤ 1`. -/
theorem one_half_le_re_inv_one_sub_iff {z : ℂ} (hz : z ≠ 1) :
    1 / 2 ≤ ((1 - z)⁻¹).re ↔ ‖z‖ ≤ 1 := by
  have hpos : 0 < 2 * ‖1 - z‖ ^ 2 := by
    have : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hz))
    positivity
  rw [← sub_nonneg, re_inv_one_sub_sub_one_half hz, le_div_iff₀ hpos, zero_mul, sub_nonneg,
    sq_le_one_iff₀ (norm_nonneg z)]

/-- For a multiset of points `z ≠ 1` of the closed unit disc, the sum of `re (1 - z)⁻¹` is at least
half the number of points. -/
theorem card_div_two_le_sum_re_inv_one_sub {s : Multiset ℂ} (h1 : 1 ∉ s) (hs : ∀ z ∈ s, ‖z‖ ≤ 1) :
    (s.card : ℝ) / 2 ≤ (s.map fun z ↦ ((1 - z)⁻¹).re).sum := by
  rw [div_eq_mul_one_div, ← nsmul_eq_mul]
  simpa using Multiset.card_nsmul_le_sum (s := s.map fun z ↦ ((1 - z)⁻¹).re) (a := 1 / 2) (by
    simpa only [Multiset.forall_mem_map_iff] using fun z hz ↦
      (one_half_le_re_inv_one_sub_iff (ne_of_mem_of_not_mem hz h1)).2 (hs z hz))

/-- The points `z ≠ 1` that `z ↦ (1 - z)⁻¹` sends to the line `re w = 1 / 2` are exactly those of
the unit circle: `re (1 - z)⁻¹ = 1 / 2` if and only if `‖z‖ = 1`. -/
theorem re_inv_one_sub_eq_one_half_iff {z : ℂ} (hz : z ≠ 1) :
    ((1 - z)⁻¹).re = 1 / 2 ↔ ‖z‖ = 1 := by
  have hpos : 0 < 2 * ‖1 - z‖ ^ 2 := by
    have : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hz))
    positivity
  rw [← sub_eq_zero, re_inv_one_sub_sub_one_half hz, div_eq_zero_iff, or_iff_left hpos.ne',
    sub_eq_zero, eq_comm, pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero]

/-- The points that `z ↦ (1 - z)⁻¹` sends into the open half-plane `re w > 1 / 2` are exactly those
of the open unit disc: `1 / 2 < re (1 - z)⁻¹` if and only if `‖z‖ < 1`. This includes `z = 1`, where
both sides are false. -/
theorem one_half_lt_re_inv_one_sub_iff {z : ℂ} : 1 / 2 < ((1 - z)⁻¹).re ↔ ‖z‖ < 1 := by
  rcases eq_or_ne z 1 with rfl | hz
  · norm_num
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, one_half_le_re_inv_one_sub_iff hz, ne_comm, Ne, Ne,
    re_inv_one_sub_eq_one_half_iff hz]

/-- If `z` lies in the closed unit disc and `re ν < 1 / 2`, then `1 + (z - 1) ν = z ν + (1 - ν)`
does not vanish. -/
theorem one_add_sub_one_mul_ne_zero {z ν : ℂ} (hz : ‖z‖ ≤ 1) (hν : ν.re < 1 / 2) :
    1 + (z - 1) * ν ≠ 0 := by
  intro h
  have h1 : z ≠ 1 := by
    rintro rfl
    simp at h
  obtain rfl : ν = (1 - z)⁻¹ := eq_inv_of_mul_eq_one_right (by linear_combination -h)
  exact hν.not_ge ((one_half_le_re_inv_one_sub_iff h1).2 hz)

/-- The "radical line" identity: for real centres `c₁` and `c₂`, the difference of the two power
functions `|z - c|² - |C - c|²` of `z` is affine in `z.re` and vanishes at `C.re`. -/
theorem normSq_sub_ofReal_sub_normSq_sub_ofReal {c₁ c₂ : ℝ} (C z : ℂ) :
    (normSq (z - c₁) - normSq (C - c₁)) -
        (normSq (z - c₂) - normSq (C - c₂)) =
      2 * (c₂ - c₁) * (z.re - C.re) := by
  simp only [normSq_apply, sub_re, sub_im, ofReal_re,
    ofReal_im, sub_zero]
  ring

/-- **The radical line of two circles.** Consider two circles centred on the real axis, the level
sets `|· - m₁|² = r₁` and `|· - m₂|² = r₂`, with `m₁ < m₂`, and a point `a` whose power
`|a - m₁|² - r₁` with respect to the first is at most its power with respect to the second. Then
every point `z` on or outside the first circle to the left of `a` is strictly outside the second:
the power with respect to the second circle minus the power with respect to the first grows by
`2 (m₂ - m₁) (Re a - Re z)` from `a` to `z`. -/
theorem lt_normSq_sub_of_le_normSq_sub (z : ℂ) {a : ℂ} {m₁ r₁ m₂ r₂ : ℝ}
    (ha : normSq (a - m₁) - r₁ ≤ normSq (a - m₂) - r₂) (hm : m₁ < m₂)
    (hz₁ : r₁ ≤ normSq (z - m₁)) (hza : z.re < a.re) :
    r₂ < normSq (z - m₂) := by
  have hz := normSq_sub_ofReal_sub_normSq_sub_ofReal (c₁ := m₁) (c₂ := m₂) a z
  nlinarith [mul_pos (sub_pos.2 hm) (sub_pos.2 hza)]

/-- **The radical line of two circles, with a witness.** Consider two circles centred on the real
axis, the level sets `|· - m₁|² = r₁` and `|· - m₂|² = r₂`, and a point `a` whose power with
respect to the first is at most that with respect to the second. Let `w`, to the left of `a`, be a
point at which the power with respect to the second circle minus the power with respect to the
first is larger than at `a`; equivalently, from `a` to `w` the signed change in the squared
distance to `m₂` is greater than the signed change in the squared distance to `m₁` (both changes
may be negative). Then every point `z` on or outside the first circle to the left of `a` is
strictly outside the second. -/
theorem lt_normSq_sub_of_le_normSq_sub_of_sub_lt_sub (z : ℂ) {a w : ℂ} {m₁ r₁ m₂ r₂ : ℝ}
    (ha : normSq (a - m₁) - r₁ ≤ normSq (a - m₂) - r₂)
    (hw : normSq (w - m₁) - normSq (a - m₁) < normSq (w - m₂) - normSq (a - m₂))
    (hz₁ : r₁ ≤ normSq (z - m₁)) (hwa : w.re < a.re) (hza : z.re < a.re) :
    r₂ < normSq (z - m₂) := by
  -- the second centre lies to the right of the first: the second power minus the first grows by
  -- `2 (m₂ - m₁) (Re a - Re w)` from `a` to `w`, to its left
  have hd := normSq_sub_ofReal_sub_normSq_sub_ofReal (c₁ := m₁) (c₂ := m₂) a w
  have hm : m₁ < m₂ := by nlinarith
  exact lt_normSq_sub_of_le_normSq_sub z ha hm hz₁ hza

/-- Let `w₁`, `w₂` lie on the circle `|· - m|² = r` and on or outside the circle
`|· - m'|² = r'`, for real centres `m` and `m'`. Then every point `z` on or outside the first
circle with real part between those of `w₁` and `w₂` lies on or outside the second. -/
theorem le_normSq_sub_of_le_normSq_sub {w₁ w₂ z : ℂ} {m r m' r' : ℝ}
    (h₁ : normSq (w₁ - m) = r) (h₂ : normSq (w₂ - m) = r)
    (h₁' : r' ≤ normSq (w₁ - m')) (h₂' : r' ≤ normSq (w₂ - m'))
    (hz : r ≤ normSq (z - m)) (h₁z : w₁.re ≤ z.re) (hz₂ : z.re ≤ w₂.re) :
    r' ≤ normSq (z - m') := by
  have e₁ := normSq_sub_ofReal_sub_normSq_sub_ofReal (c₁ := m') (c₂ := m) w₁ z
  have e₂ := normSq_sub_ofReal_sub_normSq_sub_ofReal (c₁ := m') (c₂ := m) w₂ z
  rcases le_total 0 (m - m') with h | h
  · nlinarith [mul_nonneg h (sub_nonneg.2 h₁z)]
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.2 hz₂)]

/-- On the circle `‖z‖ = R`, the factor `1 + z² / R²` has modulus `2 |re z| / R`. This is
the cancellation behind the kernel of Newman's contour argument. -/
theorem norm_one_add_sq_div_sq_of_norm_eq {z : ℂ} {R : ℝ} (hz : ‖z‖ = R) (hR : 0 < R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ = 2 * |z.re| / R := by
  have hR0 : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  -- On the circle `R² = z * conj z`, so `R² + z² = z * (conj z + z) = z * 2 re z`.
  have hR2 : (R : ℂ) ^ 2 = z * (starRingEnd ℂ) z := by
    rw [mul_conj, normSq_eq_norm_sq, hz]; push_cast; ring
  have hkey : 1 + z ^ 2 / (R : ℂ) ^ 2 = z * (z + (starRingEnd ℂ) z) / (R : ℂ) ^ 2 := by
    field_simp
    rw [hR2]
    ring
  rw [hkey, add_conj]
  simp only [norm_div, norm_mul, norm_pow, hz, norm_real, Real.norm_eq_abs,
    abs_two, abs_of_pos hR]
  field_simp

/-- A nonnegative lower bound for the absolute real coordinate gives a Euclidean lower bound
for a complex point at the same imaginary height. -/
theorem sqrt_sq_add_sq_le_norm_add_mul_I {a c t : ℝ} (ha : 0 ≤ a) (hac : a ≤ |c|) :
    Real.sqrt (a ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + t * I‖ := by
  apply (Real.sqrt_le_left (norm_nonneg _)).mpr
  rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  nlinarith only [ha, hac, sq_abs c]

/-- A complex number has norm at most that of one with the same imaginary part and a real part
of at least the same absolute value. -/
theorem norm_le_norm_of_im_eq_of_abs_re_le (z : ℂ) {w : ℂ} (him : z.im = w.im)
    (hre : |z.re| ≤ |w.re|) : ‖z‖ ≤ ‖w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, normSq_apply,
    normSq_apply, him]
  nlinarith [sq_le_sq.2 hre]

/-- The square of the extended norm of a complex number is its squared norm, in `ℝ≥0∞`. -/
theorem eNorm_sq_eq_ofReal_normSq (w : ℂ) : ‖w‖ₑ ^ 2 = ENNReal.ofReal (normSq w) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), normSq_eq_norm_sq]

/-- The fourth power of the extended norm of a complex number is the square of its squared norm,
in `ℝ≥0∞`. -/
theorem eNorm_pow_four_eq_ofReal_normSq_sq (w : ℂ) :
    ‖w‖ₑ ^ 4 = ENNReal.ofReal (normSq w) ^ 2 := by
  rw [← eNorm_sq_eq_ofReal_normSq, ← pow_mul]

/-- A nonnegative real number cast to `ℂ` has extended norm `ENNReal.ofReal r`: the extended-norm
counterpart of `Complex.norm_of_nonneg`. -/
theorem eNorm_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_of_nonneg hr]

/-- A lower bound for the quadratic `x ^ 2 + a ^ 2` with a complex parameter `a` and real `x`:
`|re a| (x ^ 2 + ‖a‖ ^ 2) ≤ ‖a‖ ‖x ^ 2 + a ^ 2‖`. -/
theorem abs_re_mul_sq_add_norm_sq_le (a : ℂ) (x : ℝ) :
    |a.re| * (x ^ 2 + ‖a‖ ^ 2) ≤ ‖a‖ * ‖(x : ℂ) ^ 2 + a ^ 2‖ := by
  -- Pairing with `conj a`: `re (conj a * (x ^ 2 + a ^ 2)) = re a * (x ^ 2 + ‖a‖ ^ 2)`.
  have hre : (starRingEnd ℂ a * ((x : ℂ) ^ 2 + a ^ 2)).re = a.re * (x ^ 2 + ‖a‖ ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sq, mul_add, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [← abs_of_nonneg (by positivity : 0 ≤ x ^ 2 + ‖a‖ ^ 2), ← abs_mul, ← hre,
    ← Complex.norm_conj a, ← norm_mul]
  exact Complex.abs_re_le_norm _

end Complex

namespace TauCeti

/-- The quadratic `x ^ 2 + a ^ 2` with a complex parameter `a` off the imaginary axis has no real
zero. -/
theorem ofReal_sq_add_sq_ne_zero {a : ℂ} (ha : a.re ≠ 0) (x : ℝ) : (x : ℂ) ^ 2 + a ^ 2 ≠ 0 := by
  intro h
  have hle := a.abs_re_mul_sq_add_norm_sq_le x
  rw [h, norm_zero, mul_zero] at hle
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 fun h ↦ ha (by rw [h, Complex.zero_re])
  exact hle.not_gt (by positivity)

/-- For `r ≤ 1`, the set of the `z` with `‖z‖ < r` and `‖z/(z - 1)‖ < s` is the intersection of
the disc `‖z‖ < r` with the region `‖z‖ < s ‖z - 1‖`. -/
theorem setOf_norm_lt_and_norm_div_sub_one_lt {r : ℝ} (hr : r ≤ 1) (s : ℝ) :
    {z : ℂ | ‖z‖ < r ∧ ‖z / (z - 1)‖ < s} = Metric.ball 0 r ∩ {z | ‖z‖ < s * ‖z - 1‖} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_ball_zero_iff]
  refine and_congr_right fun hz ↦ ?_
  have hz1 : 0 < ‖z - 1‖ :=
    norm_pos_iff.2 (sub_one_ne_zero_of_norm_lt_one (hz.trans_le hr))
  rw [norm_div, div_lt_iff₀ hz1]

end TauCeti

namespace Real

/-- The modulus of `x / (x - 1)` is less than one for a real `x < 1 / 2`. -/
theorem norm_div_sub_one_lt_one_of_lt_half {x : ℝ} (hx : x < 1 / 2) : ‖x / (x - 1)‖ < 1 := by
  simpa only [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div,
    Complex.norm_real] using
    Complex.norm_div_sub_one_lt_one_of_re_lt_half (z := x) (by rwa [Complex.ofReal_re])

/-- A real point `x` on the circle of centre `m` and radius `ρ ≥ 0` in `ℂ` lies on the sphere of
centre `m` and radius `ρ` in `ℝ`, since the inclusion `ℝ → ℂ` is an isometry. -/
theorem mem_sphere_of_normSq_sub_eq (x : ℝ) {m ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : Complex.normSq ((x : ℂ) - m) = ρ ^ 2) : x ∈ Metric.sphere m ρ := by
  rw [Metric.mem_sphere, ← Complex.isometry_ofReal.dist_eq, dist_eq_norm, Complex.norm_def, h,
    Real.sqrt_sq hρ]

end Real

namespace RingHom

/-- Under a ring homomorphism to `ℂ`, a square root of an integer `D` has norm `√|D|`. -/
theorem norm_apply_eq_sqrt_abs_of_sq_eq_intCast {E : Type*} [Ring E] (σ : E →+* ℂ) {D : ℤ}
    {b : E} (hb : b ^ 2 = (D : E)) : ‖σ b‖ = √|(D : ℝ)| := by
  have hs : ‖σ b‖ ^ 2 = |(D : ℝ)| := by
    simpa only [norm_pow, Complex.norm_intCast] using
      congrArg (fun z : ℂ ↦ ‖z‖) (TauCeti.sq_map_of_sq_eq_intCast σ hb)
  rw [← hs, Real.sqrt_sq (norm_nonneg _)]

end RingHom
