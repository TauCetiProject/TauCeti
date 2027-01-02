/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Trigonometric bounds and nonvanishing criteria

The sine of `x * π / l` is positive for real `0 < x < l` (in particular `sin (π / x) > 0` for
`x > 1`), the sine of `π * x` is positive for `0 < x < 1`, and the cosine of `π / x` is positive for
real `x > 2`; for `x > 6` it exceeds `cos (π / 6) = √3 / 2`
(`TauCeti.sqrt_three_div_two_lt_cos_pi_div`).
The sine of `π * x` is nonzero for nonzero `x ∈ (-1, 1)`, a criterion used to detect nonflat
Schwarz–Christoffel turns, and for every `x` that is not an integer
(`TauCeti.sin_pi_mul_ne_zero_of_forall_ne_intCast`).
The sine exceeds `1/2` on `(π/6, 5π/6)`, and the cosine is at least
`1/2` on `[-π/3, π/3]` (`TauCeti.two_inv_le_cos_of_abs_le`). The sine is nonpositive
on `[π, 2π]` and negative on `(π, 2π)`. For real `a < 1` the quantity `1 - a sin² θ` is
positive, a bound `a sin² φ < 1` with `φ ≤ π / 2` gives `a sin² θ < 1` for `|θ| ≤ φ`, and
`1 - k² ≤ 1 - k² sin² θ ≤ 1` for every real `k`. Where `sin a ≠ 0`, `|cos a| < 1`
(`TauCeti.abs_cos_lt_one_of_sin_ne_zero`). Where `cos a < 1`, `cos a < cosh x` for every real
`x` (`TauCeti.cos_lt_cosh_of_cos_lt_one`), in particular where `sin a ≠ 0`
(`TauCeti.cos_lt_cosh_of_sin_ne_zero`). Jordan's inequality gives `θ ≤ π / 2 * sin θ` on
`[0, π / 2]`, and `sin (π t) ^ 2 ≤ 4 t (1 - t)` on `[0, 1]`
(`TauCeti.sin_pi_mul_sq_le_four_mul_mul_one_sub`). Mathlib's form `1 - (2 / π) |y| ≤ cos y` of
Jordan's inequality (`Real.one_sub_mul_le_cos`) gives `L / 2 ≤ ∑ k < L, cos (k x)` for
`|x| * L ≤ π / 2` (`Real.div_two_le_sum_range_cos_mul`). Cosine is positive strictly between two
angles in `[-π/2, π/2]`, in either orientation (`TauCeti.cos_pos_of_mem_uIoo`). On
`(-π / 2, π / 2)` the square of the sine is less than `1`, so `sin (x / 2) ^ 2 < 1` for `|x| < π`.
Every open interval of length greater than `π` contains a zero of cosine
(`TauCeti.exists_cos_eq_zero_of_pi_lt_sub`).
For `a ≥ -π / 2`, the sine on the interval `[a, π - a]`, symmetric about `π / 2`, is smallest at the
endpoints (`Real.sin_le_sin_of_mem_Icc`), and only there (`Real.sin_lt_sin_of_mem_Ioo`).
For `|x| ≤ 3π / 2`, `x² cos x ≤ sin² x` (`Real.sq_mul_cos_le_sin_sq`).
A combination `a cos t + b sin t` is bounded by `|a| + |b|`
(`Real.abs_mul_cos_add_mul_sin_le`).
If `cos (2πr) < cos (2πx)` with `r ≥ 0`, then `x` lies within `r` of an integer
(`TauCeti.exists_abs_sub_int_lt_of_cos_lt`). For `1 ≤ x ≤ N - 1`, in particular for the discrete
frequencies `x = 1, …, N - 1`, the sine of `π x / (2N)` lies between `sin (π / (2N))` and
`cos (π / (2N))` (`TauCeti.sin_pi_mul_div_two_mul_mem_Icc`).
For `0 < φ < π / 2`, `TauCeti.exists_nat_mul_ge_pi` bounds the first multiple of `φ` at or above
`π` and gives positivity of the sine at the preceding positive multiples.

For angles `α, β > 0` and `γ ≥ 0` with
`α + β + γ < π`, the quotient `(cos α cos β + cos γ) / (sin α sin β)` is greater than `1`; by the
second hyperbolic law of cosines it is the hyperbolic cosine of the side opposite `γ` in a
hyperbolic triangle with angles `α`, `β`, `γ`. These supply the positive sine factors and the
hyperbolic scale in the matrix representations of triangle groups.
A circle of positive perimeter `2πR` has positive radius `R`
(`Real.pos_of_fact_two_pi_mul_pos`), under the instance `Fact (0 < 2 * Real.pi * R)` that makes
`AddCircle (2 * Real.pi * R)` usable.

For `|x| ≤ 1` the Taylor polynomials of degree `6` of the cosine and of degree `7` of the sine
approximate them within `|x| ^ 8 / 35840` and `|x| ^ 9 / 326592` (`TauCeti.cos_bound_six`,
`TauCeti.sin_bound_seven`); these refine Mathlib's `Real.cos_bound` and `Real.sin_bound` enough to
locate the roots of trigonometric equations to three decimal places. On the same interval `|u| ≤ 1`,
the singular parts of `1 / sin u` and `1 / u` cancel with error at most `|u| / 5`
(`TauCeti.abs_one_div_sin_sub_one_div_le`).

For complex arguments, `(Complex.sin z).re = Real.sin z.re * Real.cosh z.im` (`Complex.sin_re`),
which yields the vertical-line lower bound `|Real.sin z.re| * Real.cosh z.im ≤ ‖Complex.sin z‖`
(`Complex.abs_sin_re_mul_cosh_im_le_norm_sin`) and the reciprocal exponential decay bound
`‖(Complex.sin z)⁻¹‖ ≤ 2 / |Real.sin z.re| * Real.exp (-|z.im|)` (`Complex.norm_inv_sin_le`).
This gives the uniform vertical-line bound `‖Complex.cot z‖ ≤ 2 / |Real.sin z.re|`
(`Complex.norm_cot_le_two_div_abs_sin_re`). For `n : ℕ`, `‖sin (n z)‖ ≤ e^{n |Im z|}`
(`Complex.norm_sin_natCast_mul_le`), and for real `x` with `|x| ≤ r`, `‖cos (b x)‖ ≤ e^{|Im b| r}`
(`Complex.norm_cos_mul_ofReal_le`). The squared norm of the complex cosine is
`Real.cos z.re ^ 2 + Real.sinh z.im ^ 2` (`Complex.sq_norm_cos`) and that of the complex sine is
`Real.sin z.re ^ 2 + Real.sinh z.im ^ 2` (`Complex.sq_norm_sin`), so
`|Real.sinh z.im| ≤ ‖Complex.cos z‖` (`Complex.abs_sinh_im_le_norm_cos`) and
`|Real.sinh z.im| ≤ ‖Complex.sin z‖` (`Complex.abs_sinh_im_le_norm_sin`), and
`‖Complex.cos z‖ ^ 2 + ‖Complex.sin z‖ ^ 2 = Real.cosh (2 * z.im)`
(`Complex.sq_norm_cos_add_sq_norm_sin`).
In terms of the exponential, `exp |Im z| / 4 ≤ ‖sin z‖` for `|Im z| ≥ log 2 / 2`
(`Complex.exp_abs_im_div_four_le_norm_sin`), and `|sin (Re z)| exp |Im z| / 2 ≤ ‖sin z‖` for every
`z` (`Complex.abs_sin_re_mul_exp_abs_im_div_two_le_norm_sin`).
Both norms are at most `Real.cosh z.im` (`Complex.norm_cos_le_cosh_im`,
`Complex.norm_sin_le_cosh_im`).
For real `b` and positive `a`, the supremum of `‖Complex.cos (b * z)‖` on `|Im z| < a` is
`Real.cosh (a * b)` (`Real.isLUB_norm_cos_mul_strip`). This gives the strip norm in the
sharpness example of Trefethen and Weideman, *The exponentially convergent trapezoidal rule*,
following Theorem 2.2.
For `c : ℂ` and `|Im z| ≤ a`, the lower bound `‖c‖ - Real.cosh a ≤ ‖c - Complex.cos z‖`
bounds the norm of `1 / (c - Complex.cos z)` by `1 / (‖c‖ - Real.cosh a)` when
`Real.cosh a < ‖c‖`.
On horizontal lines `sin (π z) / π` is bounded (`Complex.isBigO_sin_pi_mul_add_mul_ofReal_div_pi`)
and, off the real axis, bounded away from zero (`Complex.isTheta_sin_pi_mul_add_mul_ofReal_div_pi`).

Away from the real axis the complex cosecant decays exponentially: if `0 < a ≤ |Im z|`, then
`‖(sin z)⁻¹‖ ≤ 2/(1 - e^{-2a}) · e^{-|Im z|}` (`Complex.norm_inv_sin_le_of_le_abs_im`). This follows
from `|sinh (Im z)| ≤ ‖sin z‖` (`Complex.abs_sinh_im_le_norm_sin`) and
`sinh y = e^y (1 - e^{-2y})/2`. The constant depends only on the distance `a` from the real axis,
which gives uniform geometric bounds for series of cosecants over the points of a lattice.

The bound is adapted from B. Braams, `lean-DLMF`,
`DLMF/JacobiElliptic/EisensteinSinTerms.lean` (`norm_one_div_sin_le`),
<https://github.com/bjbraams/lean-DLMF>.
-/

public section

open Real

/-- Two values of the cosine differ by at most `2`. -/
theorem Real.abs_cos_sub_cos_le_two (a b : ℝ) : |cos a - cos b| ≤ 2 :=
  abs_le.2
    ⟨by linarith [neg_one_le_cos a, cos_le_one b], by linarith [cos_le_one a, neg_one_le_cos b]⟩

/-- On the interval `[a, π - a]`, where `a ≥ -π / 2`, the sine is at least its value `sin a` at the
endpoints. -/
theorem Real.sin_le_sin_of_mem_Icc {a x : ℝ} (ha : -(π / 2) ≤ a) (hx : x ∈ Set.Icc a (π - a)) :
    sin a ≤ sin x := by
  obtain ⟨h₁, h₂⟩ := hx
  rw [← sub_nonneg, sin_sub_sin]
  exact mul_nonneg
    (mul_nonneg zero_le_two (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
    (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))

/-- On the open interval `(a, π - a)`, where `a ≥ -π / 2`, the sine is greater than its value
`sin a` at the endpoints. -/
theorem Real.sin_lt_sin_of_mem_Ioo {a x : ℝ} (ha : -(π / 2) ≤ a) (hx : x ∈ Set.Ioo a (π - a)) :
    sin a < sin x := by
  obtain ⟨h₁, h₂⟩ := hx
  rw [← sub_pos, sin_sub_sin]
  exact mul_pos (mul_pos zero_lt_two (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
    (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

/-- The bound `x² cos x ≤ sin² x` for `|x| ≤ 3π/2`. It says that `1 / sin x - 1 / x` has nonnegative
derivative between `0` and `π`; see `Real.monotoneOn_inv_sin_sub_inv`. -/
theorem Real.sq_mul_cos_le_sin_sq {x : ℝ} (hx : |x| ≤ 3 * π / 2) : x ^ 2 * cos x ≤ sin x ^ 2 := by
  wlog hx₀ : 0 ≤ x generalizing x
  · simpa using this (x := -x) (by rwa [abs_neg]) (by linarith)
  rw [abs_of_nonneg hx₀] at hx
  rcases le_or_gt (π / 2) x with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x)
      (cos_nonpos_of_pi_div_two_le_of_le h (by linarith))).trans (sq_nonneg _)
  -- With `s = x / 2`, combine `s cos s ≤ sin s` with `cos 2s = cos² s - sin² s ≤ cos⁴ s`.
  have hcos : 0 < cos (x / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcosx : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith, h.le⟩
  have htan : x / 2 * cos (x / 2) ≤ sin (x / 2) := by
    rw [← le_div_iff₀ hcos, ← tan_eq_sin_div_cos]
    exact le_tan (by linarith) (by linarith)
  have hsq : (x / 2) ^ 2 * cos (x / 2) ^ 2 ≤ sin (x / 2) ^ 2 := by
    rw [← mul_pow]
    gcongr
  have hc : cos x = cos (x / 2) ^ 2 - sin (x / 2) ^ 2 := by
    rw [← cos_two_mul', mul_div_cancel₀ x two_ne_zero]
  have hs : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    rw [← sin_two_mul, mul_div_cancel₀ x two_ne_zero]
  have h₁ := sin_sq_add_cos_sq (x / 2)
  refine le_of_mul_le_mul_right ?_ (pow_pos hcos 2)
  calc x ^ 2 * cos x * cos (x / 2) ^ 2
      = 4 * ((x / 2) ^ 2 * cos (x / 2) ^ 2) * cos x := by ring
    _ ≤ 4 * sin (x / 2) ^ 2 * cos x := by gcongr
    _ ≤ 4 * sin (x / 2) ^ 2 * (cos (x / 2) ^ 2 * cos (x / 2) ^ 2) := by
        gcongr
        rw [hc]
        nlinarith [sq_nonneg (sin (x / 2) ^ 2)]
    _ = sin x ^ 2 * cos (x / 2) ^ 2 := by rw [hs]; ring

/-- A circle of positive perimeter `2πR` has positive radius `R`. This recovers the radius from
the instance `Fact (0 < 2 * Real.pi * R)` that makes `AddCircle (2 * Real.pi * R)` usable. -/
theorem Real.pos_of_fact_two_pi_mul_pos {R : ℝ} [Fact (0 < 2 * Real.pi * R)] : 0 < R :=
  pos_of_mul_pos_right (Fact.out : 0 < 2 * Real.pi * R) Real.two_pi_pos.le

open Finset in
/-- For `|x| * L ≤ π / 2`, the sum of `cos (k x)` over `k < L` is at least `L / 2`. -/
theorem Real.div_two_le_sum_range_cos_mul {x : ℝ} {L : ℕ} (hx : |x| * L ≤ π / 2) :
    (L : ℝ) / 2 ≤ ∑ k ∈ range L, Real.cos (k * x) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hterm : ∀ k ∈ range L, 1 - (k : ℝ) / L ≤ Real.cos (k * x) := by
    intro k hk
    have hk : (k : ℝ) + 1 ≤ L := by exact_mod_cast mem_range.1 hk
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have hkx : |(k : ℝ) * x| ≤ π / 2 := by
      rw [abs_mul, Nat.abs_cast]
      nlinarith [abs_nonneg x, hk0]
    have hcos := Real.one_sub_mul_le_cos (abs_nonneg _) hkx
    rw [Real.cos_abs] at hcos
    have h2 : 2 / π * |(k : ℝ) * x| ≤ k / L := by
      rw [abs_mul, Nat.abs_cast, div_mul_eq_mul_div, div_le_div_iff₀ Real.pi_pos hLpos]
      nlinarith [abs_nonneg x, hk0]
    linarith
  have hsum : (∑ k ∈ range L, (k : ℝ)) / L ≤ L / 2 := by
    have h' : (∑ i ∈ range L, i) * 2 ≤ L * L :=
      (sum_range_id_mul_two L).trans_le (Nat.mul_le_mul_left L (Nat.sub_le L 1))
    have h'' : (∑ i ∈ range L, (i : ℝ)) * 2 ≤ L * L := by
      have := (Nat.cast_le (α := ℝ)).2 h'
      push_cast at this
      exact this
    rw [div_le_iff₀ hLpos]
    linarith
  calc (L : ℝ) / 2 ≤ ∑ k ∈ range L, (1 - (k : ℝ) / L) := by
        rw [sum_sub_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul, mul_one]
        linarith
    _ ≤ _ := sum_le_sum hterm

namespace TauCeti

/-- The angular derivative of a planar rotation is bounded by the coordinate absolute values. -/
theorem abs_neg_sin_mul_add_cos_mul_le (t x y : ℝ) :
    |-sin t * x + cos t * y| ≤ |x| + |y| := by
  calc
    |-sin t * x + cos t * y| ≤ |-sin t * x| + |cos t * y| := abs_add_le _ _
    _ = |sin t| * |x| + |cos t| * |y| := by rw [abs_mul, abs_mul, abs_neg]
    _ ≤ 1 * |x| + 1 * |y| := by
      gcongr
      · exact abs_sin_le_one t
      · exact abs_cos_le_one t
    _ = |x| + |y| := by ring

/-- A combination `a cos t + b sin t` is bounded by `|a| + |b|`. This is the rotated form of
`TauCeti.abs_neg_sin_mul_add_cos_mul_le`. -/
theorem _root_.Real.abs_mul_cos_add_mul_sin_le (a b t : ℝ) : |a * cos t + b * sin t| ≤ |a| + |b| :=
  calc |a * cos t + b * sin t| = |-sin t * -b + cos t * a| := by congr 1; ring
    _ ≤ |-b| + |a| := abs_neg_sin_mul_add_cos_mul_le t (-b) a
    _ = |a| + |b| := by rw [abs_neg, add_comm]

/-- The Taylor polynomial of degree `6` approximates the cosine within `|x| ^ 8 / 35840` for
`|x| ≤ 1`. -/
theorem cos_bound_six {x : ℝ} (hx : |x| ≤ 1) :
    |cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)| ≤ |x| ^ 8 / 35840 := by
  have h := Complex.exp_bound (x := x * Complex.I) (by simpa using hx) (n := 8) (by norm_num)
  have hre : (Complex.exp (x * Complex.I) -
      ∑ m ∈ Finset.range 8, (x * Complex.I) ^ m / m.factorial).re =
      cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) := by
    simp [Finset.sum_range_succ, Nat.factorial, pow_succ, Complex.mul_re, Complex.mul_im]
    ring
  rw [← hre]
  refine (Complex.abs_re_le_norm _).trans (h.trans_eq ?_)
  simp only [Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  norm_num [Nat.factorial]
  ring

/-- The Taylor polynomial of degree `7` approximates the sine within `|x| ^ 9 / 326592` for
`|x| ≤ 1`. -/
theorem sin_bound_seven {x : ℝ} (hx : |x| ≤ 1) :
    |sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)| ≤ |x| ^ 9 / 326592 := by
  have h := Complex.exp_bound (x := x * Complex.I) (by simpa using hx) (n := 9) (by norm_num)
  have him : (Complex.exp (x * Complex.I) -
      ∑ m ∈ Finset.range 9, (x * Complex.I) ^ m / m.factorial).im =
      sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) := by
    simp [Finset.sum_range_succ, Nat.factorial, pow_succ, Complex.mul_re, Complex.mul_im]
    ring
  rw [← him]
  refine (Complex.abs_im_le_norm _).trans (h.trans_eq ?_)
  simp only [Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  norm_num [Nat.factorial]
  ring

/-- For `|u| ≤ 1`, the singular parts of `1 / sin u` and `1 / u` cancel with error at most
`|u| / 5`: `|1 / sin u - 1 / u| ≤ |u| / 5`. -/
theorem abs_one_div_sin_sub_one_div_le {u : ℝ} (hu : |u| ≤ 1) :
    |1 / sin u - 1 / u| ≤ |u| / 5 := by
  -- the left side is even in `u`, so it suffices to treat `v = |u|`
  have heven : |1 / sin u - 1 / u| = |1 / sin (|u|) - 1 / (|u|)| := by
    rcases abs_choice u with h | h <;> rw [h]
    rw [sin_neg, one_div_neg_eq_neg_one_div, one_div_neg_eq_neg_one_div, neg_sub_neg, abs_sub_comm]
  rw [heven]
  rcases (abs_nonneg u).eq_or_lt with h0 | hv0
  · simp [← h0]
  set v := |u|
  have hgt : v - v ^ 3 / 6 < sin v := sin_gt_sub_cube hv0
  have hv3 : v ^ 3 ≤ v := by nlinarith [sq_nonneg v]
  have hsin0 : 0 < sin v := by linarith
  rw [abs_of_pos (sub_pos.mpr ((one_div_lt_one_div hv0 hsin0).mpr (sin_lt hv0))),
    div_sub_div _ _ hsin0.ne' hv0.ne', div_le_iff₀ (mul_pos hsin0 hv0)]
  nlinarith [sq_nonneg v]

/-- The point `(a + b) / 2 + (b - a) / 2 · sin θ` of the substitution lies in `[a, b]`. -/
theorem mem_Icc_add_mul_sin {a b : ℝ} (hab : a ≤ b) (θ : ℝ) :
    (a + b) / 2 + (b - a) / 2 * sin θ ∈ Set.Icc a b :=
  ⟨by nlinarith [neg_one_le_sin θ], by nlinarith [sin_le_one θ]⟩

/-- Cosine is positive strictly between two angles in `[-π/2, π/2]`, in either orientation. -/
theorem cos_pos_of_mem_uIoo {a b θ : ℝ}
    (ha : |a| ≤ π / 2) (hb : |b| ≤ π / 2) (hθ : θ ∈ Set.uIoo a b) :
    0 < cos θ :=
  cos_pos_of_mem_Ioo (Set.uIoo_subset_Ioo (abs_le.mp ha) (abs_le.mp hb) hθ)

/-- Every open interval of length greater than `π` contains a zero of cosine. -/
theorem exists_cos_eq_zero_of_pi_lt_sub {u v : ℝ} (h : π < v - u) :
    ∃ w ∈ Set.Ioo u v, cos w = 0 := by
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ioc pi_pos (π / 2) u
  rw [zsmul_eq_mul] at hn
  refine ⟨π / 2 + n * π, ⟨hn.1, hn.2.trans_lt (by linarith)⟩, ?_⟩
  rw [add_comm, cos_add_pi_div_two, sin_int_mul_pi, neg_zero]

/-- The sine is nonpositive on `[π, 2π]`. -/
theorem sin_nonpos_of_pi_le_of_le_two_pi {x : ℝ} (hpx : π ≤ x) (hxp : x ≤ 2 * π) : sin x ≤ 0 := by
  rw [← sin_sub_two_pi]
  exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)

/-- The sine is negative on `(π, 2π)`. -/
theorem sin_neg_of_pi_lt_of_lt_two_pi {x : ℝ} (hpx : π < x) (hxp : x < 2 * π) : sin x < 0 := by
  rw [← sin_sub_two_pi]
  exact sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)

/-- A step of nonnegative length whose direction `x` lies in `[θ, θ + π]` does not lower the
height. -/
theorem nonneg_of_step_of_le_add_pi {D x θ : ℝ}
    (h : ∃ d, 0 ≤ d ∧ D = d * Real.sin (x - θ)) (h₁ : θ ≤ x) (h₂ : x ≤ θ + Real.pi) : 0 ≤ D := by
  obtain ⟨d, hd, rfl⟩ := h
  exact mul_nonneg hd (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

/-- A step of nonnegative length whose direction `x ∈ [θ - 2π, θ - π]` does not lower the
height. -/
theorem nonneg_of_step_of_le_sub_pi {D x θ : ℝ}
    (h : ∃ d, 0 ≤ d ∧ D = d * Real.sin (x - θ)) (h₁ : θ - 2 * Real.pi ≤ x)
    (h₂ : x ≤ θ - Real.pi) : 0 ≤ D := by
  obtain ⟨d, hd, rfl⟩ := h
  rw [← Real.sin_add_two_pi]
  exact mul_nonneg hd (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

/-- A step of nonnegative length whose direction `x` lies in `[θ - π, θ]` does not raise the
height. -/
theorem nonpos_of_step_of_sub_pi_le {D x θ : ℝ}
    (h : ∃ d, 0 ≤ d ∧ D = d * Real.sin (x - θ)) (h₁ : θ - Real.pi ≤ x) (h₂ : x ≤ θ) : D ≤ 0 := by
  obtain ⟨d, hd, rfl⟩ := h
  exact mul_nonpos_of_nonneg_of_nonpos hd
    (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))

/-- A step of nonnegative length whose direction `x ∈ [θ + π, θ + 2π]` does not raise the
height. -/
theorem nonpos_of_step_of_add_pi_le {D x θ : ℝ}
    (h : ∃ d, 0 ≤ d ∧ D = d * Real.sin (x - θ)) (h₁ : θ + Real.pi ≤ x)
    (h₂ : x ≤ θ + 2 * Real.pi) : D ≤ 0 := by
  obtain ⟨d, hd, rfl⟩ := h
  exact mul_nonpos_of_nonneg_of_nonpos hd
    (sin_nonpos_of_pi_le_of_le_two_pi (by linarith) (by linarith))

/-- The quantity `1 - a sin² θ` is positive when `a < 1`. -/
theorem one_sub_mul_sin_sq_pos {a : ℝ} (ha : a < 1) (θ : ℝ) : 0 < 1 - a * sin θ ^ 2 := by
  nlinarith [sin_sq_le_one θ, mul_nonneg (sub_nonneg.2 ha.le) (sq_nonneg (sin θ))]

/-- A bound `a sin² φ < 1` propagates from `φ ≤ π / 2` to every `θ` with `|θ| ≤ φ`. -/
theorem mul_sin_sq_lt_one_of_abs_le {a θ φ : ℝ} (ha : a * sin φ ^ 2 < 1) (hθ : |θ| ≤ φ)
    (hφ : φ ≤ π / 2) : a * sin θ ^ 2 < 1 := by
  rcases le_or_gt 0 a with ha0 | ha0
  · have hcos : cos φ ≤ cos θ := by
      rw [← cos_abs θ]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [pi_pos]) hθ
    have hsin : sin θ ^ 2 ≤ sin φ ^ 2 := by
      rw [sin_sq, sin_sq]
      gcongr
      exact cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [abs_nonneg θ]) hφ
    exact (mul_le_mul_of_nonneg_left hsin ha0).trans_lt ha
  · nlinarith [sq_nonneg (sin θ)]

/-- For every real `k`, `1 - k² ≤ 1 - k² sin² θ`. -/
theorem one_sub_sq_le_one_sub_sq_mul_sin_sq (k θ : ℝ) :
    1 - k ^ 2 ≤ 1 - k ^ 2 * sin θ ^ 2 :=
  sub_le_sub_left (mul_le_of_le_one_right (sq_nonneg k) (sin_sq_le_one θ)) 1

/-- For every real `k`, `1 - k² sin² θ ≤ 1`. -/
theorem one_sub_sq_mul_sin_sq_le_one (k θ : ℝ) : 1 - k ^ 2 * sin θ ^ 2 ≤ 1 :=
  sub_le_self 1 (by positivity)

/-- The square of the sine is less than `1` on `(-π / 2, π / 2)`. -/
theorem sin_sq_lt_one_of_abs_lt {x : ℝ} (hx : |x| < π / 2) : sin x ^ 2 < 1 := by
  rw [sin_sq, sub_lt_self_iff]
  exact pow_pos (cos_pos_of_mem_Ioo ⟨neg_lt_of_abs_lt hx, lt_of_abs_lt hx⟩) 2

/-- The square of `sin (x / 2)` is less than `1` for `|x| < π`. -/
theorem sin_half_sq_lt_one_of_abs_lt {x : ℝ} (hx : |x| < π) : sin (x / 2) ^ 2 < 1 :=
  sin_sq_lt_one_of_abs_lt (by rw [abs_div, abs_two]; linarith)

/-- If `x` is nonzero and strictly between `-1` and `1`, then `sin (π * x)` is nonzero. -/
theorem sin_pi_mul_ne_zero_of_mem_Ioo_of_ne_zero {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hx0 : x ≠ 0) :
    sin (π * x) ≠ 0 := by
  rw [Ne, sin_eq_zero_iff_of_lt_of_lt (by nlinarith [hx.1, pi_pos]) (by nlinarith [hx.2, pi_pos])]
  exact mul_ne_zero pi_ne_zero hx0

/-- If `x` is not an integer, then `sin (π * x)` is nonzero. -/
theorem sin_pi_mul_ne_zero_of_forall_ne_intCast {x : ℝ} (hx : ∀ m : ℤ, x ≠ m) :
    sin (π * x) ≠ 0 :=
  sin_ne_zero_iff.2 fun m hm ↦ hx m (mul_left_cancel₀ pi_ne_zero (hm.symm.trans (mul_comm _ _)))

/-- For `0 < x < 1`, the sine of `π * x` is positive. -/
theorem sin_pi_mul_pos_of_pos_of_lt_one {x : ℝ} (h₀ : 0 < x) (h₁ : x < 1) : 0 < sin (π * x) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])

/-- Where `sin a` does not vanish, `|cos a| < 1`. -/
theorem abs_cos_lt_one_of_sin_ne_zero {a : ℝ} (ha : sin a ≠ 0) : |cos a| < 1 :=
  (abs_cos_le_one a).lt_of_ne fun h ↦ ha <| sin_eq_zero_iff_cos_eq.2 <| by
    rcases abs_eq (zero_le_one' ℝ) |>.1 h with h | h
    exacts [.inl h, .inr h]

/-- Where `cos a < 1`, `cos a < 1 ≤ cosh x`, so `cos a < cosh x` for every real `x`. -/
theorem cos_lt_cosh_of_cos_lt_one {a : ℝ} (ha : cos a < 1) (x : ℝ) : cos a < cosh x :=
  ha.trans_le (one_le_cosh x)

/-- Where `sin a` does not vanish, `cos a < 1`, so `cos a < cosh x` for every real `x`. -/
theorem cos_lt_cosh_of_sin_ne_zero {a : ℝ} (ha : sin a ≠ 0) (x : ℝ) : cos a < cosh x :=
  cos_lt_cosh_of_cos_lt_one ((le_abs_self _).trans_lt (abs_cos_lt_one_of_sin_ne_zero ha)) x

/-- For `0 < x < l`, the sine of `x * π / l` is positive. -/
theorem sin_mul_pi_div_pos {x l : ℝ} (h0 : 0 < x) (hx : x < l) : 0 < sin (x * π / l) := by
  have hl : 0 < l := h0.trans hx
  refine sin_pos_of_pos_of_lt_pi (div_pos (mul_pos h0 pi_pos) hl) ?_
  rwa [div_lt_iff₀ hl, mul_comm π, mul_lt_mul_iff_left₀ pi_pos]

/-- On `(π/6, 5π/6)`, `sin θ > 1/2`. -/
theorem two_inv_lt_sin_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (π / 6) (5 * π / 6)) :
    2⁻¹ < sin θ := by
  rw [← one_div, ← sin_pi_div_six]
  exact sin_lt_sin_of_mem_Ioo (by linarith [pi_pos]) ⟨hθ.1, by linarith [hθ.2]⟩

/-- On `[-π/3, π/3]`, `cos x ≥ 1/2`. -/
theorem two_inv_le_cos_of_abs_le {x : ℝ} (hx : |x| ≤ π / 3) : 2⁻¹ ≤ cos x := by
  rw [← cos_abs x, ← one_div, ← cos_pi_div_three]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith [pi_pos]) hx

/-- For a real denominator greater than one, the sine of `π / x` is positive. -/
theorem sin_pi_div_pos {x : ℝ} (hx : 1 < x) : 0 < sin (π / x) := by
  simpa only [one_mul] using sin_mul_pi_div_pos one_pos hx

/-- For a real denominator greater than two, the cosine of `π / x` is positive. -/
theorem cos_pi_div_pos {x : ℝ} (hx : 2 < x) : 0 < cos (π / x) := by
  have hx₀ : 0 < x := by linarith
  refine cos_pos_of_mem_Ioo ⟨by linarith [div_pos pi_pos hx₀, pi_pos], ?_⟩
  rwa [div_lt_div_iff_of_pos_left pi_pos hx₀ two_pos]

/-- For `1 ≤ x ≤ N - 1`, the sine of `π x / (2N)` lies between `sin (π / (2N))` and
`cos (π / (2N))`, its values at `x = 1` and `x = N - 1`. -/
theorem sin_pi_mul_div_two_mul_mem_Icc {x N : ℝ} (h1 : 1 ≤ x) (hx : x ≤ N - 1) :
    sin (π * x / (2 * N)) ∈ Set.Icc (sin (π / (2 * N))) (cos (π / (2 * N))) := by
  have hN : 0 < N := by linarith
  have hpos : 0 < π / (2 * N) := by positivity
  have h₁ : π / (2 * N) ≤ π * x / (2 * N) := by
    gcongr
    exact le_mul_of_one_le_right pi_pos.le h1
  have h₂ : π * x / (2 * N) ≤ π / 2 - π / (2 * N) := by
    have h : π * (N - 1) / (2 * N) = π / 2 - π / (2 * N) := by
      field_simp
    rw [← h]
    gcongr
  refine ⟨sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h₁, ?_⟩
  rw [← sin_pi_div_two_sub]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h₂

/-- For a real denominator greater than six, the cosine of `π / x` exceeds
`cos (π / 6) = √3 / 2`. -/
theorem sqrt_three_div_two_lt_cos_pi_div {x : ℝ} (hx : 6 < x) : √3 / 2 < cos (π / x) := by
  rw [← cos_pi_div_six]
  exact cos_lt_cos_of_nonneg_of_le_pi (div_pos pi_pos (by linarith)).le (by linarith [pi_pos])
    (div_lt_div_of_pos_left pi_pos (by norm_num) hx)

/-- If `α, β > 0`, `γ ≥ 0` and `α + β + γ < π`, then `(cos α cos β + cos γ) / (sin α sin β) > 1`.
Indeed `cos α cos β - sin α sin β = -cos (π - α - β)`, and `cos (π - α - β) < cos γ` because
`0 ≤ γ < π - α - β ≤ π`. -/
theorem one_lt_cos_mul_cos_add_cos_div_sin_mul_sin {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) (h : α + β + γ < π) : 1 < (cos α * cos β + cos γ) / (sin α * sin β) := by
  have hs : 0 < sin α * sin β :=
    mul_pos (sin_pos_of_pos_of_lt_pi hα (by linarith)) (sin_pos_of_pos_of_lt_pi hβ (by linarith))
  have hcos : cos (π - (α + β)) < cos γ :=
    cos_lt_cos_of_nonneg_of_le_pi hγ (by linarith) (by linarith)
  rw [cos_pi_sub, cos_add] at hcos
  rw [one_lt_div hs]
  linarith

/-- Positive angles with sum less than `π` determine a positive hyperbolic scale `t` for which
`cosh t * sin α * sin β = cos α * cos β + cos γ`. -/
theorem exists_pos_cosh_mul_sin_mul_sin_eq {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) (h : α + β + γ < π) :
    ∃ t : ℝ, 0 < t ∧ cosh t * (sin α * sin β) = cos α * cos β + cos γ := by
  have hs : 0 < sin α * sin β :=
    mul_pos (sin_pos_of_pos_of_lt_pi hα (by linarith))
      (sin_pos_of_pos_of_lt_pi hβ (by linarith))
  have hκ := one_lt_cos_mul_cos_add_cos_div_sin_mul_sin hα hβ hγ h
  refine ⟨arcosh _, arcosh_pos hκ, ?_⟩
  rw [cosh_arcosh hκ.le, div_mul_cancel₀ _ hs.ne']

/-- If `cos (2πr) < cos (2πx)` for some `0 ≤ r`, then `x` lies within `r` of an integer. -/
theorem exists_abs_sub_int_lt_of_cos_lt {x r : ℝ} (hr₀ : 0 ≤ r)
    (h : cos (2 * π * r) < cos (2 * π * x)) : ∃ k : ℤ, |x - k| < r := by
  refine ⟨round x, not_le.mp fun hle ↦ h.not_ge ?_⟩
  have hcos : cos (2 * π * x) = cos (2 * π * |x - round x|) := by
    rw [← abs_of_pos two_pi_pos, ← abs_mul, abs_of_pos two_pi_pos, cos_abs, mul_sub,
      mul_comm (2 * π) (round x : ℝ), cos_sub_int_mul_two_pi]
  rw [hcos]
  exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos, abs_sub_round x])
    (by nlinarith [pi_pos])

/-- Jordan's inequality in the form `θ ≤ π / 2 * sin θ` for `θ ∈ [0, π / 2]`. -/
theorem le_pi_div_two_mul_sin {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) : θ ≤ π / 2 * sin θ := by
  calc θ = π / 2 * (2 / π * θ) := by field_simp
    _ ≤ π / 2 * sin θ := by gcongr; exact mul_le_sin h0 h1

/-- Jordan's inequality about the midpoint `1 / 2` gives `sin (π t) ^ 2 ≤ 4 t (1 - t)` for
`t ∈ [0, 1]`, with equality at `t = 0, 1 / 2, 1`. -/
theorem sin_pi_mul_sq_le_four_mul_mul_one_sub {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    sin (π * t) ^ 2 ≤ 4 * t * (1 - t) := by
  have ht : |t - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hJ := mul_abs_le_abs_sin (x := π * (t - 1 / 2)) (by
    rw [abs_mul, abs_of_pos pi_pos]
    nlinarith [pi_pos])
  rw [abs_mul, abs_of_pos pi_pos, ← mul_assoc, div_mul_cancel₀ _ pi_ne_zero] at hJ
  have hJ2 : (2 * |t - 1 / 2|) ^ 2 ≤ sin (π * (t - 1 / 2)) ^ 2 := by
    rw [← sq_abs (sin _)]
    exact pow_le_pow_left₀ (by positivity) hJ 2
  -- Shifting by the midpoint turns the sine into `cos (π (t - 1 / 2))` via `sin_add_pi_div_two`,
  -- and `cos² = 1 - sin²` brings in the Jordan bound at `π (t - 1 / 2)`.
  have hphase : sin (π * t) = cos (π * (t - 1 / 2)) := by
    rw [← sin_add_pi_div_two]
    congr 1
    ring
  rw [hphase, cos_sq']
  nlinarith [sq_abs (t - 1 / 2)]

/-- **The parameters of the hyperbolic law of cosines.** Positive angles `α, β` and `γ ≥ 0` with
`α + β + γ < π` determine `K` with `K sin α sin β = cos α cos β + cos γ` and `t > 1` with
`t + t⁻¹ = 2 K`, that is `t ^ 2 + 1 = 2 K t`. Here `t` is the exponential of the positive number
of `exists_pos_cosh_mul_sin_mul_sin_eq`. -/
theorem exists_cosine_rule_parameter {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ)
    (h : α + β + γ < π) :
    ∃ K t : ℝ, K * (sin α * sin β) = cos α * cos β + cos γ ∧ 1 < t ∧ t ^ 2 + 1 = 2 * K * t := by
  obtain ⟨d, hd, hK⟩ := exists_pos_cosh_mul_sin_mul_sin_eq hα hβ hγ h
  refine ⟨cosh d, exp d, hK, Real.one_lt_exp_iff.2 hd, ?_⟩
  rw [cosh_eq, exp_neg]
  field_simp


/-- For `0 < φ < π / 2`, the least natural index `l` with `π ≤ l * φ` satisfies `3 ≤ l` and
`l * φ < π + φ`. Also, `0 < sin (k * φ)` for every `0 < k < l`. -/
theorem exists_nat_mul_ge_pi {φ : ℝ} (hφ₀ : 0 < φ) (hφ : φ < Real.pi / 2) :
    ∃ l : ℕ, 3 ≤ l ∧ Real.pi ≤ l * φ ∧ (l * φ < Real.pi + φ) ∧
      ∀ k : ℕ, 0 < k → k < l → 0 < Real.sin (k * φ) := by
  refine ⟨⌈Real.pi / φ⌉₊, Nat.lt_ceil.2 ?_, le_ceil_div_mul hφ₀,
    ceil_div_mul_lt_add Real.pi_pos.le hφ₀, fun k hk hkl ↦
      Real.sin_pos_of_pos_of_lt_pi (by positivity) ((lt_div_iff₀ hφ₀).1 (Nat.lt_ceil.1 hkl))⟩
  rw [lt_div_iff₀ hφ₀]
  push_cast
  linarith

end TauCeti

namespace Complex

/-- Multiplication by a real cosine contracts the absolute imaginary part. -/
theorem abs_im_mul_cos_le (z : ℂ) (θ : ℝ) : |(z * Real.cos θ).im| ≤ |z.im| := by
  rw [im_mul_ofReal, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)

/-- Translating the argument by an integer preserves the norm of `sin (π s)`. -/
@[simp] theorem norm_sin_pi_mul_add_intCast (s : ℂ) (k : ℤ) :
    ‖sin (π * (s + k))‖ = ‖sin (π * s)‖ := by
  rw [mul_add, mul_comm (π : ℂ) k, sin_antiperiodic.add_int_mul_eq, Int.cast_negOnePow]
  simp

/-- Translating the argument by a natural number preserves the norm of `sin (π s)`. -/
@[simp] theorem norm_sin_pi_mul_add_natCast (s : ℂ) (k : ℕ) :
    ‖sin (π * (s + k))‖ = ‖sin (π * s)‖ := by
  simpa only [Int.cast_natCast] using norm_sin_pi_mul_add_intCast s k

/-- The real part of the complex sine is `Real.sin z.re * Real.cosh z.im`. -/
theorem sin_re (z : ℂ) : (sin z).re = Real.sin z.re * Real.cosh z.im := by
  rw [sin_eq]
  simp only [add_re, mul_re, mul_im, I_re, I_im, sin_ofReal_re, sin_ofReal_im,
    cos_ofReal_im, cosh_ofReal_re, cosh_ofReal_im, sinh_ofReal_im]
  ring

/-- The modulus of `Complex.sin z` is at least `|Real.sin z.re| * Real.cosh z.im`, the magnitude
of its real part. -/
theorem abs_sin_re_mul_cosh_im_le_norm_sin (z : ℂ) :
    |Real.sin z.re| * Real.cosh z.im ≤ ‖sin z‖ := by
  calc |Real.sin z.re| * Real.cosh z.im
      = |(sin z).re| := by rw [sin_re, abs_mul, abs_of_pos (Real.cosh_pos _)]
    _ ≤ ‖sin z‖ := abs_re_le_norm (sin z)

/-- The norm of the complex sine is at least `|Real.sin z.re| * exp |Im z| / 2`. On the vertical
lines `Re z ∈ π / 2 + π ℤ` the factor `|Real.sin z.re|` is `1`. -/
theorem abs_sin_re_mul_exp_abs_im_div_two_le_norm_sin (z : ℂ) :
    |Real.sin z.re| * Real.exp |z.im| / 2 ≤ ‖sin z‖ := by
  have hcosh : Real.exp |z.im| / 2 ≤ Real.cosh z.im := by
    rw [← Real.cosh_abs, div_le_iff₀ two_pos, mul_comm]
    exact Real.exp_le_two_mul_cosh |z.im|
  calc |Real.sin z.re| * Real.exp |z.im| / 2
      = |Real.sin z.re| * (Real.exp |z.im| / 2) := by ring
    _ ≤ |Real.sin z.re| * Real.cosh z.im := by gcongr
    _ ≤ ‖sin z‖ := abs_sin_re_mul_cosh_im_le_norm_sin z

/-- Whenever `Real.sin z.re ≠ 0`, the reciprocal of `Complex.sin z` decays exponentially in
`|z.im|`: `‖(Complex.sin z)⁻¹‖ ≤ 2 / |Real.sin z.re| * Real.exp (-|z.im|)`. -/
theorem norm_inv_sin_le {z : ℂ} (hz : Real.sin z.re ≠ 0) :
    ‖(sin z)⁻¹‖ ≤ 2 / |Real.sin z.re| * Real.exp (-|z.im|) := by
  have hsin_pos : 0 < |Real.sin z.re| := abs_pos.mpr hz
  have hge := abs_sin_re_mul_exp_abs_im_div_two_le_norm_sin z
  rw [norm_inv]
  refine ((inv_le_inv₀ (lt_of_lt_of_le (by positivity) hge) (by positivity)).mpr hge).trans_eq ?_
  rw [Real.exp_neg]
  field_simp [hsin_pos.ne']

/-- The norm of the complex sine is bounded by the exponential of the absolute imaginary part. -/
theorem norm_sin_le_exp_abs_im (z : ℂ) : ‖sin z‖ ≤ Real.exp |z.im| := by
  have h₁ : ‖exp (-z * I)‖ ≤ Real.exp |z.im| := by
    simpa only [norm_exp, mul_I_re, neg_im, neg_neg] using
      Real.exp_le_exp.mpr (le_abs_self z.im)
  have h₂ : ‖exp (z * I)‖ ≤ Real.exp |z.im| := by
    simpa only [norm_exp, mul_I_re] using Real.exp_le_exp.mpr (neg_le_abs z.im)
  rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact (div_le_iff₀ two_pos).mpr ((norm_sub_le _ _).trans (by linarith))

/-- The norm of the complex cosine is bounded by the exponential of the absolute imaginary part. -/
theorem norm_cos_le_exp_abs_im (z : ℂ) : ‖cos z‖ ≤ Real.exp |z.im| := by
  simpa [sin_pi_div_two_sub] using norm_sin_le_exp_abs_im ((Real.pi : ℂ) / 2 - z)

/-- The bound `|cos(bx)| ≤ exp(|Im b| r)` for complex `b` and real `x` with `|x| ≤ r`. -/
theorem norm_cos_mul_ofReal_le (b : ℂ) {x r : ℝ} (hx : |x| ≤ r) :
    ‖cos (b * x)‖ ≤ Real.exp (|b.im| * r) := by
  refine (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.2 ?_)
  rw [im_mul_ofReal, abs_mul]
  gcongr

/-- The norm of `sin (n z)` is bounded by the `n`-th power of the exponential of `|Im z|`. -/
theorem norm_sin_natCast_mul_le (n : ℕ) (z : ℂ) : ‖sin (n * z)‖ ≤ Real.exp |z.im| ^ n := by
  refine (norm_sin_le_exp_abs_im _).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  simp [abs_mul]

/-- The squared norm of the complex cosine is `Real.cos z.re ^ 2 + Real.sinh z.im ^ 2`. -/
theorem sq_norm_cos (z : ℂ) : ‖cos z‖ ^ 2 = Real.cos z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [Complex.sq_norm, cos_eq, normSq_apply]
  simp only [sub_re, mul_re, sub_im, mul_im, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sin,
    ← ofReal_sinh, ofReal_re, ofReal_im, I_re, I_im]
  nlinarith [Real.cosh_sq z.im, Real.sin_sq_add_cos_sq z.re]

/-- The squared norm of the complex sine is `Real.sin z.re ^ 2 + Real.sinh z.im ^ 2`. -/
theorem sq_norm_sin (z : ℂ) : ‖sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have h := sq_norm_cos (π / 2 - z)
  rw [cos_pi_div_two_sub] at h
  simpa [Real.cos_pi_div_two_sub] using h

/-- The squared norms of the complex cosine and sine add up to `Real.cosh (2 * z.im)`. -/
theorem sq_norm_cos_add_sq_norm_sin (z : ℂ) :
    ‖cos z‖ ^ 2 + ‖sin z‖ ^ 2 = Real.cosh (2 * z.im) := by
  rw [sq_norm_cos, sq_norm_sin, Real.cosh_two_mul]
  linear_combination Real.sin_sq_add_cos_sq z.re - Real.cosh_sq z.im

/-- The norm of the complex cosine is at least `|Real.sinh z.im|`. -/
theorem abs_sinh_im_le_norm_cos (z : ℂ) : |Real.sinh z.im| ≤ ‖cos z‖ := by
  rw [← abs_norm, ← sq_le_sq, sq_norm_cos]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The norm of the complex sine is at least `|Real.sinh z.im|`. -/
theorem abs_sinh_im_le_norm_sin (z : ℂ) : |Real.sinh z.im| ≤ ‖sin z‖ := by
  have h := abs_sinh_im_le_norm_cos (π / 2 - z)
  rw [cos_pi_div_two_sub] at h
  simpa using h

/-- **Exponential decay of the cosecant.** If `0 < a ≤ |Im z|`, then
`‖(sin z)⁻¹‖ ≤ 2/(1 - e^{-2a}) · e^{-|Im z|}`. -/
theorem norm_inv_sin_le_of_le_abs_im {z : ℂ} {a : ℝ} (ha : 0 < a) (h : a ≤ |z.im|) :
    ‖(sin z)⁻¹‖ ≤ 2 / (1 - Real.exp (-(2 * a))) * Real.exp (-|z.im|) := by
  have hd := Real.one_sub_exp_neg_pos (mul_pos two_pos ha)
  -- `e^{-|y|} ≤ e^{|y|} e^{-2a}`, so `sinh |y| ≥ e^{|y|} (1 - e^{-2a})/2`
  have he : Real.exp (-|z.im|) ≤ Real.exp |z.im| * Real.exp (-(2 * a)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hlow : Real.exp |z.im| * (1 - Real.exp (-(2 * a))) / 2 ≤ ‖sin z‖ := by
    refine le_trans ?_ (abs_sinh_im_le_norm_sin z)
    rw [Real.abs_sinh, Real.sinh_eq]
    linarith
  calc ‖(sin z)⁻¹‖ = ‖sin z‖⁻¹ := norm_inv _
    _ ≤ (Real.exp |z.im| * (1 - Real.exp (-(2 * a))) / 2)⁻¹ :=
      inv_anti₀ (by positivity) hlow
    _ = 2 / (1 - Real.exp (-(2 * a))) * Real.exp (-|z.im|) := by
      rw [inv_div, div_mul_eq_div_div_swap, div_eq_mul_inv _ (Real.exp |z.im|), ← Real.exp_neg]

/-- At height `|Im z| ≥ log 2 / 2` the norm of the complex sine is at least `exp |Im z| / 4`. The
condition on `Im z` says that `exp |Im z| / 4 ≤ |sinh (Im z)|`. -/
theorem exp_abs_im_div_four_le_norm_sin {z : ℂ} (hz : Real.log 2 / 2 ≤ |z.im|) :
    Real.exp |z.im| / 4 ≤ ‖sin z‖ := by
  refine le_trans ?_ (abs_sinh_im_le_norm_sin z)
  have h : 2 * Real.exp (-|z.im|) ≤ Real.exp |z.im| := by
    have := Real.exp_le_exp.2 (by linarith : Real.log 2 + -|z.im| ≤ |z.im|)
    rwa [Real.exp_add, Real.exp_log two_pos] at this
  rw [Real.abs_sinh, Real.sinh_eq]
  linarith

/-- The norm of the complex cosine is at most `Real.cosh z.im`. -/
theorem norm_cos_le_cosh_im (z : ℂ) : ‖cos z‖ ≤ Real.cosh z.im := by
  simpa [cosh_mul_I, norm_exp, Real.cosh_eq, add_comm] using norm_cosh_le (z * I)

/-- The norm of the complex sine is at most `Real.cosh z.im`. -/
theorem norm_sin_le_cosh_im (z : ℂ) : ‖sin z‖ ≤ Real.cosh z.im := by
  simpa [cos_pi_div_two_sub] using norm_cos_le_cosh_im (π / 2 - z)

open Asymptotics Filter

/-- The normalized sine is bounded along every horizontal line, including the real axis. -/
theorem isBigO_sin_pi_mul_add_mul_ofReal_div_pi {l : Filter ℝ} (a : ℂ) (b : ℝ) :
    (fun t : ℝ => sin (π * (a + b * (t : ℂ))) / π) =O[l] fun _ => (1 : ℝ) := by
  refine isBigO_iff.mpr ⟨Real.exp |π * a.im| / π, Eventually.of_forall fun t => ?_⟩
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_one, mul_one]
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  simpa using norm_sin_le_exp_abs_im (π * (a + b * (t : ℂ)))

/-- Off the real axis the normalized sine on a horizontal line is also bounded away from zero. -/
theorem isTheta_sin_pi_mul_add_mul_ofReal_div_pi {l : Filter ℝ} {a : ℂ} (ha : a.im ≠ 0) (b : ℝ) :
    (fun t : ℝ => sin (π * (a + b * (t : ℂ))) / π) =Θ[l] fun _ => (1 : ℝ) := by
  have hp := abs_pos.mpr (Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_pos.ne' ha))
  refine ⟨isBigO_sin_pi_mul_add_mul_ofReal_div_pi a b,
    isBigO_iff.mpr ⟨π / |Real.sinh (π * a.im)|, Eventually.of_forall fun t => ?_⟩⟩
  rw [norm_one, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hl : |Real.sinh (π * a.im)| ≤ ‖sin (π * (a + b * (t : ℂ)))‖ := by
    simpa using abs_sinh_im_le_norm_sin (π * (a + b * (t : ℂ)))
  field_simp
  exact hl

/-- On a vertical line with `Real.sin z.re ≠ 0`, the norm of cotangent is bounded independently
of the imaginary part. -/
theorem norm_cot_le_two_div_abs_sin_re {z : ℂ} (hz : Real.sin z.re ≠ 0) :
    ‖cot z‖ ≤ 2 / |Real.sin z.re| := by
  calc
    ‖cot z‖ = ‖cos z‖ * ‖(sin z)⁻¹‖ := by rw [cot_eq_cos_div_sin, div_eq_mul_inv, norm_mul]
    _ ≤ Real.exp |z.im| * (2 / |Real.sin z.re| * Real.exp (-|z.im|)) :=
      mul_le_mul (norm_cos_le_exp_abs_im z) (norm_inv_sin_le hz) (norm_nonneg _)
        (Real.exp_pos _).le
    _ = 2 / |Real.sin z.re| := by rw [mul_left_comm, ← Real.exp_add]; simp

end Complex

open Complex Filter Set Topology in
/-- For real frequency `b` the norm of `cos (b z)` has supremum `cosh (a b)` on
the open strip `|Im z| < a` of positive half-width `a`. -/
theorem Real.isLUB_norm_cos_mul_strip (b : ℝ) {a : ℝ} (ha : 0 < a) :
    IsLUB ((fun z : ℂ ↦ ‖Complex.cos (b * z)‖) '' {z | |z.im| < a}) (Real.cosh (a * b)) := by
  refine isLUB_of_mem_closure ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    refine (norm_cos_le_cosh_im (b * z)).trans ?_
    rw [Real.cosh_le_cosh, im_ofReal_mul, abs_mul, abs_mul, abs_of_pos ha, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_of_lt hz) (abs_nonneg b)
  · -- Approach the boundary along the imaginary axis from inside the strip.
    have h : Continuous (fun t : ℝ ↦ Real.cosh (t * b)) := by fun_prop
    refine mem_closure_of_tendsto (h.continuousWithinAt (s := Iio a)) ?_
    filter_upwards [Ioo_mem_nhdsLT ha] with t ht
    refine ⟨t * I, by simpa [abs_of_pos ht.1] using ht.2, ?_⟩
    dsimp only
    rw [← mul_assoc, ← ofReal_mul, mul_comm b, cos_mul_I, ← ofReal_cosh,
      Complex.norm_of_nonneg (Real.cosh_pos _).le]

namespace Complex

/-- On the strip `|Im z| ≤ a`, the denominator `c - cos z` has norm at least `‖c‖ - cosh a`. -/
theorem norm_sub_cosh_le_norm_sub_cos (c : ℂ) {a : ℝ} {z : ℂ} (hz : |z.im| ≤ a) :
    ‖c‖ - Real.cosh a ≤ ‖c - cos z‖ :=
  (sub_le_sub_left ((norm_cos_le_cosh_im z).trans
    (Real.cosh_le_cosh.mpr (hz.trans (le_abs_self a)))) _).trans (norm_sub_norm_le _ _)

/-- For `cosh a < ‖c‖`, the norm of `1 / (c - cos z)` is at most `1 / (‖c‖ - cosh a)`
throughout the strip `|Im z| ≤ a`. -/
theorem norm_one_div_sub_cos_le {c : ℂ} {a : ℝ} (ha : Real.cosh a < ‖c‖) {z : ℂ}
    (hz : |z.im| ≤ a) : ‖1 / (c - cos z)‖ ≤ 1 / (‖c‖ - Real.cosh a) := by
  rw [norm_div, norm_one]
  exact one_div_le_one_div_of_le (sub_pos.mpr ha) (norm_sub_cosh_le_norm_sub_cos c hz)

end Complex
