/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ExpForm
import TauCeti.Basic.Complex.Basic
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# The argument of a quotient, and rotations onto the nonnegative real axis

Mathlib computes the argument of a quotient only modulo `2π` (`Complex.arg_div_coe_angle`), and
of a product exactly when the sum of the arguments lies in `(-π, π]`
(`Complex.arg_mul_eq_add_arg_iff`). This file records the analogue for quotients, and its most
common instances: two points of the open upper half-plane, of the open lower half-plane or of the
open right half-plane have arguments in a common open interval of length `π`, so the argument of
their quotient is the difference of their arguments. Dually, the arguments of two points of the
slit plane whose imaginary parts have opposite signs add up to a value in `(-π, π)`, and in the
right half-plane those of `z - 1` and `z + 1` add up to a value in `(-π, π]`. It also records that
every complex number is rotated onto the nonnegative real axis by the `n`-th power of a unit
complex number, for every `n ≠ 0`, and computes the argument of `-e^{2iφ}` when `φ` is not a
multiple of `π`, and that of `1 - e^{iθ}` for `0 < θ < 2π`, or of `1 - e^{2πix}` for `x ∉ ℤ`.
For `z` in the open upper half-plane it computes the three angles of the triangle `0, 1, z` as
arguments and shows that they are positive and add up to `π`.
A sector `{|arg ((z - v) / b)| < α}` of half-opening `α`, cut off by a punctured ball about its
vertex, is the image of an open rectangle in polar coordinates, and so is a slit annulus
`slitPlane ∩ {r < ‖z‖ < R}`, which is therefore connected. On the slit plane `|arg z| < π`,
rotating `z` by `-arg z / 2` lands in the open right half-plane, and the exponential maps the
horizontal strip `|im x| < π` into the slit plane. Finally, the
argument is smooth on the slit plane, where its derivative is the imaginary part of that of the
logarithm, and although it jumps across the negative real axis, a smooth `2π`-periodic function of
the argument is smooth on the whole punctured plane: near the negative real axis it is computed
from the argument of `-z`.
Since the argument is continuous on the slit plane and blind to positive real scaling,
`arg (f x) → arg Q` as soon as some positive real multiple of `f x` tends to `Q ∈ slitPlane`.
In polar coordinates, `Im (z ^ m) = |z|^m sin(m arg z)` for every integer `m`.

## Main results

* `Complex.arg_div_eq_sub_arg_iff`: `arg (x / y) = arg x - arg y` exactly when
  `arg x - arg y ∈ (-π, π]`.
* `Complex.div_eq_norm_mul_exp_sub`: the polar form of a quotient from the polar forms of its
  numerator and denominator.
* `Complex.arg_mul_exp_mul_I_eq_add_iff`: rotating a nonzero `z` by the angle `φ` adds `φ` to its
  argument exactly when `arg z + φ ∈ (-π, π]`.
* `Complex.arg_le_arg_iff_of_sub_mem_Ioc`: in this range, the sign of the determinant
  of the real and imaginary parts detects the order of the arguments.
* `Complex.exists_arg_div_add_arg_eq`: in general `arg (x / y) + arg y` is `arg x` up to a multiple
  of `2π`.
* `Complex.exists_arg_div_pi_eq_ratCast_iff`: `arg z / π` is rational exactly when a positive even
  power of `z` is a nonnegative real number.
* `Complex.exists_arg_pow_div_pi_eq`: `arg (z ^ n) / π` is `n * (arg z / π)` up to an even integer.
* `Complex.arg_pow_div_pi_eq_toIocMod`: `arg (z ^ n) / π` is the representative of
  `n * (arg z / π)` modulo `2` in `(-1, 1]`.
* `Complex.exists_arg_div_pi_eq_intCast_iff`: `arg z / π` is an integer exactly when `z` is real.
* `Complex.fract_mul_arg_div_pi_eq_zero_iff`: `n * (arg z / π)` has fractional part zero exactly
  when `z ^ n` is real.
* `Complex.arg_pos_of_im_pos`: a point of the open upper half-plane has positive argument.
* `Complex.arg_pos_iff`: a complex number has positive argument exactly when it lies in the open
  upper half-plane or on the negative real axis.
* `Complex.arg_add_pos`: the sum of two complex numbers of positive argument has positive argument.
* `Complex.arg_add_le_max`: for two points of the closed upper half-plane, the argument of the sum
  is at most the larger of the two arguments.
* `Complex.ne_zero_of_im_pos`: a point of the open upper half-plane is nonzero.
* `Complex.arg_div_of_im_pos`: if `0 < x.im` and `0 < y.im`, then `arg (x / y) = arg x - arg y`.
* `Complex.im_div_sub_ofReal_neg`: if `0 < z.im` and `0 < r`, then `z / (z - r)` has
  negative imaginary part.
* `Complex.arg_neg_div_sub_ofReal`: under the same hypotheses,
  `arg (-(z / (z - r))) = π + arg z - arg (z - r)`.
* `Complex.arg_neg_inv_of_im_pos`: if `0 < z.im`, then `arg (-z⁻¹) = π - arg z`.
* `Complex.arg_neg_conj_of_im_pos`: if `0 < z.im`, then `arg (-conj z) = π - arg z`.
* `Complex.arg_I_mul`, `Complex.arg_neg_I_mul`: multiplication by `±I` shifts the argument of
  `z ≠ 0` by `±π / 2`, when the result is still in `(-π, π]`.
* `Complex.arg_div_of_im_neg`: if `x.im < 0` and `y.im < 0`, then `arg (x / y) = arg x - arg y`.
* `Complex.arg_div_of_re_pos`: if `0 < x.re` and `0 < y.re`, then `arg (x / y) = arg x - arg y`.
* `Complex.arg_add_arg_mem_Ioo_of_im_mul_nonpos`: two points of the slit plane whose imaginary
  parts do not have the same strict sign have arguments adding up to a value in `(-π, π)`.
* `Complex.arg_sub_one_add_arg_add_one_mem_Ioc`: for `0 < re z`,
  `arg (z - 1) + arg (z + 1) ∈ (-π, π]`.
* `Complex.abs_arg_lt_three_mul_pi_div_four_iff`: for `z ≠ 0`, `|arg z| < 3π/4` exactly when
  `−Re z < |Im z|`.
* `Complex.arg_eq_arctan_of_re_pos`: `arg w = arctan (im w / re w)` in the open right half-plane.
* `Complex.arg_one_add_I`: `arg (1 + i) = π / 4`.
* `Complex.norm_mul_exp_arctan_mul_I`: the corresponding polar form in the right half-plane.
* `Complex.norm_mul_exp_arctan_natCast_add_one_add_mul_I`: the polar form of `n + 1 + iη`.
* `Complex.arg_eq_pi_div_two_sub_arctan_of_im_pos`: in the open upper half-plane,
  `arg w = π / 2 - arctan (re w / im w)`.
* `Complex.pi_div_two_sub_arg_le_div`: for `0 ≤ z.re` and `0 < z.im`,
  `π / 2 - arg z ≤ re z / im z`.
* `Complex.abs_arg_div_comm`: swapping numerator and denominator preserves `|arg (x / y)|`.
* `Complex.arg_ofReal_div`: `arg (t / w) = -arg w` for `t > 0` and `arg w ≠ π`.
* `Complex.abs_arg_ofReal_div`: `|arg (t / w)| = |arg w|` for `t > 0`.
* `Complex.exists_norm_eq_one_mul_pow_eq_norm`: every `c` has a unit `w` with `c wⁿ = ‖c‖`, for
  `n ≠ 0`.
* `Complex.exp_arg_mul_I`: `exp (i arg z) = z / |z|` for `z ≠ 0`.
* `Complex.exists_pos_mul_exp_eq`, `Complex.exists_int_eq_add_of_ofReal_mul_exp_eq`: a nonzero
  `z` is `r exp (iπφ)` with `r > 0`, and `φ` is unique modulo `2`.
* `Complex.norm_mul_exp_ofReal_mul_I`, `Complex.one_add_mul_exp_ofReal_mul_I_mem_slitPlane`:
  `‖c exp (ix)‖ = ‖c‖`, so `1 + c exp (ix) ∈ slitPlane` for `‖c‖ < 1`.
* `Complex.exists_exp_neg_pi_mul_mul_I_eq`: every nonzero complex number is `exp (-iπλ)`.
* `Complex.conj_div_eq_exp_of_eq_norm_mul_exp`: `conj w / w = exp (-2 i θ)` for
  `w = ‖w‖ · exp (i θ) ≠ 0`.
* `Complex.div_conj_eq_exp_two_mul_arg_mul_I`: `z / conj z = exp (2 i arg z)` for `z ≠ 0`.
* `Complex.contDiffOn_div_norm_pow`: `(z / |z|)^m` is smooth away from the origin.
* `TauCeti.image_polar_rectangle_eq`: in polar coordinates about `v`, rotated and scaled by `b`,
  the punctured truncated sector `{|arg ((z - v) / b)| < α}` is the image of an open rectangle.
* `Complex.arg_neg_exp_of_div_pi_ne`: if `φ / π` is not an integer, then
  `arg (-e^{2iφ}) = 2φ - π - 2π⌊φ / π⌋`.
* `Complex.arg_one_sub_exp_mul_I`: `arg (1 - exp (θ i)) = (θ - π) / 2` for `0 < θ < 2π`.
* `Complex.arg_one_sub_exp_two_pi_mul_I`: `arg (1 - exp (2 π i x)) = π (⟨x⟩ - 1/2)` when `x` is
  not an integer.
* `Complex.toIcoMod_arg_exp_mul_I`: `arg (exp (θ i))` and `θ` have the same representative modulo
  `2π` in `[a, a + 2π)`.
* `Complex.inv_exp_arg_mul_le_exp_abs_arg_mul_abs`,
  `Complex.inv_exp_arg_mul_le_exp_pi_mul_abs`:
  `(exp (arg u * r))⁻¹ ≤ exp (|arg u| * |r|) ≤ exp (π * |r|)`.
* `Complex.abs_arg_lt_pi_of_mem_slitPlane`, `Complex.abs_arg_div_two_le_pi_div_two`,
  `Complex.abs_arg_div_two_lt_pi_div_two`: `|arg z / 2| ≤ π / 2` for every `z`, with strict
  inequality when `arg z ≠ π` and `|arg z| < π` on `slitPlane`.
* `Complex.exists_ball_slitPlane_norm_arg_le`: around `w₀ ∈ slitPlane`, an open ball stays in
  `slitPlane` with `‖w‖` within a factor of `2` of `‖w₀‖` and `|w.arg| ≤ θ` for any `|w₀.arg| < θ`.
* `Complex.isOpen_slitPlane_inter_abs_arg_lt`: for any `α : ℝ`, the sector
  `{w : ℂ | w ∈ slitPlane ∧ |arg w| < α}` in the slit plane is open.
* `Complex.exists_mem_nhds_slitPlane_norm_and_arg_lt`: a point `w₀ ∈ slitPlane` with `|arg w₀| < α`
  has a neighborhood in `slitPlane` with norm bounded away from `0` and `∞` and `|arg w| ≤ α' < α`.
* `Complex.norm_ofReal_mul_exp_mul_I`, `Complex.arg_ofReal_mul_exp_mul_I`: the point `r e^{iθ}`
  has norm `r` for `r ≥ 0`, and argument `θ` for `r > 0` and `-π < θ ≤ π`.
* `Complex.abs_arg_ofReal_mul_exp_mul_I`: `|arg (r e^{iθ})| = |θ|` for `r > 0` and `|θ| ≤ π`,
  including the endpoint `θ = -π`.
* `Complex.one_add_mul_cos_div_two_le_norm_one_add_ofReal_mul_exp_mul_I`,
  `Complex.norm_one_add_ofReal_mul_exp_mul_I_le`,
  `Complex.one_add_ofReal_mul_exp_mul_I_mem_slitPlane`: along polar rays `1 + r e^{iθ}`,
  the norm lies between `(1 + r) cos (θ / 2)` and `1 + |r|`, and `1 + r e^{iθ} ∈ slitPlane`
  when `|θ| < π` and `0 ≤ r`.
* `Complex.sq_norm_ofReal_add_mul_exp`, `Complex.norm_ofReal_add_mul_exp_lt_iff`,
  `Complex.lt_norm_ofReal_add_mul_exp_iff`: for real `x`, `y`,
  `‖x + y e^{iθ}‖² = x² + y² + 2 x y cos θ`, so for `x, y, r > 0` which of `‖x + y e^{iθ}‖` and
  `r` is larger is decided by comparing `cos θ` with `(r² − y² − x²) / (2 y x)`.
* `Complex.hasDerivAt_norm_ofReal_add_mul_exp`: away from its zero, `‖x + y e^{iθ}‖` has
  derivative `-x y sin θ / ‖x + y e^{iθ}‖` in `θ`.
* `Complex.re_mul_exp_ofReal_mul_I_eq_norm_mul_cos`,
  `Complex.re_mul_exp_neg_arg_div_two_mul_I_pos`,
  `Complex.abs_arg_add_lt_pi_div_two_of_abs_le_of_re_mul_exp_mul_I_pos`,
  `Complex.mem_slitPlane_of_abs_le_of_re_mul_exp_mul_I_pos`,
  `Complex.re_mul_exp_mul_I_pos_of_mem_uIcc`: polar formula `(z * e^{iy}).re = ‖z‖ cos (arg z + y)`,
  bisecting-ray positivity on `slitPlane`, and angular convexity of `{θ | 0 < (z * e^{iθ}).re}`
  on intervals of length at most `π`.
* `Complex.arg_exp_of_im_mem_Ioc`: `arg (exp z) = z.im` for `-π < z.im ≤ π`.
* `Complex.exp_mem_slitPlane_of_abs_im_lt`: `exp x` lies in the slit plane when `|im x| < π`.
* `Complex.re_exp_pos_of_abs_im_lt`: `exp x` has positive real part when `|im x| < π / 2`.
* `Complex.abs_arg_le_pi_div_two_mul_norm_sub_one`: on the unit circle, `|arg z| ≤ (π / 2) ‖z - 1‖`.
* `Complex.contDiffAt_arg`: the argument is smooth on the slit plane.
* `TauCeti.continuousAt_abs_arg`: `|arg z|`, the unoriented angle with `1`, is continuous away
  from the origin, across the negative real axis too.
* `Complex.tendsto_arg_of_tendsto_ofReal_mul`: if `c x * f x → Q ∈ slitPlane` with `c x > 0`
  eventually, then `arg (f x) → arg Q`.
* `Complex.arg_one_sub_ofReal_mul_ne_pi`: for `z` off `(1, ∞)` and `t ∈ [0, 1]`,
  `arg (1 - t * z) ≠ π`.
* `Complex.im_zpow`: `Im (z ^ m) = |z|^m sin(m arg z)` for every integer `m`.
* `Complex.sin_arg_sub_arg_one_sub`: `sin (arg ξ - arg (1 - ξ)) = Im ξ / (|ξ| |1 - ξ|)`; for `ξ`
  in the upper half-plane, the sine of the angle at `ξ` of the triangle `0, 1, ξ`.
* `Complex.arg_sub_arg_neg_mul_im`, `Complex.arg_sub_arg_neg_mul_abs_im`: off the real axis the
  branches `arg z` and `arg (-z)` differ by `π` with the sign of `im z`, written without a case
  split as `(arg z - arg (-z)) im z = π |im z|` and `(arg z - arg (-z)) |im z| = π im z`.
* `Complex.abs_arg_neg`: for `x ≠ 0`, `|arg (-x)| = π - |arg x|`.
* `Complex.arg_one_div_one_sub_pos`, `Complex.arg_one_sub_one_div_of_im_pos`,
  `Complex.arg_add_arg_one_div_one_sub_lt_pi`: for `0 < z.im`, the angles of the triangle
  `0, 1, z` are `arg z`, `arg (1 / (1 - z))` and `arg (1 - 1 / z) = π - arg z - arg (1 / (1 - z))`,
  and all three are positive.
* `Complex.toLex_norm_arg_injective`, `Complex.polarLt`, `Complex.instIsStrictTotalOrderPolarLt`:
  the lexicographic norm–argument key `z ↦ toLex (‖z‖, arg z)` is injective on `ℂ` and induces the
  polar-lexicographic strict total order `Complex.polarLt` on `ℂ`.
* `HasDerivAt.hasFDerivAt_arg`: the real derivative of `arg ∘ f` on the slit plane is the
  imaginary part of the logarithmic derivative of `f`.
* `Complex.imMulCLM`, `Complex.hasFDerivAt_arg`, `Complex.fderiv_arg`,
  `Complex.iteratedFDeriv_one_arg`: the real derivative of the argument at `z ∈ slitPlane` is the
  form `v ↦ Im (v / z)`.
* `Complex.strictMono_add_arg_div_pi`: for `‖c‖ < 1`, `φ ↦ φ + arg (1 + c exp (-2πiφ)) / π` is
  strictly increasing.
* `ContDiff.contDiffAt_comp_arg`: a smooth `2π`-periodic function of the argument is smooth away
  from the origin.
* `TauCeti.image_polar_rectangle_eq_slitPlane_inter`,
  `TauCeti.isConnected_slitPlane_inter_setOf_lt_norm_lt`: for `0 ≤ r` the slit annulus
  `slitPlane ∩ {r < ‖z‖ < R}` is the image of an open rectangle in polar coordinates, and it is
  connected for `r < R` and `0 < R`.
-/

public section

open Real

namespace Complex

/-- The argument of a quotient is the difference of the arguments exactly when that difference
lies in `(-π, π]`. -/
theorem arg_div_eq_sub_arg_iff {x y : ℂ} (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) :
    arg (x / y) = arg x - arg y ↔ arg x - arg y ∈ Set.Ioc (-π) π := by
  rw [← arg_coe_angle_toReal_eq_arg, arg_div_coe_angle hx₀ hy₀, ← Real.Angle.coe_sub,
    Real.Angle.toReal_coe_eq_self_iff_mem_Ioc]

/-- If two complex numbers have given polar forms, their quotient has magnitude equal to the
quotient of their magnitudes and angle equal to the difference of their angles. -/
theorem div_eq_norm_mul_exp_sub {w z : ℂ} {θ φ : ℝ}
    (hw : w = ‖w‖ * exp (I * θ)) (hz : z = ‖z‖ * exp (I * φ)) :
    w / z = ‖w / z‖ * exp (I * ((θ - φ : ℝ) : ℂ)) := by
  calc
    w / z = (‖w‖ * exp (I * θ)) / (‖z‖ * exp (I * φ)) := congrArg₂ (· / ·) hw hz
    _ = _ := by
      simpa only [circleMap_zero, norm_div, mul_comm I] using circleMap_zero_div ‖w‖ ‖z‖ θ φ

/-- When the difference of the arguments is in `(-π, π]`, their order is detected
by the sign of the determinant of their real and imaginary parts. -/
theorem arg_le_arg_iff_of_sub_mem_Ioc {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : y.arg - x.arg ∈ Set.Ioc (-π) π) :
    x.arg ≤ y.arg ↔ 0 ≤ x.re * y.im - x.im * y.re := by
  have harg : arg (y / x) = y.arg - x.arg := (arg_div_eq_sub_arg_iff hy hx).2 h
  have hnorm : 0 < normSq x := normSq_pos.mpr hx
  calc
    x.arg ≤ y.arg ↔ 0 ≤ (y / x).im := by rw [← sub_nonneg, ← harg, arg_nonneg_iff]
    _ ↔ 0 ≤ (y.im * x.re - y.re * x.im) / normSq x := by rw [div_im, ← sub_div]
    _ ↔ 0 ≤ x.re * y.im - x.im * y.re := by
      rw [le_div_iff₀ hnorm, zero_mul, mul_comm y.im, mul_comm y.re]

/-- The argument of a quotient plus that of the denominator is the argument of the numerator up
to a multiple of `2π`. -/
theorem exists_arg_div_add_arg_eq {x y : ℂ} (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) :
    ∃ m : ℤ, arg (x / y) + arg y = arg x + 2 * π * m := by
  have h := arg_div_coe_angle hx₀ hy₀
  rw [← Real.Angle.coe_sub, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by linarith⟩

/-- `arg z / π` is rational exactly when some positive even power `z ^ (2 * m)` equals
`‖z‖ ^ (2 * m)`, that is, is a nonnegative real number. -/
theorem exists_arg_div_pi_eq_ratCast_iff (z : ℂ) :
    (∃ r : ℚ, arg z / Real.pi = r) ↔
      ∃ m : ℕ, 0 < m ∧ z ^ (2 * m) = (‖z‖ : ℂ) ^ (2 * m) := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact iff_of_true ⟨0, by simp⟩ ⟨1, one_pos, by simp⟩
  have key (m : ℕ) : z ^ (2 * m) = (‖z‖ : ℂ) ^ (2 * m) ↔
      Circle.exp (2 * Real.pi * (arg z / Real.pi)) ^ m = 1 := by
    have hn : (‖z‖ : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ (by simpa using hz)
    have h2 : 2 * Real.pi * (arg z / Real.pi) = 2 * arg z := by field_simp
    conv_lhs => lhs; rw [← norm_mul_exp_arg_mul_I z]
    rw [mul_pow, mul_eq_left₀ hn, h2, pow_mul, ← exp_natCast_mul 2, ← Circle.coe_inj,
      Circle.coe_pow, Circle.coe_exp]
    simp [mul_assoc]
  simp only [key]
  rw [← isOfFinOrder_iff_pow_eq_one, Circle.isOfFinOrder_exp_two_pi_mul_iff, Irrational, not_not,
    Set.mem_range]
  exact exists_congr fun r => eq_comm

/-- The argument of a power, in units of `π`: `arg (z ^ n) / π` is `n * (arg z / π)` up to an even
integer. -/
theorem exists_arg_pow_div_pi_eq (z : ℂ) (n : ℕ) :
    ∃ k : ℤ, arg (z ^ n) / π = n * (arg z / π) + 2 * k := by
  have h : (arg (z ^ n) : Real.Angle) = ((n * arg z : ℝ) : Real.Angle) := by
    rw [arg_pow_coe_angle, ← nsmul_eq_mul, Real.Angle.coe_nsmul]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  exact ⟨k, by field_simp; linarith⟩

/-- The argument of a power, in units of `π`: `arg (z ^ n) / π` is the representative of
`n * (arg z / π)` modulo `2` in `(-1, 1]`. -/
theorem arg_pow_div_pi_eq_toIocMod (z : ℂ) (n : ℕ) :
    arg (z ^ n) / π = toIocMod two_pos (-1) (n * (arg z / π)) := by
  obtain ⟨k, hk⟩ := exists_arg_pow_div_pi_eq z n
  refine ((toIocMod_eq_iff _).mpr ⟨⟨?_, ?_⟩, -k, ?_⟩).symm
  · rw [lt_div_iff₀ pi_pos, neg_one_mul]
    exact neg_pi_lt_arg _
  · norm_num [div_le_one pi_pos, arg_le_pi]
  · rw [hk, neg_smul, zsmul_eq_mul]
    ring

/-- The argument of `z`, in units of `π`, is an integer exactly when `z` is real. -/
theorem exists_arg_div_pi_eq_intCast_iff (z : ℂ) : (∃ n : ℤ, arg z / π = n) ↔ z.im = 0 := by
  have h : z.im = 0 ↔ Real.sin (arg z) = 0 := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [← norm_mul_sin_arg z, mul_eq_zero, or_iff_right (norm_ne_zero_iff.mpr hz)]
  rw [h, Real.sin_eq_zero_iff]
  exact exists_congr fun n => by rw [div_eq_iff pi_ne_zero, eq_comm]

/-- The multiple `n * (arg z / π)` of the argument of `z`, in units of `π`, has fractional part
zero exactly when `z ^ n` is real. -/
theorem fract_mul_arg_div_pi_eq_zero_iff (z : ℂ) (n : ℕ) :
    Int.fract (n * (arg z / π)) = 0 ↔ (z ^ n).im = 0 := by
  obtain ⟨k, hk⟩ := exists_arg_pow_div_pi_eq z n
  rw [Int.fract_eq_zero_iff, ← exists_arg_div_pi_eq_intCast_iff, hk]
  simp only [Set.mem_range, eq_comm (b := (n : ℝ) * (arg z / π))]
  exact ⟨fun ⟨m, hm⟩ => ⟨m + 2 * k, by simp [hm]⟩,
    fun ⟨m, hm⟩ => ⟨m - 2 * k, by push_cast; linarith⟩⟩

/-- A point of the open upper half-plane has positive argument. -/
theorem arg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < arg z :=
  (arg_nonneg_iff.2 hz.le).lt_of_ne' fun h ↦ hz.ne' (arg_eq_zero_iff.1 h).2

/-- A complex number has positive argument exactly when it lies in the open upper half-plane or on
the negative real axis. -/
theorem arg_pos_iff {z : ℂ} : 0 < arg z ↔ 0 < z.im ∨ z.im = 0 ∧ z.re < 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases (arg_nonneg_iff.1 h.le).lt_or_eq with him | him
    · exact .inl him
    · exact .inr ⟨him.symm, not_le.1 fun hre ↦ h.ne' (arg_eq_zero_iff.2 ⟨hre, him.symm⟩)⟩
  · rintro (h | ⟨him, hre⟩)
    · exact arg_pos_of_im_pos h
    · rw [arg_eq_pi_iff.2 ⟨hre, him⟩]
      exact Real.pi_pos

/-- The sum of two complex numbers of positive argument has positive argument: the semi-closed
upper half-plane is closed under addition. -/
theorem arg_add_pos {z w : ℂ} (hz : 0 < arg z) (hw : 0 < arg w) : 0 < arg (z + w) := by
  rw [arg_pos_iff] at hz hw ⊢
  rw [add_im, add_re]
  grind

/-- The argument of a sum of two points of the closed upper half-plane is at most the larger of
their arguments. For points on both sides of the real axis this can fail: the sum of two conjugate
points of negative real part has argument `π`. -/
theorem arg_add_le_max {z w : ℂ} (hz : 0 ≤ arg z) (hw : 0 ≤ arg w) :
    arg (z + w) ≤ max (arg z) (arg w) := by
  wlog h : arg z ≤ arg w generalizing z w
  · rw [add_comm, max_comm]
    exact this hw hz (le_of_not_ge h)
  rw [max_eq_right h]
  rcases eq_or_ne z 0 with rfl | hz₀
  · rw [zero_add]
  rcases eq_or_ne w 0 with rfl | hw₀
  · rwa [add_zero]
  rcases eq_or_ne (z + w) 0 with hzw | hzw
  · rwa [hzw, arg_zero]
  rcases hw.eq_or_lt with hw' | hw'
  · -- both points are nonnegative real numbers
    obtain ⟨hzr, hzi⟩ := arg_eq_zero_iff.1 (hz.antisymm' (h.trans_eq hw'.symm))
    obtain ⟨hwr, hwi⟩ := arg_eq_zero_iff.1 hw'.symm
    rw [← hw', arg_eq_zero_iff.2 ⟨by simpa using add_nonneg hzr hwr, by simp [hzi, hwi]⟩]
  have hzw₀ : 0 ≤ arg (z + w) := arg_nonneg_iff.2 <| by
    simpa using add_nonneg (arg_nonneg_iff.1 hz) (arg_nonneg_iff.1 hw)
  -- the determinants of `z`, `w` and of `z + w`, `w` agree
  rw [arg_le_arg_iff_of_sub_mem_Ioc hz₀ hw₀
    ⟨by linarith [arg_le_pi z], by linarith [arg_le_pi w]⟩] at h
  rw [arg_le_arg_iff_of_sub_mem_Ioc hzw hw₀
    ⟨by linarith [arg_le_pi (z + w)], by linarith [arg_le_pi w]⟩, add_re, add_im]
  linarith

/-- Every point in the open upper half-plane is nonzero. -/
theorem ne_zero_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ≠ 0 := by
  rintro rfl
  simp at hz

/-- The argument of the quotient of two points of the open upper half-plane is the difference of
their arguments. -/
theorem arg_div_of_im_pos {x y : ℂ} (hx : 0 < x.im) (hy : 0 < y.im) :
    arg (x / y) = arg x - arg y :=
  (arg_div_eq_sub_arg_iff (ne_zero_of_im_pos hx) (ne_zero_of_im_pos hy)).2
    ⟨by linarith [arg_nonneg_iff.2 hx.le, arg_lt_pi_iff.2 (Or.inr hy.ne')],
      by linarith [arg_nonneg_iff.2 hy.le, arg_le_pi x]⟩

/-- Dividing an upper-half-plane point by its left translate gives negative imaginary part. -/
theorem im_div_sub_ofReal_neg {z : ℂ} {r : ℝ} (hz : 0 < z.im) (hr : 0 < r) :
    (z / (z - (r : ℂ))).im < 0 := by
  have hw : 0 < (z - (r : ℂ)).im := by simpa using hz
  rw [div_im, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero, ← sub_div]
  refine div_neg_of_neg_of_pos ?_ (normSq_pos.mpr (ne_zero_of_im_pos hw))
  calc
    z.im * (z.re - r) - z.re * z.im = -(z.im * r) := by ring
    _ < 0 := neg_neg_of_pos (mul_pos hz hr)

/-- Negating the quotient by a left translate adds `π` to its argument in the upper half-plane. -/
theorem arg_neg_div_sub_ofReal {z : ℂ} {r : ℝ} (hz : 0 < z.im) (hr : 0 < r) :
    (-(z / (z - (r : ℂ)))).arg = Real.pi + z.arg - (z - (r : ℂ)).arg := by
  have hw : 0 < (z - (r : ℂ)).im := by simpa using hz
  rw [arg_neg_eq_arg_add_pi_of_im_neg (im_div_sub_ofReal_neg hz hr), arg_div_of_im_pos hz hw]
  ring

/-- The argument of the negative reciprocal of an upper-half-plane point is supplementary. -/
theorem arg_neg_inv_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    (-z⁻¹).arg = Real.pi - z.arg := by
  have him : z⁻¹.im < 0 := by
    rw [inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hz) (normSq_pos.mpr (ne_zero_of_im_pos hz))
  have hπ := (arg_lt_pi_iff.mpr (Or.inr hz.ne')).ne
  rw [arg_neg_eq_arg_add_pi_of_im_neg him, arg_inv]
  simp [hπ, sub_eq_add_neg, add_comm]

open ComplexConjugate in
/-- Reflection in the imaginary axis takes an upper-half-plane point of argument `θ` to one of
argument `π - θ`. -/
theorem arg_neg_conj_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    (-conj z).arg = Real.pi - z.arg := by
  have hπ := (arg_lt_pi_iff.mpr (Or.inr hz.ne')).ne
  rw [arg_neg_eq_arg_add_pi_of_im_neg (by simpa using hz), arg_conj]
  simp [hπ, neg_add_eq_sub]

/-- If `z ≠ 0` and `arg z ≤ π / 2`, then `arg (I * z) = arg z + π / 2`. -/
theorem arg_I_mul {z : ℂ} (hz₀ : z ≠ 0) (hz : arg z ≤ π / 2) : arg (I * z) = arg z + π / 2 := by
  rw [arg_mul I_ne_zero hz₀ (by rw [arg_I]; constructor <;> linarith [neg_pi_lt_arg z]), arg_I]
  ring

/-- If `z ≠ 0` and `-(π / 2) < arg z`, then `arg (-I * z) = arg z - π / 2`. -/
theorem arg_neg_I_mul {z : ℂ} (hz₀ : z ≠ 0) (hz : -(π / 2) < arg z) :
    arg (-I * z) = arg z - π / 2 := by
  rw [arg_mul (neg_ne_zero.2 I_ne_zero) hz₀
    (by rw [arg_neg_I]; constructor <;> linarith [arg_le_pi z]), arg_neg_I]
  ring

/-- The argument of the quotient of two points of the open lower half-plane is the difference of
their arguments. -/
theorem arg_div_of_im_neg {x y : ℂ} (hx : x.im < 0) (hy : y.im < 0) :
    arg (x / y) = arg x - arg y :=
  (arg_div_eq_sub_arg_iff (fun h ↦ hx.ne (by rw [h, zero_im]))
    (fun h ↦ hy.ne (by rw [h, zero_im]))).2
    ⟨by linarith [neg_pi_lt_arg x, arg_neg_iff.2 hy],
      by linarith [arg_neg_iff.2 hx, neg_pi_lt_arg y]⟩

/-- The argument of the quotient of two points of the open right half-plane is the difference of
their arguments. -/
theorem arg_div_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    arg (x / y) = arg x - arg y := by
  have hx' := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hx))
  have hy' := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hy))
  exact (arg_div_eq_sub_arg_iff (fun h ↦ hx.ne' (by rw [h, zero_re]))
    (fun h ↦ hy.ne' (by rw [h, zero_re]))).2 ⟨by linarith, by linarith⟩

/-- Swapping numerator and denominator preserves the absolute value of the argument of a
quotient. -/
theorem abs_arg_div_comm (a b : ℂ) : |(a / b).arg| = |(b / a).arg| := by
  rw [← inv_div, abs_arg_inv]

/-- Dividing a positive real number by a complex number off the negative real axis negates the
argument: `arg (t / w) = -arg w` for `t > 0` and `arg w ≠ π`. -/
theorem arg_ofReal_div (w : ℂ) {t : ℝ} (ht : 0 < t) (hw : w.arg ≠ π) :
    ((t : ℂ) / w).arg = -w.arg := by
  rw [div_eq_mul_inv, arg_ofReal_mul ht, arg_inv, ite_eq_right hw]

/-- Dividing a positive real number by a complex number preserves the absolute value of the
argument: `|arg (t / w)| = |arg w|` for `t > 0`. -/
theorem abs_arg_ofReal_div (w : ℂ) {t : ℝ} (ht : 0 < t) :
    |((t : ℂ) / w).arg| = |w.arg| := by
  rw [div_eq_mul_inv, arg_ofReal_mul ht, abs_arg_inv]

/-- A complex number has argument within `π / 2` of `π / 2`, that is, in `(0, π)`, exactly when
it lies in the open upper half-plane. -/
@[simp]
theorem abs_arg_sub_pi_div_two_lt_iff {w : ℂ} : |w.arg - π / 2| < π / 2 ↔ 0 < w.im := by
  rw [abs_sub_lt_iff]
  refine ⟨fun h ↦ ?_, fun hw ↦ ?_⟩
  · -- `0 < arg w` rules out the nonnegative real axis, and `arg w < π` the negative one
    have h₀ : 0 < w.arg := by linarith [h.2]
    refine (arg_nonneg_iff.1 h₀.le).lt_of_ne' fun him ↦ h₀.ne' (arg_eq_zero_iff.2 ⟨?_, him⟩)
    exact (arg_lt_pi_iff.1 (by linarith [h.1])).resolve_right (not_not.2 him)
  · have h₀ : 0 < w.arg :=
      (arg_nonneg_iff.2 hw.le).lt_of_ne' fun h ↦ hw.ne' (arg_eq_zero_iff.1 h).2
    have hπ := arg_lt_pi_iff.2 (Or.inr hw.ne')
    constructor <;> linarith

/-- A nonzero complex number lies in the open sector `|arg z| < 3π/4` exactly when it lies outside
the closed sector `|Im z| ≤ −Re z` about the negative real axis. -/
theorem abs_arg_lt_three_mul_pi_div_four_iff {z : ℂ} (hz : z ≠ 0) :
    |arg z| < 3 * π / 4 ↔ -z.re < |z.im| := by
  rcases le_or_gt 0 z.re with hre | hre
  · refine iff_of_true (by linarith [abs_arg_le_pi_div_two_iff.2 hre, Real.pi_pos])
      (not_le.1 fun h ↦ hz ?_)
    have him := abs_nonneg z.im
    exact Complex.ext (by rw [zero_re]; linarith) (abs_eq_zero.1 (by linarith))
  · have hcos : Real.cos (3 * π / 4) = -(√2 / 2) := by
      rw [← Real.cos_pi_div_four, ← Real.cos_pi_sub]
      ring_nf
    have hre' : 0 ≤ -z.re := neg_nonneg.2 hre.le
    have hcmp : |arg z| < 3 * π / 4 ↔ -z.re < √2 / 2 * ‖z‖ := by
      rw [← Real.strictAntiOn_cos.lt_iff_gt ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨abs_nonneg _, abs_arg_le_pi z⟩, hcos, Real.cos_abs, cos_arg hz,
        lt_div_iff₀ (norm_pos_iff.2 hz), neg_mul, neg_lt]
    have hnorm : -z.re < √2 / 2 * ‖z‖ ↔ (-z.re) ^ 2 < (√2 / 2 * ‖z‖) ^ 2 :=
      (sq_lt_sq₀ hre' (by positivity)).symm
    have him : -z.re < |z.im| ↔ (-z.re) ^ 2 < |z.im| ^ 2 := (sq_lt_sq₀ hre' (abs_nonneg _)).symm
    -- both squared inequalities say that `(Re z)² < (Im z)²`
    have hsq : (√2 / 2 * ‖z‖) ^ 2 = (z.re ^ 2 + z.im ^ 2) / 2 := by
      simp only [mul_pow, div_pow, Real.sq_sqrt zero_le_two, Complex.sq_norm, normSq_apply]
      ring
    rw [hcmp, hnorm, him, hsq]
    simp only [neg_sq, sq_abs]
    constructor <;> intro h <;> linarith

/-- On the right half-plane the principal argument is an arctangent:
`arg w = arctan (im w / re w)` for `re w > 0`. -/
theorem arg_eq_arctan_of_re_pos {w : ℂ} (hw : 0 < w.re) : arg w = Real.arctan (w.im / w.re) := by
  have h := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hw))
  rw [← tan_arg, Real.arctan_tan h.1 h.2]

/-- For nonnegative slope `c`, the inequality `|Im t| < c Re t` describes exactly the
nonzero points with `|arg t| < arctan c`. -/
theorem abs_im_lt_mul_re_iff {c : ℝ} (hc : 0 ≤ c) {t : ℂ} :
    |t.im| < c * t.re ↔ t ≠ 0 ∧ |t.arg| < Real.arctan c := by
  by_cases hre : 0 < t.re
  · simp only [and_iff_right (ne_zero_of_re_pos hre), arg_eq_arctan_of_re_pos hre,
      abs_lt, ← Real.arctan_neg,
      Real.arctan_lt_arctan_iff, lt_div_iff₀ hre,
      div_lt_iff₀ hre, neg_mul]
  · constructor
    · exact fun h => (hre (pos_of_mul_pos_right ((abs_nonneg _).trans_lt h) hc)).elim
    · rintro ⟨ht, h⟩
      exact (hre ((abs_arg_lt_pi_div_two_iff.mp
        (h.trans (Real.arctan_lt_pi_div_two c))).resolve_right ht)).elim

/-- The argument of `1 + i` is `π / 4`. -/
theorem arg_one_add_I : arg (1 + I) = π / 4 := by
  rw [arg_eq_arctan_of_re_pos (by simp)]
  simp

/-- The polar form on the right half-plane: `w = |w| e^{i arctan(im w / re w)}` for
`re w > 0`. -/
theorem norm_mul_exp_arctan_mul_I {w : ℂ} (hw : 0 < w.re) :
    (‖w‖ : ℂ) * exp ((Real.arctan (w.im / w.re) : ℂ) * I) = w := by
  rw [← arg_eq_arctan_of_re_pos hw]
  exact norm_mul_exp_arg_mul_I w

/-- The polar form of a positive shifted natural number plus a purely imaginary number. -/
theorem norm_mul_exp_arctan_natCast_add_one_add_mul_I (n : ℕ) (η : ℝ) :
    (‖(n : ℂ) + 1 + η * I‖ : ℂ) * exp ((Real.arctan (η / ((n : ℝ) + 1)) : ℂ) * I) =
      (n : ℂ) + 1 + η * I := by
  simpa using norm_mul_exp_arctan_mul_I (re_natCast_add_one_add_mul_I_pos n η)

/-- In the open upper half-plane the argument is measured from the imaginary axis by an arctangent:
`arg w = π / 2 - arctan (re w / im w)`. -/
theorem arg_eq_pi_div_two_sub_arctan_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    w.arg = π / 2 - Real.arctan (w.re / w.im) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_arg_sub_pi_div_two_lt_iff.2 hw)
  rw [Real.arctan_eq_of_tan_eq (x := π / 2 - w.arg) ?_ ⟨by linarith, by linarith⟩]
  · ring
  · rw [Real.tan_pi_div_two_sub, tan_arg, inv_div]

/-- If `0 ≤ z.re` and `0 < z.im`, then `arg z` falls short of `π / 2` by at most
`re z / im z`. -/
theorem pi_div_two_sub_arg_le_div {z : ℂ} (hre : 0 ≤ z.re) (him : 0 < z.im) :
    π / 2 - z.arg ≤ z.re / z.im := by
  rw [arg_eq_pi_div_two_sub_arctan_of_im_pos him, sub_sub_cancel]
  exact Real.arctan_le_self (div_nonneg hre him.le)

/-- Every complex number `c` is rotated onto the nonnegative real axis by the `n`-th power of a
unit, for `n ≠ 0`: `c wⁿ = ‖c‖`. -/
theorem exists_norm_eq_one_mul_pow_eq_norm (c : ℂ) {n : ℕ} (hn : n ≠ 0) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ c * w ^ n = ‖c‖ := by
  obtain ⟨w, hw⟩ := (Circle.exp (-arg c)).exists_pow_nat_eq hn
  exact ⟨w, w.norm_coe, by rw [← Circle.coe_pow, hw, mul_comm, Circle.exp_neg_arg_mul_self]⟩

/-- If `φ / π` is not an integer, then `-e^{2iφ} = e^{iψ}` for the angle
`ψ = 2φ - π - 2π⌊φ / π⌋`, which lies in `(-π, π)`, so `ψ` is the argument of `-e^{2iφ}`. -/
theorem arg_neg_exp_of_div_pi_ne {φ : ℝ} (hφ : ∀ k : ℤ, φ / π ≠ k) :
    arg (-exp (↑(2 * φ) * I)) = 2 * φ - π - 2 * π * ⌊φ / π⌋ := by
  -- `-e^{2iφ} = e^{i(2φ - π)}`, and `ψ` is the representative of `2φ - π` in `(-π, π]`
  rw [← exp_sub_pi_mul_I, ← sub_mul, ← ofReal_sub, arg_exp_mul_I, toIocMod_eq_iff]
  refine ⟨?_, ⌊φ / π⌋, by rw [zsmul_eq_mul]; ring⟩
  -- `ψ = 2π fract (φ / π) - π`, and `0 < fract (φ / π) < 1` as `φ / π` is not an integer
  have hψ : 2 * φ - π - 2 * π * ⌊φ / π⌋ = 2 * π * Int.fract (φ / π) - π := by
    rw [Int.fract]
    field_simp
    ring
  have hfr : 0 < Int.fract (φ / π) := Int.fract_pos.2 fun h ↦ hφ _ h
  rw [hψ]
  constructor <;> nlinarith [pi_pos, Int.fract_lt_one (φ / π)]

/-- **The argument inverts `θ ↦ exp (θ i)` modulo `2π`**: `arg (exp (θ i))` and `θ` have the same
representative modulo `2π` in every half-open period `[a, a + 2π)`. For `θ` in this period the
representative is `θ` itself (`toIcoMod_eq_self`), so at `a = 0` this recovers an angle
`θ ∈ [0, 2π)` from the point `exp (θ i)` of the unit circle. -/
@[simp]
theorem toIcoMod_arg_exp_mul_I (a θ : ℝ) :
    toIcoMod Real.two_pi_pos a (arg (exp (θ * I))) = toIcoMod Real.two_pi_pos a θ := by
  rw [arg_exp_mul_I, toIcoMod_toIocMod]

/-- The argument of `1 - exp (θ i)` for `0 < θ < 2π`: since
`1 - exp (θ i) = 2 sin (θ / 2) exp ((θ - π) i / 2)` with `sin (θ / 2) > 0`, it is `(θ - π) / 2`. -/
theorem arg_one_sub_exp_mul_I {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * π)) :
    arg (1 - exp (θ * I)) = (θ - π) / 2 := by
  -- `1 - e^{iθ} = -2i e^{iθ/2} sin (θ/2) = 2 sin (θ/2) e^{i(θ - π)/2}`, with `sin (θ/2) > 0`
  have hfac : 1 - exp (θ * I) =
      ((2 * Real.sin (θ / 2) : ℝ) : ℂ) * exp (((θ - π) / 2 : ℝ) * I) := by
    rw [mul_comm (θ : ℂ) I, one_sub_exp_mul_I, show (((θ - π) / 2 : ℝ) : ℂ) * I =
      I * θ / 2 + -(π / 2) * I by push_cast; ring, Complex.exp_add, ← log_neg_I,
      exp_log (neg_ne_zero.2 I_ne_zero)]
    push_cast
    ring
  have hsin : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  rw [hfac, arg_ofReal_mul (by positivity), arg_exp_mul_I, toIocMod_eq_self]
  constructor <;> linarith [hθ.1, hθ.2, Real.pi_pos]

/-- For a real number `x` that is not an integer, the argument of `1 - exp (2 π i x)` is
`π (⟨x⟩ - 1/2)`, where `⟨x⟩ = Int.fract x` is the fractional part of `x`. -/
theorem arg_one_sub_exp_two_pi_mul_I {x : ℝ} (hx : Int.fract x ≠ 0) :
    arg (1 - exp (2 * π * I * x)) = π * (Int.fract x - 1 / 2) := by
  -- This is `arg_one_sub_exp_mul_I` at the angle `2 π ⟨x⟩ ∈ (0, 2π)`.
  have hexp : exp (2 * π * I * x) = exp ((2 * π * Int.fract x : ℝ) * I) := by
    have h : 2 * π * I * x = (2 * π * Int.fract x : ℝ) * I + (⌊x⌋ : ℂ) * (2 * π * I) := by
      rw [Int.fract]
      push_cast
      ring
    rw [h, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hpos : 0 < Int.fract x := (Int.fract_nonneg x).lt_of_ne (Ne.symm hx)
  have hlt := Int.fract_lt_one x
  rw [hexp, arg_one_sub_exp_mul_I ⟨mul_pos Real.two_pi_pos hpos, by nlinarith [Real.pi_pos]⟩]
  ring

/-- The inverse of `exp (arg u * r)` is at most `exp (|arg u| * |r|)`. -/
theorem inv_exp_arg_mul_le_exp_abs_arg_mul_abs (u : ℂ) (r : ℝ) :
    (Real.exp (u.arg * r))⁻¹ ≤ Real.exp (|u.arg| * |r|) := by
  rw [← Real.exp_neg, Real.exp_le_exp, ← abs_mul]
  exact neg_le_abs _

/-- The inverse of `exp (arg u * r)` is at most `exp (π * |r|)`. -/
theorem inv_exp_arg_mul_le_exp_pi_mul_abs (u : ℂ) (r : ℝ) :
    (Real.exp (u.arg * r))⁻¹ ≤ Real.exp (Real.pi * |r|) :=
  (inv_exp_arg_mul_le_exp_abs_arg_mul_abs u r).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (abs_arg_le_pi _) (abs_nonneg _)))

/-- The unit complex number `exp (i arg z)` is `z / |z|` for `z ≠ 0`. -/
theorem exp_arg_mul_I {z : ℂ} (hz : z ≠ 0) : exp (arg z * I) = z / (‖z‖ : ℂ) := by
  rw [eq_div_iff (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)), mul_comm]
  exact norm_mul_exp_arg_mul_I z

/-- A nonzero complex number is a positive real multiple of `exp (iπφ)` for some real `φ`. -/
theorem exists_pos_mul_exp_eq {z : ℂ} (hz : z ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ φ : ℝ, (r : ℂ) * exp (↑(π * φ) * I) = z :=
  ⟨‖z‖, norm_pos_iff.2 hz, arg z / π, by
    rw [mul_div_cancel₀ _ pi_ne_zero, norm_mul_exp_arg_mul_I]⟩

/-- Positive real multiples of `exp (iπa)` and `exp (iπb)` agree only if `a` and `b` differ by an
even integer. -/
theorem exists_int_eq_add_of_ofReal_mul_exp_eq {m m' a b : ℝ} (hm : 0 < m) (hm' : 0 < m')
    (h : (m : ℂ) * exp (↑(π * a) * I) = m' * exp (↑(π * b) * I)) :
    ∃ n : ℤ, a = b + 2 * n := by
  have hmm : m = m' := by
    simpa [abs_of_pos hm, abs_of_pos hm', Complex.norm_exp] using congrArg norm h
  subst hmm
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ (ofReal_ne_zero.2 hm.ne') h)
  have hab : ((π * a : ℝ) : ℂ) = ((π * (b + 2 * n) : ℝ) : ℂ) := by
    apply mul_right_cancel₀ I_ne_zero
    rw [hn]
    push_cast
    ring
  exact ⟨n, mul_left_cancel₀ pi_ne_zero (ofReal_injective hab)⟩

/-- Multiplication by `exp (ix)` preserves the norm. -/
theorem norm_mul_exp_ofReal_mul_I (c : ℂ) (x : ℝ) : ‖c * exp (↑x * I)‖ = ‖c‖ := by
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]

/-- For `‖c‖ < 1`, the point `1 + c exp (ix)` lies in the slit plane. -/
theorem one_add_mul_exp_ofReal_mul_I_mem_slitPlane {c : ℂ} (hc : ‖c‖ < 1) (x : ℝ) :
    1 + c * exp (↑x * I) ∈ slitPlane :=
  mem_slitPlane_of_norm_lt_one ((norm_mul_exp_ofReal_mul_I c x).trans_lt hc)

/-- Every nonzero complex number is `exp (-iπλ)` for some `λ ∈ ℂ`. -/
theorem exists_exp_neg_pi_mul_mul_I_eq {a : ℂ} (ha : a ≠ 0) :
    ∃ l : ℂ, exp (-(π : ℂ) * l * I) = a := by
  obtain ⟨w, rfl⟩ := Set.mem_range.1 (by rw [range_exp]; exact Set.mem_compl_singleton_iff.2 ha)
  refine ⟨I * w / π, congrArg exp ?_⟩
  field_simp
  rw [I_sq]
  ring

open ComplexConjugate in
/-- **The phase of `conj w / w`.** If `w = ‖w‖ · exp (i θ)` is nonzero, then
`conj w / w = exp (-2 i θ)`. -/
theorem conj_div_eq_exp_of_eq_norm_mul_exp {w : ℂ} (hw : w ≠ 0) {θ : ℝ}
    (h : w = ‖w‖ * exp (I * θ)) : conj w / w = exp (-2 * I * θ) := by
  have he : conj (exp (I * θ)) = exp (-2 * I * θ) * exp (I * θ) := by
    rw [← exp_conj, map_mul, conj_I, conj_ofReal, ← exp_add]
    ring_nf
  rw [div_eq_iff hw]
  conv_lhs => rw [h]
  conv_rhs => rw [h]
  rw [map_mul, conj_ofReal, he]
  ring

open ComplexConjugate in
/-- A nonzero complex number divided by its conjugate is `exp (2 i arg z)`. -/
theorem div_conj_eq_exp_two_mul_arg_mul_I {z : ℂ} (hz : z ≠ 0) :
    z / conj z = exp (2 * arg z * I) := by
  have h := conj_div_eq_exp_of_eq_norm_mul_exp hz (θ := arg z)
    (by rw [mul_comm I]; exact (norm_mul_exp_arg_mul_I z).symm)
  rw [← inv_div, h, ← exp_neg]
  ring_nf

/-- The unit direction `z / |z|` is homogeneous of degree `0` under positive dilations. -/
theorem smul_div_norm_smul {t : ℝ} (ht : 0 < t) (z : ℂ) :
    t • z / (‖t • z‖ : ℂ) = z / (‖z‖ : ℂ) := by
  simpa [NormedSpace.normalize, real_smul, div_eq_inv_mul] using
    NormedSpace.normalize_smul_of_pos ht z

/-- The power `(z / |z|)^m` of the unit direction is smooth away from the origin. -/
theorem contDiffOn_div_norm_pow (m : ℕ) {N : WithTop ℕ∞} :
    ContDiffOn ℝ N (fun z : ℂ ↦ (z / (‖z‖ : ℂ)) ^ m) {0}ᶜ := by
  intro z hz
  have hz : z ≠ 0 := hz
  have hn : ContDiffAt ℝ N (fun w : ℂ ↦ (‖w‖ : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℂ hz)
  have hp : ContDiffAt ℝ N (fun w : ℂ ↦ w / (‖w‖ : ℂ)) z := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, id_eq] using
      contDiffAt_id.mul (hn.inv (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)))
  exact (hp.pow m).contDiffWithinAt

/-- On the slit plane the argument lies strictly between `-π` and `π`. -/
theorem abs_arg_lt_pi_of_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) : |arg z| < π :=
  abs_lt.2 ⟨neg_pi_lt_arg z, lt_of_le_of_ne (arg_le_pi z) (slitPlane_arg_ne_pi hz)⟩

/-- The arguments of two points of the slit plane whose imaginary parts do not have the same strict
sign add up to a value in `(-π, π)`. -/
theorem arg_add_arg_mem_Ioo_of_im_mul_nonpos {x y : ℂ} (hx : x ∈ slitPlane) (hy : y ∈ slitPlane)
    (h : x.im * y.im ≤ 0) : arg x + arg y ∈ Set.Ioo (-π) π := by
  have hx' := abs_lt.1 (abs_arg_lt_pi_of_mem_slitPlane hx)
  have hy' := abs_lt.1 (abs_arg_lt_pi_of_mem_slitPlane hy)
  -- on the slit plane, `arg w ≤ 0` when `im w ≤ 0`, by conjugation
  have hle : ∀ {w : ℂ}, w ∈ slitPlane → w.im ≤ 0 → arg w ≤ 0 := fun {w} hw hw' => by
    have := arg_nonneg_iff.2 (by simpa using hw' : 0 ≤ ((starRingEnd ℂ) w).im)
    simp only [arg_conj, slitPlane_arg_ne_pi hw, ite_false] at this
    linarith
  rcases mul_nonpos_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have := arg_nonneg_iff.2 h₁
    have := hle hy h₂
    constructor <;> linarith
  · have := hle hx h₁
    have := arg_nonneg_iff.2 h₂
    constructor <;> linarith

/-- In the right half-plane the arguments of `z - 1` and `z + 1` add up to a value in the principal
range `(-π, π]`. -/
theorem arg_sub_one_add_arg_add_one_mem_Ioc {z : ℂ} (hre : 0 < z.re) :
    arg (z - 1) + arg (z + 1) ∈ Set.Ioc (-π) π := by
  have hy : z + 1 ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
  by_cases hz : z - 1 ∈ slitPlane
  · -- `(z² - 1) * conj (z + 1)` is a positive multiple of `z - 1`, and its two factors have
    -- imaginary parts of opposite signs
    have hp := sq_sub_one_mem_slitPlane hz hre
    have hc : (starRingEnd ℂ) (z + 1) ∈ slitPlane := conj_mem_slitPlane.2 hy
    have h := (arg_mul_eq_add_arg_iff (slitPlane_ne_zero hp) (slitPlane_ne_zero hc)).2
      (Set.Ioo_subset_Ioc_self (arg_add_arg_mem_Ioo_of_im_mul_nonpos hp hc (by
        simp only [sub_im, one_im, sub_zero, sq, mul_im, conj_im, add_im]
        nlinarith [mul_nonneg hre.le (mul_self_nonneg z.im)])))
    rw [show (z ^ 2 - 1) * (starRingEnd ℂ) (z + 1) = (z - 1) * ((normSq (z + 1) : ℝ) : ℂ) by
        rw [← mul_conj]; ring,
      arg_mul_ofReal _ (normSq_pos.2 (slitPlane_ne_zero hy))] at h
    simp only [arg_conj, slitPlane_arg_ne_pi hy, ite_false] at h
    rw [show arg (z - 1) + arg (z + 1) = arg (z ^ 2 - 1) by linarith]
    exact arg_mem_Ioc _
  · have him : z.im = 0 := by simpa using im_eq_zero_of_notMem_slitPlane hz
    rw [(arg_eq_zero_iff (z := z + 1)).2 ⟨by simp; linarith, by simp [him]⟩, add_zero]
    exact arg_mem_Ioc _

/-- Around any `w₀ ∈ slitPlane` and for any `θ` with `|w₀.arg| < θ`, there is `ρ > 0` such that
every `w ∈ Metric.ball w₀ ρ` stays in `slitPlane` with `‖w₀‖ / 2 ≤ ‖w‖ ≤ 2 * ‖w₀‖` and
`|w.arg| ≤ θ`. -/
theorem exists_ball_slitPlane_norm_arg_le {w₀ : ℂ} (hw₀ : w₀ ∈ slitPlane) {θ : ℝ}
    (hθ : |w₀.arg| < θ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ w ∈ Metric.ball w₀ ρ,
      w ∈ slitPlane ∧ ‖w₀‖ / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * ‖w₀‖ ∧ |w.arg| ≤ θ := by
  obtain ⟨ρ₁, hρ₁, hsub₁⟩ := Metric.isOpen_iff.1 isOpen_slitPlane w₀ hw₀
  have hcont_arg : ContinuousAt (fun w : ℂ ↦ |w.arg|) w₀ :=
    continuous_abs.continuousAt.comp (continuousAt_arg hw₀)
  obtain ⟨ρ₂, hρ₂, hsub₂⟩ := Metric.eventually_nhds_iff_ball.1
    (hcont_arg.eventually (gt_mem_nhds hθ))
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.2 (slitPlane_ne_zero hw₀)
  refine ⟨min (‖w₀‖ / 2) (min ρ₁ ρ₂), lt_min (by positivity) (lt_min hρ₁ hρ₂), fun w hw ↦ ?_⟩
  have hwn : ‖w - w₀‖ < ‖w₀‖ / 2 := (mem_ball_iff_norm.1 hw).trans_le (min_le_left _ _)
  have hlt := hsub₂ w (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hw)
  exact ⟨hsub₁ (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hw),
    by linarith [norm_sub_norm_le w₀ w, norm_sub_rev w₀ w],
    by linarith [norm_le_norm_sub_add w w₀], hlt.le⟩

/-- For any `α : ℝ`, the sector `{w : ℂ | w ∈ slitPlane ∧ |arg w| < α}` in the slit plane is
open. -/
theorem isOpen_slitPlane_inter_abs_arg_lt (α : ℝ) :
    IsOpen {w : ℂ | w ∈ slitPlane ∧ |arg w| < α} :=
  continuousOn_arg.abs.isOpen_inter_preimage isOpen_slitPlane isOpen_Iio

open Filter Topology in
/-- Around any point `w₀ ∈ slitPlane` with `|arg w₀| < α`, there is a neighborhood contained in
`slitPlane` on which the norm is bounded away from `0` and `∞` and `|arg w|` stays bounded by a
constant `α' < α`. -/
theorem exists_mem_nhds_slitPlane_norm_and_arg_lt {w₀ : ℂ} {α : ℝ}
    (hw₀ : w₀ ∈ slitPlane) (harg : |arg w₀| < α) :
    ∃ U ∈ 𝓝 w₀, ∃ r₀ r₁ α' : ℝ,
      0 < r₀ ∧ α' < α ∧
      ∀ w ∈ U, w ∈ slitPlane ∧ r₀ ≤ ‖w‖ ∧ ‖w‖ ≤ r₁ ∧ |arg w| ≤ α' := by
  have hnorm_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr (slitPlane_ne_zero hw₀)
  let r₀ := ‖w₀‖ / 2
  let r₁ := 2 * ‖w₀‖
  let α' := (|arg w₀| + α) / 2
  have hα'_gt : |arg w₀| < α' := by dsimp [α']; linarith
  have hU_slit : slitPlane ∈ 𝓝 w₀ := isOpen_slitPlane.mem_nhds hw₀
  have hU_lo : {w : ℂ | r₀ < ‖w‖} ∈ 𝓝 w₀ :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds (by dsimp [r₀]; linarith)
  have hU_hi : {w : ℂ | ‖w‖ < r₁} ∈ 𝓝 w₀ :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by dsimp [r₁]; linarith)
  have hU_arg : {w : ℂ | |arg w| < α'} ∈ 𝓝 w₀ :=
    (continuousAt_arg hw₀).abs.preimage_mem_nhds (Iio_mem_nhds hα'_gt)
  refine ⟨slitPlane ∩ {w | r₀ < ‖w‖} ∩ {w | ‖w‖ < r₁} ∩ {w | |arg w| < α'},
    inter_mem (inter_mem (inter_mem hU_slit hU_lo) hU_hi) hU_arg,
    r₀, r₁, α', by positivity, by dsimp [α']; linarith, ?_⟩
  rintro w ⟨⟨⟨hslit, hlo⟩, hhi⟩, harg'⟩
  exact ⟨hslit, le_of_lt hlo, le_of_lt hhi, le_of_lt harg'⟩

/-- On the principal strip `-π < im z ≤ π`, the argument of `exp z` is `im z`. -/
theorem arg_exp_of_im_mem_Ioc {z : ℂ} (hz : z.im ∈ Set.Ioc (-π) π) :
    arg (exp z) = z.im := by
  rw [← log_im, log_exp hz.1 hz.2]

/-- The exponential of a point of the horizontal strip `|im x| < π` lies in the slit plane. -/
theorem exp_mem_slitPlane_of_abs_im_lt {x : ℂ} (hx : |x.im| < π) : exp x ∈ slitPlane := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
  rw [exp_mem_slitPlane, (toIocMod_eq_self _).2 ⟨h₁, by linarith [pi_pos]⟩]
  exact h₂.ne

/-- A quotient of powers lies in the slit plane if the difference of the scaled principal
arguments lies strictly between `-π` and `π`. -/
theorem pow_div_pow_mem_slitPlane_of_abs_arg_sub_lt {p q : ℂ} {m n : ℕ} (hp : p ≠ 0)
    (hq : q ≠ 0) (h : |m * p.arg - n * q.arg| < π) : p ^ m / q ^ n ∈ slitPlane := by
  have he : exp (m • log p - n • log q) = p ^ m / q ^ n := by
    simp only [exp_sub, exp_nsmul, exp_log hp, exp_log hq]
  rw [← he]
  exact exp_mem_slitPlane_of_abs_im_lt (by simpa [log_im] using h)

/-- The exponential of a point of the horizontal strip `|im x| < π / 2` lies in the right
half-plane. -/
theorem re_exp_pos_of_abs_im_lt {x : ℂ} (hx : |x.im| < π / 2) : 0 < (exp x).re := by
  rw [exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 hx))

/-- **The argument near one on the unit circle.** A unit complex number `z` has
`|arg z| ≤ (π / 2) ‖z - 1‖`: writing `z = exp (i θ)` with `θ = arg z`, `‖z - 1‖ = 2 |sin (θ / 2)|`
and Jordan's inequality gives `|θ| / 2 ≤ (π / 2) sin (|θ| / 2)`. -/
theorem abs_arg_le_pi_div_two_mul_norm_sub_one {z : ℂ} (hz : ‖z‖ = 1) :
    |arg z| ≤ π / 2 * ‖z - 1‖ := by
  have hz' : ‖z - 1‖ = 2 * |Real.sin (arg z / 2)| := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z, hz, ofReal_one, one_mul, mul_comm]
    rw [norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  have hj := TauCeti.le_pi_div_two_mul_sin (θ := |arg z| / 2) (by positivity)
    (by linarith [abs_arg_le_pi z])
  have hsin : Real.sin (|arg z| / 2) ≤ |Real.sin (arg z / 2)| := by
    rcases abs_cases (arg z) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact le_abs_self _
    · rw [neg_div, Real.sin_neg]
      exact neg_le_abs _
  rw [hz']
  nlinarith [pi_pos]

/-- The argument is smooth on the slit plane, where it is the imaginary part of the principal
logarithm. -/
theorem contDiffAt_arg {z : ℂ} (hz : z ∈ slitPlane) {n : WithTop ℕ∞} : ContDiffAt ℝ n arg z := by
  have h := (imCLM.contDiff.contDiffAt (n := n) (x := log z)).comp z
    ((contDiffAt_log hz (n := n)).restrict_scalars ℝ)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ (log_im w).symm)

open Filter Topology in
/-- Positive real scaling does not move the argument: if `Q ∈ slitPlane`, eventually `0 < c x`,
and `c x * f x → Q`, then `arg (f x) → arg Q`. -/
theorem tendsto_arg_of_tendsto_ofReal_mul {α : Type*} {l : Filter α} {c : α → ℝ} {f : α → ℂ}
    {Q : ℂ} (hQ : Q ∈ slitPlane) (hc : ∀ᶠ x in l, 0 < c x)
    (h : Tendsto (fun x ↦ (c x : ℂ) * f x) l (𝓝 Q)) :
    Tendsto (fun x ↦ arg (f x)) l (𝓝 (arg Q)) :=
  ((continuousAt_arg hQ).tendsto.comp h).congr' (hc.mono fun _ hx ↦ arg_ofReal_mul hx _)

/-- For `z` off the open ray `(1, ∞)` (i.e. `z.im ≠ 0 ∨ z.re ≤ 1`) and `t ∈ [0, 1]`, the radial
point `1 - t * z` never lies on the open negative real axis, so its principal argument is not
`π`. -/
theorem arg_one_sub_ofReal_mul_ne_pi (z : ℂ) (hz : z.im ≠ 0 ∨ z.re ≤ 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ((1 : ℂ) - (t : ℂ) * z).arg ≠ π := by
  rcases eq_or_ne z 1 with rfl | hz1
  · have hsub : (1 : ℂ) - (t : ℂ) * 1 = ((1 - t : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, arg_ofReal_of_nonneg (sub_nonneg.mpr ht.2)]
    exact Real.pi_ne_zero.symm
  · exact slitPlane_arg_ne_pi
      (one_sub_ofReal_mul_mem_slitPlane ((one_sub_mem_slitPlane_iff z).mpr ⟨hz, hz1⟩) ht)

/-- The point `r e^{iθ}` with `r ≥ 0` has norm `r`. -/
theorem norm_ofReal_mul_exp_mul_I {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * exp (θ * I)‖ = r := by
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr]

/-- The point `r e^{iθ}` with `r > 0` and `-π < θ ≤ π` has argument `θ`. -/
theorem arg_ofReal_mul_exp_mul_I {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioc (-π) π) :
    arg (r * exp (θ * I)) = θ := by
  rw [exp_mul_I]
  exact arg_mul_cos_add_sin_mul_I hr hθ

/-- The point `r e^{iθ}` with `r > 0` and `|θ| ≤ π` has `|arg (r e^{iθ})| = |θ|`. At `θ = -π`
the argument is `π`, not `θ`, but the absolute values agree. -/
theorem abs_arg_ofReal_mul_exp_mul_I {r θ : ℝ} (hr : 0 < r) (hθ : |θ| ≤ π) :
    |arg (r * exp (θ * I))| = |θ| := by
  rw [abs_le] at hθ
  rcases hθ.1.eq_or_lt with h | h
  · rw [← h, ofReal_neg, neg_mul, exp_neg_pi_mul_I, mul_neg_one, ← ofReal_neg,
      arg_ofReal_of_neg (neg_lt_zero.2 hr), abs_neg, abs_of_pos pi_pos]
  · rw [arg_ofReal_mul_exp_mul_I hr ⟨h, hθ.2⟩]

/-- Rotating a nonzero complex number `z` by the angle `φ` adds `φ` to its principal argument
exactly when `arg z + φ` lies in `(-π, π]`. -/
theorem arg_mul_exp_mul_I_eq_add_iff {z : ℂ} {φ : ℝ} (hz : z ≠ 0) :
    arg (z * exp (φ * I)) = arg z + φ ↔ arg z + φ ∈ Set.Ioc (-π) π := by
  refine ⟨fun h ↦ h ▸ arg_mem_Ioc _, fun h ↦ ?_⟩
  have hpolar : z * exp (φ * I) = ‖z‖ * exp ((arg z + φ : ℝ) * I) := by
    rw [ofReal_add, add_mul, exp_add, ← mul_assoc, norm_mul_exp_arg_mul_I]
  rw [hpolar, arg_ofReal_mul_exp_mul_I (norm_pos_iff.mpr hz) h]

/-- Rotating `1 + r * exp (θ * I)` by `exp (-(θ / 2) * I)` projects onto the bisecting direction,
giving `(1 + r) * cos (θ / 2) ≤ ‖1 + r * exp (θ * I)‖` for all real `θ` and `r`. -/
theorem one_add_mul_cos_div_two_le_norm_one_add_ofReal_mul_exp_mul_I (θ r : ℝ) :
    (1 + r) * Real.cos (θ / 2) ≤ ‖1 + (r : ℂ) * exp ((θ : ℂ) * I)‖ := by
  have hrot : (1 + (r : ℂ) * exp ((θ : ℂ) * I)) * exp ((-(θ / 2) : ℝ) * I) =
      exp ((-(θ / 2) : ℝ) * I) + (r : ℂ) * exp (((θ / 2) : ℝ) * I) := by
    rw [add_mul, one_mul, mul_assoc, ← exp_add, ← add_mul, ← ofReal_add, ← sub_eq_add_neg, sub_half]
  have hre : (exp ((-(θ / 2) : ℝ) * I) + (r : ℂ) * exp (((θ / 2) : ℝ) * I)).re =
      (1 + r) * Real.cos (θ / 2) := by
    rw [add_re, re_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_re, Real.cos_neg]; ring
  exact (hre ▸ re_le_norm _).trans_eq <| by
    rw [← hrot, norm_mul, norm_exp_ofReal_mul_I, mul_one]

/-- For any real angle `θ` and real scalar `r`, `‖1 + r * exp (θ * I)‖ ≤ 1 + |r|`. -/
theorem norm_one_add_ofReal_mul_exp_mul_I_le (θ r : ℝ) :
    ‖1 + (r : ℂ) * exp ((θ : ℂ) * I)‖ ≤ 1 + |r| :=
  (norm_add_le _ _).trans_eq (by simp [norm_exp_ofReal_mul_I])

/-- `‖x + y e^{iθ}‖² = x² + y² + 2 x y cos θ` for real `x`, `y`. -/
theorem sq_norm_ofReal_add_mul_exp (x y θ : ℝ) :
    ‖(x : ℂ) + y * exp (θ * I)‖ ^ 2 = x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ := by
  rw [Complex.sq_norm, normSq_apply]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero, zero_add]
  linear_combination y ^ 2 * Real.sin_sq_add_cos_sq θ

/-- For `x, y, r > 0`, `‖x + y e^{iθ}‖ < r` if and only if
`cos θ < (r² − y² − x²) / (2 y x)`. -/
theorem norm_ofReal_add_mul_exp_lt_iff {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r)
    (θ : ℝ) :
    ‖(x : ℂ) + y * exp (θ * I)‖ < r ↔ Real.cos θ < (r ^ 2 - y ^ 2 - x ^ 2) / (2 * y * x) := by
  rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero, sq_norm_ofReal_add_mul_exp,
    lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- For `x, y, r > 0`, `r < ‖x + y e^{iθ}‖` if and only if
`(r² − y² − x²) / (2 y x) < cos θ`. -/
theorem lt_norm_ofReal_add_mul_exp_iff {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r)
    (θ : ℝ) :
    r < ‖(x : ℂ) + y * exp (θ * I)‖ ↔ (r ^ 2 - y ^ 2 - x ^ 2) / (2 * y * x) < Real.cos θ := by
  rw [← pow_lt_pow_iff_left₀ hr.le (norm_nonneg _) two_ne_zero, sq_norm_ofReal_add_mul_exp,
    div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- The radius `‖x + y e^{iθ}‖` of the circle `θ ↦ x + y e^{iθ}`, for real `x`, `y`, has
derivative `-x y sin θ / ‖x + y e^{iθ}‖` in `θ` wherever `x + y e^{iθ} ≠ 0`. -/
theorem hasDerivAt_norm_ofReal_add_mul_exp {x y θ : ℝ} (h : (x : ℂ) + y * exp (θ * I) ≠ 0) :
    HasDerivAt (fun θ : ℝ => ‖(x : ℂ) + y * exp (θ * I)‖)
      (-(x * y * Real.sin θ) / ‖(x : ℂ) + y * exp (θ * I)‖) θ := by
  have hs : HasDerivAt (fun θ => x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ)
      (-(2 * x * y * Real.sin θ)) θ := by
    convert ((Real.hasDerivAt_cos θ).const_mul (2 * x * y)).const_add (x ^ 2 + y ^ 2) using 1
    ring
  have hsq (θ : ℝ) : Real.sqrt (x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ) =
      ‖(x : ℂ) + y * exp (θ * I)‖ := by
    rw [← sq_norm_ofReal_add_mul_exp, Real.sqrt_sq (norm_nonneg _)]
  have hne : x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ ≠ 0 := by
    rw [← sq_norm_ofReal_add_mul_exp]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr h)
  have hd := (Real.hasDerivAt_sqrt hne).comp θ hs
  simp only [Function.comp_def, hsq] at hd
  convert hd using 1
  field_simp

/-- Along any ray avoiding the negative real axis (`|θ| < π`, `0 ≤ r`), `1 + r * exp (θ * I)` lies
in the slit plane. -/
theorem one_add_ofReal_mul_exp_mul_I_mem_slitPlane {θ r : ℝ} (hθ : |θ| < π) (hr : 0 ≤ r) :
    1 + (r : ℂ) * exp ((θ : ℂ) * I) ∈ slitPlane := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [slitPlane]
  · simpa using TauCeti.ofReal_add_mem_slitPlane
      (TauCeti.ofReal_mul_mem_slitPlane hr (exp_mem_slitPlane_of_abs_im_lt (by simpa using hθ)))
      zero_le_one

/-- Half the principal argument of any complex number lies in `[-π / 2, π / 2]`. -/
theorem abs_arg_div_two_le_pi_div_two (z : ℂ) : |arg z / 2| ≤ π / 2 := by
  rw [abs_div, abs_two]
  exact div_le_div_of_nonneg_right (abs_arg_le_pi z) two_pos.le

/-- Away from the negative real axis (`arg z ≠ π`), half the principal argument lies strictly
between `-π / 2` and `π / 2`. -/
theorem abs_arg_div_two_lt_pi_div_two {z : ℂ} (hz : arg z ≠ π) : |arg z / 2| < π / 2 := by
  rw [abs_div, abs_two, div_lt_div_iff_of_pos_right two_pos]
  exact abs_lt.2 ⟨neg_pi_lt_arg z, (arg_le_pi z).lt_of_ne hz⟩

/-- In polar coordinates, the real part of `z * exp (y * I)` is `‖z‖ * cos (arg z + y)`. -/
theorem re_mul_exp_ofReal_mul_I_eq_norm_mul_cos (z : ℂ) (y : ℝ) :
    (z * exp ((y : ℂ) * I)).re = ‖z‖ * Real.cos (arg z + y) := by
  nth_rw 1 [(norm_mul_exp_arg_mul_I z).symm]
  rw [mul_assoc, ← exp_add, ← add_mul, ← ofReal_add, re_ofReal_mul, exp_ofReal_mul_I_re]

/-- Rotating a point `z` of the slit plane by `-arg z / 2` lands in the open right half-plane,
with real part `‖z‖ * cos (arg z / 2) > 0`. -/
theorem re_mul_exp_neg_arg_div_two_mul_I_pos {z : ℂ} (hz : z ∈ slitPlane) :
    0 < (z * exp ((-(arg z / 2) : ℝ) * I)).re := by
  rw [re_mul_exp_ofReal_mul_I_eq_norm_mul_cos, ← sub_eq_add_neg, sub_half]
  exact mul_pos (norm_pos_iff.2 (slitPlane_ne_zero hz))
    (Real.cos_pos_of_mem_Ioo (abs_lt.1 (abs_arg_div_two_lt_pi_div_two (slitPlane_arg_ne_pi hz))))

/-- If `z * exp (θ * I)` has positive real part for some angle `|θ| ≤ π / 2`, then
`|arg z + θ| < π / 2`. -/
theorem abs_arg_add_lt_pi_div_two_of_abs_le_of_re_mul_exp_mul_I_pos {z : ℂ} {θ : ℝ}
    (hθ : |θ| ≤ π / 2) (hre : 0 < (z * exp ((θ : ℂ) * I)).re) :
    |arg z + θ| < π / 2 := by
  have hz0 : z ≠ 0 := fun hz => by simp [hz] at hre
  rw [re_mul_exp_ofReal_mul_I_eq_norm_mul_cos, mul_pos_iff_of_pos_left (norm_pos_iff.2 hz0)]
    at hre
  by_contra! hge
  have hub : |arg z + θ| ≤ 3 * π / 2 :=
    (abs_add_le _ _).trans (by linarith [abs_arg_le_pi z])
  have hsin : 0 ≤ Real.sin (|arg z + θ| - π / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [Real.sin_sub_pi_div_two, Real.cos_abs] at hsin
  linarith

/-- If `z * exp (θ * I)` has positive real part for some angle `|θ| ≤ π / 2`, then `z` lies in the
slit plane. -/
theorem mem_slitPlane_of_abs_le_of_re_mul_exp_mul_I_pos {z : ℂ} {θ : ℝ}
    (hθ : |θ| ≤ π / 2) (hre : 0 < (z * exp ((θ : ℂ) * I)).re) : z ∈ slitPlane := by
  have hz0 : z ≠ 0 := fun hz => by simp [hz] at hre
  have hlt := (abs_lt.1 (abs_arg_add_lt_pi_div_two_of_abs_le_of_re_mul_exp_mul_I_pos hθ hre)).2
  exact mem_slitPlane_iff_arg.2 ⟨by linarith [(abs_le.1 hθ).1], hz0⟩

/-- If `z * exp (θ₁ * I)` and `z * exp (θ₂ * I)` both have positive real part at two angles
separated by `|θ₁ - θ₂| ≤ π`, then `z * exp (θ * I)` stays in the open right half-plane at every
intermediate angle `θ ∈ Set.uIcc θ₁ θ₂`. -/
theorem re_mul_exp_mul_I_pos_of_mem_uIcc {z : ℂ} {θ₁ θ₂ θ : ℝ}
    (hθ₁₂ : |θ₁ - θ₂| ≤ π) (hre₁ : 0 < (z * exp ((θ₁ : ℂ) * I)).re)
    (hre₂ : 0 < (z * exp ((θ₂ : ℂ) * I)).re) (hθ : θ ∈ Set.uIcc θ₁ θ₂) :
    0 < (z * exp ((θ : ℂ) * I)).re := by
  set m : ℝ := (θ₁ + θ₂) / 2
  set w : ℂ := z * exp ((m : ℂ) * I)
  have hshift (y : ℝ) : (w * exp (((y - m : ℝ) : ℂ) * I)).re = (z * exp ((y : ℂ) * I)).re := by
    dsimp only [w]
    rw [mul_assoc, ← exp_add, ← add_mul, ← ofReal_add, add_sub_cancel]
  obtain ⟨h12l, h12r⟩ := abs_le.1 hθ₁₂
  have hδ₁ : |θ₁ - m| ≤ π / 2 := by rw [abs_le]; dsimp only [m]; constructor <;> linarith
  have hδ₂ : |θ₂ - m| ≤ π / 2 := by rw [abs_le]; dsimp only [m]; constructor <;> linarith
  have hre₁' : 0 < (w * exp (((θ₁ - m : ℝ) : ℂ) * I)).re := (hshift θ₁).symm ▸ hre₁
  have hw0 : w ≠ 0 := fun hw => by simp [hw] at hre₁'
  obtain ⟨h₁l, h₁r⟩ := abs_lt.1
    (abs_arg_add_lt_pi_div_two_of_abs_le_of_re_mul_exp_mul_I_pos hδ₁ hre₁')
  obtain ⟨h₂l, h₂r⟩ := abs_lt.1
    (abs_arg_add_lt_pi_div_two_of_abs_le_of_re_mul_exp_mul_I_pos hδ₂ ((hshift θ₂).symm ▸ hre₂))
  rw [← hshift θ, re_mul_exp_ofReal_mul_I_eq_norm_mul_cos]
  rcases Set.mem_uIcc.1 hθ with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
    exact mul_pos (norm_pos_iff.2 hw0) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

/-- `Im (z ^ m) = |z|^m sin(m arg z)` for every integer `m`. -/
theorem im_zpow (z : ℂ) (m : ℤ) : (z ^ m).im = ‖z‖ ^ m * Real.sin (m * arg z) := by
  conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
  rw [mul_zpow, ← exp_intCast_mul, ← ofReal_zpow, ← mul_assoc, ← ofReal_intCast, ← ofReal_mul,
    im_ofReal_mul, exp_ofReal_mul_I_im]

/-- `sin (arg ξ - arg (1 - ξ)) = Im ξ / (|ξ| |1 - ξ|)` for every `ξ`; both sides vanish at `ξ = 0`
and `ξ = 1`. For `ξ` in the upper half-plane, `π - arg ξ + arg (1 - ξ)` is the angle at `ξ` of the
triangle `0, 1, ξ`, so this is the sine of that angle. -/
theorem sin_arg_sub_arg_one_sub (ξ : ℂ) :
    Real.sin (arg ξ - arg (1 - ξ)) = ξ.im / (‖ξ‖ * ‖1 - ξ‖) := by
  rcases eq_or_ne ξ 0 with rfl | h₀
  · simp
  rcases eq_or_ne ξ 1 with rfl | h₁
  · simp
  have h₁ : 1 - ξ ≠ 0 := sub_ne_zero.2 (Ne.symm h₁)
  rw [Real.sin_sub, sin_arg, sin_arg, cos_arg h₀, cos_arg h₁]
  have : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 h₀
  have : ‖1 - ξ‖ ≠ 0 := norm_ne_zero_iff.2 h₁
  field_simp
  simp
  ring

/-- The branches `arg z` and `arg (-z)` of the argument differ by `π` off the real axis, with the
sign of `im z`: `(arg z - arg (-z)) im z = π |im z|`, with no case split. -/
theorem arg_sub_arg_neg_mul_im (z : ℂ) : (arg z - arg (-z)) * z.im = π * |z.im| := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [arg_neg_eq_arg_add_pi_of_im_neg h, abs_of_neg h]
    ring
  · simp [h]
  · rw [arg_neg_eq_arg_sub_pi_of_im_pos h, abs_of_pos h]
    ring

/-- The branches `arg z` and `arg (-z)` of the argument differ by `π` off the real axis, with the
sign of `im z`: `(arg z - arg (-z)) |im z| = π im z`, with no case split. -/
theorem arg_sub_arg_neg_mul_abs_im (z : ℂ) : (arg z - arg (-z)) * |z.im| = π * z.im := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [arg_neg_eq_arg_add_pi_of_im_neg h, abs_of_neg h]
    ring
  · simp [h]
  · rw [arg_neg_eq_arg_sub_pi_of_im_pos h, abs_of_pos h]
    ring

/-- For `x ≠ 0`, the angle of `-x` with the positive real axis is the supplement of that of `x`:
`|arg (-x)| = π - |arg x|`. -/
theorem abs_arg_neg {x : ℂ} (hx : x ≠ 0) : |arg (-x)| = π - |arg x| := by
  rcases lt_trichotomy x.im 0 with hi | hi | hi
  · rw [arg_neg_eq_arg_add_pi_of_im_neg hi, abs_of_neg (arg_neg_iff.2 hi),
      abs_of_nonneg (by linarith [neg_pi_lt_arg x])]
    ring
  · have hre : x.re ≠ 0 := fun h ↦ hx (Complex.ext h hi)
    rcases hre.lt_or_gt with hr | hr
    · rw [arg_neg_eq_arg_sub_pi_iff.2 (Or.inr ⟨hi, hr⟩), arg_eq_pi_iff.2 ⟨hr, hi⟩]
      simp [abs_of_pos Real.pi_pos]
    · rw [arg_neg_eq_arg_add_pi_iff.2 (Or.inr ⟨hi, hr⟩), arg_eq_zero_iff.2 ⟨hr.le, hi⟩]
      simp [abs_of_pos Real.pi_pos]
  · rw [arg_neg_eq_arg_sub_pi_of_im_pos hi, abs_of_nonpos (by linarith [arg_le_pi x]),
      abs_of_nonneg (arg_nonneg_iff.2 hi.le)]
    ring

/-- For `z` in the open upper half-plane, the angle `arg (1 / (1 - z))` at `1` of the triangle
`0, 1, z` is positive. -/
theorem arg_one_div_one_sub_pos {z : ℂ} (hz : 0 < z.im) : 0 < arg (1 / (1 - z)) := by
  have hv : 1 - z ≠ 0 := fun h ↦ hz.ne' (by simpa using congrArg im h)
  exact arg_pos_of_im_pos (by simpa using div_pos hz (normSq_pos.2 hv))

/-- **The angle at `z` of the triangle `0, 1, z`.** For `z` in the open upper half-plane, the
angles of the triangle at `0` and `1` are `arg z` and `arg (1 / (1 - z))`, and the angle at `z`,
which is `π` minus their sum, is the argument of `1 - 1 / z`. -/
theorem arg_one_sub_one_div_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    arg (1 - 1 / z) = π - arg z - arg (1 / (1 - z)) := by
  have hz₀ : z ≠ 0 := fun h ↦ hz.ne' (by simp [h])
  have hv : (1 - z).im < 0 := by simpa using hz
  have hπ : arg (1 - z) ≠ π := fun h ↦ hv.ne (arg_eq_pi_iff.1 h).2
  have hw : 1 - 1 / z = (z - 1) / z := by field_simp
  rw [hw, arg_div_of_im_pos (by simpa using hz) hz, one_div (1 - z), arg_inv,
    ← neg_sub 1 z, arg_neg_eq_arg_add_pi_of_im_neg hv]
  simp only [hπ, ↓reduceIte]
  ring

/-- **The angle sum of the triangle `0, 1, z`.** For `z` in the open upper half-plane, the angles
`arg z` at `0` and `arg (1 / (1 - z))` at `1` add up to less than `π`, so the third angle
`π - arg z - arg (1 / (1 - z))` is positive. -/
theorem arg_add_arg_one_div_one_sub_lt_pi {z : ℂ} (hz : 0 < z.im) :
    arg z + arg (1 / (1 - z)) < π := by
  have hz₀ : z ≠ 0 := fun h ↦ hz.ne' (by simp [h])
  have hc : 0 < (1 - 1 / z).im := by simpa [neg_div] using div_pos hz (normSq_pos.2 hz₀)
  linarith [arg_pos_of_im_pos hc, arg_one_sub_one_div_of_im_pos hz]

/-- Injectivity of the lexicographic norm–argument key `z ↦ toLex (‖z‖, arg z)` on `ℂ`. -/
theorem toLex_norm_arg_injective : Function.Injective fun z : ℂ ↦ toLex (‖z‖, arg z) :=
  fun _ _ h ↦ let ⟨h₁, h₂⟩ := Prod.ext_iff.1 (toLex.injective h); ext_norm_arg h₁ h₂

/-- Polar-lexicographic strict order on `ℂ`: `w.polarLt z` holds when `‖w‖ < ‖z‖`, or when
`‖w‖ = ‖z‖` and `w.arg < z.arg`. -/
def polarLt (w z : ℂ) : Prop :=
  toLex (‖w‖, w.arg) < toLex (‖z‖, z.arg)

/-- `Complex.polarLt` is comparison of the lexicographic norm–argument key
`z ↦ toLex (‖z‖, z.arg)`. -/
theorem polarLt_iff_toLex_norm_arg (w z : ℂ) :
    w.polarLt z ↔ toLex (‖w‖, w.arg) < toLex (‖z‖, z.arg) :=
  Iff.rfl

/-- Unfolding lemma for `Complex.polarLt`. -/
@[grind =]
theorem polarLt_def (w z : ℂ) :
    w.polarLt z ↔ ‖w‖ < ‖z‖ ∨ ‖w‖ = ‖z‖ ∧ w.arg < z.arg :=
  Prod.Lex.toLex_lt_toLex

/-- `Complex.polarLt` is a strict total order on `ℂ`. -/
instance instIsStrictTotalOrderPolarLt : IsStrictTotalOrder ℂ polarLt :=
  toLex_norm_arg_injective.isStrictTotalOrder_onFun (· < ·)

/-- Strict norm inequality implies `Complex.polarLt`. -/
theorem polarLt_of_norm_lt {w z : ℂ} (h : ‖w‖ < ‖z‖) : w.polarLt z :=
  Prod.Lex.toLex_lt_toLex.mpr (.inl h)

/-- Equal norms and strict argument inequality imply `Complex.polarLt`. -/
theorem polarLt_of_norm_eq_of_arg_lt {w z : ℂ} (hn : ‖w‖ = ‖z‖) (ha : w.arg < z.arg) :
    w.polarLt z :=
  Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨hn, ha⟩)

/-- `Complex.polarLt` is compatible with nondecreasing norms. -/
theorem polarLt.norm_le {w z : ℂ} (h : w.polarLt z) : ‖w‖ ≤ ‖z‖ :=
  ((polarLt_def w z).mp h).elim le_of_lt fun h' => h'.1.le

/-- Nothing precedes `0` in `Complex.polarLt`. -/
@[simp]
theorem not_polarLt_zero (w : ℂ) : ¬ w.polarLt 0 := by
  rw [polarLt_def]
  rintro (h | ⟨hn, ha⟩)
  · exact (norm_nonneg w).not_gt (by simpa using h)
  · rw [norm_zero, norm_eq_zero] at hn
    subst hn
    exact lt_irrefl _ ha

/-- `0` precedes every nonzero complex number in `Complex.polarLt`. -/
@[simp]
theorem zero_polarLt_iff {z : ℂ} : (0 : ℂ).polarLt z ↔ z ≠ 0 :=
  ⟨fun h hz => not_polarLt_zero 0 (hz ▸ h),
    fun hz => polarLt_of_norm_lt (by simpa using norm_pos_iff.mpr hz)⟩

/-- Along a single ray (`w.arg = z.arg`), `Complex.polarLt` reduces to strict norm comparison. -/
theorem polarLt_iff_of_arg_eq {w z : ℂ} (h : w.arg = z.arg) : w.polarLt z ↔ ‖w‖ < ‖z‖ :=
  ⟨fun hp => ((polarLt_def w z).mp hp).elim id fun ⟨_, ha⟩ => absurd (h ▸ ha) (lt_irrefl _),
    polarLt_of_norm_lt⟩

/-- On a circle (`‖w‖ = ‖z‖`), `Complex.polarLt` reduces to strict argument comparison. -/
theorem polarLt_iff_of_norm_eq {w z : ℂ} (h : ‖w‖ = ‖z‖) : w.polarLt z ↔ w.arg < z.arg :=
  ⟨fun hp => ((polarLt_def w z).mp hp).elim (fun hn => absurd (h ▸ hn) (lt_irrefl _)) And.right,
    polarLt_of_norm_eq_of_arg_lt h⟩

end Complex

/-- If `f` has complex derivative `f'` at `z` and `f z` lies in the slit plane, then the argument
`w ↦ arg (f w)` has real derivative `v ↦ Im (v * f' / f z)` at `z`, the imaginary part of the
derivative of `log ∘ f`. -/
theorem HasDerivAt.hasFDerivAt_arg {f : ℂ → ℂ} {f' z : ℂ} (hf : HasDerivAt f f' z)
    (hz : f z ∈ Complex.slitPlane) :
    HasFDerivAt (fun w ↦ Complex.arg (f w))
      (Complex.imCLM ∘L
        ((ContinuousLinearMap.toSpanSingleton ℂ (f' / f z)).restrictScalars ℝ)) z := by
  simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using
    Complex.imCLM.hasFDerivAt.comp z ((hf.clog hz).hasFDerivAt.restrictScalars ℝ)

namespace Complex

/-- The real-bilinear form `(c, v) ↦ Im (v * c)` on `ℂ`, as a continuous linear function of `c`.
For `z ∈ slitPlane`, `imMulCLM z⁻¹` is the derivative of the argument at `z`
(`Complex.hasFDerivAt_arg`). -/
noncomputable def imMulCLM : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  ContinuousLinearMap.compL ℝ ℂ ℂ ℝ imCLM ∘L (ContinuousLinearMap.mul ℝ ℂ).flip

@[simp] theorem imMulCLM_apply (c v : ℂ) : imMulCLM c v = (v * c).im := by
  simp [imMulCLM, mul_comm]

theorem opNorm_imMulCLM_apply_le (c : ℂ) : ‖imMulCLM c‖ ≤ ‖c‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun v ↦ by
    rw [imMulCLM_apply, Real.norm_eq_abs, mul_comm ‖c‖, ← norm_mul]
    exact abs_im_le_norm _

/-- The real derivative of the argument at a point `z` of the slit plane is `v ↦ Im (v / z)`. -/
theorem hasFDerivAt_arg {z : ℂ} (hz : z ∈ slitPlane) : HasFDerivAt arg (imMulCLM z⁻¹) z := by
  refine ((hasDerivAt_id z).hasFDerivAt_arg hz).congr_fderiv ?_
  ext v
  simp [div_eq_mul_inv]

/-- The real derivative of the argument at a point `z` of the slit plane is `v ↦ Im (v / z)`. -/
theorem fderiv_arg {z : ℂ} (hz : z ∈ slitPlane) : fderiv ℝ arg z = imMulCLM z⁻¹ :=
  (hasFDerivAt_arg hz).fderiv

/-- The first iterated derivative of the argument at a point `z` of the slit plane is the form
`v ↦ Im (v / z)`, as a one-variable multilinear map. -/
theorem iteratedFDeriv_one_arg {z : ℂ} (hz : z ∈ slitPlane) :
    iteratedFDeriv ℝ 1 arg z = (continuousMultilinearCurryFin1 ℝ ℂ ℝ).symm (imMulCLM z⁻¹) := by
  ext m
  simp [fderiv_arg hz]

/-- For `‖c‖ < 1`, the phase `φ + arg (1 + c exp (-2πiφ)) / π` of `exp (iπφ) + c exp (-iπφ)` is
strictly increasing in `φ`. -/
theorem strictMono_add_arg_div_pi {c : ℂ} (hc : ‖c‖ < 1) :
    StrictMono fun φ : ℝ ↦ φ + arg (1 + c * exp (↑(-(2 * π * φ)) * I)) / π := by
  refine strictMono_of_deriv_pos fun φ ↦ ?_
  set u := c * exp (↑(-(2 * π * φ)) * I) with hu
  have hw : 1 + u ∈ slitPlane := one_add_mul_exp_ofReal_mul_I_mem_slitPlane hc _
  have hu' : HasDerivAt (fun φ : ℝ ↦ 1 + c * exp (↑(-(2 * π * φ)) * I))
      (u * (↑(-(2 * π)) * I)) φ := by
    have h := (((((hasDerivAt_id φ).const_mul (-(2 * π))).ofReal_comp.mul_const I).cexp).const_mul
      c).const_add 1
    simpa [hu, mul_assoc] using h
  have hF : HasDerivAt (fun φ : ℝ ↦ φ + arg (1 + c * exp (↑(-(2 * π * φ)) * I)) / π)
      (1 + imMulCLM (1 + u)⁻¹ (u * (↑(-(2 * π)) * I)) / π) φ :=
    (hasDerivAt_id' φ).add (((hasFDerivAt_arg hw).comp_hasDerivAt φ hu').div_const π)
  rw [hF.deriv]
  -- The derivative is `(1 - |u|²) / |1 + u|²`.
  have hD : 0 < normSq (1 + u) := normSq_pos.2 (slitPlane_ne_zero hw)
  have hu2 : normSq u < 1 := by
    have hu1 : ‖u‖ < 1 := by
      rw [hu]
      exact (norm_mul_exp_ofReal_mul_I c _).trans_lt hc
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg u]
  have key : 1 + imMulCLM (1 + u)⁻¹ (u * (↑(-(2 * π)) * I)) / π =
      (1 - normSq u) / normSq (1 + u) := by
    clear_value u
    obtain ⟨x, y⟩ := u
    rw [imMulCLM_apply, inv_def]
    simp only [normSq_apply, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, conj_re, conj_im,
      add_re, add_im, one_re, one_im, zero_add] at hD ⊢
    have hD' : (1 + x) ^ 2 + y ^ 2 ≠ 0 := by rw [sq, sq]; exact hD.ne'
    field_simp
    ring
  rw [key]
  exact div_pos (by linarith) hD

end Complex

/-- A `2π`-periodic function of the argument of a nonzero complex number `z` may be computed from
the argument of `-z`, which differs from that of `z` by `π` modulo `2π`. -/
theorem Function.Periodic.apply_arg_eq_apply_arg_neg_add_pi {α : Type*} {g : ℝ → α}
    (hg : Function.Periodic g (2 * π)) {z : ℂ} (hz : z ≠ 0) :
    g (Complex.arg z) = g (Complex.arg (-z) + π) := by
  have h := Complex.arg_neg_coe_angle (neg_ne_zero.2 hz)
  rw [neg_neg, ← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  rw [show Complex.arg z = Complex.arg (-z) + π + k * (2 * π) by linarith]
  exact hg.int_mul k _

/-- A smooth `2π`-periodic function of the argument is smooth away from the origin, although the
argument itself jumps across the negative real axis. -/
theorem ContDiff.contDiffAt_comp_arg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {n : WithTop ℕ∞} (hg : ContDiff ℝ n g) (hper : Function.Periodic g (2 * π))
    {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ n (fun w ↦ g (Complex.arg w)) z := by
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hz with h | h
  · exact hg.contDiffAt.comp z (Complex.contDiffAt_arg h)
  · have h' : ContDiffAt ℝ n (fun w : ℂ ↦ Complex.arg (-w) + π) z :=
      ((Complex.contDiffAt_arg h).comp z contDiff_neg.contDiffAt).add contDiffAt_const
    refine (hg.contDiffAt.comp z h').congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact hper.apply_arg_eq_apply_arg_neg_add_pi hw

namespace TauCeti

open Complex Metric Set

/-- The absolute value of the argument, the unoriented angle with `1`, is continuous away from
`0`, across the negative real axis too, where the argument itself jumps. -/
theorem continuousAt_abs_arg {w : ℂ} (hw : w ≠ 0) : ContinuousAt (fun z : ℂ => |z.arg|) w := by
  refine (InnerProductGeometry.continuousAt_angle_left 1 hw).congr ?_
  filter_upwards [isOpen_ne.mem_nhds hw] with z hz
  exact angle_one_right hz

/-- In polar coordinates about `v`, rotated and scaled by `b`, the open sector
`{|arg ((z - v) / b)| < α}` of half-opening `α`, cut off by the punctured ball of radius `δ`, is
the image of an open rectangle. -/
theorem image_polar_rectangle_eq {v b : ℂ} (hb : b ≠ 0) {δ α : ℝ} :
    (fun p : ℝ × ℝ => v + b * ((p.1 : ℂ) * (Complex.cos (p.2 : ℂ) + Complex.sin (p.2 : ℂ) * I))) ''
        (Ioo 0 (δ / ‖b‖) ×ˢ Ioo (-α) α) =
      {z | z ∈ ball v δ ∧ z ≠ v ∧ |((z - v) / b).arg| < α} := by
  have hb' : 0 < ‖b‖ := norm_pos_iff.mpr hb
  ext z
  constructor
  · rintro ⟨⟨r, θ⟩, ⟨⟨hr, hrδ⟩, hθ⟩, rfl⟩
    have hdiv : (v + b * ((r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * I)) - v) / b =
        (r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * I) := by
      field_simp
      ring
    have hnorm : ‖v + b * ((r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * I)) - v‖ =
        ‖b‖ * r := by
      rw [add_sub_cancel_left, norm_mul, norm_mul, norm_real, norm_cos_add_sin_mul_I,
        Real.norm_of_nonneg hr.le, mul_one]
    refine ⟨?_, fun h => ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, hnorm]
      rwa [lt_div_iff₀' hb'] at hrδ
    · beta_reduce at h
      rw [h, sub_self, norm_zero] at hnorm
      exact (mul_pos hb' hr).ne' hnorm.symm
    · rw [hdiv]
      rcases le_or_gt α Real.pi with hα | hα
      · rw [arg_mul_cos_add_sin_mul_I hr ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.2]⟩]
        exact abs_lt.mpr hθ
      · exact (abs_arg_le_pi _).trans_lt hα
  · rintro ⟨hzb, hzv, harg⟩
    have hw : (z - v) / b ≠ 0 := div_ne_zero (sub_ne_zero.mpr hzv) hb
    refine ⟨(‖(z - v) / b‖, ((z - v) / b).arg), ⟨⟨norm_pos_iff.mpr hw, ?_⟩, abs_lt.mp harg⟩, ?_⟩
    · rw [norm_div, div_lt_div_iff_of_pos_right hb', ← dist_eq_norm]
      exact mem_ball.mp hzb
    · simp only [norm_mul_cos_add_sin_mul_I]
      field_simp
      ring

/-- For `0 ≤ r`, the slit annulus `slitPlane ∩ {r < ‖z‖ < R}` is the image of the open rectangle
`(r, R) × (-π, π)` in polar coordinates. -/
theorem image_polar_rectangle_eq_slitPlane_inter {r R : ℝ} (hr : 0 ≤ r) :
    (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * (Complex.cos p.2 + Complex.sin p.2 * I)) ''
        (Ioo r R ×ˢ Ioo (-π) π) =
      slitPlane ∩ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by
  ext z
  constructor
  · rintro ⟨⟨ρ, t⟩, ⟨⟨hρ1, hρ2⟩, ht1, ht2⟩, rfl⟩
    dsimp only at hρ1 hρ2 ht1 ht2 ⊢
    have hρ : 0 < ρ := hr.trans_lt hρ1
    have hnorm : ‖(ρ : ℂ) * (Complex.cos t + Complex.sin t * I)‖ = ρ := by
      rw [norm_mul, norm_cos_add_sin_mul_I, mul_one, norm_real, Real.norm_of_nonneg hρ.le]
    refine ⟨mem_slitPlane_iff_arg.2 ⟨?_, ?_⟩, by rw [hnorm]; exact hρ1, by rw [hnorm]; exact hρ2⟩
    · rw [arg_mul_cos_add_sin_mul_I hρ ⟨ht1, ht2.le⟩]
      exact ht2.ne
    · rw [← norm_ne_zero_iff, hnorm]
      exact hρ.ne'
  · rintro ⟨hz, h1, h2⟩
    refine ⟨(‖z‖, arg z), ⟨⟨h1, h2⟩, neg_pi_lt_arg z,
      (arg_le_pi z).lt_of_ne (slitPlane_arg_ne_pi hz)⟩, ?_⟩
    exact norm_mul_cos_add_sin_mul_I z

/-- The slit annulus `slitPlane ∩ {r < ‖z‖ < R}` is connected for `r < R` and `0 < R`. For
`0 ≤ r` it is the image of the rectangle `(r, R) × (-π, π)` in polar coordinates, and for `r < 0`
it is the slit disk `slitPlane ∩ ball 0 R`. -/
theorem isConnected_slitPlane_inter_setOf_lt_norm_lt {r R : ℝ} (hrR : r < R) (hR : 0 < R) :
    IsConnected (slitPlane ∩ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R}) := by
  rcases lt_or_ge r 0 with hr | hr
  · have hset : slitPlane ∩ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} = slitPlane ∩ ball 0 R := by
      ext z
      simp [hr.trans_le (norm_nonneg z)]
    rw [hset]
    refine ⟨⟨((R / 2 : ℝ) : ℂ), ofReal_mem_slitPlane.2 (by positivity), ?_⟩,
      isPreconnected_slitPlane_inter_ball R⟩
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  rw [← image_polar_rectangle_eq_slitPlane_inter hr]
  exact ((isConnected_Ioo hrR).prod (isConnected_Ioo (by linarith [Real.pi_pos]))).image _
    (by fun_prop)

end TauCeti
