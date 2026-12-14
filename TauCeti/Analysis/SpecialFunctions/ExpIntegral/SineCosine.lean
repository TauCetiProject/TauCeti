/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Ein
public import TauCeti.Analysis.SpecialFunctions.SineIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.HalfPlaneUnbounded
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic

/-!
# The sine and cosine integrals

This file defines the sine and cosine integrals of a complex variable and their hyperbolic
analogues (DLMF §6.2(ii)):

* the entire functions `Si(z) = ∫₀^z sin t / t dt`, `Cin(z) = ∫₀^z (1 − cos t)/t dt` and
  `Shi(z) = ∫₀^z sinh t / t dt`, as integrals along the segment from `0` to `z`;
* `si(z) = Si(z) − π/2`;
* `Ci(z) = −Cin(z) + ln z + γ` and `Chi(z) = γ + ln z + ∫₀^z (cosh t − 1)/t dt`, with the principal
  logarithm, holomorphic on `slitPlane`.

The three entire functions are linear combinations of the complementary exponential integral
`TauCeti.expIntegralEin`: `2i Si(z) = Ein(iz) − Ein(−iz)`, `2 Cin(z) = Ein(iz) + Ein(−iz)` and
`2 Shi(z) = Ein(z) − Ein(−z)`. Their derivatives come from those of `Ein`. Through DLMF 6.2.4 for
`E₁`, the same combinations give `Si` and `Ci` in terms of `E₁(±iz)` in the right half-plane
(DLMF 6.5.5–6.5.6). The bound `‖E₁(w)‖ ≤ e^{−Re w}/|Im w|` then shows that `si` and `Ci` tend
to `0` along every horizontal ray to the right, which gives the limits at `+∞` and the ray
integral DLMF 6.2.11 for `si`. On the real axis `Si` is Tau Ceti's real sine integral
`Real.sineIntegral`.

## Main definitions

* `TauCeti.sinIntegral`, `TauCeti.sinIntegralTail`: `Si` and `si` (DLMF 6.2.9–6.2.10).
* `TauCeti.cosIntegralCin`, `TauCeti.cosIntegral`: `Cin` and `Ci` (DLMF 6.2.12–6.2.13).
* `TauCeti.sinhIntegral`, `TauCeti.coshIntegral`: `Shi` and `Chi` (DLMF 6.2.15–6.2.16).

## Main results

* `TauCeti.sinIntegral_eq_expIntegralEin`, `TauCeti.cosIntegralCin_eq_expIntegralEin`,
  `TauCeti.sinhIntegral_eq_expIntegralEin`: the three entire functions through `Ein`.
* `TauCeti.sinhIntegral_eq_neg_I_mul_sinIntegral`, `TauCeti.coshIntegral_eq_cosIntegralCin`:
  `Shi(z) = −i Si(iz)` and `Chi(z) = γ + ln z − Cin(iz)`.
* `TauCeti.hasDerivAt_sinIntegral`, `TauCeti.hasDerivAt_sinIntegralTail`,
  `TauCeti.hasDerivAt_cosIntegralCin`, `TauCeti.hasDerivAt_sinhIntegral` and their values at `0`,
  with the matching `deriv` lemmas: `Si′(z) = si′(z) = sin z / z`,
  `Cin′(z) = (1 − cos z)/z`, `Shi′(z) = sinh z / z`. `TauCeti.hasDerivAt_cosIntegral`,
  `TauCeti.hasDerivAt_coshIntegral` (and `deriv` forms): `Ci′(z) = cos z / z` and
  `Chi′(z) = cosh z / z` on `slitPlane`.
* `TauCeti.odd_sinIntegral`, `TauCeti.even_cosIntegralCin`, `TauCeti.odd_sinhIntegral`: parity.
* `TauCeti.cosIntegral_neg_eq_sub_pi_mul_I`, `TauCeti.cosIntegral_neg_eq_add_pi_mul_I`, and the
  same for `Chi`: `Ci(z e^{±πi}) = Ci(z) ± πi` (DLMF 6.4.4–6.4.5) with principal values, on the
  closed half-planes where the principal argument of `−z` is `arg z ∓ π`.
  `TauCeti.cosIntegral_exp`, `TauCeti.coshIntegral_exp`: `Ci(e^w) = −Cin(e^w) + w + γ` and
  `Chi(e^w) = γ + w − Cin(i e^w)` for `−π < Im w ≤ π`, whose right-hand sides continue `Ci` and
  `Chi` to the logarithmic plane.
* `TauCeti.sinIntegral_conj` and its companions: the functions commute with conjugation (`Ci` and
  `Chi` off the negative real axis), and they are real on `[0, ∞)`.
* `TauCeti.ofReal_sineIntegral`: `Si(x) = Real.sineIntegral x` for real `x`.
* `TauCeti.sinIntegral_eq_expIntegralE`, `TauCeti.cosIntegral_eq_expIntegralE`: DLMF 6.5.5–6.5.6
  for `Re z > 0`, and `TauCeti.coshIntegral_eq_cosIntegral_I_mul`: `Chi(z) = Ci(iz) − πi/2`
  for `z ≠ 0` with `arg z ≤ π/2`.
* `TauCeti.tendsto_sinIntegralTail_add_atTop`, `TauCeti.tendsto_cosIntegral_add_atTop`:
  `si(z + R) → 0` and `Ci(z + R) → 0` as `R → +∞`, for every `z`. On the real axis these are
  `TauCeti.tendsto_sinIntegral_atTop`, `TauCeti.tendsto_sinIntegralTail_atTop` and
  `TauCeti.tendsto_cosIntegral_atTop`: `Si(x) → π/2` (DLMF 6.2.14), `si(x) → 0`, `Ci(x) → 0`.
* `TauCeti.tendsto_integral_sin_div_neg_sinIntegralTail`: `si(z) = −∫_z^∞ sin t / t dt` along the
  horizontal ray, for every `z` (DLMF 6.2.11).

## References

* NIST *Digital Library of Mathematical Functions*, §6.2(ii), §6.4, §6.5,
  <https://dlmf.nist.gov/6.2>.
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Ch. 2, §§3.3–3.4,
  pp. 41–42.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover, 1972, (3.3.1)–(3.3.2),
  pp. 33–35.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate

namespace TauCeti

/-! ### Definitions -/

/-- The sine integral `Si(z) = ∫₀^z sin t / t dt` (DLMF 6.2.9), an entire function. The integral is
taken along the segment from `0` to `z`, written with the parameter `s ∈ [0, 1]`; the integrand
`sin(zs)/s` has a removable singularity at `s = 0`. -/
def sinIntegral (z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, Complex.sin (z * s) / s

/-- The defining formula DLMF 6.2.9. -/
theorem sinIntegral_def (z : ℂ) :
    sinIntegral z = ∫ s in (0 : ℝ)..1, Complex.sin (z * s) / s := (rfl)

/-- The complementary sine integral `si(z) = Si(z) − π/2` (DLMF 6.2.10). -/
def sinIntegralTail (z : ℂ) : ℂ :=
  sinIntegral z - π / 2

/-- The defining formula DLMF 6.2.10. -/
theorem sinIntegralTail_def (z : ℂ) : sinIntegralTail z = sinIntegral z - π / 2 := (rfl)

/-- The entire cosine integral `Cin(z) = ∫₀^z (1 − cos t)/t dt` (DLMF 6.2.12), as an integral along
the segment from `0` to `z`. -/
def cosIntegralCin (z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, (1 - Complex.cos (z * s)) / s

/-- The defining formula DLMF 6.2.12. -/
theorem cosIntegralCin_def (z : ℂ) :
    cosIntegralCin z = ∫ s in (0 : ℝ)..1, (1 - Complex.cos (z * s)) / s := (rfl)

/-- The cosine integral `Ci(z) = −Cin(z) + ln z + γ` (DLMF 6.2.13), with the principal logarithm
and Euler's constant `γ`. It is holomorphic on `slitPlane`. -/
def cosIntegral (z : ℂ) : ℂ :=
  -cosIntegralCin z + log z + Real.eulerMascheroniConstant

/-- The defining formula DLMF 6.2.13. -/
theorem cosIntegral_def (z : ℂ) :
    cosIntegral z = -cosIntegralCin z + log z + Real.eulerMascheroniConstant := (rfl)

/-- The hyperbolic sine integral `Shi(z) = ∫₀^z sinh t / t dt` (DLMF 6.2.15), an entire function,
as an integral along the segment from `0` to `z`. -/
def sinhIntegral (z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, Complex.sinh (z * s) / s

/-- The defining formula DLMF 6.2.15. -/
theorem sinhIntegral_def (z : ℂ) :
    sinhIntegral z = ∫ s in (0 : ℝ)..1, Complex.sinh (z * s) / s := (rfl)

/-- The hyperbolic cosine integral `Chi(z) = γ + ln z + ∫₀^z (cosh t − 1)/t dt` (DLMF 6.2.16),
with the principal logarithm and the integral along the segment from `0` to `z`. It is
holomorphic on `slitPlane`. -/
def coshIntegral (z : ℂ) : ℂ :=
  Real.eulerMascheroniConstant + log z + ∫ s in (0 : ℝ)..1, (Complex.cosh (z * s) - 1) / s

/-- The defining formula DLMF 6.2.16. -/
theorem coshIntegral_def (z : ℂ) :
    coshIntegral z = Real.eulerMascheroniConstant + log z +
      ∫ s in (0 : ℝ)..1, (Complex.cosh (z * s) - 1) / s := (rfl)

/-! ### The entire functions through `Ein` -/

/-- The difference of two values of `Ein` as one segment integral. -/
private theorem expIntegralEin_sub_expIntegralEin (a b : ℂ) :
    expIntegralEin a - expIntegralEin b =
      ∫ s in (0 : ℝ)..1, (cexp (-(b * s)) - cexp (-(a * s))) / s := by
  rw [expIntegralEin_def, expIntegralEin_def, ← intervalIntegral.integral_sub
    (intervalIntegrable_one_sub_exp_neg_mul_div a) (intervalIntegrable_one_sub_exp_neg_mul_div b)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← sub_div]
  ring_nf

/-- The sum of two values of `Ein` as one segment integral. -/
private theorem expIntegralEin_add_expIntegralEin (a b : ℂ) :
    expIntegralEin a + expIntegralEin b =
      ∫ s in (0 : ℝ)..1, (2 - cexp (-(a * s)) - cexp (-(b * s))) / s := by
  rw [expIntegralEin_def, expIntegralEin_def, ← intervalIntegral.integral_add
    (intervalIntegrable_one_sub_exp_neg_mul_div a) (intervalIntegrable_one_sub_exp_neg_mul_div b)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← add_div]
  ring_nf

/-- `sin w = (e^{iw} − e^{−iw})/(2i)`, in the form the `Ein` combinations produce. -/
private theorem sin_eq_exp (w : ℂ) :
    Complex.sin w = (cexp (I * w) - cexp (-(I * w))) / (2 * I) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero I_ne_zero), mul_comm I w, ← neg_mul]
  linear_combination I * two_sin w + (cexp (-w * I) - cexp (w * I)) * I_sq

/-- `cos w = (e^{iw} + e^{−iw})/2`, in the form the `Ein` combinations produce. -/
private theorem cos_eq_exp (w : ℂ) : Complex.cos w = (cexp (I * w) + cexp (-(I * w))) / 2 := by
  rw [eq_div_iff two_ne_zero, mul_comm, two_cos, mul_comm I, neg_mul]

/-- `sinh w = (e^w − e^{−w})/2`. -/
private theorem sinh_eq_exp (w : ℂ) : Complex.sinh w = (cexp w - cexp (-w)) / 2 := by
  rw [eq_div_iff two_ne_zero, mul_comm, two_sinh]

/-- `Si(z) = (Ein(iz) − Ein(−iz))/(2i)`. -/
theorem sinIntegral_eq_expIntegralEin (z : ℂ) :
    sinIntegral z = (expIntegralEin (I * z) - expIntegralEin (-I * z)) / (2 * I) := by
  rw [expIntegralEin_sub_expIntegralEin, ← intervalIntegral.integral_div, sinIntegral_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [sin_eq_exp, neg_mul, neg_neg, mul_assoc]
  ring

/-- `Cin(z) = (Ein(iz) + Ein(−iz))/2`. -/
theorem cosIntegralCin_eq_expIntegralEin (z : ℂ) :
    cosIntegralCin z = (expIntegralEin (I * z) + expIntegralEin (-I * z)) / 2 := by
  rw [expIntegralEin_add_expIntegralEin, ← intervalIntegral.integral_div, cosIntegralCin_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [cos_eq_exp, neg_mul, neg_neg, mul_assoc]
  ring

/-- `Shi(z) = (Ein(z) − Ein(−z))/2`. -/
theorem sinhIntegral_eq_expIntegralEin (z : ℂ) :
    sinhIntegral z = (expIntegralEin z - expIntegralEin (-z)) / 2 := by
  rw [expIntegralEin_sub_expIntegralEin, ← intervalIntegral.integral_div, sinhIntegral_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [sinh_eq_exp, neg_mul, neg_neg]
  ring

/-- `Shi(z) = −i Si(iz)`. -/
theorem sinhIntegral_eq_neg_I_mul_sinIntegral (z : ℂ) :
    sinhIntegral z = -I * sinIntegral (I * z) := by
  rw [sinIntegral_def, ← intervalIntegral.integral_const_mul, sinhIntegral_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [show I * z * s = z * s * I by ring, Complex.sin_mul_I]
  linear_combination (Complex.sinh (z * s) / s) * I_sq

/-- `Chi(z) = γ + ln z − Cin(iz)`. -/
theorem coshIntegral_eq_cosIntegralCin (z : ℂ) :
    coshIntegral z = Real.eulerMascheroniConstant + log z - cosIntegralCin (I * z) := by
  rw [coshIntegral_def, cosIntegralCin_def, sub_eq_add_neg, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [show I * z * s = z * s * I by ring, Complex.cos_mul_I, ← neg_div, neg_sub]

/-! ### Special values and parity -/

/-- `Si(0) = 0`. -/
@[simp]
theorem sinIntegral_zero : sinIntegral 0 = 0 := by
  simp [sinIntegral_def]

/-- `si(0) = −π/2`. -/
@[simp]
theorem sinIntegralTail_zero : sinIntegralTail 0 = -(π / 2) := by
  rw [sinIntegralTail_def, sinIntegral_zero, zero_sub]

/-- `Cin(0) = 0`. -/
@[simp]
theorem cosIntegralCin_zero : cosIntegralCin 0 = 0 := by
  simp [cosIntegralCin_def]

/-- `Shi(0) = 0`. -/
@[simp]
theorem sinhIntegral_zero : sinhIntegral 0 = 0 := by
  simp [sinhIntegral_def]

/-- `Si` is odd. -/
@[simp]
theorem sinIntegral_neg (z : ℂ) : sinIntegral (-z) = -sinIntegral z := by
  simp only [sinIntegral_def, neg_mul, Complex.sin_neg, neg_div, intervalIntegral.integral_neg]

/-- `Cin` is even. -/
@[simp]
theorem cosIntegralCin_neg (z : ℂ) : cosIntegralCin (-z) = cosIntegralCin z := by
  simp only [cosIntegralCin_def, neg_mul, Complex.cos_neg]

/-- `Shi` is odd. -/
@[simp]
theorem sinhIntegral_neg (z : ℂ) : sinhIntegral (-z) = -sinhIntegral z := by
  simp only [sinhIntegral_def, neg_mul, Complex.sinh_neg, neg_div, intervalIntegral.integral_neg]

/-- `Si` is an odd function. -/
theorem odd_sinIntegral : Function.Odd sinIntegral :=
  sinIntegral_neg

/-- `Cin` is an even function. -/
theorem even_cosIntegralCin : Function.Even cosIntegralCin :=
  cosIntegralCin_neg

/-- `Shi` is an odd function. -/
theorem odd_sinhIntegral : Function.Odd sinhIntegral :=
  sinhIntegral_neg

/-! ### Derivatives -/

/-- The derivative of `z ↦ Ein(cz)` at `z ≠ 0` is `(1 − e^{−cz})/z`. -/
private theorem hasDerivAt_expIntegralEin_const_mul (c : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun z ↦ expIntegralEin (c * z)) ((1 - cexp (-(c * z))) / z) z := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using hasDerivAt_const z (0 : ℂ)
  refine ((hasDerivAt_expIntegralEin (mul_ne_zero hc hz)).comp z
    ((hasDerivAt_id z).const_mul c)).congr_deriv ?_
  field_simp

/-- The derivative of `z ↦ Ein(cz)` at `0` is `c`. -/
private theorem hasDerivAt_expIntegralEin_const_mul_zero (c : ℂ) :
    HasDerivAt (fun z ↦ expIntegralEin (c * z)) c 0 := by
  refine ((mul_zero c ▸ hasDerivAt_expIntegralEin_zero).comp (0 : ℂ)
    ((hasDerivAt_id (0 : ℂ)).const_mul c)).congr_deriv ?_
  rw [one_mul, mul_one]

/-- `Si′(z) = sin z / z` for `z ≠ 0`. -/
theorem hasDerivAt_sinIntegral {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt sinIntegral (Complex.sin z / z) z := by
  rw [show sinIntegral = _ from funext sinIntegral_eq_expIntegralEin]
  convert ((hasDerivAt_expIntegralEin_const_mul I hz).sub
    (hasDerivAt_expIntegralEin_const_mul (-I) hz)).div_const (2 * I) using 1
  simp only [sin_eq_exp, neg_mul, neg_neg]
  ring

/-- `Si′(0) = 1`. -/
theorem hasDerivAt_sinIntegral_zero : HasDerivAt sinIntegral 1 0 := by
  rw [show sinIntegral = _ from funext sinIntegral_eq_expIntegralEin]
  convert ((hasDerivAt_expIntegralEin_const_mul_zero I).sub
    (hasDerivAt_expIntegralEin_const_mul_zero (-I))).div_const (2 * I) using 1
  field_simp
  ring

/-- `Cin′(z) = (1 − cos z)/z` for `z ≠ 0`. -/
theorem hasDerivAt_cosIntegralCin {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt cosIntegralCin ((1 - Complex.cos z) / z) z := by
  rw [show cosIntegralCin = _ from funext cosIntegralCin_eq_expIntegralEin]
  convert ((hasDerivAt_expIntegralEin_const_mul I hz).add
    (hasDerivAt_expIntegralEin_const_mul (-I) hz)).div_const 2 using 1
  simp only [cos_eq_exp, neg_mul, neg_neg]
  ring

/-- `Cin′(0) = 0`. -/
theorem hasDerivAt_cosIntegralCin_zero : HasDerivAt cosIntegralCin 0 0 := by
  rw [show cosIntegralCin = _ from funext cosIntegralCin_eq_expIntegralEin]
  convert ((hasDerivAt_expIntegralEin_const_mul_zero I).add
    (hasDerivAt_expIntegralEin_const_mul_zero (-I))).div_const 2 using 1
  ring

/-- `Shi′(z) = sinh z / z` for `z ≠ 0`. -/
theorem hasDerivAt_sinhIntegral {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt sinhIntegral (Complex.sinh z / z) z := by
  rw [show sinhIntegral = _ from funext sinhIntegral_eq_expIntegralEin]
  have h := ((hasDerivAt_expIntegralEin_const_mul 1 hz).sub
    (hasDerivAt_expIntegralEin_const_mul (-1) hz)).div_const 2
  simp only [one_mul, neg_one_mul] at h
  convert h using 1
  simp only [sinh_eq_exp, neg_neg]
  ring

/-- `Shi′(0) = 1`. -/
theorem hasDerivAt_sinhIntegral_zero : HasDerivAt sinhIntegral 1 0 := by
  rw [show sinhIntegral = _ from funext sinhIntegral_eq_expIntegralEin]
  have h := ((hasDerivAt_expIntegralEin_const_mul_zero 1).sub
    (hasDerivAt_expIntegralEin_const_mul_zero (-1))).div_const 2
  simp only [one_mul, neg_one_mul] at h
  convert h using 1
  norm_num

/-- `Si′(z) = sin z / z` for `z ≠ 0`. -/
@[simp]
theorem deriv_sinIntegral {z : ℂ} (hz : z ≠ 0) : deriv sinIntegral z = Complex.sin z / z :=
  (hasDerivAt_sinIntegral hz).deriv

/-- `Si′(0) = 1`. -/
@[simp]
theorem deriv_sinIntegral_zero : deriv sinIntegral 0 = 1 :=
  hasDerivAt_sinIntegral_zero.deriv

/-- `Cin′(z) = (1 − cos z)/z` for `z ≠ 0`. -/
@[simp]
theorem deriv_cosIntegralCin {z : ℂ} (hz : z ≠ 0) :
    deriv cosIntegralCin z = (1 - Complex.cos z) / z :=
  (hasDerivAt_cosIntegralCin hz).deriv

/-- `Cin′(0) = 0`. -/
@[simp]
theorem deriv_cosIntegralCin_zero : deriv cosIntegralCin 0 = 0 :=
  hasDerivAt_cosIntegralCin_zero.deriv

/-- `Shi′(z) = sinh z / z` for `z ≠ 0`. -/
@[simp]
theorem deriv_sinhIntegral {z : ℂ} (hz : z ≠ 0) : deriv sinhIntegral z = Complex.sinh z / z :=
  (hasDerivAt_sinhIntegral hz).deriv

/-- `Shi′(0) = 1`. -/
@[simp]
theorem deriv_sinhIntegral_zero : deriv sinhIntegral 0 = 1 :=
  hasDerivAt_sinhIntegral_zero.deriv

/-- `Si` is entire. -/
@[fun_prop]
theorem differentiable_sinIntegral : Differentiable ℂ sinIntegral := by
  have := differentiable_expIntegralEin
  rw [show sinIntegral = _ from funext sinIntegral_eq_expIntegralEin]
  fun_prop

/-- `Cin` is entire. -/
@[fun_prop]
theorem differentiable_cosIntegralCin : Differentiable ℂ cosIntegralCin := by
  have := differentiable_expIntegralEin
  rw [show cosIntegralCin = _ from funext cosIntegralCin_eq_expIntegralEin]
  fun_prop

/-- `Shi` is entire. -/
@[fun_prop]
theorem differentiable_sinhIntegral : Differentiable ℂ sinhIntegral := by
  have := differentiable_expIntegralEin
  rw [show sinhIntegral = _ from funext sinhIntegral_eq_expIntegralEin]
  fun_prop

/-- `si′(z) = sin z / z` for `z ≠ 0`. -/
theorem hasDerivAt_sinIntegralTail {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt sinIntegralTail (Complex.sin z / z) z := by
  rw [show sinIntegralTail = _ from funext sinIntegralTail_def]
  exact (hasDerivAt_sinIntegral hz).sub_const _

/-- `si′(0) = 1`. -/
theorem hasDerivAt_sinIntegralTail_zero : HasDerivAt sinIntegralTail 1 0 := by
  rw [show sinIntegralTail = _ from funext sinIntegralTail_def]
  exact hasDerivAt_sinIntegral_zero.sub_const _

/-- `si′(z) = sin z / z` for `z ≠ 0`. -/
@[simp]
theorem deriv_sinIntegralTail {z : ℂ} (hz : z ≠ 0) :
    deriv sinIntegralTail z = Complex.sin z / z :=
  (hasDerivAt_sinIntegralTail hz).deriv

/-- `si′(0) = 1`. -/
@[simp]
theorem deriv_sinIntegralTail_zero : deriv sinIntegralTail 0 = 1 :=
  hasDerivAt_sinIntegralTail_zero.deriv

/-- `si` is entire. -/
@[fun_prop]
theorem differentiable_sinIntegralTail : Differentiable ℂ sinIntegralTail := by
  rw [show sinIntegralTail = _ from funext sinIntegralTail_def]
  fun_prop

/-- `Ci′(z) = cos z / z` on `slitPlane`. -/
theorem hasDerivAt_cosIntegral {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt cosIntegral (Complex.cos z / z) z := by
  have hz0 := slitPlane_ne_zero hz
  rw [show cosIntegral = _ from funext cosIntegral_def]
  convert (((hasDerivAt_cosIntegralCin hz0).neg.add (hasDerivAt_log hz)).add_const
    (Real.eulerMascheroniConstant : ℂ)) using 1
  field_simp
  ring

/-- `Chi′(z) = cosh z / z` on `slitPlane`. -/
theorem hasDerivAt_coshIntegral {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt coshIntegral (Complex.cosh z / z) z := by
  have hz0 := slitPlane_ne_zero hz
  rw [show coshIntegral = _ from funext coshIntegral_eq_cosIntegralCin]
  have h := (hasDerivAt_cosIntegralCin (mul_ne_zero I_ne_zero hz0)).comp z
    ((hasDerivAt_id z).const_mul I)
  refine (((hasDerivAt_log hz).const_add (Real.eulerMascheroniConstant : ℂ)).sub h).congr_deriv ?_
  rw [show I * z = z * I by ring, Complex.cos_mul_I]
  field_simp
  ring

/-- `Ci′(z) = cos z / z` on `slitPlane`. -/
@[simp]
theorem deriv_cosIntegral {z : ℂ} (hz : z ∈ slitPlane) : deriv cosIntegral z = Complex.cos z / z :=
  (hasDerivAt_cosIntegral hz).deriv

/-- `Chi′(z) = cosh z / z` on `slitPlane`. -/
@[simp]
theorem deriv_coshIntegral {z : ℂ} (hz : z ∈ slitPlane) :
    deriv coshIntegral z = Complex.cosh z / z :=
  (hasDerivAt_coshIntegral hz).deriv

/-- `Ci` is holomorphic on `slitPlane`. -/
theorem differentiableOn_cosIntegral : DifferentiableOn ℂ cosIntegral slitPlane :=
  fun _ hz ↦ (hasDerivAt_cosIntegral hz).differentiableAt.differentiableWithinAt

/-- `Chi` is holomorphic on `slitPlane`. -/
theorem differentiableOn_coshIntegral : DifferentiableOn ℂ coshIntegral slitPlane :=
  fun _ hz ↦ (hasDerivAt_coshIntegral hz).differentiableAt.differentiableWithinAt

/-! ### Crossing the negative real axis -/

/-- **DLMF 6.4.4**, lower sign, with principal values: `Ci(−z) = Ci(z) − πi` when `Im z > 0`, and
also on the negative real axis. -/
theorem cosIntegral_neg_eq_sub_pi_mul_I {z : ℂ} (hz : 0 < z.im ∨ z.im = 0 ∧ z.re < 0) :
    cosIntegral (-z) = cosIntegral z - π * I := by
  rw [cosIntegral_def, cosIntegral_def, cosIntegralCin_neg, log_neg_eq_log_sub_pi_mul_I_iff.2 hz]
  ring

/-- **DLMF 6.4.4**, upper sign, with principal values: `Ci(−z) = Ci(z) + πi` when `Im z < 0`, and
also on the positive real axis. -/
theorem cosIntegral_neg_eq_add_pi_mul_I {z : ℂ} (hz : z.im < 0 ∨ z.im = 0 ∧ 0 < z.re) :
    cosIntegral (-z) = cosIntegral z + π * I := by
  have h := cosIntegral_neg_eq_sub_pi_mul_I (z := -z) (by simpa using hz)
  rw [neg_neg] at h
  rw [h]
  ring

/-- **DLMF 6.4.5**, lower sign, with principal values: `Chi(−z) = Chi(z) − πi` when `Im z > 0`,
and also on the negative real axis. -/
theorem coshIntegral_neg_eq_sub_pi_mul_I {z : ℂ} (hz : 0 < z.im ∨ z.im = 0 ∧ z.re < 0) :
    coshIntegral (-z) = coshIntegral z - π * I := by
  rw [coshIntegral_eq_cosIntegralCin, coshIntegral_eq_cosIntegralCin, mul_neg,
    cosIntegralCin_neg, log_neg_eq_log_sub_pi_mul_I_iff.2 hz]
  ring

/-- **DLMF 6.4.5**, upper sign, with principal values: `Chi(−z) = Chi(z) + πi` when `Im z < 0`,
and also on the positive real axis. -/
theorem coshIntegral_neg_eq_add_pi_mul_I {z : ℂ} (hz : z.im < 0 ∨ z.im = 0 ∧ 0 < z.re) :
    coshIntegral (-z) = coshIntegral z + π * I := by
  have h := coshIntegral_neg_eq_sub_pi_mul_I (z := -z) (by simpa using hz)
  rw [neg_neg] at h
  rw [h]
  ring

/-! ### Conjugation and real arguments -/

/-- `Si(conj z)` is the conjugate of `Si(z)`. -/
theorem sinIntegral_conj (z : ℂ) : sinIntegral (conj z) = conj (sinIntegral z) := by
  simp only [sinIntegral_def, intervalIntegral.integral_of_le zero_le_one, ← integral_conj,
    map_div₀, ← Complex.sin_conj, map_mul, Complex.conj_ofReal]

/-- `si(conj z)` is the conjugate of `si(z)`. -/
theorem sinIntegralTail_conj (z : ℂ) : sinIntegralTail (conj z) = conj (sinIntegralTail z) := by
  simp only [sinIntegralTail_def, sinIntegral_conj, map_sub, map_div₀, Complex.conj_ofReal,
    map_ofNat]

/-- `Cin(conj z)` is the conjugate of `Cin(z)`. -/
theorem cosIntegralCin_conj (z : ℂ) : cosIntegralCin (conj z) = conj (cosIntegralCin z) := by
  simp only [cosIntegralCin_def, intervalIntegral.integral_of_le zero_le_one, ← integral_conj,
    map_div₀, map_sub, map_one, ← Complex.cos_conj, map_mul, Complex.conj_ofReal]

/-- `Shi(conj z)` is the conjugate of `Shi(z)`. -/
theorem sinhIntegral_conj (z : ℂ) : sinhIntegral (conj z) = conj (sinhIntegral z) := by
  simp only [sinhIntegral_def, intervalIntegral.integral_of_le zero_le_one, ← integral_conj,
    map_div₀, ← Complex.sinh_conj, map_mul, Complex.conj_ofReal]

/-- `Ci(conj z)` is the conjugate of `Ci(z)` off the negative real axis. -/
theorem cosIntegral_conj {z : ℂ} (hz : z.arg ≠ π) :
    cosIntegral (conj z) = conj (cosIntegral z) := by
  simp only [cosIntegral_def, cosIntegralCin_conj, log_conj z hz, map_add, map_neg,
    Complex.conj_ofReal]

/-- `Chi(conj z)` is the conjugate of `Chi(z)` off the negative real axis. -/
theorem coshIntegral_conj {z : ℂ} (hz : z.arg ≠ π) :
    coshIntegral (conj z) = conj (coshIntegral z) := by
  have hI : I * conj z = -conj (I * z) := by
    rw [map_mul, conj_I]
    ring
  simp only [coshIntegral_eq_cosIntegralCin, hI, cosIntegralCin_neg, cosIntegralCin_conj,
    log_conj z hz, map_sub, map_add, Complex.conj_ofReal]

/-- `Si` is real on the real axis. -/
@[simp]
theorem sinIntegral_ofReal_im (x : ℝ) : (sinIntegral x).im = 0 :=
  conj_eq_iff_im.1 (by rw [← sinIntegral_conj, conj_ofReal])

/-- `Cin` is real on the real axis. -/
@[simp]
theorem cosIntegralCin_ofReal_im (x : ℝ) : (cosIntegralCin x).im = 0 :=
  conj_eq_iff_im.1 (by rw [← cosIntegralCin_conj, conj_ofReal])

/-- `Shi` is real on the real axis. -/
@[simp]
theorem sinhIntegral_ofReal_im (x : ℝ) : (sinhIntegral x).im = 0 :=
  conj_eq_iff_im.1 (by rw [← sinhIntegral_conj, conj_ofReal])

/-- `Ci` is real on `[0, ∞)`; at `0` it takes the junk value `γ`. -/
theorem cosIntegral_ofReal_im {x : ℝ} (hx : 0 ≤ x) : (cosIntegral x).im = 0 := by
  have hx' : (x : ℂ).arg ≠ π := by
    rw [arg_ofReal_of_nonneg hx]
    exact Real.pi_pos.ne
  exact conj_eq_iff_im.1 (by rw [← cosIntegral_conj hx', conj_ofReal])

/-- `Chi` is real on `[0, ∞)`; at `0` it takes the junk value `γ`. -/
theorem coshIntegral_ofReal_im {x : ℝ} (hx : 0 ≤ x) : (coshIntegral x).im = 0 := by
  have hx' : (x : ℂ).arg ≠ π := by
    rw [arg_ofReal_of_nonneg hx]
    exact Real.pi_pos.ne
  exact conj_eq_iff_im.1 (by rw [← coshIntegral_conj hx', conj_ofReal])

/-- On the real axis `Si` is Tau Ceti's real sine integral `Real.sineIntegral`. -/
@[simp, norm_cast]
theorem ofReal_sineIntegral (x : ℝ) : ((Real.sineIntegral x : ℝ) : ℂ) = sinIntegral x := by
  symm
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h := intervalIntegral.integral_comp_mul_left Real.sinc (c := x) (a := 0) (b := 1) hx
  rw [mul_zero, mul_one, Real.integral_sinc_eq_sub, Real.sineIntegral_zero, sub_zero,
    smul_eq_mul] at h
  have hSi : Real.sineIntegral x = ∫ s in (0 : ℝ)..1, x * Real.sinc (x * s) := by
    rw [intervalIntegral.integral_const_mul, h, mul_inv_cancel_left₀ hx]
  rw [hSi, ← intervalIntegral.integral_ofReal, sinIntegral_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume 0] with s hs _
  rw [Real.sinc_of_ne_zero (mul_ne_zero hx hs)]
  push_cast
  field_simp

/-! ### Logarithmic coordinates -/

/-- `Ci(e^w) = −Cin(e^w) + w + γ` for `−π < Im w ≤ π`. The right-hand side, which is entire in
`w`, continues `Ci` to the logarithmic plane; there DLMF 6.4.4 says that it changes by `±πi`
under `w ↦ w ± πi`, because `Cin` is even. -/
theorem cosIntegral_exp {w : ℂ} (hw₁ : -π < w.im) (hw₂ : w.im ≤ π) :
    cosIntegral (cexp w) = -cosIntegralCin (cexp w) + w + Real.eulerMascheroniConstant := by
  rw [cosIntegral_def, log_exp hw₁ hw₂]

/-- `Chi(e^w) = γ + w − Cin(i e^w)` for `−π < Im w ≤ π`, the continuation of `Chi` to the
logarithmic plane, as for `TauCeti.cosIntegral_exp`. -/
theorem coshIntegral_exp {w : ℂ} (hw₁ : -π < w.im) (hw₂ : w.im ≤ π) :
    coshIntegral (cexp w) =
      Real.eulerMascheroniConstant + w - cosIntegralCin (I * cexp w) := by
  rw [coshIntegral_eq_cosIntegralCin, log_exp hw₁ hw₂]

/-! ### The exponential integral forms in the right half-plane -/

/-- DLMF 6.2.4 at `iz` for `Re z > 0`: `E₁(iz) = Ein(iz) − ln z − πi/2 − γ`. -/
private theorem expIntegralE_one_I_mul {z : ℂ} (hz : 0 < z.re) :
    expIntegralE 1 (I * z) =
      expIntegralEin (I * z) - log z - π / 2 * I - Real.eulerMascheroniConstant := by
  have hz0 : z ≠ 0 := fun h ↦ hz.ne' (by rw [h, zero_re])
  have harg := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
  rw [expIntegralE_one (mem_slitPlane_iff.2 (Or.inr (by simp [hz.ne']))),
    log_mul I_ne_zero hz0 ⟨by linarith [arg_I, Real.pi_pos], by linarith [arg_I]⟩, log_I]
  ring

/-- DLMF 6.2.4 at `−iz` for `Re z > 0`: `E₁(−iz) = Ein(−iz) − ln z + πi/2 − γ`. -/
private theorem expIntegralE_one_neg_I_mul {z : ℂ} (hz : 0 < z.re) :
    expIntegralE 1 (-I * z) =
      expIntegralEin (-I * z) - log z + π / 2 * I - Real.eulerMascheroniConstant := by
  have hz0 : z ≠ 0 := fun h ↦ hz.ne' (by rw [h, zero_re])
  have harg := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
  rw [expIntegralE_one (mem_slitPlane_iff.2 (Or.inr (by simp [hz.ne']))),
    log_mul (neg_ne_zero.2 I_ne_zero) hz0 ⟨by linarith [arg_neg_I],
      by linarith [arg_neg_I, Real.pi_pos]⟩, log_neg_I]
  ring

/-- **DLMF 6.5.5**: `Si(z) = (i/2)(E₁(−iz) − E₁(iz)) + π/2` for `Re z > 0`. -/
theorem sinIntegral_eq_expIntegralE {z : ℂ} (hz : 0 < z.re) :
    sinIntegral z = I / 2 * (expIntegralE 1 (-I * z) - expIntegralE 1 (I * z)) + π / 2 := by
  rw [expIntegralE_one_I_mul hz, expIntegralE_one_neg_I_mul hz, sinIntegral_eq_expIntegralEin,
    mul_comm (2 : ℂ) I, ← div_div, div_I]
  linear_combination (-(π : ℂ) / 2) * I_sq

/-- **DLMF 6.5.6**: `Ci(z) = −(E₁(iz) + E₁(−iz))/2` for `Re z > 0`. -/
theorem cosIntegral_eq_expIntegralE {z : ℂ} (hz : 0 < z.re) :
    cosIntegral z = -(expIntegralE 1 (I * z) + expIntegralE 1 (-I * z)) / 2 := by
  rw [expIntegralE_one_I_mul hz, expIntegralE_one_neg_I_mul hz, cosIntegral_def,
    cosIntegralCin_eq_expIntegralEin]
  ring

/-- `Chi(z) = Ci(iz) − πi/2` for `z ≠ 0` with `arg z ≤ π/2`, where `ln(iz) = ln z + πi/2`; on
the positive real axis this is DLMF 6.5.4. -/
theorem coshIntegral_eq_cosIntegral_I_mul {z : ℂ} (hz : z ≠ 0) (harg : z.arg ≤ π / 2) :
    coshIntegral z = cosIntegral (I * z) - π / 2 * I := by
  rw [coshIntegral_eq_cosIntegralCin, cosIntegral_def,
    log_mul I_ne_zero hz ⟨by linarith [arg_I, neg_pi_lt_arg z, Real.pi_pos], by linarith [arg_I]⟩,
    log_I]
  ring

/-! ### Limits at `+∞` and the ray integral -/

/-- `‖E₁(±iw)‖ ≤ e^{|Im w|}/Re w` for `Re w > 0`. -/
private theorem norm_expIntegralE_one_I_mul_le {c w : ℂ} (hc : c = I ∨ c = -I) (hw : 0 < w.re) :
    ‖expIntegralE 1 (c * w)‖ ≤ Real.exp |w.im| / w.re := by
  have him : |(c * w).im| = w.re := by rcases hc with rfl | rfl <;> simp [abs_of_pos hw]
  have hre : -(c * w).re ≤ |w.im| := by
    rcases hc with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
  have h := norm_expIntegralE_one_le (z := c * w) (by rw [← abs_ne_zero, him]; exact hw.ne')
  rw [him] at h
  exact h.trans (by gcongr)

/-- `E₁(±i(z + R)) → 0` as `R → +∞`. -/
private theorem tendsto_expIntegralE_one_I_mul_add_atTop {c : ℂ} (hc : c = I ∨ c = -I) (z : ℂ) :
    Tendsto (fun R : ℝ ↦ expIntegralE 1 (c * (z + R))) atTop (𝓝 0) := by
  have hden : Tendsto (fun R : ℝ ↦ z.re + R) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := Real.exp |z.im|)).div_atTop hden)
  filter_upwards [eventually_lt_re_add_ofReal z 0] with R hw
  simpa using norm_expIntegralE_one_I_mul_le hc hw

/-- `si(z + R) → 0` as `R → +∞`, for every `z`. -/
theorem tendsto_sinIntegralTail_add_atTop (z : ℂ) :
    Tendsto (fun R : ℝ ↦ sinIntegralTail (z + R)) atTop (𝓝 0) := by
  have h := ((tendsto_expIntegralE_one_I_mul_add_atTop (Or.inr rfl) z).sub
    (tendsto_expIntegralE_one_I_mul_add_atTop (Or.inl rfl) z)).const_mul (I / 2)
  rw [sub_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_lt_re_add_ofReal z 0] with R hw
  rw [sinIntegralTail_def, sinIntegral_eq_expIntegralE hw]
  ring

/-- `Ci(z + R) → 0` as `R → +∞`, for every `z`. -/
theorem tendsto_cosIntegral_add_atTop (z : ℂ) :
    Tendsto (fun R : ℝ ↦ cosIntegral (z + R)) atTop (𝓝 0) := by
  have h := ((tendsto_expIntegralE_one_I_mul_add_atTop (Or.inl rfl) z).add
    (tendsto_expIntegralE_one_I_mul_add_atTop (Or.inr rfl) z)).neg.div_const 2
  rw [add_zero, neg_zero, zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_lt_re_add_ofReal z 0] with R hw
  rw [cosIntegral_eq_expIntegralE hw]

/-- `si(x) → 0` as `x → +∞` along the real axis. -/
theorem tendsto_sinIntegralTail_atTop :
    Tendsto (fun x : ℝ ↦ sinIntegralTail x) atTop (𝓝 0) := by
  simpa using tendsto_sinIntegralTail_add_atTop 0

/-- `Si(x) → π/2` as `x → +∞` along the real axis (DLMF 6.2.14). -/
theorem tendsto_sinIntegral_atTop :
    Tendsto (fun x : ℝ ↦ sinIntegral x) atTop (𝓝 (π / 2 : ℂ)) := by
  simpa [sinIntegralTail_def] using tendsto_sinIntegralTail_atTop.add_const (π / 2 : ℂ)

/-- `Ci(x) → 0` as `x → +∞` along the real axis. With `Cin(x) − ln x − γ = −Ci(x)`, this fixes
the sign of `Cin` in DLMF 6.2.13. -/
theorem tendsto_cosIntegral_atTop :
    Tendsto (fun x : ℝ ↦ cosIntegral x) atTop (𝓝 0) := by
  simpa using tendsto_cosIntegral_add_atTop 0

/-- `dslope sin 0 w = sin w / w` for `w ≠ 0`. -/
private theorem dslope_sin_zero_of_ne {w : ℂ} (hw : w ≠ 0) :
    dslope Complex.sin 0 w = Complex.sin w / w := by
  rw [dslope_of_ne _ hw, slope_def_field, Complex.sin_zero, sub_zero, sub_zero]

/-- `Si′(w) = dslope sin 0 w` for every `w`: the derivative of `Si` is the continuous extension of
`sin w / w` across `w = 0`. -/
private theorem hasDerivAt_sinIntegral_dslope (w : ℂ) :
    HasDerivAt sinIntegral (dslope Complex.sin 0 w) w := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [dslope_same, Complex.deriv_sin, Complex.cos_zero]
    exact hasDerivAt_sinIntegral_zero
  · rw [dslope_sin_zero_of_ne hw]
    exact hasDerivAt_sinIntegral hw

/-- **DLMF 6.2.11**: `si(z) = −∫_z^∞ sin t / t dt`, the integral taken along the horizontal ray
`z + t`, `t ≥ 0`, as an improper integral. DLMF's restriction `|ph z| < π` is not needed for this
path: when the ray passes through `0`, the integrand has a removable singularity there. -/
theorem tendsto_integral_sin_div_neg_sinIntegralTail (z : ℂ) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, Complex.sin (z + t) / (z + t)) atTop
      (𝓝 (-sinIntegralTail z)) := by
  have h := (tendsto_sinIntegralTail_add_atTop z).sub_const (sinIntegralTail z)
  rw [zero_sub] at h
  refine h.congr fun R ↦ ?_
  have hcont : Continuous (dslope Complex.sin 0) := continuousOn_univ.1
    ((continuousOn_dslope univ_mem).2 ⟨Complex.continuous_sin.continuousOn,
      Complex.differentiableAt_sin⟩)
  have heq : ∫ t in (0 : ℝ)..R, Complex.sin (z + t) / (z + t) =
      ∫ t in (0 : ℝ)..R, dslope Complex.sin 0 (z + t) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (-z.re)] with t ht _
    have hne : z + t ≠ 0 := fun h0 ↦ ht (by
      have := congrArg re h0
      rw [add_re, ofReal_re, zero_re] at this
      linarith)
    rw [dslope_sin_zero_of_ne hne]
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ sinIntegral (z + t))
    (fun t _ ↦ ((hasDerivAt_sinIntegral_dslope _).comp_const_add z t).comp_ofReal)
    ((hcont.comp (by fun_prop)).intervalIntegrable _ _),
    sinIntegralTail_def, sinIntegralTail_def, ofReal_zero, add_zero]
  ring

end TauCeti
