/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Ein
public import TauCeti.Analysis.SpecialFunctions.SineIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Inner
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Sine and cosine integrals

The sine, cosine and hyperbolic sine and cosine integrals of DLMF §6.2(ii):

* `Si(z) = ∫₀^z sin t / t dt`, `Cin(z) = ∫₀^z (1 − cos t)/t dt` and `Shi(z) = ∫₀^z sinh t / t dt`,
  entire functions, written as integrals over `s ∈ [0, 1]` along the segment from `0` to `z`,
  like `TauCeti.expIntegralEin`; `Si` and `Shi` are odd and `Cin` is even;
* the tail `si(z) = Si(z) − π/2` (DLMF 6.2.10);
* `Ci(z) = −Cin(z) + ln z + γ` (DLMF 6.2.13) and `Chi(z) = γ + ln z + ∫₀^z (cosh t − 1)/t dt`
  (DLMF 6.2.16), with the principal logarithm and Euler's constant `γ`. They are holomorphic on
  `slitPlane`; at `z = 0` they take the junk value `γ`, and on the negative real axis their
  values are the limits from above.

On the real axis `Si` is Tau Ceti's real sine integral `Real.sineIntegral`.

All three entire functions are combinations of `Ein(±z)` and `Ein(±iz)`; in particular `Ein(iz)
= Cin(z) + i Si(z)`. Their derivatives follow from those of `Ein`; parity and conjugation
symmetry follow directly from the defining integrals. The limit `Si(x) → π/2` (DLMF 6.2.14) is
the Dirichlet integral; along every horizontal ray `Si(z + t) − Si(t) → 0` by the mean value
inequality, which gives DLMF 6.2.11 as an improper integral. The limit `Ci(x) → 0` follows from
`Ci(x) − i si(x) = −E₁(ix)` and the bound `‖E₁(z)‖ ≤ 1/‖z‖` on the closed right half-plane.

## Main definitions

* `TauCeti.sinIntegral`, `TauCeti.sinIntegralTail`: `Si(z)` (DLMF 6.2.9) and `si(z)` (DLMF 6.2.10).
* `TauCeti.cosIntegralCin`, `TauCeti.cosIntegral`: `Cin(z)` (DLMF 6.2.12) and `Ci(z)`
  (DLMF 6.2.13).
* `TauCeti.sinhIntegral`, `TauCeti.coshIntegral`: `Shi(z)` (DLMF 6.2.15) and `Chi(z)`
  (DLMF 6.2.16).

## Main results

* `TauCeti.expIntegralEin_I_mul`: `Ein(iz) = Cin(z) + i Si(z)`, with
  `TauCeti.sinIntegral_eq_expIntegralEin`, `TauCeti.cosIntegralCin_eq_expIntegralEin`,
  `TauCeti.sinhIntegral_eq_expIntegralEin`, `TauCeti.coshIntegral_eq_cosIntegralCin` and
  `TauCeti.sinhIntegral_eq_neg_I_mul_sinIntegral` (`Shi(z) = −i Si(iz)`).
* `TauCeti.differentiable_sinIntegral`, `TauCeti.differentiable_cosIntegralCin`,
  `TauCeti.differentiable_sinhIntegral`: `Si`, `Cin` and `Shi` are entire, with derivatives
  `sin z / z`, `(1 − cos z)/z` and `sinh z / z` for `z ≠ 0` (`TauCeti.hasDerivAt_sinIntegral` and
  its companions) and `1`, `0`, `1` at `0` (for `Cin` the junk value `0/0 = 0` is the derivative).
* `TauCeti.hasDerivAt_cosIntegral`, `TauCeti.hasDerivAt_coshIntegral`: `Ci′(z) = cos z / z` and
  `Chi′(z) = cosh z / z` on `slitPlane`.
* `TauCeti.sinIntegral_conj` and its companions: `Si`, `Cin`, `Shi` commute with conjugation,
  and `Ci`, `Chi` do so on `slitPlane`; all five are real on the closed positive real axis, and
  `TauCeti.sinIntegral_ofReal`: `Si(x) = Real.sineIntegral x`.
* `TauCeti.tendsto_sinIntegral_ofReal_atTop`, `TauCeti.tendsto_cosIntegral_ofReal_atTop`:
  `Si(x) → π/2` and `Ci(x) → 0` as `x → +∞` (DLMF 6.2.14).
* `TauCeti.tendsto_integral_sin_div_add_atTop`: DLMF 6.2.11, `si(z) = −∫_z^∞ sin t / t dt`
  along the horizontal ray from `z`, as an improper integral.
* `TauCeti.cosIntegral_continuation_add_pi_mul_I`,
  `TauCeti.cosIntegral_continuation_sub_pi_mul_I` and their `coshIntegral` companions:
  DLMF 6.4.4–6.4.5 in logarithmic coordinates, where `Ci(e^w) = −Cin(e^w) + w + γ` and
  `Chi(e^w) = γ + w − Cin(i e^w)` (`TauCeti.cosIntegral_exp`, `TauCeti.coshIntegral_exp`), and
  `TauCeti.cosIntegral_neg_eq_sub_pi_mul_I` and its companions on the principal branch:
  `Ci(−z) = Ci(z) ∓ πi` and `Chi(−z) = Chi(z) ∓ πi` when `ph(−z) = ph z ∓ π`.
* `TauCeti.coshIntegral_eq_cosIntegral_I_mul`: `Chi(z) = Ci(iz) − πi/2` for `z ≠ 0` with
  `ph z ≤ π/2` (DLMF 6.5.4).
* `TauCeti.norm_expIntegralE_one_le`: `‖E₁(z)‖ ≤ 1/‖z‖` for `Re z ≥ 0`.

## References

* NIST *Digital Library of Mathematical Functions*, §6.2(ii), §6.4 and §6.5,
  <https://dlmf.nist.gov/6.2>.
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Ch. 2, §§3.3–3.4,
  pp. 41–42.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover, 1972, (3.3.1)–(3.3.2),
  pp. 33–35.

The statements follow B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/ExpIntegrals/Basic/Functions.lean`, `DLMF/ExpIntegrals/Basic/Properties.lean`,
`DLMF/ExpIntegrals/AnalyticProperties.lean` and `DLMF/ExpIntegrals/Continuation.lean`; there the
entire functions are defined by their power series, and the proofs here are for the integral
definitions.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate

namespace TauCeti

/-! ### Definitions -/

/-- The sine integral `Si(z) = ∫₀^z sin t / t dt` (DLMF 6.2.9), an entire function. The integral
is taken along the segment from `0` to `z`, written with the parameter `s ∈ [0, 1]`. -/
def sinIntegral (z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, Complex.sin (z * s) / s

/-- The defining formula DLMF 6.2.9. -/
theorem sinIntegral_def (z : ℂ) :
    sinIntegral z = ∫ s in (0 : ℝ)..1, Complex.sin (z * s) / s := (rfl)

/-- The tail sine integral `si(z) = Si(z) − π/2` (DLMF 6.2.10), an entire function. -/
def sinIntegralTail (z : ℂ) : ℂ :=
  sinIntegral z - π / 2

/-- The defining formula DLMF 6.2.10. -/
theorem sinIntegralTail_def (z : ℂ) : sinIntegralTail z = sinIntegral z - π / 2 := (rfl)

/-- The complementary cosine integral `Cin(z) = ∫₀^z (1 − cos t)/t dt` (DLMF 6.2.12), an entire
function, written as an integral over `s ∈ [0, 1]` along the segment from `0` to `z`. -/
def cosIntegralCin (z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, (1 - Complex.cos (z * s)) / s

/-- The defining formula DLMF 6.2.12. -/
theorem cosIntegralCin_def (z : ℂ) :
    cosIntegralCin z = ∫ s in (0 : ℝ)..1, (1 - Complex.cos (z * s)) / s := (rfl)

/-- The cosine integral `Ci(z) = −Cin(z) + ln z + γ` (DLMF 6.2.13), with the principal
logarithm. It is holomorphic on `slitPlane`; at `z = 0` it takes the junk value `γ`, and on the
negative real axis it is the limit from above. -/
def cosIntegral (z : ℂ) : ℂ :=
  -cosIntegralCin z + log z + Real.eulerMascheroniConstant

/-- The defining formula DLMF 6.2.13. -/
theorem cosIntegral_def (z : ℂ) :
    cosIntegral z = -cosIntegralCin z + log z + Real.eulerMascheroniConstant := (rfl)

/-- The hyperbolic sine integral `Shi(z) = ∫₀^z sinh t / t dt` (DLMF 6.2.15), an entire function,
written as an integral over `s ∈ [0, 1]` along the segment from `0` to `z`. -/
def sinhIntegral (z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, Complex.sinh (z * s) / s

/-- The defining formula DLMF 6.2.15. -/
theorem sinhIntegral_def (z : ℂ) :
    sinhIntegral z = ∫ s in (0 : ℝ)..1, Complex.sinh (z * s) / s := (rfl)

/-- The hyperbolic cosine integral `Chi(z) = γ + ln z + ∫₀^z (cosh t − 1)/t dt` (DLMF 6.2.16),
with the principal logarithm. It is holomorphic on `slitPlane`; at `z = 0` it takes the junk
value `γ`. -/
def coshIntegral (z : ℂ) : ℂ :=
  Real.eulerMascheroniConstant + log z + ∫ s in (0 : ℝ)..1, (Complex.cosh (z * s) - 1) / s

/-- The defining formula DLMF 6.2.16. -/
theorem coshIntegral_def (z : ℂ) :
    coshIntegral z = Real.eulerMascheroniConstant + log z +
      ∫ s in (0 : ℝ)..1, (Complex.cosh (z * s) - 1) / s := (rfl)

/-! ### Representations through `Ein` -/

/-- `sin w` through the `Ein` integrand `1 − e^{−u}` at `u = ±iw`. -/
private theorem sin_eq_one_sub_exp (w : ℂ) :
    Complex.sin w = ((1 - cexp (-(I * w))) - (1 - cexp (-(-I * w)))) / (2 * I) := by
  have h2 : Complex.sin w = (cexp (-w * I) - cexp (w * I)) * I / 2 := by
    linear_combination Complex.two_sin w / 2
  rw [h2, show -(I * w) = -w * I by ring, show -(-I * w) = w * I by ring]
  generalize cexp (-w * I) = A
  generalize cexp (w * I) = B
  field_simp
  linear_combination (A - B) * I_sq

/-- `1 − cos w` through the `Ein` integrand `1 − e^{−u}` at `u = ±iw`. -/
private theorem one_sub_cos_eq_one_sub_exp (w : ℂ) :
    1 - Complex.cos w = ((1 - cexp (-(I * w))) + (1 - cexp (-(-I * w)))) / 2 := by
  rw [show -(I * w) = -w * I by ring, show -(-I * w) = w * I by ring]
  linear_combination -Complex.two_cos w / 2

/-- `sinh w` through the `Ein` integrand `1 − e^{−u}` at `u = ±w`. -/
private theorem sinh_eq_one_sub_exp (w : ℂ) :
    Complex.sinh w = ((1 - cexp (-w)) - (1 - cexp (-(-w)))) / 2 := by
  rw [neg_neg]
  linear_combination Complex.two_sinh w / 2

/-- `cosh w − 1` through the `Ein` integrand `1 − e^{−u}` at `u = ±w`. -/
private theorem cosh_sub_one_eq_one_sub_exp (w : ℂ) :
    Complex.cosh w - 1 = -((1 - cexp (-w)) + (1 - cexp (-(-w)))) / 2 := by
  rw [neg_neg]
  linear_combination Complex.two_cosh w / 2

/-- A linear combination of two `Ein` integrands integrates to the same combination of values of
`Ein`. -/
private theorem integral_add_expIntegralEin (a b c d : ℂ) :
    ∫ s in (0 : ℝ)..1, (c * ((1 - cexp (-(a * s))) / s) + d * ((1 - cexp (-(b * s))) / s)) =
      c * expIntegralEin a + d * expIntegralEin b := by
  rw [intervalIntegral.integral_add ((intervalIntegrable_one_sub_exp_neg_mul_div a).const_mul c)
    ((intervalIntegrable_one_sub_exp_neg_mul_div b).const_mul d),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, expIntegralEin_def,
    expIntegralEin_def]

/-- `Si(z) = (Ein(iz) − Ein(−iz))/(2i)`. -/
theorem sinIntegral_eq_expIntegralEin (z : ℂ) :
    sinIntegral z = (expIntegralEin (I * z) - expIntegralEin (-I * z)) / (2 * I) := by
  have h := integral_add_expIntegralEin (I * z) (-I * z) (2 * I)⁻¹ (-(2 * I)⁻¹)
  refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans (h.trans (by ring))
  simp only [sin_eq_one_sub_exp (z * s), mul_assoc]
  ring

/-- `Cin(z) = (Ein(iz) + Ein(−iz))/2`. -/
theorem cosIntegralCin_eq_expIntegralEin (z : ℂ) :
    cosIntegralCin z = (expIntegralEin (I * z) + expIntegralEin (-I * z)) / 2 := by
  have h := integral_add_expIntegralEin (I * z) (-I * z) 2⁻¹ 2⁻¹
  refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans (h.trans (by ring))
  simp only [one_sub_cos_eq_one_sub_exp (z * s), mul_assoc]
  ring

/-- `Shi(z) = (Ein(z) − Ein(−z))/2`. -/
theorem sinhIntegral_eq_expIntegralEin (z : ℂ) :
    sinhIntegral z = (expIntegralEin z - expIntegralEin (-z)) / 2 := by
  have h := integral_add_expIntegralEin z (-z) 2⁻¹ (-2⁻¹)
  refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans (h.trans (by ring))
  simp only [sinh_eq_one_sub_exp (z * s), neg_mul]
  ring

/-- The integral part of `Chi`: `∫₀^z (cosh t − 1)/t dt = −Cin(iz)`. -/
private theorem integral_cosh_sub_one_div (z : ℂ) :
    ∫ s in (0 : ℝ)..1, (Complex.cosh (z * s) - 1) / s = -cosIntegralCin (I * z) := by
  have h := integral_add_expIntegralEin z (-z) (-2⁻¹) (-2⁻¹)
  simp only [cosIntegralCin_eq_expIntegralEin, neg_mul, I_mul_I_mul, neg_neg]
  refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans (h.trans (by ring))
  simp only [cosh_sub_one_eq_one_sub_exp (z * s), neg_mul]
  ring

/-- `Chi(z) = γ + ln z − Cin(iz)`. -/
theorem coshIntegral_eq_cosIntegralCin (z : ℂ) :
    coshIntegral z = Real.eulerMascheroniConstant + log z - cosIntegralCin (I * z) := by
  rw [coshIntegral_def, integral_cosh_sub_one_div, ← sub_eq_add_neg]

/-- `Ein(iz) = Cin(z) + i Si(z)`. -/
theorem expIntegralEin_I_mul (z : ℂ) :
    expIntegralEin (I * z) = cosIntegralCin z + I * sinIntegral z := by
  rw [cosIntegralCin_eq_expIntegralEin, sinIntegral_eq_expIntegralEin]
  field_simp
  ring

/-- `Shi(z) = −i Si(iz)`. -/
theorem sinhIntegral_eq_neg_I_mul_sinIntegral (z : ℂ) :
    sinhIntegral z = -I * sinIntegral (I * z) := by
  simp only [sinhIntegral_eq_expIntegralEin, sinIntegral_eq_expIntegralEin, neg_mul,
    I_mul_I_mul, neg_neg]
  field_simp
  ring

/-! ### Derivatives -/

/-- `Ein(cz)` has derivative `(1 − e^{−cz})/z` at `z ≠ 0`. -/
private theorem hasDerivAt_expIntegralEin_mul (c : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun z ↦ expIntegralEin (c * z)) ((1 - cexp (-(c * z))) / z) z := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using hasDerivAt_const z (expIntegralEin 0)
  refine ((hasDerivAt_expIntegralEin (mul_ne_zero hc hz)).comp z
    (hasDerivAt_const_mul c)).congr_deriv ?_
  field_simp

/-- `Ein(cz)` has derivative `c` at `0`. -/
private theorem hasDerivAt_expIntegralEin_mul_zero (c : ℂ) :
    HasDerivAt (fun z ↦ expIntegralEin (c * z)) c 0 := by
  have h := hasDerivAt_expIntegralEin_zero
  rw [← mul_zero c] at h
  exact (h.comp (0 : ℂ) (hasDerivAt_const_mul c)).congr_deriv (one_mul c)

/-- `Si′(z) = sin z / z` for `z ≠ 0`. -/
theorem hasDerivAt_sinIntegral {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt sinIntegral (Complex.sin z / z) z := by
  rw [funext sinIntegral_eq_expIntegralEin]
  convert ((hasDerivAt_expIntegralEin_mul I hz).sub
    (hasDerivAt_expIntegralEin_mul (-I) hz)).div_const (2 * I) using 1
  rw [sin_eq_one_sub_exp z]
  ring

/-- `Si′(0) = 1`. -/
theorem hasDerivAt_sinIntegral_zero : HasDerivAt sinIntegral 1 0 := by
  rw [funext sinIntegral_eq_expIntegralEin]
  convert ((hasDerivAt_expIntegralEin_mul_zero I).sub
    (hasDerivAt_expIntegralEin_mul_zero (-I))).div_const (2 * I) using 1
  field_simp
  ring

/-- `Si` is entire. -/
theorem differentiable_sinIntegral : Differentiable ℂ sinIntegral := by
  rw [funext sinIntegral_eq_expIntegralEin]
  exact ((differentiable_expIntegralEin.comp (differentiable_id.const_mul I)).sub
    (differentiable_expIntegralEin.comp (differentiable_id.const_mul (-I)))).div_const _

/-- `Cin′(0) = 0`. -/
private theorem hasDerivAt_cosIntegralCin_zero : HasDerivAt cosIntegralCin 0 0 := by
  rw [funext cosIntegralCin_eq_expIntegralEin]
  convert ((hasDerivAt_expIntegralEin_mul_zero I).add
    (hasDerivAt_expIntegralEin_mul_zero (-I))).div_const 2 using 1
  ring

/-- `Cin′(z) = (1 − cos z)/z`. At `z = 0` the junk value `0/0 = 0` is the true derivative. -/
theorem hasDerivAt_cosIntegralCin (z : ℂ) :
    HasDerivAt cosIntegralCin ((1 - Complex.cos z) / z) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simpa using hasDerivAt_cosIntegralCin_zero
  rw [funext cosIntegralCin_eq_expIntegralEin]
  convert ((hasDerivAt_expIntegralEin_mul I hz).add
    (hasDerivAt_expIntegralEin_mul (-I) hz)).div_const 2 using 1
  rw [one_sub_cos_eq_one_sub_exp z]
  ring

/-- `Cin` is entire. -/
theorem differentiable_cosIntegralCin : Differentiable ℂ cosIntegralCin := by
  rw [funext cosIntegralCin_eq_expIntegralEin]
  exact ((differentiable_expIntegralEin.comp (differentiable_id.const_mul I)).add
    (differentiable_expIntegralEin.comp (differentiable_id.const_mul (-I)))).div_const _

/-- `Shi′(z) = sinh z / z` for `z ≠ 0`. -/
theorem hasDerivAt_sinhIntegral {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt sinhIntegral (Complex.sinh z / z) z := by
  rw [funext sinhIntegral_eq_neg_I_mul_sinIntegral]
  refine (((hasDerivAt_sinIntegral (mul_ne_zero I_ne_zero hz)).comp z
    (hasDerivAt_const_mul I)).const_mul (-I)).congr_deriv ?_
  rw [mul_comm I z, Complex.sin_mul_I]
  field_simp
  linear_combination -Complex.sinh z * I_sq

/-- `Shi′(0) = 1`. -/
theorem hasDerivAt_sinhIntegral_zero : HasDerivAt sinhIntegral 1 0 := by
  rw [funext sinhIntegral_eq_neg_I_mul_sinIntegral]
  have h := hasDerivAt_sinIntegral_zero
  rw [← mul_zero I] at h
  refine ((h.comp (0 : ℂ) (hasDerivAt_const_mul I)).const_mul (-I)).congr_deriv ?_
  rw [one_mul, neg_mul, I_mul_I, neg_neg]

/-- `Shi` is entire. -/
theorem differentiable_sinhIntegral : Differentiable ℂ sinhIntegral := by
  rw [funext sinhIntegral_eq_neg_I_mul_sinIntegral]
  exact (differentiable_sinIntegral.comp (differentiable_id.const_mul I)).const_mul _

/-- `Ci′(z) = cos z / z` on `slitPlane`. -/
theorem hasDerivAt_cosIntegral {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt cosIntegral (Complex.cos z / z) z := by
  have hz0 := slitPlane_ne_zero hz
  rw [funext cosIntegral_def]
  refine (((hasDerivAt_cosIntegralCin z).neg.add (hasDerivAt_log hz)).add_const
    (Real.eulerMascheroniConstant : ℂ)).congr_deriv ?_
  field_simp
  ring

/-- `Chi′(z) = cosh z / z` on `slitPlane`. -/
theorem hasDerivAt_coshIntegral {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt coshIntegral (Complex.cosh z / z) z := by
  have hz0 := slitPlane_ne_zero hz
  rw [funext coshIntegral_eq_cosIntegralCin]
  refine (((hasDerivAt_log hz).const_add (Real.eulerMascheroniConstant : ℂ)).sub
    ((hasDerivAt_cosIntegralCin (I * z)).comp z
      (hasDerivAt_const_mul I))).congr_deriv ?_
  rw [mul_comm I z, Complex.cos_mul_I]
  field_simp
  ring

/-! ### Values at `0`, parity and conjugation -/

/-- `Si(0) = 0`. -/
@[simp]
theorem sinIntegral_zero : sinIntegral 0 = 0 := by
  simp [sinIntegral_def]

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

/-- `Si(conj z)` is the conjugate of `Si(z)`. -/
theorem sinIntegral_conj (z : ℂ) : sinIntegral (conj z) = conj (sinIntegral z) := by
  simp only [sinIntegral_def, intervalIntegral.integral_of_le zero_le_one, ← integral_conj,
    map_div₀, ← Complex.sin_conj, map_mul, Complex.conj_ofReal]

/-- `Cin(conj z)` is the conjugate of `Cin(z)`. -/
theorem cosIntegralCin_conj (z : ℂ) : cosIntegralCin (conj z) = conj (cosIntegralCin z) := by
  simp only [cosIntegralCin_def, intervalIntegral.integral_of_le zero_le_one, ← integral_conj,
    map_div₀, map_sub, map_one, ← Complex.cos_conj, map_mul, Complex.conj_ofReal]

/-- `Shi(conj z)` is the conjugate of `Shi(z)`. -/
theorem sinhIntegral_conj (z : ℂ) : sinhIntegral (conj z) = conj (sinhIntegral z) := by
  simp only [sinhIntegral_def, intervalIntegral.integral_of_le zero_le_one, ← integral_conj,
    map_div₀, ← Complex.sinh_conj, map_mul, Complex.conj_ofReal]

/-- `Ci(conj z)` is the conjugate of `Ci(z)` on `slitPlane`. -/
theorem cosIntegral_conj {z : ℂ} (hz : z ∈ slitPlane) :
    cosIntegral (conj z) = conj (cosIntegral z) := by
  rw [cosIntegral_def, cosIntegral_def, cosIntegralCin_conj,
    Complex.log_conj z (mem_slitPlane_iff_arg.1 hz).1]
  simp only [map_add, map_neg, Complex.conj_ofReal]

/-- `Chi(conj z)` is the conjugate of `Chi(z)` on `slitPlane`. -/
theorem coshIntegral_conj {z : ℂ} (hz : z ∈ slitPlane) :
    coshIntegral (conj z) = conj (coshIntegral z) := by
  have hI : I * conj z = conj (-(I * z)) := by
    rw [map_neg, map_mul, conj_I, neg_mul, neg_neg]
  rw [coshIntegral_eq_cosIntegralCin, coshIntegral_eq_cosIntegralCin, hI, cosIntegralCin_conj,
    cosIntegralCin_neg, Complex.log_conj z (mem_slitPlane_iff_arg.1 hz).1]
  simp only [map_sub, map_add, Complex.conj_ofReal]

/-! ### Real arguments -/

/-- On the real axis `Si` is the real sine integral `Real.sineIntegral`. -/
@[simp, norm_cast]
theorem sinIntegral_ofReal (x : ℝ) : sinIntegral x = Real.sineIntegral x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h := intervalIntegral.integral_comp_mul_left (fun t ↦ Real.sin t / t) hx (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  rw [sinIntegral_def, Real.sineIntegral_eq_integral_sin_div]
  calc ∫ s in (0 : ℝ)..1, Complex.sin (x * s) / s
      = ((∫ s in (0 : ℝ)..1, x * (Real.sin (x * s) / (x * s)) : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rcases eq_or_ne s 0 with rfl | hs
        · simp
        push_cast
        field_simp
    _ = _ := by rw [intervalIntegral.integral_const_mul, h, mul_inv_cancel_left₀ hx]

/-- `Si` is real on the real axis. -/
theorem sinIntegral_ofReal_im (x : ℝ) : (sinIntegral x).im = 0 := by
  rw [sinIntegral_ofReal, Complex.ofReal_im]

/-- `Cin` is real on the real axis. -/
@[simp]
theorem cosIntegralCin_ofReal_im (x : ℝ) : (cosIntegralCin x).im = 0 :=
  Complex.conj_eq_iff_im.1 (by rw [← cosIntegralCin_conj, Complex.conj_ofReal])

/-- `Shi` is real on the real axis. -/
@[simp]
theorem sinhIntegral_ofReal_im (x : ℝ) : (sinhIntegral x).im = 0 :=
  Complex.conj_eq_iff_im.1 (by rw [← sinhIntegral_conj, Complex.conj_ofReal])

/-- `Ci` is real on the closed positive real axis; `Ci(0) = γ` is a junk value. -/
theorem cosIntegral_ofReal_im {x : ℝ} (hx : 0 ≤ x) : (cosIntegral x).im = 0 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [cosIntegral_def]
  exact Complex.conj_eq_iff_im.1 (by
    rw [← cosIntegral_conj (Complex.ofReal_mem_slitPlane.2 hx), Complex.conj_ofReal])

/-- `Chi` is real on the closed positive real axis; `Chi(0) = γ` is a junk value. -/
theorem coshIntegral_ofReal_im {x : ℝ} (hx : 0 ≤ x) : (coshIntegral x).im = 0 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [coshIntegral_eq_cosIntegralCin]
  exact Complex.conj_eq_iff_im.1 (by
    rw [← coshIntegral_conj (Complex.ofReal_mem_slitPlane.2 hx), Complex.conj_ofReal])

/-! ### Limits and the tail integral -/

/-- **DLMF 6.2.14**: `Si(x) → π/2` as `x → +∞` along the real axis. -/
theorem tendsto_sinIntegral_ofReal_atTop :
    Tendsto (fun x : ℝ ↦ sinIntegral x) atTop (𝓝 (π / 2 : ℂ)) := by
  have h := Real.tendsto_sineIntegral_mul_atTop 1
  simp only [mul_one, Real.sign_one] at h
  simpa only [sinIntegral_ofReal, Complex.ofReal_div, Complex.ofReal_ofNat, Function.comp_def]
    using (Complex.continuous_ofReal.tendsto _).comp h

/-- Mean value bound for `Si` on the segment from `t` to `t + z`, for `t > ‖z‖`. -/
private theorem norm_sinIntegral_add_sub_le (z : ℂ) {t : ℝ} (ht : ‖z‖ < t) :
    ‖sinIntegral (t + z) - sinIntegral t‖ ≤ Real.exp ‖z‖ / (t - ‖z‖) * ‖z‖ := by
  have hw : ∀ w ∈ segment ℝ (t : ℂ) (t + z), t - ‖z‖ ≤ ‖w‖ ∧ |w.im| ≤ ‖z‖ := by
    intro w hw
    rw [segment_eq_image'] at hw
    obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hw
    rw [add_sub_cancel_left]
    refine ⟨?_, ?_⟩
    · have h := norm_sub_norm_le (t : ℂ) (-(θ • z))
      rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg h0, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [norm_nonneg z])] at h
      nlinarith [norm_nonneg z]
    · rw [add_im, ofReal_im, zero_add, smul_im, smul_eq_mul, abs_mul, abs_of_nonneg h0]
      nlinarith [abs_nonneg z.im, abs_im_le_norm z]
  have hpos : 0 < t - ‖z‖ := sub_pos.2 ht
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := sinIntegral)
    (f' := fun w ↦ Complex.sin w / w) (C := Real.exp ‖z‖ / (t - ‖z‖))
    (fun w hw' ↦ (hasDerivAt_sinIntegral
      (norm_pos_iff.1 (hpos.trans_le (hw w hw').1))).hasDerivWithinAt) (fun w hw' ↦ ?_)
    (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  · rwa [add_sub_cancel_left] at h
  rw [norm_div]
  exact div_le_div₀ (Real.exp_pos _).le ((Complex.norm_sin_le_exp_abs_im w).trans
    (Real.exp_le_exp.2 (hw w hw').2)) hpos (hw w hw').1

/-- `Si(z + t) → π/2` as `t → +∞`, along every horizontal ray. -/
theorem tendsto_sinIntegral_add_ofReal_atTop (z : ℂ) :
    Tendsto (fun t : ℝ ↦ sinIntegral (z + t)) atTop (𝓝 (π / 2 : ℂ)) := by
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp ‖z‖ / (t - ‖z‖) * ‖z‖) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ (-‖z‖) tendsto_id)).mul_const ‖z‖
  have hd : Tendsto (fun t : ℝ ↦ sinIntegral (z + t) - sinIntegral t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop ‖z‖] with t ht
    rw [add_comm z]
    exact norm_sinIntegral_add_sub_le z ht
  simpa using hd.add tendsto_sinIntegral_ofReal_atTop

/-- `∫₀^T sin(z + t)/(z + t) dt = Si(z + T) − Si(z)`. -/
private theorem integral_sin_div_add (z : ℂ) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, Complex.sin (z + t) / (z + t) = sinIntegral (z + T) - sinIntegral z := by
  by_cases him : z.im ≠ 0
  · have hne (t : ℝ) : z + t ≠ 0 := fun h ↦ him (by simpa using congrArg Complex.im h)
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ sinIntegral (z + t))
      (fun t _ ↦ ((hasDerivAt_sinIntegral (hne t)).comp_const_add z t).comp_ofReal)
      (ContinuousOn.intervalIntegrable ?_)).trans (by simp)
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t _ ↦ hne t
  -- On the real axis the integrand is real, and the real sine integral applies.
  have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simpa using not_not.1 him)
  have h := intervalIntegral.integral_comp_add_left (fun t ↦ Real.sin t / t) z.re (a := 0) (b := T)
  rw [add_zero] at h
  rw [hzr, ← Complex.ofReal_add, sinIntegral_ofReal, sinIntegral_ofReal, ← Complex.ofReal_sub,
    ← Real.integral_sin_div_eq_sub, ← h, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [Complex.ofReal_div, Complex.ofReal_sin, Complex.ofReal_add]

/-- **DLMF 6.2.11**: `si(z) = −∫_z^∞ sin t / t dt`, the integral taken along the horizontal ray
from `z` as an improper integral. For `z ∈ slitPlane` the ray avoids `0`; on the closed negative
real axis the integrand has a removable singularity, taking the value `0` there, which does not
change the integrals. -/
theorem tendsto_integral_sin_div_add_atTop (z : ℂ) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Complex.sin (z + t) / (z + t)) atTop
      (𝓝 (-sinIntegralTail z)) := by
  rw [sinIntegralTail_def, neg_sub]
  refine ((tendsto_sinIntegral_add_ofReal_atTop z).sub_const (sinIntegral z)).congr' ?_
  exact Eventually.of_forall fun T ↦ (integral_sin_div_add z T).symm

/-! ### Continuation across the cut -/

/-- On the principal sheet, `Ci(e^w) = −Cin(e^w) + w + γ` for `−π < Im w ≤ π`; the right side
continues `Ci` to the logarithmic plane. -/
theorem cosIntegral_exp {w : ℂ} (hw₁ : -π < w.im) (hw₂ : w.im ≤ π) :
    cosIntegral (cexp w) = -cosIntegralCin (cexp w) + w + Real.eulerMascheroniConstant := by
  rw [cosIntegral_def, Complex.log_exp hw₁ hw₂]

/-- On the principal sheet, `Chi(e^w) = γ + w − Cin(i e^w)` for `−π < Im w ≤ π`; the right side
continues `Chi` to the logarithmic plane. -/
theorem coshIntegral_exp {w : ℂ} (hw₁ : -π < w.im) (hw₂ : w.im ≤ π) :
    coshIntegral (cexp w) = Real.eulerMascheroniConstant + w - cosIntegralCin (I * cexp w) := by
  rw [coshIntegral_eq_cosIntegralCin, Complex.log_exp hw₁ hw₂]

/-- **DLMF 6.4.4–6.4.5** in logarithmic coordinates, upper sign: `Cin(c e^{w + πi}) = Cin(c e^w)`.
With `c = 1` and `c = i` this gives `Ci(e^{w + πi}) = Ci(e^w) + πi` and
`Chi(e^{w + πi}) = Chi(e^w) + πi` for the continuations of `cosIntegral_exp` and
`coshIntegral_exp`. -/
theorem cosIntegralCin_mul_exp_add_pi_mul_I (c w : ℂ) :
    cosIntegralCin (c * cexp (w + π * I)) = cosIntegralCin (c * cexp w) := by
  rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, mul_neg, cosIntegralCin_neg]

/-- **DLMF 6.4.4–6.4.5** in logarithmic coordinates, lower sign: `Cin(c e^{w − πi}) = Cin(c e^w)`;
see `cosIntegralCin_mul_exp_add_pi_mul_I`. -/
theorem cosIntegralCin_mul_exp_sub_pi_mul_I (c w : ℂ) :
    cosIntegralCin (c * cexp (w - π * I)) = cosIntegralCin (c * cexp w) := by
  rw [Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one, mul_neg, cosIntegralCin_neg]

/-- **DLMF 6.4.4** on the logarithmic plane: the continuation of `Ci` increases by `πi`
under `w ↦ w + πi`. -/
theorem cosIntegral_continuation_add_pi_mul_I (w : ℂ) :
    -cosIntegralCin (cexp (w + π * I)) + (w + π * I) + Real.eulerMascheroniConstant =
      (-cosIntegralCin (cexp w) + w + Real.eulerMascheroniConstant) + π * I := by
  have h := cosIntegralCin_mul_exp_add_pi_mul_I 1 w
  simp only [one_mul] at h
  rw [h]
  ring

/-- **DLMF 6.4.4** on the logarithmic plane: the continuation of `Ci` decreases by `πi`
under `w ↦ w − πi`. -/
theorem cosIntegral_continuation_sub_pi_mul_I (w : ℂ) :
    -cosIntegralCin (cexp (w - π * I)) + (w - π * I) + Real.eulerMascheroniConstant =
      (-cosIntegralCin (cexp w) + w + Real.eulerMascheroniConstant) - π * I := by
  have h := cosIntegralCin_mul_exp_sub_pi_mul_I 1 w
  simp only [one_mul] at h
  rw [h]
  ring

/-- **DLMF 6.4.5** on the logarithmic plane: the continuation of `Chi` increases by `πi`
under `w ↦ w + πi`. -/
theorem coshIntegral_continuation_add_pi_mul_I (w : ℂ) :
    Real.eulerMascheroniConstant + (w + π * I) - cosIntegralCin (I * cexp (w + π * I)) =
      (Real.eulerMascheroniConstant + w - cosIntegralCin (I * cexp w)) + π * I := by
  rw [cosIntegralCin_mul_exp_add_pi_mul_I]
  ring

/-- **DLMF 6.4.5** on the logarithmic plane: the continuation of `Chi` decreases by `πi`
under `w ↦ w − πi`. -/
theorem coshIntegral_continuation_sub_pi_mul_I (w : ℂ) :
    Real.eulerMascheroniConstant + (w - π * I) - cosIntegralCin (I * cexp (w - π * I)) =
      (Real.eulerMascheroniConstant + w - cosIntegralCin (I * cexp w)) - π * I := by
  rw [cosIntegralCin_mul_exp_sub_pi_mul_I]
  ring

/-- **DLMF 6.4.4** on the principal branch: `Ci(−z) = Ci(z) − πi` for `z` in the open upper
half-plane or on the negative real axis, where `ph(−z) = ph z − π`. -/
theorem cosIntegral_neg_eq_sub_pi_mul_I {z : ℂ} (hz : 0 < z.im ∨ z.im = 0 ∧ z.re < 0) :
    cosIntegral (-z) = cosIntegral z - π * I := by
  rw [cosIntegral_def, cosIntegral_def, cosIntegralCin_neg,
    Complex.log_neg_eq_log_sub_pi_mul_I_iff.2 hz]
  ring

/-- **DLMF 6.4.4** on the principal branch: `Ci(−z) = Ci(z) + πi` for `z` in the open lower
half-plane or on the positive real axis, where `ph(−z) = ph z + π`. -/
theorem cosIntegral_neg_eq_add_pi_mul_I {z : ℂ} (hz : z.im < 0 ∨ z.im = 0 ∧ 0 < z.re) :
    cosIntegral (-z) = cosIntegral z + π * I := by
  have h := cosIntegral_neg_eq_sub_pi_mul_I (z := -z) (by simpa using hz)
  rw [neg_neg] at h
  rw [h]
  ring

/-- **DLMF 6.4.5** on the principal branch: `Chi(−z) = Chi(z) − πi` for `z` in the open upper
half-plane or on the negative real axis. -/
theorem coshIntegral_neg_eq_sub_pi_mul_I {z : ℂ} (hz : 0 < z.im ∨ z.im = 0 ∧ z.re < 0) :
    coshIntegral (-z) = coshIntegral z - π * I := by
  rw [coshIntegral_eq_cosIntegralCin, coshIntegral_eq_cosIntegralCin, mul_neg,
    cosIntegralCin_neg, Complex.log_neg_eq_log_sub_pi_mul_I_iff.2 hz]
  ring

/-- **DLMF 6.4.5** on the principal branch: `Chi(−z) = Chi(z) + πi` for `z` in the open lower
half-plane or on the positive real axis. -/
theorem coshIntegral_neg_eq_add_pi_mul_I {z : ℂ} (hz : z.im < 0 ∨ z.im = 0 ∧ 0 < z.re) :
    coshIntegral (-z) = coshIntegral z + π * I := by
  have h := coshIntegral_neg_eq_sub_pi_mul_I (z := -z) (by simpa using hz)
  rw [neg_neg] at h
  rw [h]
  ring

/-! ### `Chi` through `Ci`, and `Ci(x) → 0` -/

/-- **DLMF 6.5.4**: `Chi(z) = Ci(iz) − πi/2` for `z ≠ 0` with `ph z ≤ π/2`, in particular on
the closed right half-plane without `0`. -/
theorem coshIntegral_eq_cosIntegral_I_mul {z : ℂ} (hz : z ≠ 0) (harg : arg z ≤ π / 2) :
    coshIntegral z = cosIntegral (I * z) - π / 2 * I := by
  have hlog : log (I * z) = log z + π / 2 * I := by
    rw [Complex.log_mul I_ne_zero hz ⟨by rw [arg_I]; linarith [neg_pi_lt_arg z],
      by rw [arg_I]; linarith⟩, log_I]
    ring
  rw [coshIntegral_eq_cosIntegralCin, cosIntegral_def, hlog]
  ring

/-- On the positive real axis, `Ci(x) − i si(x) = −E₁(ix)`. -/
private theorem cosIntegral_sub_I_mul_sinIntegralTail_ofReal {x : ℝ} (hx : 0 < x) :
    cosIntegral x - I * sinIntegralTail x = -expIntegralE 1 (I * x) := by
  have hmem : I * x ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    right
    simp [hx.ne']
  have hlog : log (I * x) = Real.log x + π / 2 * I := by
    rw [mul_comm, Complex.log_ofReal_mul hx I_ne_zero, log_I]
  rw [expIntegralE_one hmem, expIntegralEin_I_mul, hlog, cosIntegral_def, sinIntegralTail_def,
    Complex.ofReal_log hx.le]
  ring

/-- **DLMF 6.2.14**: `Ci(x) → 0` as `x → +∞` along the real axis. -/
theorem tendsto_cosIntegral_ofReal_atTop :
    Tendsto (fun x : ℝ ↦ cosIntegral x) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hre : (cosIntegral x).re = (cosIntegral x - I * sinIntegralTail x).re := by
    simp [sinIntegralTail_def]
  rw [← Complex.abs_re_eq_norm.2 (cosIntegral_ofReal_im hx.le), hre,
    cosIntegral_sub_I_mul_sinIntegralTail_ofReal hx]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_neg]
  refine (norm_expIntegralE_one_le (by simp)).trans_eq ?_
  rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]

end TauCeti
