/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.SinCosIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Complex.ClosedHalfPlane
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.Basic.Complex.Basic
import TauCeti.Basic.Complex.OfRealSub
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.IntervalIntegral.SlitPlane

/-!
# The auxiliary functions of the sine and cosine integrals

The auxiliary functions `f` and `g` of DLMF §6.2(iii),

`f(z) = Ci(z) sin z − si(z) cos z` and `g(z) = −Ci(z) cos z − si(z) sin z`,

in terms of which `si` and `Ci` are `sin` and `cos` with slowly varying amplitudes. They are
holomorphic on `slitPlane`, with `f′ = −g` and `g′ = f − 1/z`. In the closed right half-plane,
excluding zero for `g`, they have Laplace representations,

`f(z) = ∫₀^∞ e^{−zt}/(t² + 1) dt` and `g(z) = ∫₀^∞ t e^{−zt}/(t² + 1) dt`,

and on `slitPlane` they are the improper integrals `∫₀^∞ sin t/(t + z) dt` and
`∫₀^∞ cos t/(t + z) dt`.

The combination `g + i f = −e^{−iz} (Ci + i si)` carries the proofs. `Ci + i si` is a primitive of
`e^{iz}/z` which tends to `0` along horizontal rays, so `g + i f` is `e^{−iz} ∫_z^∞ e^{it}/t dt`.
For `Re z > 0`, rotating the Kummer integral for `e^{−iz} E₁(−iz)` by `π/2` expresses `g + i f`
as the Laplace transform of `1/(t − i)`. Conjugation then separates `f` and `g`. On the nonzero
imaginary axis the integral for `g` converges only conditionally, by one integration by parts.

## Main definitions

* `TauCeti.sinIntegralAuxF`, `TauCeti.sinIntegralAuxG`: `f` and `g` (DLMF 6.2.17 and 6.2.18).

## Main results

* `TauCeti.sinIntegralTail_eq_sinIntegralAux`, `TauCeti.cosIntegral_eq_sinIntegralAux`: `si` and
  `Ci` in terms of `f` and `g` (DLMF 6.2.19 and 6.2.20).
* `TauCeti.hasDerivAt_sinIntegralAuxF`, `TauCeti.hasDerivAt_sinIntegralAuxG`: the derivatives
  (DLMF 6.2.21).
* `TauCeti.sinIntegralAuxF_continuation_add_pi_mul_I` and its three companions: the half-turn
  relations on the logarithmic plane (DLMF 6.4.6 and 6.4.7).
* `TauCeti.tendsto_exp_mul_integral_exp_div_add_sinIntegralAux`: `g + i f` as an improper integral
  along a horizontal ray (DLMF 6.7.12), with the limits of both sides at the cut in
  `TauCeti.tendsto_sinIntegralAux_neg_add_mul_I`,
  `TauCeti.tendsto_limUnder_integral_exp_div_neg_add_mul_I_sinIntegralAux` and their companions
  below the cut.
* `TauCeti.tendsto_integral_sin_div_add_sinIntegralAuxF` and `TauCeti.sinIntegralAuxF_eq_integral`:
  the two integrals for `f` (DLMF 6.7.13).
* `TauCeti.tendsto_integral_cos_div_add_sinIntegralAuxG`, `TauCeti.sinIntegralAuxG_eq_integral` and
  `TauCeti.tendsto_integral_mul_exp_neg_mul_div_sq_add_one_sinIntegralAuxG`: the two integrals for
  `g` (DLMF 6.7.14), the second for `Re z > 0` and, as an improper integral, for `Re z ≥ 0`,
  `z ≠ 0`.
* `TauCeti.sinIntegralAuxF_ofReal_re_pos`, `TauCeti.sinIntegralAuxG_ofReal_re_pos`: positivity on
  the positive real axis.

## References

* NIST Digital Library of Mathematical Functions, §§6.2(iii), 6.4 and 6.7(iii),
  <https://dlmf.nist.gov/6.2>, <https://dlmf.nist.gov/6.4>, <https://dlmf.nist.gov/6.7>.
* The formulas are also proved, by other routes, in B. Braams, `lean-DLMF`
  (<https://github.com/bjbraams/lean-DLMF>), files `DLMF/ExpIntegrals/Representations.lean`,
  `DLMF/ExpIntegrals/LaplaceAndAngular.lean` and `DLMF/ExpIntegrals/Continuation.lean`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate

namespace TauCeti

/-! ### Definitions and the relations to `si` and `Ci` -/

/-- The auxiliary function `f(z) = Ci(z) sin z − si(z) cos z` (DLMF 6.2.17). It is holomorphic on
`slitPlane`, and `f(0) = π/2`. -/
def sinIntegralAuxF (z : ℂ) : ℂ :=
  cosIntegral z * Complex.sin z - sinIntegralTail z * Complex.cos z

/-- The auxiliary function `g(z) = −Ci(z) cos z − si(z) sin z` (DLMF 6.2.18). It is holomorphic on
`slitPlane`; at `z = 0` it takes the junk value `−γ`. -/
def sinIntegralAuxG (z : ℂ) : ℂ :=
  -cosIntegral z * Complex.cos z - sinIntegralTail z * Complex.sin z

/-- The defining formula DLMF 6.2.17. -/
theorem sinIntegralAuxF_def (z : ℂ) : sinIntegralAuxF z =
    cosIntegral z * Complex.sin z - sinIntegralTail z * Complex.cos z := (rfl)

/-- The defining formula DLMF 6.2.18. -/
theorem sinIntegralAuxG_def (z : ℂ) : sinIntegralAuxG z =
    -cosIntegral z * Complex.cos z - sinIntegralTail z * Complex.sin z := (rfl)

/-- `f(0) = π/2`. -/
@[simp]
theorem sinIntegralAuxF_zero : sinIntegralAuxF 0 = π / 2 := by
  simp [sinIntegralAuxF_def]

/-- The totalized value of `g` at zero is the negative Euler–Mascheroni constant. -/
@[simp]
theorem sinIntegralAuxG_zero : sinIntegralAuxG 0 = -(Real.eulerMascheroniConstant : ℂ) := by
  simp [sinIntegralAuxG_def, cosIntegral_def]

/-- **DLMF 6.2.19**: `si(z) = −f(z) cos z − g(z) sin z`. -/
theorem sinIntegralTail_eq_sinIntegralAux (z : ℂ) : sinIntegralTail z =
    -sinIntegralAuxF z * Complex.cos z - sinIntegralAuxG z * Complex.sin z := by
  rw [sinIntegralAuxF_def, sinIntegralAuxG_def]
  linear_combination -sinIntegralTail z * Complex.sin_sq_add_cos_sq z

/-- **DLMF 6.2.20**: `Ci(z) = f(z) sin z − g(z) cos z`. -/
theorem cosIntegral_eq_sinIntegralAux (z : ℂ) : cosIntegral z =
    sinIntegralAuxF z * Complex.sin z - sinIntegralAuxG z * Complex.cos z := by
  rw [sinIntegralAuxF_def, sinIntegralAuxG_def]
  linear_combination -cosIntegral z * Complex.sin_sq_add_cos_sq z

/-- `g(z) + i f(z) = −e^{−iz} (Ci(z) + i si(z))`. -/
private theorem auxG_add_I_mul_auxF (z : ℂ) : sinIntegralAuxG z + I * sinIntegralAuxF z =
    -cexp (-(I * z)) * (cosIntegral z + I * sinIntegralTail z) := by
  rw [sinIntegralAuxF_def, sinIntegralAuxG_def, show -(I * z) = -z * I by ring, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg]
  linear_combination -(sinIntegralTail z * Complex.sin z) * I_sq

/-! ### Derivatives and conjugation -/

/-- **DLMF 6.2.21**: `f′(z) = −g(z)` on `slitPlane`. -/
theorem hasDerivAt_sinIntegralAuxF {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt sinIntegralAuxF (-sinIntegralAuxG z) z := by
  have hz0 := slitPlane_ne_zero hz
  rw [funext sinIntegralAuxF_def]
  refine (((hasDerivAt_cosIntegral hz).mul (Complex.hasDerivAt_sin z)).sub
    ((hasDerivAt_sinIntegralTail hz0).mul (Complex.hasDerivAt_cos z))).congr_deriv ?_
  rw [sinIntegralAuxG_def]
  ring

/-- **DLMF 6.2.21**: `g′(z) = f(z) − 1/z` on `slitPlane`. -/
theorem hasDerivAt_sinIntegralAuxG {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt sinIntegralAuxG (sinIntegralAuxF z - 1 / z) z := by
  have hz0 := slitPlane_ne_zero hz
  rw [funext sinIntegralAuxG_def]
  refine (((hasDerivAt_cosIntegral hz).neg.mul (Complex.hasDerivAt_cos z)).sub
    ((hasDerivAt_sinIntegralTail hz0).mul (Complex.hasDerivAt_sin z))).congr_deriv ?_
  rw [sinIntegralAuxF_def, Pi.neg_apply]
  linear_combination -z⁻¹ * Complex.sin_sq_add_cos_sq z

/-- **DLMF 6.2.21**: `f′(z) = −g(z)` on `slitPlane`. -/
@[simp]
theorem deriv_sinIntegralAuxF {z : ℂ} (hz : z ∈ slitPlane) :
    deriv sinIntegralAuxF z = -sinIntegralAuxG z :=
  (hasDerivAt_sinIntegralAuxF hz).deriv

/-- **DLMF 6.2.21**: `g′(z) = f(z) − 1/z` on `slitPlane`. -/
@[simp]
theorem deriv_sinIntegralAuxG {z : ℂ} (hz : z ∈ slitPlane) :
    deriv sinIntegralAuxG z = sinIntegralAuxF z - 1 / z :=
  (hasDerivAt_sinIntegralAuxG hz).deriv

/-- `f` is holomorphic on `slitPlane`. -/
theorem differentiableOn_sinIntegralAuxF : DifferentiableOn ℂ sinIntegralAuxF slitPlane :=
  fun _ hz ↦ (hasDerivAt_sinIntegralAuxF hz).differentiableAt.differentiableWithinAt

/-- `g` is holomorphic on `slitPlane`. -/
theorem differentiableOn_sinIntegralAuxG : DifferentiableOn ℂ sinIntegralAuxG slitPlane :=
  fun _ hz ↦ (hasDerivAt_sinIntegralAuxG hz).differentiableAt.differentiableWithinAt

/-- `f(conj z)` is the conjugate of `f(z)` on `slitPlane`. -/
theorem sinIntegralAuxF_conj {z : ℂ} (hz : z ∈ slitPlane) :
    sinIntegralAuxF (conj z) = conj (sinIntegralAuxF z) := by
  simp only [sinIntegralAuxF_def, cosIntegral_conj hz, sinIntegralTail_conj, Complex.sin_conj,
    Complex.cos_conj, map_sub, map_mul]

/-- `g(conj z)` is the conjugate of `g(z)` on `slitPlane`. -/
theorem sinIntegralAuxG_conj {z : ℂ} (hz : z ∈ slitPlane) :
    sinIntegralAuxG (conj z) = conj (sinIntegralAuxG z) := by
  simp only [sinIntegralAuxG_def, cosIntegral_conj hz, sinIntegralTail_conj, Complex.sin_conj,
    Complex.cos_conj, map_sub, map_mul, map_neg]

/-! ### Half-turns on the logarithmic plane -/

/-- On the principal sheet, `f(e^w) = Ci(e^w) sin e^w − si(e^w) cos e^w` for `−π < Im w ≤ π`, where
`Ci(e^w) = −Cin(e^w) + w + γ`; the right side continues `f` to the logarithmic plane. -/
theorem sinIntegralAuxF_exp {w : ℂ} (hw₁ : -π < w.im) (hw₂ : w.im ≤ π) :
    sinIntegralAuxF (cexp w) =
      (-cosIntegralCin (cexp w) + w + Real.eulerMascheroniConstant) * Complex.sin (cexp w) -
        sinIntegralTail (cexp w) * Complex.cos (cexp w) := by
  rw [sinIntegralAuxF_def, cosIntegral_exp hw₁ hw₂]

/-- On the principal sheet, `g(e^w) = −Ci(e^w) cos e^w − si(e^w) sin e^w` for `−π < Im w ≤ π`, where
`Ci(e^w) = −Cin(e^w) + w + γ`; the right side continues `g` to the logarithmic plane. -/
theorem sinIntegralAuxG_exp {w : ℂ} (hw₁ : -π < w.im) (hw₂ : w.im ≤ π) :
    sinIntegralAuxG (cexp w) =
      -(-cosIntegralCin (cexp w) + w + Real.eulerMascheroniConstant) * Complex.cos (cexp w) -
        sinIntegralTail (cexp w) * Complex.sin (cexp w) := by
  rw [sinIntegralAuxG_def, cosIntegral_exp hw₁ hw₂]

/-- **DLMF 6.4.6**, upper sign, on the logarithmic plane: the continuation `F` of `f` of
`TauCeti.sinIntegralAuxF_exp` satisfies `F(w + πi) = π e^{−iz} − F(w)`, where `z = e^w`. -/
theorem sinIntegralAuxF_continuation_add_pi_mul_I (w : ℂ) :
    (-cosIntegralCin (cexp (w + π * I)) + (w + π * I) + Real.eulerMascheroniConstant) *
          Complex.sin (cexp (w + π * I)) -
        sinIntegralTail (cexp (w + π * I)) * Complex.cos (cexp (w + π * I)) =
      π * cexp (-(I * cexp w)) -
        ((-cosIntegralCin (cexp w) + w + Real.eulerMascheroniConstant) * Complex.sin (cexp w) -
          sinIntegralTail (cexp w) * Complex.cos (cexp w)) := by
  rw [Complex.exp_add_pi_mul_I, cosIntegralCin_neg, sinIntegralTail_neg, Complex.sin_neg,
    Complex.cos_neg, show -(I * cexp w) = -cexp w * I by ring, ← Complex.cos_sub_sin_I]
  ring

/-- **DLMF 6.4.6**, lower sign, on the logarithmic plane: the continuation `F` of `f` of
`TauCeti.sinIntegralAuxF_exp` satisfies `F(w − πi) = π e^{iz} − F(w)`, where `z = e^w`. -/
theorem sinIntegralAuxF_continuation_sub_pi_mul_I (w : ℂ) :
    (-cosIntegralCin (cexp (w - π * I)) + (w - π * I) + Real.eulerMascheroniConstant) *
          Complex.sin (cexp (w - π * I)) -
        sinIntegralTail (cexp (w - π * I)) * Complex.cos (cexp (w - π * I)) =
      π * cexp (I * cexp w) -
        ((-cosIntegralCin (cexp w) + w + Real.eulerMascheroniConstant) * Complex.sin (cexp w) -
          sinIntegralTail (cexp w) * Complex.cos (cexp w)) := by
  rw [Complex.exp_sub_pi_mul_I, cosIntegralCin_neg, sinIntegralTail_neg, Complex.sin_neg,
    Complex.cos_neg, mul_comm I, Complex.exp_mul_I]
  ring

/-- **DLMF 6.4.7**, upper sign, on the logarithmic plane: the continuation `G` of `g` of
`TauCeti.sinIntegralAuxG_exp` satisfies `G(w + πi) = −πi e^{−iz} + G(w)`, where `z = e^w`. -/
theorem sinIntegralAuxG_continuation_add_pi_mul_I (w : ℂ) :
    -(-cosIntegralCin (cexp (w + π * I)) + (w + π * I) + Real.eulerMascheroniConstant) *
          Complex.cos (cexp (w + π * I)) -
        sinIntegralTail (cexp (w + π * I)) * Complex.sin (cexp (w + π * I)) =
      -(π * I * cexp (-(I * cexp w))) +
        (-(-cosIntegralCin (cexp w) + w + Real.eulerMascheroniConstant) * Complex.cos (cexp w) -
          sinIntegralTail (cexp w) * Complex.sin (cexp w)) := by
  rw [Complex.exp_add_pi_mul_I, cosIntegralCin_neg, sinIntegralTail_neg, Complex.sin_neg,
    Complex.cos_neg, show -(I * cexp w) = -cexp w * I by ring, ← Complex.cos_sub_sin_I]
  linear_combination -(π * Complex.sin (cexp w)) * I_sq

/-- **DLMF 6.4.7**, lower sign, on the logarithmic plane: the continuation `G` of `g` of
`TauCeti.sinIntegralAuxG_exp` satisfies `G(w − πi) = πi e^{iz} + G(w)`, where `z = e^w`. -/
theorem sinIntegralAuxG_continuation_sub_pi_mul_I (w : ℂ) :
    -(-cosIntegralCin (cexp (w - π * I)) + (w - π * I) + Real.eulerMascheroniConstant) *
          Complex.cos (cexp (w - π * I)) -
        sinIntegralTail (cexp (w - π * I)) * Complex.sin (cexp (w - π * I)) =
      π * I * cexp (I * cexp w) +
        (-(-cosIntegralCin (cexp w) + w + Real.eulerMascheroniConstant) * Complex.cos (cexp w) -
          sinIntegralTail (cexp w) * Complex.sin (cexp w)) := by
  rw [Complex.exp_sub_pi_mul_I, cosIntegralCin_neg, sinIntegralTail_neg, Complex.sin_neg,
    Complex.cos_neg, mul_comm I, Complex.exp_mul_I]
  linear_combination -(π * Complex.sin (cexp w)) * I_sq

/-! ### Laplace integrals -/

/-- The Laplace transform of `1/(t − i)`, which is `g + i f` on the right half-plane. -/
private def auxK (z : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), cexp (-z * t) • ((t : ℂ) - I)⁻¹

/-- Rotate the Kummer integral for `e^{−iz} E₁(−iz)` onto the positive imaginary axis. -/
private theorem auxG_add_I_mul_auxF_eq_auxK {z : ℂ} (hz : 0 < z.re) :
    sinIntegralAuxG z + I * sinIntegralAuxF z = auxK z := by
  have hE : cosIntegral z + I * sinIntegralTail z = -expIntegralE 1 (-I * z) := by
    rw [cosIntegral_eq_expIntegralE hz, sinIntegralTail_def, sinIntegral_eq_expIntegralE hz]
    linear_combination ((expIntegralE 1 (-I * z) - expIntegralE 1 (I * z)) / 2) * I_sq
  have hrot : -I * z * I = z := by linear_combination -z * I_sq
  have hθ : cexp (((π / 2 : ℝ) : ℂ) * I) = I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hmem : -I * z ∈ slitPlane := Or.inr (by simpa using hz.ne')
  -- The Kummer form of `e^{−iz} E₁(−iz)`.
  have hkummer : sinIntegralAuxG z + I * sinIntegralAuxF z = kummerLaplace 0 (-1) (-I * z) := by
    have hexp : cexp (-(I * z)) * cexp (-(-I * z)) = 1 := by simp [← Complex.exp_add]
    rw [auxG_add_I_mul_auxF, hE, expIntegralE_eq_exp_neg_mul_kummerLaplace 1 hmem]
    linear_combination kummerLaplace 0 (-1) (-I * z) * hexp
  -- The same integral on the ray of angle `π/2`.
  have hray : kummerLaplace 0 (-1) (-I * z) =
      I * ∫ t in Ioi (0 : ℝ), cexp (-(-I * z) * (t * I)) * (1 + t * I)⁻¹ := by
    have h := kummerLaplace_eq_ray_integral_of_abs_le_of_re_mul_exp_mul_I_pos 0 (-1)
      (z := -I * z) (θ := π / 2) (abs_of_pos (by positivity)).le (by rwa [hθ, hrot])
    simpa only [hθ, pow_zero, mul_one, cpow_neg_one] using h
  rw [hkummer, hray, auxK, ← integral_const_mul]
  congr 1 with t
  have hker : (1 + t * I : ℂ) = (t - I) * I := by linear_combination I_sq
  have hexp : -(-I * z) * (t * I) = -z * t := by linear_combination z * t * I_sq
  rw [hker, hexp, smul_eq_mul]
  field_simp

private theorem norm_exp_neg_mul_div_le {z : ℂ} (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖cexp (-(z * t)) / (t ^ 2 + 1)‖ ≤ (1 + t ^ 2)⁻¹ := by
  rw [norm_div, norm_ofReal_sq_add_one, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity)
    (by simpa only [neg_mul] using Complex.norm_exp_neg_mul_ofReal_le_one hz ht)

private theorem continuous_exp_neg_mul_div (z : ℂ) :
    Continuous fun t : ℝ ↦ cexp (-(z * t)) / (t ^ 2 + 1) :=
  Continuous.div (by fun_prop) (by fun_prop)
    fun t ↦ (add_comm _ _).trans_ne (one_add_ofReal_sq_ne_zero t)

/-- `t ↦ e^{−zt}/(t² + 1)`, the integrand of `TauCeti.sinIntegralAuxF_eq_integral` (DLMF 6.7.13),
is integrable on `(0, ∞)` for `Re z ≥ 0`. -/
theorem integrableOn_exp_neg_mul_div_sq_add_one {z : ℂ} (hz : 0 ≤ z.re) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(z * t)) / (t ^ 2 + 1)) (Ioi 0) :=
  integrable_inv_one_add_sq.integrableOn.mono' (continuous_exp_neg_mul_div z).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ norm_exp_neg_mul_div_le hz (le_of_lt ht))

/-- `t ↦ t e^{−zt}/(t² + 1)`, the integrand of `TauCeti.sinIntegralAuxG_eq_integral`
(DLMF 6.7.14), is integrable on `(0, ∞)` for `Re z > 0`. -/
theorem integrableOn_mul_exp_neg_mul_div_sq_add_one {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ t * cexp (-(z * t)) / (t ^ 2 + 1)) (Ioi 0) := by
  have hcont : Continuous fun t : ℝ ↦ t * cexp (-(z * t)) / (t ^ 2 + 1) := by
    simpa only [mul_div_assoc] using continuous_ofReal.fun_mul (continuous_exp_neg_mul_div z)
  refine (hasLaplace_one hz).integrable.mono hcont.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  have hle : |t| / (1 + t ^ 2) ≤ 1 :=
    div_le_one_of_le₀ (by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]) (by positivity)
  calc ‖t * cexp (-(z * t)) / (t ^ 2 + 1)‖
      = |t| / (1 + t ^ 2) * ‖cexp (-(z * t))‖ := by
        rw [norm_div, norm_mul, norm_ofReal_sq_add_one, norm_real, Real.norm_eq_abs,
          mul_div_right_comm]
    _ ≤ ‖cexp (-(z * t))‖ := mul_le_of_le_one_left (norm_nonneg _) hle
    _ = ‖cexp (-z * t) • (1 : ℂ)‖ := by simp

private theorem auxK_eq {z : ℂ} (hz : 0 < z.re) :
    auxK z = (∫ t in Ioi (0 : ℝ), t * cexp (-(z * t)) / (t ^ 2 + 1)) +
      I * ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) / (t ^ 2 + 1) := by
  rw [auxK, ← integral_const_mul, ← integral_add (integrableOn_mul_exp_neg_mul_div_sq_add_one hz)
    ((integrableOn_exp_neg_mul_div_sq_add_one hz.le).const_mul I)]
  congr 1 with t
  have h1 := Complex.ofReal_sub_ne_zero_of_im_ne_zero (z := I) (by simp) t
  have h2 : (t : ℂ) ^ 2 + 1 ≠ 0 := (add_comm _ _).trans_ne (one_add_ofReal_sq_ne_zero t)
  rw [smul_eq_mul, neg_mul]
  field_simp
  linear_combination I_sq

/-- Both Laplace integrals on the open right half-plane: `g + i f` is `auxK`, and conjugation gives
`g − i f`. -/
private theorem auxG_eq_and_auxF_eq {z : ℂ} (hz : 0 < z.re) :
    sinIntegralAuxG z = ∫ t in Ioi (0 : ℝ), t * cexp (-(z * t)) / (t ^ 2 + 1) ∧
      sinIntegralAuxF z = ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) / (t ^ 2 + 1) := by
  have hz' : 0 < (conj z).re := by simpa using hz
  have h1 := auxG_add_I_mul_auxF_eq_auxK hz
  have h2 := congrArg conj (auxG_add_I_mul_auxF_eq_auxK hz')
  rw [auxK_eq hz] at h1
  rw [auxK_eq hz', sinIntegralAuxG_conj (Or.inl hz), sinIntegralAuxF_conj (Or.inl hz)] at h2
  simp only [map_add, map_mul, conj_conj, conj_I, ← integral_conj, map_div₀, ← Complex.exp_conj,
    map_neg, map_pow, conj_ofReal, map_one] at h2
  constructor
  · linear_combination (h1 + h2) / 2
  · linear_combination -I * (h1 - h2) / 2 +
      (sinIntegralAuxF z - ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) / (t ^ 2 + 1)) * I_sq

/-- Extension to the boundary: if `F = G` on the open right half-plane, `F` is continuous at a point
`z` of the closed half-plane and `G` is continuous on the closed half-plane at `z`, then
`F z = G z`. -/
private theorem eq_of_eq_of_re_pos {F G : ℂ → ℂ} {z : ℂ} (hz : 0 ≤ z.re) (hF : ContinuousAt F z)
    (hG : ContinuousWithinAt G {w | 0 ≤ w.re} z) (h : ∀ w : ℂ, 0 < w.re → F w = G w) :
    F z = G z := by
  have := nhdsWithin_setOfPred_lt_re_neBot hz
  exact tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[{w | 0 < w.re}] z) hF.continuousWithinAt
    (hG.mono (ofPred_subset_ofPred.2 fun _ ↦ le_of_lt)) (eventually_mem_nhdsWithin.mono h)

/-- **DLMF 6.7.13**, second integral: `f(z) = ∫₀^∞ e^{−zt}/(t² + 1) dt` for `Re z ≥ 0`. -/
theorem sinIntegralAuxF_eq_integral {z : ℂ} (hz : 0 ≤ z.re) :
    sinIntegralAuxF z = ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) / (t ^ 2 + 1) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · have h := integral_Ioi_inv_one_add_sq (i := 0)
    rw [Real.arctan_zero, sub_zero] at h
    have h' := congrArg ((↑) : ℝ → ℂ) h
    rw [← integral_complex_ofReal] at h'
    simpa [add_comm] using h'.symm
  have hq : IntegrableOn (fun t : ℝ ↦ Real.exp (-0 * t) • ((t : ℂ) ^ 2 + 1)⁻¹) (Ioi 0) := by
    simpa using integrableOn_exp_neg_mul_div_sq_add_one (z := 0) le_rfl
  have hF : ContinuousOn (fun w : ℂ ↦ ∫ t in Ioi (0 : ℝ), cexp (-(w * t)) / (t ^ 2 + 1))
      {w | 0 ≤ w.re} := by
    simpa only [smul_eq_mul, neg_mul, div_eq_mul_inv] using
      continuousOn_setIntegral_cexp_neg_mul_smul hq
  exact eq_of_eq_of_re_pos hz
    (hasDerivAt_sinIntegralAuxF (mem_slitPlane_of_re_nonneg_of_ne_zero hz hz0)).continuousAt
    (hF z hz) fun _ hw ↦ (auxG_eq_and_auxF_eq hw).2

/-- **DLMF 6.7.14**, second integral: `g(z) = ∫₀^∞ t e^{−zt}/(t² + 1) dt` for `Re z > 0`, where the
integral converges absolutely. For `Re z = 0`, `z ≠ 0`, see
`TauCeti.tendsto_integral_mul_exp_neg_mul_div_sq_add_one_sinIntegralAuxG`. -/
theorem sinIntegralAuxG_eq_integral {z : ℂ} (hz : 0 < z.re) :
    sinIntegralAuxG z = ∫ t in Ioi (0 : ℝ), t * cexp (-(z * t)) / (t ^ 2 + 1) :=
  (auxG_eq_and_auxF_eq hz).1

/-- The integrand left over when `∫ t e^{−zt}/(t² + 1) dt` is integrated by parts once. -/
private theorem norm_byParts_le {z : ℂ} (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖cexp (-(z * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2)‖ ≤ (1 + t ^ 2)⁻¹ := by
  have hexp : ‖cexp (-(z * t))‖ ≤ 1 := by
    simpa only [neg_mul] using Complex.norm_exp_neg_mul_ofReal_le_one hz ht
  have hnum : ‖(1 : ℂ) - t ^ 2‖ ≤ 1 + t ^ 2 := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_one, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
  have hrat : ‖((1 : ℂ) - t ^ 2) / (t ^ 2 + 1) ^ 2‖ ≤ (1 + t ^ 2)⁻¹ :=
    calc ‖((1 : ℂ) - t ^ 2) / (t ^ 2 + 1) ^ 2‖
        = ‖(1 : ℂ) - t ^ 2‖ / (1 + t ^ 2) ^ 2 := by
          rw [norm_div, norm_pow, norm_ofReal_sq_add_one]
      _ ≤ (1 + t ^ 2) / (1 + t ^ 2) ^ 2 := by gcongr
      _ = (1 + t ^ 2)⁻¹ := by field_simp
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hexp).trans hrat

private theorem continuous_byParts (z : ℂ) :
    Continuous fun t : ℝ ↦ cexp (-(z * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2) :=
  Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
    fun t ↦ pow_ne_zero 2 ((add_comm _ _).trans_ne (one_add_ofReal_sq_ne_zero t)))

/-- One integration by parts:
`∫₀ᵀ t e^{−zt}/(t² + 1) dt → z⁻¹ ∫₀^∞ e^{−zt} (1 − t²)/(t² + 1)² dt` for `Re z ≥ 0`, `z ≠ 0`. -/
private theorem tendsto_integral_byParts {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, t * cexp (-(z * t)) / (t ^ 2 + 1)) atTop
      (𝓝 (z⁻¹ * ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2))) := by
  have hcont := continuous_byParts z
  have hint : IntegrableOn (fun t : ℝ ↦ cexp (-(z * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2))
      (Ioi 0) := integrable_inv_one_add_sq.integrableOn.mono' hcont.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ norm_byParts_le hz (le_of_lt ht))
  have hparts (T : ℝ) (hT : 0 ≤ T) : ∫ t in (0 : ℝ)..T, t * cexp (-(z * t)) / (t ^ 2 + 1) =
      z⁻¹ * (∫ t in (0 : ℝ)..T, cexp (-(z * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2)) -
        z⁻¹ * (cexp (-(z * T)) / (T ^ 2 + 1) * T) := by
    let f : ℝ → ℂ := fun t ↦ t / ((t : ℂ) ^ 2 + 1)
    let g : ℝ → ℂ := fun t ↦ (1 - (t : ℂ) ^ 2) / ((t : ℂ) ^ 2 + 1) ^ 2
    have hg : Continuous g := by simpa [g] using continuous_byParts 0
    have hd (t : ℝ) : HasDerivAt f (g t) t := by
      have h := ((hasDerivAt_id' (t : ℂ)).fun_div ((hasDerivAt_pow 2 (t : ℂ)).add_const 1)
        ((add_comm _ _).trans_ne (one_add_ofReal_sq_ne_zero t))).comp_ofReal
      refine h.congr_deriv ?_
      dsimp [g]
      ring
    have h := intervalIntegral_cexp_neg_mul_smul_of_eq_add_intervalIntegral (f := f) z hT
      (hg.intervalIntegrable 0 T) fun t _ ↦ by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
          (hg.intervalIntegrable 0 t), add_sub_cancel]
    have hmul (t : ℝ) : cexp (-(z * t)) * f t = t * cexp (-(z * t)) / (t ^ 2 + 1) := by
      dsimp [f]
      rw [mul_comm, div_mul_eq_mul_div]
    simp only [smul_eq_mul, hmul, show f 0 = 0 by simp [f], sub_zero, neg_mul, g] at h
    rw [← mul_sub, eq_inv_mul_iff_mul_eq₀ hz0, div_mul_eq_mul_div, mul_comm (cexp _) (↑T : ℂ)]
    linear_combination -h
  have hbdry : Tendsto (fun T : ℝ ↦ cexp (-(z * T)) / (T ^ 2 + 1) * T) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [norm_mul, norm_real, Real.norm_of_nonneg hT.le]
    refine (mul_le_mul_of_nonneg_right (norm_exp_neg_mul_div_le hz hT.le) hT.le).trans ?_
    rw [inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ hT]
    nlinarith
  have hlim := ((intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).const_mul z⁻¹).sub
    (hbdry.const_mul z⁻¹)
  rw [mul_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT using (hparts T hT).symm

/-- **DLMF 6.7.14**, second integral, on the closed half-plane: for `Re z ≥ 0` and `z ≠ 0`,
`g(z) = ∫₀^∞ t e^{−zt}/(t² + 1) dt` as an improper integral. On the imaginary axis it does not
converge absolutely. -/
theorem tendsto_integral_mul_exp_neg_mul_div_sq_add_one_sinIntegralAuxG {z : ℂ} (hz : 0 ≤ z.re)
    (hz0 : z ≠ 0) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, t * cexp (-(z * t)) / (t ^ 2 + 1)) atTop
      (𝓝 (sinIntegralAuxG z)) := by
  convert tendsto_integral_byParts hz hz0 using 2
  have hq : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-0 * t) • ((1 - (t : ℂ) ^ 2) / ((t : ℂ) ^ 2 + 1) ^ 2)) (Ioi 0) := by
    refine integrable_inv_one_add_sq.integrableOn.mono'
      (by simpa using (continuous_byParts 0).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).2 <| ae_of_all _ fun t ht ↦ ?_)
    simpa using norm_byParts_le (z := 0) le_rfl (le_of_lt ht)
  have hF : ContinuousOn
      (fun w : ℂ ↦ ∫ t in Ioi (0 : ℝ), cexp (-(w * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2))
      {w | 0 ≤ w.re} := by
    simpa only [smul_eq_mul, neg_mul] using continuousOn_setIntegral_cexp_neg_mul_smul hq
  refine eq_of_eq_of_re_pos hz
    (hasDerivAt_sinIntegralAuxG (mem_slitPlane_of_re_nonneg_of_ne_zero hz hz0)).continuousAt
    ((continuousAt_inv₀ hz0).continuousWithinAt.mul (hF z hz)) fun w hw ↦ ?_
  rw [sinIntegralAuxG_eq_integral hw]
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_mul_exp_neg_mul_div_sq_add_one hw) tendsto_id)
    (tendsto_integral_byParts (le_of_lt hw) (ne_zero_of_re_pos hw))

/-! ### Integrals along horizontal rays -/

/-- **DLMF 6.7.12**: `g(z) + i f(z) = e^{−iz} ∫_z^∞ e^{it}/t dt` for `z ∈ slitPlane`, the integral
taken along the horizontal ray `z + t`, `t ≥ 0`, as an improper integral. The ray avoids the cut
and `0`. -/
theorem tendsto_exp_mul_integral_exp_div_add_sinIntegralAux {z : ℂ} (hz : z ∈ slitPlane) :
    Tendsto (fun T : ℝ ↦ cexp (-(I * z)) * ∫ t in (0 : ℝ)..T, cexp (I * (z + t)) / (z + t)) atTop
      (𝓝 (sinIntegralAuxG z + I * sinIntegralAuxF z)) := by
  have hint : ∀ᶠ T : ℝ in atTop, (cosIntegral (z + T) + I * sinIntegralTail (z + T)) -
      (cosIntegral z + I * sinIntegralTail z) =
        ∫ t in (0 : ℝ)..T, cexp (I * (z + t)) / (z + t) := by
    filter_upwards [eventually_ge_atTop 0] with T hT
    have hmem (t : ℝ) (ht : t ∈ uIcc 0 T) : z + t ∈ slitPlane :=
      add_ofReal_mem_slitPlane hz (by rw [uIcc_of_le hT] at ht; exact ht.1)
    refine ((intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦
      ((hasDerivAt_cosIntegral_add_I_mul_sinIntegralTail
        (hmem t ht)).comp_const_add z t).comp_ofReal)
      (ContinuousOn.intervalIntegrable ?_)).trans (by simp)).symm
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ slitPlane_ne_zero (hmem t ht)
  have h := (((tendsto_cosIntegral_add_I_mul_sinIntegralTail_add_ofReal_atTop z).sub_const
    (cosIntegral z + I * sinIntegralTail z)).congr' hint).const_mul (cexp (-(I * z)))
  convert h using 2
  rw [auxG_add_I_mul_auxF]
  ring

/-- `∫₀^∞ e^{it}/(t + z) dt = g(z) + i f(z)`, and its conjugate. -/
private theorem tendsto_integral_exp_I_mul_div_add {z : ℂ} (hz : z ∈ slitPlane) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (I * t) / (t + z)) atTop
      (𝓝 (sinIntegralAuxG z + I * sinIntegralAuxF z)) := by
  refine (tendsto_exp_mul_integral_exp_div_add_sinIntegralAux hz).congr fun T ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  congr 1 with t
  rw [← mul_div_assoc, ← Complex.exp_add, add_comm z, show -(I * z) + I * (t + z) = I * t by ring]

private theorem tendsto_integral_exp_neg_I_mul_div_add {z : ℂ} (hz : z ∈ slitPlane) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (-(I * t)) / (t + z)) atTop
      (𝓝 (sinIntegralAuxG z - I * sinIntegralAuxF z)) := by
  have h := (continuous_conj.tendsto _).comp
    (tendsto_integral_exp_I_mul_div_add (Complex.conj_mem_slitPlane.mpr hz))
  simp only [Function.comp_def, sinIntegralAuxG_conj hz, sinIntegralAuxF_conj hz, map_add, map_mul,
    conj_conj, conj_I, neg_mul, ← sub_eq_add_neg, ← intervalIntegral.intervalIntegral_conj] at h
  refine h.congr fun T ↦ ?_
  congr 1 with t
  simp [← Complex.exp_conj]

/-- **DLMF 6.7.13**, first integral: `f(z) = ∫₀^∞ sin t/(t + z) dt` for `z ∈ slitPlane`, as an
improper integral. -/
theorem tendsto_integral_sin_div_add_sinIntegralAuxF {z : ℂ} (hz : z ∈ slitPlane) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Complex.sin t / (t + z)) atTop
      (𝓝 (sinIntegralAuxF z)) := by
  have h := ((tendsto_integral_exp_I_mul_div_add hz).sub
    (tendsto_integral_exp_neg_I_mul_div_add hz)).const_mul (2 * I)⁻¹
  have hval : (2 * I)⁻¹ * (sinIntegralAuxG z + I * sinIntegralAuxF z -
      (sinIntegralAuxG z - I * sinIntegralAuxF z)) = sinIntegralAuxF z := by
    field_simp
    ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [← intervalIntegral.integral_sub
    (intervalIntegrable_div_add_of_mem_slitPlane hz (by fun_prop) hT)
    (intervalIntegrable_div_add_of_mem_slitPlane hz (by fun_prop) hT),
    ← intervalIntegral.integral_const_mul]
  congr 1 with t
  rw [mul_comm I, ← neg_mul, Complex.exp_mul_I, ← Complex.cos_sub_sin_I]
  field_simp
  ring

/-- **DLMF 6.7.14**, first integral: `g(z) = ∫₀^∞ cos t/(t + z) dt` for `z ∈ slitPlane`, as an
improper integral. -/
theorem tendsto_integral_cos_div_add_sinIntegralAuxG {z : ℂ} (hz : z ∈ slitPlane) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Complex.cos t / (t + z)) atTop
      (𝓝 (sinIntegralAuxG z)) := by
  have h := ((tendsto_integral_exp_I_mul_div_add hz).add
    (tendsto_integral_exp_neg_I_mul_div_add hz)).const_mul 2⁻¹
  have hval : 2⁻¹ * (sinIntegralAuxG z + I * sinIntegralAuxF z +
      (sinIntegralAuxG z - I * sinIntegralAuxF z)) = sinIntegralAuxG z := by ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [← intervalIntegral.integral_add
    (intervalIntegrable_div_add_of_mem_slitPlane hz (by fun_prop) hT)
    (intervalIntegrable_div_add_of_mem_slitPlane hz (by fun_prop) hT),
    ← intervalIntegral.integral_const_mul]
  congr 1 with t
  rw [mul_comm I, ← neg_mul, Complex.exp_mul_I, ← Complex.cos_sub_sin_I]
  ring

/-! ### The positive real axis -/

/-- `f` is real on the closed positive real axis. -/
theorem sinIntegralAuxF_ofReal_im {x : ℝ} (hx : 0 ≤ x) : (sinIntegralAuxF x).im = 0 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  exact Complex.conj_eq_iff_im.1 (by
    rw [← sinIntegralAuxF_conj (ofReal_mem_slitPlane.2 hx), Complex.conj_ofReal])

/-- `g` is real on the closed positive real axis; `g(0) = −γ` is a junk value. -/
theorem sinIntegralAuxG_ofReal_im {x : ℝ} (hx : 0 ≤ x) : (sinIntegralAuxG x).im = 0 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  exact Complex.conj_eq_iff_im.1 (by
    rw [← sinIntegralAuxG_conj (ofReal_mem_slitPlane.2 hx), Complex.conj_ofReal])

private theorem re_integral_weighted_exp_pos {x : ℝ} (a : ℝ → ℝ)
    (ha : ∀ t, 0 < t → 0 < a t)
    (hint : IntegrableOn (fun t : ℝ ↦ a t * cexp (-(x * t)) / (t ^ 2 + 1)) (Ioi 0)) :
    0 < (∫ t in Ioi (0 : ℝ), a t * cexp (-(x * t)) / (t ^ 2 + 1)).re := by
  rw [← reCLM_apply, ← reCLM.integral_comp_comm hint]
  refine setIntegral_pos_of_ae_pos (by simp) (reCLM.integrable_comp hint) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h : 0 < a t * Real.exp (-(x * t)) / (t ^ 2 + 1) :=
    div_pos (mul_pos (ha t ht) (Real.exp_pos _)) (by positivity)
  rw [← Complex.ofReal_re (a t * Real.exp (-(x * t)) / (t ^ 2 + 1))] at h
  push_cast at h
  exact h

/-- `f(x) > 0` for `x ≥ 0`, from its Laplace integral DLMF 6.7.13. -/
theorem sinIntegralAuxF_ofReal_re_pos {x : ℝ} (hx : 0 ≤ x) : 0 < (sinIntegralAuxF x).re := by
  have hz : 0 ≤ (x : ℂ).re := by rwa [Complex.ofReal_re]
  rw [sinIntegralAuxF_eq_integral hz]
  simpa using re_integral_weighted_exp_pos (x := x) (fun _ ↦ 1) (fun _ _ ↦ one_pos)
    (by simpa using integrableOn_exp_neg_mul_div_sq_add_one hz)

/-- `g(x) > 0` for `x > 0`, from its Laplace integral DLMF 6.7.14. -/
theorem sinIntegralAuxG_ofReal_re_pos {x : ℝ} (hx : 0 < x) : 0 < (sinIntegralAuxG x).re := by
  have hz : 0 < (x : ℂ).re := by rwa [Complex.ofReal_re]
  rw [sinIntegralAuxG_eq_integral hz]
  exact re_integral_weighted_exp_pos (x := x) id (fun _ ht ↦ ht)
    (integrableOn_mul_exp_neg_mul_div_sq_add_one hz)

/-! ### Limits at the cut -/

/-- If `z → −x` along a filter and
`Ci(z) → Ci(x) + c`, then `g(z) + i f(z) → g(x) − i f(x) + (πi − c) e^{ix}`. -/
private theorem tendsto_auxG_add_I_mul_auxF_of_tendsto {l : Filter ℝ} {u : ℝ → ℂ} {x c : ℂ}
    (hu : Tendsto u l (𝓝 (-x)))
    (hCi : Tendsto (fun y ↦ cosIntegral (u y)) l (𝓝 (cosIntegral x + c))) :
    Tendsto (fun y ↦ sinIntegralAuxG (u y) + I * sinIntegralAuxF (u y)) l
      (𝓝 (sinIntegralAuxG x - I * sinIntegralAuxF x + (π * I - c) * cexp (I * x))) := by
  have hsi : Continuous sinIntegralTail := differentiable_sinIntegralTail.continuous
  have he : Continuous fun z : ℂ ↦ -cexp (-(I * z)) := by fun_prop
  have h := ((he.tendsto _).comp hu).mul (hCi.add (((hsi.tendsto _).comp hu).const_mul I))
  simp only [Function.comp_def, ← auxG_add_I_mul_auxF] at h
  convert h using 2
  rw [sinIntegralTail_neg, show -(I * -x) = x * I by ring, mul_comm I (x : ℂ), Complex.exp_mul_I,
    sinIntegralAuxF_def, sinIntegralAuxG_def]
  linear_combination -(Complex.sin x * sinIntegralTail x) * I_sq

/-- The left side of DLMF 6.7.12 on the upper side of the cut: for `x > 0`,
`g(−x + iy) + i f(−x + iy) → g(x) − i f(x)` as `y → 0+`. By DLMF 6.4.6–6.4.7
(`TauCeti.sinIntegralAuxF_continuation_add_pi_mul_I` and
`TauCeti.sinIntegralAuxG_continuation_add_pi_mul_I`) this is the value of the continuation of
`g + i f` at `ln x + πi`. -/
theorem tendsto_sinIntegralAux_neg_add_mul_I {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ sinIntegralAuxG (-x + y * I) + I * sinIntegralAuxF (-x + y * I)) (𝓝[>] 0)
      (𝓝 (sinIntegralAuxG x - I * sinIntegralAuxF x)) := by
  have h := tendsto_auxG_add_I_mul_auxF_of_tendsto (l := 𝓝[>] 0) (u := fun y ↦ -x + y * I)
    (by simpa using
      (Real.tendsto_ofReal_add_mul_I_nhdsWithin_im_pos (-x)).mono_right nhdsWithin_le_nhds)
    (tendsto_cosIntegral_neg_add_mul_I hx)
  convert h using 2
  ring

/-- The left side of DLMF 6.7.12 on the lower side of the cut: for `x > 0`,
`g(−x − iy) + i f(−x − iy) → g(x) − i f(x) + 2πi e^{ix}` as `y → 0+`. By DLMF 6.4.6–6.4.7
(`TauCeti.sinIntegralAuxF_continuation_sub_pi_mul_I` and
`TauCeti.sinIntegralAuxG_continuation_sub_pi_mul_I`) this is the value of the continuation of
`g + i f` at `ln x − πi`. -/
theorem tendsto_sinIntegralAux_neg_sub_mul_I {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ sinIntegralAuxG (-x - y * I) + I * sinIntegralAuxF (-x - y * I)) (𝓝[>] 0)
      (𝓝 (sinIntegralAuxG x - I * sinIntegralAuxF x + 2 * π * I * cexp (I * x))) := by
  have h := tendsto_auxG_add_I_mul_auxF_of_tendsto (l := 𝓝[>] 0)
    (by simpa using
      (Real.tendsto_ofReal_sub_mul_I_nhdsWithin_im_neg (-x)).mono_right nhdsWithin_le_nhds)
    (by simpa only [sub_eq_add_neg] using tendsto_cosIntegral_neg_sub_mul_I hx)
  convert h using 2
  ring

/-- **DLMF 6.7.12** on the upper side of the cut: for `x > 0`, the limit as `y → 0+` of
`e^{−iz} ∫_z^∞ e^{it}/t dt` at `z = −x + iy` is `g(x) − i f(x)`, the limit of `g(z) + i f(z)` in
`TauCeti.tendsto_sinIntegralAux_neg_add_mul_I`. The integral is the improper integral along the
horizontal ray. -/
theorem tendsto_limUnder_integral_exp_div_neg_add_mul_I_sinIntegralAux {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ limUnder atTop fun T : ℝ ↦ cexp (-(I * (-x + y * I))) *
        ∫ t in (0 : ℝ)..T, cexp (I * (-x + y * I + t)) / (-x + y * I + t)) (𝓝[>] 0)
      (𝓝 (sinIntegralAuxG x - I * sinIntegralAuxF x)) := by
  refine (tendsto_sinIntegralAux_neg_add_mul_I hx).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (tendsto_exp_mul_integral_exp_div_add_sinIntegralAux
    (Or.inr (by simpa using (mem_Ioi.1 hy).ne'))).limUnder_eq.symm

/-- **DLMF 6.7.12** on the lower side of the cut: for `x > 0`, the limit as `y → 0+` of
`e^{−iz} ∫_z^∞ e^{it}/t dt` at `z = −x − iy` is `g(x) − i f(x) + 2πi e^{ix}`, the limit of
`g(z) + i f(z)` in `TauCeti.tendsto_sinIntegralAux_neg_sub_mul_I`. The integral is the improper
integral along the horizontal ray. -/
theorem tendsto_limUnder_integral_exp_div_neg_sub_mul_I_sinIntegralAux {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ limUnder atTop fun T : ℝ ↦ cexp (-(I * (-x - y * I))) *
        ∫ t in (0 : ℝ)..T, cexp (I * (-x - y * I + t)) / (-x - y * I + t)) (𝓝[>] 0)
      (𝓝 (sinIntegralAuxG x - I * sinIntegralAuxF x + 2 * π * I * cexp (I * x))) := by
  refine (tendsto_sinIntegralAux_neg_sub_mul_I hx).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (tendsto_exp_mul_integral_exp_div_add_sinIntegralAux
    (Or.inr (by simpa using (mem_Ioi.1 hy).ne'))).limUnder_eq.symm

end TauCeti
