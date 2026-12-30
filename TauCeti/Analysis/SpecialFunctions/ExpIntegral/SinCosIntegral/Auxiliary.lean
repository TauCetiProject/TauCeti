/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.SinCosIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Complex.ClosedHalfPlane
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.LaplaceTransform.Decay
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.Analysis.LaplaceTransform.RealPart
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.Analysis.SpecialFunctions.ExpIntegral.IntegralRepresentations
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Integral.Exp.Complex

/-!
# Auxiliary functions of the sine and cosine integrals

The auxiliary functions of DLMF §6.2(ii),

* `f(z) = Ci(z) sin z − si(z) cos z` (DLMF 6.2.17) and
* `g(z) = −Ci(z) cos z − si(z) sin z` (DLMF 6.2.18),

are holomorphic on `slitPlane`. In terms of them, `Si(z) = π/2 − f(z) cos z − g(z) sin z` and
`Ci(z) = f(z) sin z − g(z) cos z` (DLMF 6.2.19–6.2.20). For large real `x` they decay like
`1/x` and `1/x²` with no oscillating factor, so they carry the asymptotic behaviour of `Si` and
`Ci`.

This file proves the differential equations, the continuation formulas and the integral
representations of DLMF §6.4 and §6.7, together with the behaviour of `f` and `g` on the
positive real axis.

## Main definitions

* `TauCeti.sinIntegralAuxF`, `TauCeti.sinIntegralAuxG`: `f(z)` and `g(z)`.

## Main results

* `TauCeti.sinIntegral_eq_sinIntegralAux`, `TauCeti.sinIntegralTail_eq_sinIntegralAux`,
  `TauCeti.cosIntegral_eq_sinIntegralAux`: DLMF 6.2.19–6.2.20.
* `TauCeti.hasDerivAt_sinIntegralAuxF`, `TauCeti.hasDerivAt_sinIntegralAuxG`: DLMF 6.2.21,
  `f′ = −g` and `g′ = f − 1/z` on `slitPlane`.
* `TauCeti.sinIntegralAuxF_conj`, `TauCeti.sinIntegralAuxF_ofReal_im` and their `g` companions:
  conjugation symmetry on `slitPlane` and reality on the closed positive real axis.
* `TauCeti.sinIntegralAuxF_continuation_add_pi_mul_I`,
  `TauCeti.sinIntegralAuxF_continuation_sub_pi_mul_I` and their `g` companions: DLMF 6.4.6–6.4.7
  in logarithmic coordinates, with `TauCeti.sinIntegralAuxF_exp` and `TauCeti.sinIntegralAuxG_exp`
  on the principal sheet and `TauCeti.sinIntegralAuxF_neg_eq_pi_mul_exp_I_mul_sub` and its
  companions on the principal branch: `f(−z) = π e^{∓iz} − f(z)` and
  `g(−z) = g(z) ∓ πi e^{∓iz}` for `±Im z < 0`.
  `TauCeti.tendsto_sinIntegralAuxF_neg_add_mul_I_nhdsGT` and its companions give the limits from
  the two banks of the cut.
* `TauCeti.tendsto_exp_mul_integral_exp_div_add_atTop`: DLMF 6.7.12,
  `g(z) + i f(z) = e^{−iz} ∫_z^∞ e^{it}/t dt` for `z ∈ slitPlane`, along the horizontal ray as an
  improper integral. `TauCeti.tendsto_limUnder_exp_mul_integral_exp_div_neg_add_mul_I_nhdsGT` and
  `TauCeti.tendsto_limUnder_exp_mul_integral_exp_div_neg_add_mul_I_nhdsLT` give the limits of the
  ray integral from the two banks of the cut, which are the values of `g + i f` at `ln x ± πi`.
* `TauCeti.tendsto_integral_sin_div_ofReal_add_atTop`,
  `TauCeti.tendsto_integral_cos_div_ofReal_add_atTop`: the first integrals of DLMF 6.7.13–6.7.14,
  `f(z) = ∫₀^∞ sin t/(t + z) dt` and `g(z) = ∫₀^∞ cos t/(t + z) dt` for `z ∈ slitPlane`.
* `TauCeti.sinIntegralAuxF_eq_integral`: the second integral of DLMF 6.7.13,
  `f(z) = ∫₀^∞ e^{−zt}/(t² + 1) dt` for `Re z ≥ 0`.
* `TauCeti.sinIntegralAuxG_eq_integral`,
  `TauCeti.tendsto_integral_mul_exp_neg_mul_div_sq_add_one_atTop`: the second integral of
  DLMF 6.7.14, `g(z) = ∫₀^∞ t e^{−zt}/(t² + 1) dt`, as a Lebesgue integral for `Re z > 0` and as
  an improper integral for `Re z ≥ 0`, `z ≠ 0`.
* `TauCeti.tendsto_mul_sinIntegralAuxF_ofReal_atTop`,
  `TauCeti.tendsto_sq_mul_sinIntegralAuxG_ofReal_atTop`: `x f(x) → 1` and `x² g(x) → 1` as
  `x → +∞`.
* `TauCeti.sinIntegralAuxF_ofReal_re_pos`, `TauCeti.sinIntegralAuxG_ofReal_re_pos`: `f(x) > 0`
  for `x ≥ 0` and `g(x) > 0` for `x > 0`.
* `TauCeti.sinIntegralAuxF_zero`: `f(0) = π/2`.

## Implementation notes

The ray integrals follow from the primitive `−Ci(u) ∓ i si(u)` of `−e^{±iu}/u` and the vanishing
of `Ci` and `si` at the far end of every horizontal ray. For `Re z > 0` the Laplace integrals
`F` and `G` have closed forms through `E₁(±iz)` (`TauCeti.integral_exp_neg_mul_div_sq_add_sq`,
`TauCeti.tendsto_integral_mul_exp_neg_mul_div_sq_add_sq`), and so have `Si` and `Ci`
(DLMF 6.5.5–6.5.6); comparing them gives `f = F` and `g = G`. The first integral extends to the
imaginary axis by dominated convergence. For the second, an integration by parts writes `z G(z)`
as the integral of `e^{−zt}(1 − t²)/(t² + 1)²`, which is continuous up to the imaginary axis; the
improper integral over `[0, T]` is handled by the same integration by parts.

## References

* NIST *Digital Library of Mathematical Functions*, §6.2(ii), §6.4 and §6.7(iii),
  <https://dlmf.nist.gov/6.2>.
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Ch. 2, §3.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate

namespace TauCeti

/-! ### Definitions and the relations with `Si` and `Ci` -/

/-- The auxiliary function `f(z) = Ci(z) sin z − si(z) cos z` of the sine and cosine integrals
(DLMF 6.2.17). It is holomorphic on `slitPlane`. -/
def sinIntegralAuxF (z : ℂ) : ℂ :=
  cosIntegral z * Complex.sin z - sinIntegralTail z * Complex.cos z

/-- The defining formula DLMF 6.2.17. -/
theorem sinIntegralAuxF_def (z : ℂ) :
    sinIntegralAuxF z = cosIntegral z * Complex.sin z - sinIntegralTail z * Complex.cos z :=
  (rfl)

/-- The auxiliary function `g(z) = −Ci(z) cos z − si(z) sin z` of the sine and cosine integrals
(DLMF 6.2.18). It is holomorphic on `slitPlane`; at `z = 0` it takes the junk value `−γ`
inherited from `Ci(0)`. -/
def sinIntegralAuxG (z : ℂ) : ℂ :=
  -cosIntegral z * Complex.cos z - sinIntegralTail z * Complex.sin z

/-- The defining formula DLMF 6.2.18. -/
theorem sinIntegralAuxG_def (z : ℂ) :
    sinIntegralAuxG z = -cosIntegral z * Complex.cos z - sinIntegralTail z * Complex.sin z :=
  (rfl)

/-- **DLMF 6.2.19** for the tail: `si(z) = −f(z) cos z − g(z) sin z`. -/
theorem sinIntegralTail_eq_sinIntegralAux (z : ℂ) :
    sinIntegralTail z =
      -sinIntegralAuxF z * Complex.cos z - sinIntegralAuxG z * Complex.sin z := by
  rw [sinIntegralAuxF_def, sinIntegralAuxG_def]
  linear_combination (-sinIntegralTail z) * Complex.sin_sq_add_cos_sq z

/-- **DLMF 6.2.19**: `Si(z) = π/2 − f(z) cos z − g(z) sin z`. -/
theorem sinIntegral_eq_sinIntegralAux (z : ℂ) :
    sinIntegral z =
      π / 2 - sinIntegralAuxF z * Complex.cos z - sinIntegralAuxG z * Complex.sin z := by
  linear_combination sinIntegralTail_eq_sinIntegralAux z - sinIntegralTail_def z

/-- **DLMF 6.2.20**: `Ci(z) = f(z) sin z − g(z) cos z`. -/
theorem cosIntegral_eq_sinIntegralAux (z : ℂ) :
    cosIntegral z = sinIntegralAuxF z * Complex.sin z - sinIntegralAuxG z * Complex.cos z := by
  rw [sinIntegralAuxF_def, sinIntegralAuxG_def]
  linear_combination (-cosIntegral z) * Complex.sin_sq_add_cos_sq z

/-- For a sign `s = ±1`, `cos z + s i sin z = e^{s i z}`. -/
private theorem cos_add_sign_mul_I_mul_sin {s : ℂ} (hs : s = 1 ∨ s = -1) (z : ℂ) :
    Complex.cos z + s * I * Complex.sin z = cexp (s * I * z) := by
  rcases hs with rfl | rfl
  · rw [show (1 : ℂ) * I * z = z * I by ring, Complex.exp_mul_I]
    ring
  · rw [show (-1 : ℂ) * I * z = -z * I by ring, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg]
    ring

/-- For a sign `s = ±1`, `(s i)² = −1`. -/
private theorem sign_mul_I_sq {s : ℂ} (hs : s = 1 ∨ s = -1) : (s * I) ^ 2 = -1 := by
  rcases hs with rfl | rfl <;> simp

/-- For a sign `s = ±1`, `e^{s i z} (g(z) + s i f(z)) = −Ci(z) − s i si(z)`: both signs of the
relation behind DLMF 6.7.12. -/
theorem exp_mul_sinIntegralAuxG_add_mul_sinIntegralAuxF {s : ℂ} (hs : s = 1 ∨ s = -1) (z : ℂ) :
    cexp (s * I * z) * (sinIntegralAuxG z + s * I * sinIntegralAuxF z) =
      -cosIntegral z - s * I * sinIntegralTail z := by
  rw [← cos_add_sign_mul_I_mul_sin hs, sinIntegralAuxF_def, sinIntegralAuxG_def]
  linear_combination (-cosIntegral z - s * I * sinIntegralTail z) * Complex.sin_sq_add_cos_sq z +
    (cosIntegral z * Complex.sin z ^ 2 - sinIntegralTail z * Complex.cos z * Complex.sin z) *
      sign_mul_I_sq hs

/-! ### Derivatives, values and symmetry -/

/-- **DLMF 6.2.21**: `f′(z) = −g(z)` on `slitPlane`. -/
theorem hasDerivAt_sinIntegralAuxF {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt sinIntegralAuxF (-sinIntegralAuxG z) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (((hasDerivAt_cosIntegral hz).mul (Complex.hasDerivAt_sin z)).sub
    ((hasDerivAt_sinIntegralTail hz0).mul (Complex.hasDerivAt_cos z))).congr_deriv ?_
  rw [sinIntegralAuxG_def]
  field_simp
  ring

/-- **DLMF 6.2.21**: `g′(z) = f(z) − 1/z` on `slitPlane`. -/
theorem hasDerivAt_sinIntegralAuxG {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt sinIntegralAuxG (sinIntegralAuxF z - 1 / z) z := by
  have hz0 := slitPlane_ne_zero hz
  refine ((((hasDerivAt_cosIntegral hz).neg).mul (Complex.hasDerivAt_cos z)).sub
    ((hasDerivAt_sinIntegralTail hz0).mul (Complex.hasDerivAt_sin z))).congr_deriv ?_
  rw [sinIntegralAuxF_def, Pi.neg_apply]
  field_simp
  linear_combination (-1 : ℂ) * Complex.sin_sq_add_cos_sq z

/-- `f` is holomorphic on `slitPlane`. -/
theorem differentiableOn_sinIntegralAuxF : DifferentiableOn ℂ sinIntegralAuxF slitPlane :=
  fun _ hz ↦ (hasDerivAt_sinIntegralAuxF hz).differentiableAt.differentiableWithinAt

/-- `g` is holomorphic on `slitPlane`. -/
theorem differentiableOn_sinIntegralAuxG : DifferentiableOn ℂ sinIntegralAuxG slitPlane :=
  fun _ hz ↦ (hasDerivAt_sinIntegralAuxG hz).differentiableAt.differentiableWithinAt

/-- `f′ = −g` on `slitPlane`. -/
@[simp]
theorem deriv_sinIntegralAuxF {z : ℂ} (hz : z ∈ slitPlane) :
    deriv sinIntegralAuxF z = -sinIntegralAuxG z :=
  (hasDerivAt_sinIntegralAuxF hz).deriv

/-- `g′(z) = f(z) − 1/z` on `slitPlane`. -/
@[simp]
theorem deriv_sinIntegralAuxG {z : ℂ} (hz : z ∈ slitPlane) :
    deriv sinIntegralAuxG z = sinIntegralAuxF z - 1 / z :=
  (hasDerivAt_sinIntegralAuxG hz).deriv

/-- `f(0) = π/2`, the limit of `f` at `0`. -/
@[simp]
theorem sinIntegralAuxF_zero : sinIntegralAuxF 0 = π / 2 := by
  simp [sinIntegralAuxF_def, sinIntegralTail_zero]

/-- `f(conj z)` is the conjugate of `f(z)` on `slitPlane`. -/
theorem sinIntegralAuxF_conj {z : ℂ} (hz : z ∈ slitPlane) :
    sinIntegralAuxF (conj z) = conj (sinIntegralAuxF z) := by
  simp only [sinIntegralAuxF_def, cosIntegral_conj hz, sinIntegralTail_conj, ← Complex.sin_conj,
    ← Complex.cos_conj, map_sub, map_mul]

/-- `g(conj z)` is the conjugate of `g(z)` on `slitPlane`. -/
theorem sinIntegralAuxG_conj {z : ℂ} (hz : z ∈ slitPlane) :
    sinIntegralAuxG (conj z) = conj (sinIntegralAuxG z) := by
  simp only [sinIntegralAuxG_def, cosIntegral_conj hz, sinIntegralTail_conj, ← Complex.sin_conj,
    ← Complex.cos_conj, map_sub, map_mul, map_neg]

/-- `f` is real on the closed positive real axis. -/
theorem sinIntegralAuxF_ofReal_im {x : ℝ} (hx : 0 ≤ x) : (sinIntegralAuxF x).im = 0 := by
  have hCi := cosIntegral_ofReal_im hx
  simp [sinIntegralAuxF_def, sinIntegralTail_ofReal, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    hCi]

/-- `g` is real on the closed positive real axis (where `g(0) = −γ` is a junk value). -/
theorem sinIntegralAuxG_ofReal_im {x : ℝ} (hx : 0 ≤ x) : (sinIntegralAuxG x).im = 0 := by
  have hCi := cosIntegral_ofReal_im hx
  simp [sinIntegralAuxG_def, sinIntegralTail_ofReal, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    hCi]

/-! ### Continuation across the cut -/

/-- The computation behind DLMF 6.4.6: for a sign `σ = ±1` and `C' = C + σπi`,
`C' sin(−u) − si(−u) cos(−u) = π e^{−σ i u} − (C sin u − si(u) cos u)`. With `C = Ci(z)` and
`C' = Ci(−z)` it relates `f(−z)` to `f(z)`; with the continuation of `Ci` to the logarithmic plane
it gives the continuation of `f`. -/
private theorem mul_sin_neg_sub_sinIntegralTail_mul_cos_neg {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    {u C C' : ℂ} (h : C' = C + σ * π * I) :
    C' * Complex.sin (-u) - sinIntegralTail (-u) * Complex.cos (-u) =
      π * cexp (-σ * I * u) - (C * Complex.sin u - sinIntegralTail u * Complex.cos u) := by
  rw [← cos_add_sign_mul_I_mul_sin (s := -σ) (by rcases hσ with rfl | rfl <;> norm_num), h,
    sinIntegralTail_neg, Complex.sin_neg, Complex.cos_neg]
  ring

/-- The computation behind DLMF 6.4.7: for a sign `σ = ±1` and `C' = C + σπi`,
`−C' cos(−u) − si(−u) sin(−u) = (−C cos u − si(u) sin u) − σπi e^{−σ i u}`. -/
private theorem neg_mul_cos_neg_sub_sinIntegralTail_mul_sin_neg {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    {u C C' : ℂ} (h : C' = C + σ * π * I) :
    -C' * Complex.cos (-u) - sinIntegralTail (-u) * Complex.sin (-u) =
      (-C * Complex.cos u - sinIntegralTail u * Complex.sin u) - σ * π * I * cexp (-σ * I * u) := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [← cos_add_sign_mul_I_mul_sin (s := -σ) (by rcases hσ with rfl | rfl <;> norm_num), h,
    sinIntegralTail_neg, Complex.sin_neg, Complex.cos_neg]
  linear_combination ((π : ℂ) * Complex.sin u) * hσ2 + (-(π : ℂ) * σ ^ 2 * Complex.sin u) * I_sq

/-- **DLMF 6.4.6** on the principal branch, `f(z e^{−πi}) = π e^{iz} − f(z)`: for `z` in the open
upper half-plane or on the negative real axis, where `ph(−z) = ph z − π`. -/
theorem sinIntegralAuxF_neg_eq_pi_mul_exp_I_mul_sub {z : ℂ}
    (hz : 0 < z.im ∨ z.im = 0 ∧ z.re < 0) :
    sinIntegralAuxF (-z) = π * cexp (I * z) - sinIntegralAuxF z := by
  rw [sinIntegralAuxF_def, sinIntegralAuxF_def, mul_sin_neg_sub_sinIntegralTail_mul_cos_neg
    (σ := -1) (.inr rfl) (C := cosIntegral z) (C' := cosIntegral (-z))
    (by rw [cosIntegral_neg_eq_sub_pi_mul_I hz]; ring)]
  ring_nf

/-- **DLMF 6.4.6** on the principal branch, `f(z e^{πi}) = π e^{−iz} − f(z)`: for `z` in the open
lower half-plane or on the positive real axis, where `ph(−z) = ph z + π`. -/
theorem sinIntegralAuxF_neg_eq_pi_mul_exp_neg_I_mul_sub {z : ℂ}
    (hz : z.im < 0 ∨ z.im = 0 ∧ 0 < z.re) :
    sinIntegralAuxF (-z) = π * cexp (-(I * z)) - sinIntegralAuxF z := by
  rw [sinIntegralAuxF_def, sinIntegralAuxF_def, mul_sin_neg_sub_sinIntegralTail_mul_cos_neg
    (σ := 1) (.inl rfl) (C := cosIntegral z) (C' := cosIntegral (-z))
    (by rw [cosIntegral_neg_eq_add_pi_mul_I hz]; ring)]
  ring_nf

/-- **DLMF 6.4.7** on the principal branch, `g(z e^{−πi}) = πi e^{iz} + g(z)`: for `z` in the open
upper half-plane or on the negative real axis. -/
theorem sinIntegralAuxG_neg_eq_pi_mul_I_mul_exp_I_mul_add {z : ℂ}
    (hz : 0 < z.im ∨ z.im = 0 ∧ z.re < 0) :
    sinIntegralAuxG (-z) = π * I * cexp (I * z) + sinIntegralAuxG z := by
  rw [sinIntegralAuxG_def, sinIntegralAuxG_def, neg_mul_cos_neg_sub_sinIntegralTail_mul_sin_neg
    (σ := -1) (.inr rfl) (C := cosIntegral z) (C' := cosIntegral (-z))
    (by rw [cosIntegral_neg_eq_sub_pi_mul_I hz]; ring)]
  ring_nf

/-- **DLMF 6.4.7** on the principal branch, `g(z e^{πi}) = −πi e^{−iz} + g(z)`: for `z` in the
open lower half-plane or on the positive real axis. -/
theorem sinIntegralAuxG_neg_eq_neg_pi_mul_I_mul_exp_neg_I_mul_add {z : ℂ}
    (hz : z.im < 0 ∨ z.im = 0 ∧ 0 < z.re) :
    sinIntegralAuxG (-z) = -(π * I * cexp (-(I * z))) + sinIntegralAuxG z := by
  rw [sinIntegralAuxG_def, sinIntegralAuxG_def, neg_mul_cos_neg_sub_sinIntegralTail_mul_sin_neg
    (σ := 1) (.inl rfl) (C := cosIntegral z) (C' := cosIntegral (-z))
    (by rw [cosIntegral_neg_eq_add_pi_mul_I hz]; ring)]
  ring_nf

/-- On the principal sheet, `f(e^w) = (−Cin(e^w) + w + γ) sin e^w − si(e^w) cos e^w` for
`−π < Im w ≤ π`; the right side continues `f` to the logarithmic plane. -/
theorem sinIntegralAuxF_exp {w : ℂ} (hw₁ : -π < w.im) (hw₂ : w.im ≤ π) :
    sinIntegralAuxF (cexp w) =
      (-cosIntegralCin (cexp w) + w + Real.eulerMascheroniConstant) * Complex.sin (cexp w) -
        sinIntegralTail (cexp w) * Complex.cos (cexp w) := by
  rw [sinIntegralAuxF_def, cosIntegral_exp hw₁ hw₂]

/-- On the principal sheet, `g(e^w) = −(−Cin(e^w) + w + γ) cos e^w − si(e^w) sin e^w` for
`−π < Im w ≤ π`; the right side continues `g` to the logarithmic plane. -/
theorem sinIntegralAuxG_exp {w : ℂ} (hw₁ : -π < w.im) (hw₂ : w.im ≤ π) :
    sinIntegralAuxG (cexp w) =
      -(-cosIntegralCin (cexp w) + w + Real.eulerMascheroniConstant) * Complex.cos (cexp w) -
        sinIntegralTail (cexp w) * Complex.sin (cexp w) := by
  rw [sinIntegralAuxG_def, cosIntegral_exp hw₁ hw₂]

/-- **DLMF 6.4.6** on the logarithmic plane, upper sign: the continuation of `f` (see
`sinIntegralAuxF_exp`) satisfies `f(e^{w + πi}) = π e^{−i e^w} − f(e^w)`. -/
theorem sinIntegralAuxF_continuation_add_pi_mul_I (w : ℂ) :
    (-cosIntegralCin (cexp (w + π * I)) + (w + π * I) + Real.eulerMascheroniConstant) *
        Complex.sin (cexp (w + π * I)) -
      sinIntegralTail (cexp (w + π * I)) * Complex.cos (cexp (w + π * I)) =
      π * cexp (-(I * cexp w)) -
        ((-cosIntegralCin (cexp w) + w + Real.eulerMascheroniConstant) * Complex.sin (cexp w) -
          sinIntegralTail (cexp w) * Complex.cos (cexp w)) := by
  rw [Complex.exp_add_pi_mul_I, mul_sin_neg_sub_sinIntegralTail_mul_cos_neg (σ := 1) (.inl rfl)
    (C := -cosIntegralCin (cexp w) + w + Real.eulerMascheroniConstant)
    (by rw [cosIntegralCin_neg]; ring)]
  ring_nf

/-- **DLMF 6.4.6** on the logarithmic plane, lower sign: the continuation of `f` satisfies
`f(e^{w − πi}) = π e^{i e^w} − f(e^w)`. -/
theorem sinIntegralAuxF_continuation_sub_pi_mul_I (w : ℂ) :
    (-cosIntegralCin (cexp (w - π * I)) + (w - π * I) + Real.eulerMascheroniConstant) *
        Complex.sin (cexp (w - π * I)) -
      sinIntegralTail (cexp (w - π * I)) * Complex.cos (cexp (w - π * I)) =
      π * cexp (I * cexp w) -
        ((-cosIntegralCin (cexp w) + w + Real.eulerMascheroniConstant) * Complex.sin (cexp w) -
          sinIntegralTail (cexp w) * Complex.cos (cexp w)) := by
  rw [Complex.exp_sub_pi_mul_I, mul_sin_neg_sub_sinIntegralTail_mul_cos_neg (σ := -1) (.inr rfl)
    (C := -cosIntegralCin (cexp w) + w + Real.eulerMascheroniConstant)
    (by rw [cosIntegralCin_neg]; ring)]
  ring_nf

/-- **DLMF 6.4.7** on the logarithmic plane, upper sign: the continuation of `g` (see
`sinIntegralAuxG_exp`) satisfies `g(e^{w + πi}) = −πi e^{−i e^w} + g(e^w)`. -/
theorem sinIntegralAuxG_continuation_add_pi_mul_I (w : ℂ) :
    -(-cosIntegralCin (cexp (w + π * I)) + (w + π * I) + Real.eulerMascheroniConstant) *
        Complex.cos (cexp (w + π * I)) -
      sinIntegralTail (cexp (w + π * I)) * Complex.sin (cexp (w + π * I)) =
      -(π * I * cexp (-(I * cexp w))) +
        (-(-cosIntegralCin (cexp w) + w + Real.eulerMascheroniConstant) * Complex.cos (cexp w) -
          sinIntegralTail (cexp w) * Complex.sin (cexp w)) := by
  rw [Complex.exp_add_pi_mul_I, neg_mul_cos_neg_sub_sinIntegralTail_mul_sin_neg (σ := 1)
    (.inl rfl) (C := -cosIntegralCin (cexp w) + w + Real.eulerMascheroniConstant)
    (by rw [cosIntegralCin_neg]; ring)]
  ring_nf

/-- **DLMF 6.4.7** on the logarithmic plane, lower sign: the continuation of `g` satisfies
`g(e^{w − πi}) = πi e^{i e^w} + g(e^w)`. -/
theorem sinIntegralAuxG_continuation_sub_pi_mul_I (w : ℂ) :
    -(-cosIntegralCin (cexp (w - π * I)) + (w - π * I) + Real.eulerMascheroniConstant) *
        Complex.cos (cexp (w - π * I)) -
      sinIntegralTail (cexp (w - π * I)) * Complex.sin (cexp (w - π * I)) =
      π * I * cexp (I * cexp w) +
        (-(-cosIntegralCin (cexp w) + w + Real.eulerMascheroniConstant) * Complex.cos (cexp w) -
          sinIntegralTail (cexp w) * Complex.sin (cexp w)) := by
  rw [Complex.exp_sub_pi_mul_I, neg_mul_cos_neg_sub_sinIntegralTail_mul_sin_neg (σ := -1)
    (.inr rfl) (C := -cosIntegralCin (cexp w) + w + Real.eulerMascheroniConstant)
    (by rw [cosIntegralCin_neg]; ring)]
  ring_nf

/-! ### Integrals along the horizontal ray -/

/-- For a sign `s = ±1`, `−Ci(u) − s i si(u)` is a primitive of `−e^{s i u}/u` on `slitPlane`. -/
private theorem hasDerivAt_neg_cosIntegral_sub_mul_sinIntegralTail {s : ℂ} (hs : s = 1 ∨ s = -1)
    {u : ℂ} (hu : u ∈ slitPlane) :
    HasDerivAt (fun u ↦ -cosIntegral u - s * I * sinIntegralTail u) (-cexp (s * I * u) / u) u := by
  refine ((hasDerivAt_cosIntegral hu).neg.sub
    ((hasDerivAt_sinIntegralTail (slitPlane_ne_zero hu)).const_mul (s * I))).congr_deriv ?_
  rw [← cos_add_sign_mul_I_mul_sin hs]
  ring

/-- For `z ∈ slitPlane` and `T ≥ 0`, `t ↦ e^{cit}/(t + z)` is integrable on `[0, T]`. -/
private theorem intervalIntegrable_exp_mul_I_div_add (c : ℂ) {z : ℂ} (hz : z ∈ slitPlane)
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t : ℝ ↦ cexp (c * I * t) / (t + z)) volume 0 T := by
  refine ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
  intro t ht
  rw [uIcc_of_le hT] at ht
  exact slitPlane_ne_zero (ofReal_add_mem_slitPlane hz ht.1)

/-- For a sign `s = ±1` and `z ∈ slitPlane`, `∫₀^T e^{s i t}/(t + z) dt → g(z) + s i f(z)` as
`T → ∞`. -/
private theorem tendsto_integral_exp_sign_mul_I_div_add {s : ℂ} (hs : s = 1 ∨ s = -1) {z : ℂ}
    (hz : z ∈ slitPlane) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (s * I * t) / (t + z)) atTop
      (𝓝 (sinIntegralAuxG z + s * I * sinIntegralAuxF z)) := by
  set Φ : ℂ → ℂ := fun u ↦ -cosIntegral u - s * I * sinIntegralTail u with hΦ
  have he : cexp (-(s * I * z)) * cexp (s * I * z) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  -- the value of the integral over `[0, T]`, for `T ≥ 0`
  have hint (T : ℝ) (hT : 0 ≤ T) : ∫ t in (0 : ℝ)..T, cexp (s * I * t) / (t + z) =
      cexp (-(s * I * z)) * (Φ z - Φ (z + T)) := by
    have hmem (t : ℝ) (ht : t ∈ uIcc 0 T) : z + t ∈ slitPlane :=
      add_ofReal_mem_slitPlane hz (by rw [uIcc_of_le hT] at ht; exact ht.1)
    have hderiv (t : ℝ) (ht : t ∈ uIcc 0 T) : HasDerivAt (fun t : ℝ ↦ -(cexp (-(s * I * z)) *
        Φ (z + t))) (cexp (s * I * t) / (t + z)) t := by
      refine ((((hasDerivAt_neg_cosIntegral_sub_mul_sinIntegralTail hs (hmem t ht)).comp_const_add
        z t).comp_ofReal).const_mul _).neg.congr_deriv ?_
      rw [mul_add, Complex.exp_add, add_comm (t : ℂ) z]
      field_simp
      linear_combination (z + t)⁻¹ * he
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
    · simp only [Complex.ofReal_zero, add_zero]
      ring
    · exact intervalIntegrable_exp_mul_I_div_add s hz hT
  have hlim : Tendsto (fun T : ℝ ↦ Φ (z + T)) atTop (𝓝 0) := by
    simpa [hΦ] using ((tendsto_cosIntegral_add_ofReal_atTop z).neg.sub
      ((tendsto_sinIntegralTail_add_ofReal_atTop z).const_mul (s * I)))
  have hval : cexp (-(s * I * z)) * (Φ z - 0) =
      sinIntegralAuxG z + s * I * sinIntegralAuxF z := by
    rw [sub_zero, hΦ]
    dsimp only
    rw [← exp_mul_sinIntegralAuxG_add_mul_sinIntegralAuxF hs, ← mul_assoc, he, one_mul]
  rw [← hval]
  refine (tendsto_const_nhds.sub hlim |>.const_mul _).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  exact (hint T hT).symm

/-- **DLMF 6.7.12**: `g(z) + i f(z) = e^{−iz} ∫_z^∞ e^{it}/t dt` for `z ∈ slitPlane`, the integral
taken along the horizontal ray from `z` as an improper integral. -/
theorem tendsto_exp_mul_integral_exp_div_add_atTop {z : ℂ} (hz : z ∈ slitPlane) :
    Tendsto (fun T : ℝ ↦ cexp (-(I * z)) * ∫ t in (0 : ℝ)..T, cexp (I * (z + t)) / (z + t))
      atTop (𝓝 (sinIntegralAuxG z + I * sinIntegralAuxF z)) := by
  have h := tendsto_integral_exp_sign_mul_I_div_add (s := 1) (.inl rfl) hz
  simp only [one_mul] at h
  refine h.congr fun T ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [mul_add, Complex.exp_add, add_comm (t : ℂ) z, ← mul_div_assoc, ← mul_assoc,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- **DLMF 6.7.13**, first integral: `f(z) = ∫₀^∞ sin t/(t + z) dt` for `z ∈ slitPlane`, as an
improper integral. -/
theorem tendsto_integral_sin_div_ofReal_add_atTop {z : ℂ} (hz : z ∈ slitPlane) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Complex.sin t / (t + z)) atTop
      (𝓝 (sinIntegralAuxF z)) := by
  have h := ((tendsto_integral_exp_sign_mul_I_div_add (.inl rfl) hz).sub
    (tendsto_integral_exp_sign_mul_I_div_add (.inr rfl) hz)).div_const (2 * I)
  rw [show (sinIntegralAuxG z + 1 * I * sinIntegralAuxF z -
      (sinIntegralAuxG z + -1 * I * sinIntegralAuxF z)) / (2 * I) = sinIntegralAuxF z by
    field_simp; ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [← intervalIntegral.integral_sub (intervalIntegrable_exp_mul_I_div_add 1 hz hT)
    (intervalIntegrable_exp_mul_I_div_add (-1) hz hT), ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← cos_add_sign_mul_I_mul_sin (.inl rfl), ← cos_add_sign_mul_I_mul_sin (.inr rfl)]
  field_simp
  ring

/-- **DLMF 6.7.14**, first integral: `g(z) = ∫₀^∞ cos t/(t + z) dt` for `z ∈ slitPlane`, as an
improper integral. -/
theorem tendsto_integral_cos_div_ofReal_add_atTop {z : ℂ} (hz : z ∈ slitPlane) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Complex.cos t / (t + z)) atTop
      (𝓝 (sinIntegralAuxG z)) := by
  have h := ((tendsto_integral_exp_sign_mul_I_div_add (.inl rfl) hz).add
    (tendsto_integral_exp_sign_mul_I_div_add (.inr rfl) hz)).div_const 2
  rw [show (sinIntegralAuxG z + 1 * I * sinIntegralAuxF z +
      (sinIntegralAuxG z + -1 * I * sinIntegralAuxF z)) / 2 = sinIntegralAuxG z by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [← intervalIntegral.integral_add (intervalIntegrable_exp_mul_I_div_add 1 hz hT)
    (intervalIntegrable_exp_mul_I_div_add (-1) hz hT), ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← cos_add_sign_mul_I_mul_sin (.inl rfl), ← cos_add_sign_mul_I_mul_sin (.inr rfl)]
  ring

/-! ### Values on the two banks of the cut -/

/-- `x − iy → x` as `y → 0`. -/
private theorem tendsto_ofReal_sub_mul_I (x : ℝ) :
    Tendsto (fun y : ℝ ↦ (x : ℂ) - y * I) (𝓝 0) (𝓝 (x : ℂ)) := by
  have hc : Continuous fun y : ℝ ↦ (x : ℂ) - y * I := by fun_prop
  simpa using hc.tendsto 0

/-- A function continuous at `x`, composed with `y ↦ x − iy`, along `𝓝[s] 0`. -/
private theorem tendsto_comp_ofReal_sub_mul_I {φ : ℂ → ℂ} {x : ℝ} (hφ : ContinuousAt φ x)
    (s : Set ℝ) : Tendsto (fun y : ℝ ↦ φ (x - y * I)) (𝓝[s] 0) (𝓝 (φ x)) :=
  (hφ.tendsto.comp (tendsto_ofReal_sub_mul_I x)).mono_left nhdsWithin_le_nhds

/-- `f` is continuous at every point of the positive real axis. -/
private theorem continuousAt_sinIntegralAuxF_ofReal {x : ℝ} (hx : 0 < x) :
    ContinuousAt sinIntegralAuxF x :=
  (differentiableOn_sinIntegralAuxF.differentiableAt
    (isOpen_slitPlane.mem_nhds (ofReal_mem_slitPlane.2 hx))).continuousAt

/-- `g` is continuous at every point of the positive real axis. -/
private theorem continuousAt_sinIntegralAuxG_ofReal {x : ℝ} (hx : 0 < x) :
    ContinuousAt sinIntegralAuxG x :=
  (differentiableOn_sinIntegralAuxG.differentiableAt
    (isOpen_slitPlane.mem_nhds (ofReal_mem_slitPlane.2 hx))).continuousAt

/-- `−x + iy = −(x − iy)`. -/
private theorem neg_ofReal_add_mul_I (x y : ℝ) : -(x : ℂ) + y * I = -((x : ℂ) - y * I) := by ring

/-- **DLMF 6.4.6** on the upper bank of the cut: for `x > 0`, `f(−x + iy) → π e^{−ix} − f(x)` as
`y → 0+`, the value of the continuation of `f` at `w = ln x + πi`. -/
theorem tendsto_sinIntegralAuxF_neg_add_mul_I_nhdsGT {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ sinIntegralAuxF (-x + y * I)) (𝓝[>] 0)
      (𝓝 (π * cexp (-(I * x)) - sinIntegralAuxF x)) := by
  refine (tendsto_comp_ofReal_sub_mul_I (φ := fun u ↦ π * cexp (-(I * u)) - sinIntegralAuxF u)
    ((by fun_prop : Continuous fun u : ℂ ↦ (π : ℂ) * cexp (-(I * u))).continuousAt.sub
      (continuousAt_sinIntegralAuxF_ofReal hx)) _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  rw [neg_ofReal_add_mul_I,
    sinIntegralAuxF_neg_eq_pi_mul_exp_neg_I_mul_sub (.inl (by simpa using hy))]

/-- **DLMF 6.4.6** on the lower bank of the cut: for `x > 0`, `f(−x + iy) → π e^{ix} − f(x)` as
`y → 0−`, the value of the continuation of `f` at `w = ln x − πi`. -/
theorem tendsto_sinIntegralAuxF_neg_add_mul_I_nhdsLT {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ sinIntegralAuxF (-x + y * I)) (𝓝[<] 0)
      (𝓝 (π * cexp (I * x) - sinIntegralAuxF x)) := by
  refine (tendsto_comp_ofReal_sub_mul_I (φ := fun u ↦ π * cexp (I * u) - sinIntegralAuxF u)
    ((by fun_prop : Continuous fun u : ℂ ↦ (π : ℂ) * cexp (I * u)).continuousAt.sub
      (continuousAt_sinIntegralAuxF_ofReal hx)) _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
  rw [neg_ofReal_add_mul_I,
    sinIntegralAuxF_neg_eq_pi_mul_exp_I_mul_sub (.inl (by simpa using hy))]

/-- **DLMF 6.4.7** on the upper bank of the cut: for `x > 0`, `g(−x + iy) → −πi e^{−ix} + g(x)` as
`y → 0+`, the value of the continuation of `g` at `w = ln x + πi`. -/
theorem tendsto_sinIntegralAuxG_neg_add_mul_I_nhdsGT {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ sinIntegralAuxG (-x + y * I)) (𝓝[>] 0)
      (𝓝 (-(π * I * cexp (-(I * x))) + sinIntegralAuxG x)) := by
  refine (tendsto_comp_ofReal_sub_mul_I
    (φ := fun u ↦ -(π * I * cexp (-(I * u))) + sinIntegralAuxG u)
    ((by fun_prop : Continuous fun u : ℂ ↦ -((π : ℂ) * I * cexp (-(I * u)))).continuousAt.add
      (continuousAt_sinIntegralAuxG_ofReal hx)) _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  rw [neg_ofReal_add_mul_I,
    sinIntegralAuxG_neg_eq_neg_pi_mul_I_mul_exp_neg_I_mul_add (.inl (by simpa using hy))]

/-- **DLMF 6.4.7** on the lower bank of the cut: for `x > 0`, `g(−x + iy) → πi e^{ix} + g(x)` as
`y → 0−`, the value of the continuation of `g` at `w = ln x − πi`. -/
theorem tendsto_sinIntegralAuxG_neg_add_mul_I_nhdsLT {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ sinIntegralAuxG (-x + y * I)) (𝓝[<] 0)
      (𝓝 (π * I * cexp (I * x) + sinIntegralAuxG x)) := by
  refine (tendsto_comp_ofReal_sub_mul_I (φ := fun u ↦ π * I * cexp (I * u) + sinIntegralAuxG u)
    ((by fun_prop : Continuous fun u : ℂ ↦ (π : ℂ) * I * cexp (I * u)).continuousAt.add
      (continuousAt_sinIntegralAuxG_ofReal hx)) _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
  rw [neg_ofReal_add_mul_I,
    sinIntegralAuxG_neg_eq_pi_mul_I_mul_exp_I_mul_add (.inl (by simpa using hy))]

/-- The improper integral `e^{−iz} ∫_z^∞ e^{it}/t dt` of DLMF 6.7.12 along the horizontal ray from
`z`, as the limit of its truncations. -/
private theorem limUnder_exp_mul_integral_exp_div_add {z : ℂ} (hz : z ∈ slitPlane) :
    limUnder atTop (fun T : ℝ ↦ cexp (-(I * z)) * ∫ t in (0 : ℝ)..T,
      cexp (I * (z + t)) / (z + t)) = sinIntegralAuxG z + I * sinIntegralAuxF z :=
  (tendsto_exp_mul_integral_exp_div_add_atTop hz).limUnder_eq

/-- **DLMF 6.7.12** on the upper bank of the cut: for `x > 0`, the horizontal-ray integral
`e^{−iz} ∫_z^∞ e^{it}/t dt` from `z = −x + iy` tends to `g(x) − i f(x)` as `y → 0+`; this is
`g + i f` at `w = ln x + πi`, by DLMF 6.4.6–6.4.7. -/
theorem tendsto_limUnder_exp_mul_integral_exp_div_neg_add_mul_I_nhdsGT {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ limUnder atTop (fun T : ℝ ↦ cexp (-(I * (-x + y * I))) *
        ∫ t in (0 : ℝ)..T, cexp (I * (-x + y * I + t)) / (-x + y * I + t))) (𝓝[>] 0)
      (𝓝 (sinIntegralAuxG x - I * sinIntegralAuxF x)) := by
  have h := (tendsto_sinIntegralAuxG_neg_add_mul_I_nhdsGT hx).add
    ((tendsto_sinIntegralAuxF_neg_add_mul_I_nhdsGT hx).const_mul I)
  rw [show -(π * I * cexp (-(I * x))) + sinIntegralAuxG x +
      I * (π * cexp (-(I * x)) - sinIntegralAuxF x) = sinIntegralAuxG x - I * sinIntegralAuxF x by
    ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  rw [limUnder_exp_mul_integral_exp_div_add (mem_slitPlane_iff.2 (.inr (by simpa using hy.ne')))]

/-- **DLMF 6.7.12** on the lower bank of the cut: for `x > 0`, the horizontal-ray integral
`e^{−iz} ∫_z^∞ e^{it}/t dt` from `z = −x + iy` tends to `g(x) − i f(x) + 2πi e^{ix}` as `y → 0−`;
this is `g + i f` at `w = ln x − πi`, by DLMF 6.4.6–6.4.7. -/
theorem tendsto_limUnder_exp_mul_integral_exp_div_neg_add_mul_I_nhdsLT {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ limUnder atTop (fun T : ℝ ↦ cexp (-(I * (-x + y * I))) *
        ∫ t in (0 : ℝ)..T, cexp (I * (-x + y * I + t)) / (-x + y * I + t))) (𝓝[<] 0)
      (𝓝 (sinIntegralAuxG x - I * sinIntegralAuxF x + 2 * π * I * cexp (I * x))) := by
  have h := (tendsto_sinIntegralAuxG_neg_add_mul_I_nhdsLT hx).add
    ((tendsto_sinIntegralAuxF_neg_add_mul_I_nhdsLT hx).const_mul I)
  rw [show π * I * cexp (I * x) + sinIntegralAuxG x + I * (π * cexp (I * x) - sinIntegralAuxF x) =
      sinIntegralAuxG x - I * sinIntegralAuxF x + 2 * π * I * cexp (I * x) by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
  rw [limUnder_exp_mul_integral_exp_div_add (mem_slitPlane_iff.2 (.inr (by simpa using hy.ne)))]

/-! ### Laplace integrals -/

/-- `(t : ℂ)² + 1 ≠ 0` for real `t`. -/
private theorem ofReal_sq_add_one_ne_zero (t : ℝ) : (t : ℂ) ^ 2 + 1 ≠ 0 := by
  rw [show (t : ℂ) ^ 2 + 1 = ((1 + t ^ 2 : ℝ) : ℂ) by push_cast; ring]
  exact_mod_cast (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'

/-- `‖((t : ℂ)² + 1)⁻¹‖ = (1 + t²)⁻¹`. -/
private theorem norm_inv_ofReal_sq_add_one (t : ℝ) : ‖((t : ℂ) ^ 2 + 1)⁻¹‖ = (1 + t ^ 2)⁻¹ := by
  rw [show (t : ℂ) ^ 2 + 1 = ((1 + t ^ 2 : ℝ) : ℂ) by push_cast; ring, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- `‖t ((t : ℂ)² + 1)⁻¹‖ ≤ 1`. -/
private theorem norm_ofReal_mul_inv_sq_add_one_le (t : ℝ) :
    ‖(t : ℂ) * ((t : ℂ) ^ 2 + 1)⁻¹‖ ≤ 1 := by
  rw [norm_mul, norm_inv_ofReal_sq_add_one, Complex.norm_real, Real.norm_eq_abs,
    ← div_eq_mul_inv, div_le_one (by positivity)]
  nlinarith [sq_abs t, abs_nonneg t]

/-- `t ↦ ((t : ℂ)² + 1)⁻¹` is continuous. -/
private theorem continuous_inv_ofReal_sq_add_one :
    Continuous fun t : ℝ ↦ ((t : ℂ) ^ 2 + 1)⁻¹ := by
  have := ofReal_sq_add_one_ne_zero
  fun_prop

/-- `t ↦ ((t : ℂ)² + 1)⁻¹` is integrable on `(0, ∞)`. -/
private theorem integrableOn_inv_ofReal_sq_add_one :
    IntegrableOn (fun t : ℝ ↦ ((t : ℂ) ^ 2 + 1)⁻¹) (Ioi 0) :=
  integrable_inv_one_add_sq.integrableOn.mono' continuous_inv_ofReal_sq_add_one.aestronglyMeasurable
    (.of_forall fun t ↦ (norm_inv_ofReal_sq_add_one t).le)

/-- The Laplace transform `F(s) = ∫₀^∞ e^{−st}/(t² + 1) dt`. -/
private def lapF (s : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), cexp (-s * t) • ((t : ℂ) ^ 2 + 1)⁻¹

/-- The Laplace transform `G(s) = ∫₀^∞ t e^{−st}/(t² + 1) dt`. -/
private def lapG (s : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), cexp (-s * t) • ((t : ℂ) * ((t : ℂ) ^ 2 + 1)⁻¹)

/-- `F(s)` is the Laplace transform of `1/(t² + 1)` for `Re s ≥ 0`. -/
private theorem hasLaplace_lapF {s : ℂ} (hs : 0 ≤ s.re) :
    HasLaplace (fun t : ℝ ↦ ((t : ℂ) ^ 2 + 1)⁻¹) s (lapF s) :=
  .intro (integrable_cexp_neg_mul_smul_of_re_le (s₀ := 0)
    (by simpa using integrableOn_inv_ofReal_sq_add_one.integrable)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ le_of_lt ht) (by simpa using hs)) rfl

/-- `G(s)` is the Laplace transform of `t/(t² + 1)` for `Re s > 0`. -/
private theorem hasLaplace_lapG {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ (t : ℂ) * ((t : ℂ) ^ 2 + 1)⁻¹) s (lapG s) :=
  .intro (integrable_cexp_neg_mul_smul_of_norm_le_mul_exp (M := 1) (σ := 0) (c := 0)
    (Complex.continuous_ofReal.mul continuous_inv_ofReal_sq_add_one).aestronglyMeasurable
    (.of_forall fun t ↦ by simpa using norm_ofReal_mul_inv_sq_add_one_le t) hs) rfl

/-- For `Re z > 0` and `t ≥ 0`, the points `z (t ± i)` lie in `slitPlane`. -/
private theorem mul_ofReal_add_mul_I_mem_slitPlane {z : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : 0 ≤ t) :
    z * (t + 1 * I) ∈ slitPlane ∧ z * (t - 1 * I) ∈ slitPlane := by
  refine ⟨?_, ?_⟩ <;> rw [mem_slitPlane_iff, or_iff_not_imp_right, not_not] <;> intro h <;>
    simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, one_mul, I_re,
      I_im, add_zero, sub_zero, zero_add, zero_sub] at h ⊢ <;>
    rcases ht.lt_or_eq with ht | rfl
  · nlinarith [mul_pos hz (mul_pos ht ht)]
  · linarith
  · nlinarith [mul_pos hz (mul_pos ht ht)]
  · linarith

/-- **DLMF 6.7.13** for `Re z > 0`: `f(z) = F(z)`, by the closed forms of `F` (through `E₁(±iz)`)
and of `Si`, `Ci` (DLMF 6.5.5–6.5.6). -/
private theorem sinIntegralAuxF_eq_lapF_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    sinIntegralAuxF z = lapF z := by
  have h := integral_exp_neg_mul_div_sq_add_sq (a := 1) (x := 0) hz.le one_ne_zero
    (fun t ht ↦ (mul_ofReal_add_mul_I_mem_slitPlane hz ht).1)
    (fun t ht ↦ (mul_ofReal_add_mul_I_mem_slitPlane hz ht).2)
  have hF : lapF z = ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) / ((1 : ℂ) ^ 2 + (t : ℂ) ^ 2) :=
    integral_congr_ae (.of_forall fun t ↦ by
      simp only [smul_eq_mul, neg_mul, div_eq_mul_inv, one_pow, add_comm (1 : ℂ)])
  have hF' : lapF z = (cexp (-z * I) * expIntegralE 1 (-I * z) -
      cexp (z * I) * expIntegralE 1 (I * z)) / (2 * I) := by
    rw [hF, h]
    push_cast
    ring_nf
  rw [hF', sinIntegralAuxF_def, sinIntegralTail_def, sinIntegral_eq_expIntegralE hz,
    cosIntegral_eq_expIntegralE hz, Complex.sin, Complex.cos, ← div_div, div_I]
  ring

/-- **DLMF 6.7.14** for `Re z > 0`: `g(z) = G(z)`, by the closed forms of `G` (through `E₁(±iz)`)
and of `Si`, `Ci` (DLMF 6.5.5–6.5.6). -/
private theorem sinIntegralAuxG_eq_lapG {z : ℂ} (hz : 0 < z.re) : sinIntegralAuxG z = lapG z := by
  have h := tendsto_integral_mul_exp_neg_mul_div_sq_add_sq (a := 1) (x := 0) hz.le
    (fun t ht ↦ (mul_ofReal_add_mul_I_mem_slitPlane hz ht).1)
    (fun t ht ↦ (mul_ofReal_add_mul_I_mem_slitPlane hz ht).2)
  have hG := intervalIntegral_tendsto_integral_Ioi 0 (hasLaplace_lapG hz).integrable tendsto_id
  have heq : lapG z = _ := tendsto_nhds_unique hG (h.congr fun R ↦
    intervalIntegral.integral_congr fun t _ ↦ by
      simp only [smul_eq_mul, neg_mul, div_eq_mul_inv, one_pow, add_comm (1 : ℂ)]
      ring)
  have hG' : lapG z = (cexp (z * I) * expIntegralE 1 (I * z) +
      cexp (-z * I) * expIntegralE 1 (-I * z)) / 2 := by
    rw [heq]
    push_cast
    ring_nf
  rw [hG', sinIntegralAuxG_def, sinIntegralTail_def, sinIntegral_eq_expIntegralE hz,
    cosIntegral_eq_expIntegralE hz, Complex.sin, Complex.cos]
  linear_combination (-(expIntegralE 1 (-I * z) - expIntegralE 1 (I * z)) *
    (cexp (-z * I) - cexp (z * I)) / 4) * I_sq

/-- `F` is continuous on the closed right half-plane, by dominated convergence. -/
private theorem continuousOn_lapF : ContinuousOn lapF {s : ℂ | 0 ≤ s.re} :=
  continuousOn_setIntegral_cexp_neg_mul_smul (c := 0)
    (by simpa using integrableOn_inv_ofReal_sq_add_one)

/-- `F(0) = ∫₀^∞ dt/(t² + 1) = π/2`. -/
private theorem lapF_zero : lapF 0 = π / 2 := by
  have h : ∫ t in Ioi (0 : ℝ), ((1 + t ^ 2)⁻¹ : ℝ) = π / 2 := by
    rw [integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
  rw [lapF, show (π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) by push_cast; ring, ← h,
    ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [neg_zero, zero_mul, Complex.exp_zero, one_smul]
  push_cast
  ring

/-- `f = F` on the closed right half-plane: on the open half-plane by
`sinIntegralAuxF_eq_lapF_of_re_pos`, on the imaginary axis away from `0` by continuity, and at `0`
by the value `π/2` of both. -/
private theorem sinIntegralAuxF_eq_lapF {z : ℂ} (hz : 0 ≤ z.re) : sinIntegralAuxF z = lapF z := by
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [sinIntegralAuxF_zero, lapF_zero]
  exact eq_of_eqOn_setOf_lt_re hz ((differentiableOn_sinIntegralAuxF.differentiableAt
    (isOpen_slitPlane.mem_nhds (mem_slitPlane_of_re_nonneg_of_ne_zero hz hz0))).continuousAt
    |>.continuousWithinAt) (continuousOn_lapF z hz) fun _ hw ↦ sinIntegralAuxF_eq_lapF_of_re_pos hw

/-- The derivative of `t/(t² + 1)` is `(1 − t²)/(t² + 1)²`. -/
private theorem hasDerivAt_ofReal_mul_inv_sq_add_one (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) * ((t : ℂ) ^ 2 + 1)⁻¹)
      ((1 - (t : ℂ) ^ 2) * ((t : ℂ) ^ 2 + 1)⁻¹ ^ 2) t := by
  have ht := ofReal_sq_add_one_ne_zero t
  have h := ((hasDerivAt_id' (t : ℂ)).mul
    (((hasDerivAt_pow 2 (t : ℂ)).add_const 1).inv ht)).comp_ofReal
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, Pi.inv_apply]
  field_simp
  ring

/-- `‖(1 − t²)/(t² + 1)²‖ ≤ (1 + t²)⁻¹`. -/
private theorem norm_one_sub_sq_mul_inv_sq_add_one_sq_le (t : ℝ) :
    ‖(1 - (t : ℂ) ^ 2) * ((t : ℂ) ^ 2 + 1)⁻¹ ^ 2‖ ≤ (1 + t ^ 2)⁻¹ := by
  rw [show (1 : ℂ) - (t : ℂ) ^ 2 = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; ring, norm_mul,
    Complex.norm_real, norm_pow, norm_inv_ofReal_sq_add_one, Real.norm_eq_abs]
  calc |1 - t ^ 2| * (1 + t ^ 2)⁻¹ ^ 2 ≤ (1 + t ^ 2) * (1 + t ^ 2)⁻¹ ^ 2 := by
        gcongr
        exact abs_le.2 ⟨by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg t]⟩
    _ = (1 + t ^ 2)⁻¹ := by field_simp

/-- `t ↦ (1 − t²)/(t² + 1)²` is continuous. -/
private theorem continuous_one_sub_sq_mul_inv_sq_add_one_sq :
    Continuous fun t : ℝ ↦ (1 - (t : ℂ) ^ 2) * ((t : ℂ) ^ 2 + 1)⁻¹ ^ 2 :=
  (by fun_prop : Continuous fun t : ℝ ↦ 1 - (t : ℂ) ^ 2).mul
    (continuous_inv_ofReal_sq_add_one.pow 2)

/-- `t ↦ (1 − t²)/(t² + 1)²` is integrable on `(0, ∞)`. -/
private theorem integrableOn_one_sub_sq_mul_inv_sq_add_one_sq :
    IntegrableOn (fun t : ℝ ↦ (1 - (t : ℂ) ^ 2) * ((t : ℂ) ^ 2 + 1)⁻¹ ^ 2) (Ioi 0) :=
  integrable_inv_one_add_sq.integrableOn.mono'
    continuous_one_sub_sq_mul_inv_sq_add_one_sq.aestronglyMeasurable
    (.of_forall norm_one_sub_sq_mul_inv_sq_add_one_sq_le)

/-- The Laplace transform `H(s) = ∫₀^∞ e^{−st} (1 − t²)/(t² + 1)² dt` of the derivative of
`t/(t² + 1)`; it converges absolutely on the closed right half-plane. -/
private def lapH (s : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), cexp (-s * t) • ((1 - (t : ℂ) ^ 2) * ((t : ℂ) ^ 2 + 1)⁻¹ ^ 2)

/-- The integrand of `H(s)` is integrable for `Re s ≥ 0`. -/
private theorem integrable_lapH {s : ℂ} (hs : 0 ≤ s.re) :
    Integrable (fun t : ℝ ↦ cexp (-s * t) • ((1 - (t : ℂ) ^ 2) * ((t : ℂ) ^ 2 + 1)⁻¹ ^ 2))
      (volume.restrict (Ioi 0)) :=
  integrable_cexp_neg_mul_smul_of_re_le (s₀ := 0)
    (by simpa using integrableOn_one_sub_sq_mul_inv_sq_add_one_sq.integrable)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ le_of_lt ht) (by simpa using hs)

/-- `H(s) = s G(s)` on the open right half-plane: the Laplace transform of a derivative. -/
private theorem lapH_eq_mul_lapG {s : ℂ} (hs : 0 < s.re) : lapH s = s * lapG s := by
  have h := hasLaplace_deriv (Complex.continuous_ofReal.mul
      continuous_inv_ofReal_sq_add_one).continuousWithinAt
    (fun t _ ↦ hasDerivAt_ofReal_mul_inv_sq_add_one t) (hasLaplace_lapG hs) (integrable_lapH hs.le)
  rw [lapH, h.integral_eq]
  simp

/-- `g(z) = H(z)/z` on the closed right half-plane without `0`. -/
private theorem sinIntegralAuxG_eq_lapH_div {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
    sinIntegralAuxG z = lapH z / z := by
  have hH : ContinuousWithinAt lapH {s : ℂ | 0 ≤ s.re} z :=
    continuousOn_setIntegral_cexp_neg_mul_smul (c := 0)
      (by simpa using integrableOn_one_sub_sq_mul_inv_sq_add_one_sq) z hz
  refine eq_of_eqOn_setOf_lt_re (ψ := fun s ↦ lapH s / s) hz
    ((differentiableOn_sinIntegralAuxG.differentiableAt (isOpen_slitPlane.mem_nhds
      (mem_slitPlane_of_re_nonneg_of_ne_zero hz hz0))).continuousAt.continuousWithinAt)
    (hH.div continuousWithinAt_id hz0) fun w (hw : 0 < w.re) ↦ ?_
  dsimp only
  rw [sinIntegralAuxG_eq_lapG hw, lapH_eq_mul_lapG hw,
    mul_div_cancel_left₀ _ (ne_zero_of_re_pos hw)]

/-- **DLMF 6.7.13**, second integral: `f(z) = ∫₀^∞ e^{−zt}/(t² + 1) dt` for `Re z ≥ 0`. -/
theorem sinIntegralAuxF_eq_integral {z : ℂ} (hz : 0 ≤ z.re) :
    sinIntegralAuxF z = ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) / ((t : ℂ) ^ 2 + 1) := by
  rw [sinIntegralAuxF_eq_lapF hz, lapF]
  simp only [smul_eq_mul, neg_mul, div_eq_mul_inv]

/-- **DLMF 6.7.14**, second integral: `g(z) = ∫₀^∞ t e^{−zt}/(t² + 1) dt` for `Re z > 0`. -/
theorem sinIntegralAuxG_eq_integral {z : ℂ} (hz : 0 < z.re) :
    sinIntegralAuxG z = ∫ t in Ioi (0 : ℝ), t * cexp (-(z * t)) / ((t : ℂ) ^ 2 + 1) := by
  rw [sinIntegralAuxG_eq_lapG hz, lapG]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [smul_eq_mul, neg_mul, div_eq_mul_inv]
  ring

/-- `f(x) → 0` as `x → +∞`. -/
theorem tendsto_sinIntegralAuxF_ofReal_atTop :
    Tendsto (fun x : ℝ ↦ sinIntegralAuxF x) atTop (𝓝 0) := by
  have h := tendsto_cosIntegral_ofReal_atTop.norm.add tendsto_sinIntegralTail_ofReal_atTop.norm
  rw [norm_zero, add_zero] at h
  refine squeeze_zero_norm (fun x ↦ ?_) h
  rw [sinIntegralAuxF_def]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
  · exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using Complex.norm_sin_le_exp_abs_im x)
  · exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using Complex.norm_cos_le_exp_abs_im x)

/-- `g(x) → 0` as `x → +∞`. -/
theorem tendsto_sinIntegralAuxG_ofReal_atTop :
    Tendsto (fun x : ℝ ↦ sinIntegralAuxG x) atTop (𝓝 0) := by
  have h := tendsto_cosIntegral_ofReal_atTop.norm.add tendsto_sinIntegralTail_ofReal_atTop.norm
  rw [norm_zero, add_zero] at h
  refine squeeze_zero_norm (fun x ↦ ?_) h
  rw [sinIntegralAuxG_def]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
  · rw [norm_neg]
    exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using Complex.norm_cos_le_exp_abs_im x)
  · exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using Complex.norm_sin_le_exp_abs_im x)

/-- Integration by parts on `[0, T]`: for `z ≠ 0`,
`∫₀^T t e^{−zt}/(t² + 1) dt = −e^{−zT} T/((T² + 1) z) + z⁻¹ ∫₀^T e^{−zt} (1 − t²)/(t² + 1)² dt`. -/
private theorem integral_mul_exp_neg_mul_div_sq_add_one_eq {z : ℂ} (hz0 : z ≠ 0) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, t * cexp (-(z * t)) / ((t : ℂ) ^ 2 + 1) =
      -(cexp (-z * T) * ((T : ℂ) * ((T : ℂ) ^ 2 + 1)⁻¹)) / z +
        (∫ t in (0 : ℝ)..T, cexp (-z * t) • ((1 - (t : ℂ) ^ 2) * ((t : ℂ) ^ 2 + 1)⁻¹ ^ 2)) / z := by
  set q : ℝ → ℂ := fun t ↦ (t : ℂ) * ((t : ℂ) ^ 2 + 1)⁻¹ with hq
  set r : ℝ → ℂ := fun t ↦ (1 - (t : ℂ) ^ 2) * ((t : ℂ) ^ 2 + 1)⁻¹ ^ 2 with hr
  set Φ : ℝ → ℂ := fun t ↦ -(cexp (-z * t) * q t) / z with hΦ
  have hderiv (t : ℝ) : HasDerivAt Φ (cexp (-z * t) • q t - cexp (-z * t) • r t / z) t := by
    have he : HasDerivAt (fun t : ℝ ↦ cexp (-z * t)) (cexp (-z * t) * -z) t := by
      simpa using ((hasDerivAt_id (t : ℂ)).const_mul (-z)).cexp.comp_ofReal
    refine ((he.mul (hasDerivAt_ofReal_mul_inv_sq_add_one t)).neg.div_const z).congr_deriv ?_
    simp only [smul_eq_mul, hr, hq]
    field_simp
    ring
  have hq_int : IntervalIntegrable (fun t : ℝ ↦ cexp (-z * t) • q t) volume 0 T :=
    ((by fun_prop : Continuous fun t : ℝ ↦ cexp (-z * t)).smul (Complex.continuous_ofReal.mul
      continuous_inv_ofReal_sq_add_one)).intervalIntegrable _ _
  have hr_int : IntervalIntegrable (fun t : ℝ ↦ cexp (-z * t) • r t / z) volume 0 T :=
    (((by fun_prop : Continuous fun t : ℝ ↦ cexp (-z * t)).smul
      continuous_one_sub_sq_mul_inv_sq_add_one_sq).div_const z).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    (hq_int.sub hr_int)
  rw [intervalIntegral.integral_sub hq_int hr_int, intervalIntegral.integral_div] at h
  have h0 : Φ 0 = 0 := by simp [hΦ, hq]
  rw [h0, sub_zero] at h
  rw [show (∫ t in (0 : ℝ)..T, t * cexp (-(z * t)) / ((t : ℂ) ^ 2 + 1)) =
      ∫ t in (0 : ℝ)..T, cexp (-z * t) • q t from
    intervalIntegral.integral_congr fun t _ ↦ by simp only [hq, smul_eq_mul, neg_mul]; ring]
  linear_combination h

/-- **DLMF 6.7.14**, second integral on the closed right half-plane: for `Re z ≥ 0` and `z ≠ 0`,
`g(z) = ∫₀^∞ t e^{−zt}/(t² + 1) dt` as an improper integral. On the imaginary axis the integral
does not converge absolutely, so it is taken as the limit of the integrals over `[0, T]`. -/
theorem tendsto_integral_mul_exp_neg_mul_div_sq_add_one_atTop {z : ℂ} (hz : 0 ≤ z.re)
    (hz0 : z ≠ 0) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, t * cexp (-(z * t)) / ((t : ℂ) ^ 2 + 1)) atTop
      (𝓝 (sinIntegralAuxG z)) := by
  set q : ℝ → ℂ := fun t ↦ (t : ℂ) * ((t : ℂ) ^ 2 + 1)⁻¹ with hq
  -- the boundary term `−e^{−zt} q(t)/z` of the integration by parts
  set Φ : ℝ → ℂ := fun t ↦ -(cexp (-z * t) * q t) / z with hΦ
  -- the boundary term tends to `0`
  have hΦlim : Tendsto Φ atTop (𝓝 0) := by
    have hlim : Tendsto (fun T : ℝ ↦ T⁻¹ / ‖z‖) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.div_const ‖z‖
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [hΦ, norm_div, norm_neg, norm_mul]
    gcongr
    calc ‖cexp (-z * T)‖ * ‖q T‖ ≤ 1 * ‖q T‖ := by
          gcongr
          exact Complex.norm_exp_neg_mul_ofReal_le_one hz hT.le
      _ ≤ T⁻¹ := by
          rw [one_mul, hq, norm_mul, norm_inv_ofReal_sq_add_one, Complex.norm_real,
            Real.norm_of_nonneg hT.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          field_simp
          nlinarith
  have hHlim := intervalIntegral_tendsto_integral_Ioi 0 (integrable_lapH hz) tendsto_id
  rw [sinIntegralAuxG_eq_lapH_div hz hz0, ← zero_add (lapH z / z)]
  exact (hΦlim.add (hHlim.div_const z)).congr fun T ↦
    (integral_mul_exp_neg_mul_div_sq_add_one_eq hz0 T).symm

/-! ### Behaviour on the positive real axis -/

/-- `‖((t : ℂ)² + 1)⁻¹ − 1‖ ≤ t²`. -/
private theorem norm_inv_ofReal_sq_add_one_sub_one_le (t : ℝ) :
    ‖((t : ℂ) ^ 2 + 1)⁻¹ - 1‖ ≤ t ^ 2 := by
  have ht := ofReal_sq_add_one_ne_zero t
  rw [show ((t : ℂ) ^ 2 + 1)⁻¹ - 1 = (t : ℂ) ^ 2 * -((t : ℂ) ^ 2 + 1)⁻¹ by field_simp; ring,
    norm_mul, norm_neg, norm_inv_ofReal_sq_add_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  exact mul_le_of_le_one_right (sq_nonneg t) (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t]))

/-- `‖t ((t : ℂ)² + 1)⁻¹ − t‖ ≤ |t|³`. -/
private theorem norm_ofReal_mul_inv_sq_add_one_sub_le (t : ℝ) :
    ‖(t : ℂ) * ((t : ℂ) ^ 2 + 1)⁻¹ - (t : ℂ) ^ 1‖ ≤ |t| ^ 3 := by
  rw [pow_one, ← mul_sub_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, pow_succ' |t| 2,
    sq_abs t]
  exact mul_le_mul_of_nonneg_left (norm_inv_ofReal_sq_add_one_sub_one_le t) (abs_nonneg t)

/-- `|f(x) − 1/x| ≤ 2/x³` for `x > 0`. -/
private theorem norm_sinIntegralAuxF_ofReal_sub_inv_le {x : ℝ} (hx : 0 < x) :
    ‖sinIntegralAuxF x - (x : ℂ)⁻¹‖ ≤ 2 / x ^ 3 := by
  have hxr : 0 < (x : ℂ).re := by simpa using hx
  have h := (hasLaplace_lapF hxr.le).sub (hasLaplace_one hxr)
  rw [sinIntegralAuxF_eq_lapF hxr.le, ← h.integral_eq]
  simpa using norm_integral_cexp_neg_mul_smul_le_of_norm_le_pow 2
    (f := fun t : ℝ ↦ ((t : ℂ) ^ 2 + 1)⁻¹ - 1)
    (fun t _ ↦ norm_inv_ofReal_sq_add_one_sub_one_le t) hxr

/-- `|g(x) − 1/x²| ≤ 6/x⁴` for `x > 0`. -/
private theorem norm_sinIntegralAuxG_ofReal_sub_inv_sq_le {x : ℝ} (hx : 0 < x) :
    ‖sinIntegralAuxG x - ((x : ℂ) ^ 2)⁻¹‖ ≤ 6 / x ^ 4 := by
  have hxr : 0 < (x : ℂ).re := by simpa using hx
  have h := (hasLaplace_lapG hxr).sub (hasLaplace_pow 1 hxr)
  have hval : lapG x - ((x : ℂ) ^ 2)⁻¹ = lapG x - (Nat.factorial 1 : ℂ) / (x : ℂ) ^ (1 + 1) := by
    simp
  rw [sinIntegralAuxG_eq_lapG hxr, hval, ← h.integral_eq]
  have hb := norm_integral_cexp_neg_mul_smul_le_of_norm_le_pow 3
    (f := fun t : ℝ ↦ (t : ℂ) * ((t : ℂ) ^ 2 + 1)⁻¹ - (t : ℂ) ^ 1)
    (fun t ht ↦ by simpa [abs_of_pos ht] using norm_ofReal_mul_inv_sq_add_one_sub_le t) hxr
  norm_num [Nat.factorial] at hb
  simpa using hb

/-- `f(x) ∼ 1/x` as `x → +∞`: `x f(x) → 1`. -/
theorem tendsto_mul_sinIntegralAuxF_ofReal_atTop :
    Tendsto (fun x : ℝ ↦ x * sinIntegralAuxF x) atTop (𝓝 1) := by
  have hlim : Tendsto (fun x : ℝ ↦ 2 / x ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_ hlim)
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [norm_norm, show (x : ℂ) * sinIntegralAuxF x - 1 = x * (sinIntegralAuxF x - (x : ℂ)⁻¹) by
    field_simp, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]
  calc x * ‖sinIntegralAuxF x - (x : ℂ)⁻¹‖ ≤ x * (2 / x ^ 3) := by
        gcongr
        exact norm_sinIntegralAuxF_ofReal_sub_inv_le hx
    _ = 2 / x ^ 2 := by field_simp

/-- `g(x) ∼ 1/x²` as `x → +∞`: `x² g(x) → 1`. -/
theorem tendsto_sq_mul_sinIntegralAuxG_ofReal_atTop :
    Tendsto (fun x : ℝ ↦ (x : ℂ) ^ 2 * sinIntegralAuxG x) atTop (𝓝 1) := by
  have hlim : Tendsto (fun x : ℝ ↦ 6 / x ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_ hlim)
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [norm_norm, show (x : ℂ) ^ 2 * sinIntegralAuxG x - 1 =
      (x : ℂ) ^ 2 * (sinIntegralAuxG x - ((x : ℂ) ^ 2)⁻¹) by field_simp, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hx.le]
  calc x ^ 2 * ‖sinIntegralAuxG x - ((x : ℂ) ^ 2)⁻¹‖ ≤ x ^ 2 * (6 / x ^ 4) := by
        gcongr
        exact norm_sinIntegralAuxG_ofReal_sub_inv_sq_le hx
    _ = 6 / x ^ 2 := by field_simp

/-- For real `x` and `t`, `e^{−xt} (t² + 1)⁻¹` is the real number `e^{−xt}/(t² + 1)`. -/
private theorem cexp_neg_mul_smul_inv_sq_add_one_ofReal (x t : ℝ) :
    cexp (-(x : ℂ) * t) • ((t : ℂ) ^ 2 + 1)⁻¹ = ((Real.exp (-x * t) * (t ^ 2 + 1)⁻¹ : ℝ) : ℂ) := by
  rw [smul_eq_mul]
  push_cast
  ring

/-- `f(x) > 0` for `x ≥ 0` (DLMF 6.7.13). -/
theorem sinIntegralAuxF_ofReal_re_pos {x : ℝ} (hx : 0 ≤ x) : 0 < (sinIntegralAuxF x).re := by
  have hxr : 0 ≤ (x : ℂ).re := by simpa using hx
  rw [sinIntegralAuxF_eq_lapF hxr]
  refine (hasLaplace_lapF hxr).re_pos fun t _ ↦ ?_
  rw [cexp_neg_mul_smul_inv_sq_add_one_ofReal, Complex.ofReal_re]
  positivity

/-- `g(x) > 0` for `x > 0` (DLMF 6.7.14). -/
theorem sinIntegralAuxG_ofReal_re_pos {x : ℝ} (hx : 0 < x) : 0 < (sinIntegralAuxG x).re := by
  have hxr : 0 < (x : ℂ).re := by simpa using hx
  rw [sinIntegralAuxG_eq_lapG hxr]
  refine (hasLaplace_lapG hxr).re_pos fun t ht ↦ ?_
  rw [show cexp (-(x : ℂ) * t) • ((t : ℂ) * ((t : ℂ) ^ 2 + 1)⁻¹) =
      ((t * (Real.exp (-x * t) * (t ^ 2 + 1)⁻¹) : ℝ) : ℂ) by rw [smul_eq_mul]; push_cast; ring,
    Complex.ofReal_re]
  positivity

end TauCeti
