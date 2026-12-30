/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.SinCosIntegral.Basic
import TauCeti.Analysis.Complex.ClosedHalfPlane
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.LaplaceTransform.OneAddSqKernel
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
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

* `TauCeti.sinIntegral_eq_sinIntegralAux`, `TauCeti.sinIntegralTail_eq_sinIntegralAux`,
  `TauCeti.cosIntegral_eq_sinIntegralAux`: `Si`, `si` and `Ci` in terms of `f` and `g`
  (DLMF 6.2.19 and 6.2.20).
* `TauCeti.hasDerivAt_sinIntegralAuxF`, `TauCeti.hasDerivAt_sinIntegralAuxG`: the derivatives
  (DLMF 6.2.21).
* `TauCeti.sinIntegralAuxF_continuation_add_pi_mul_I` and its three companions: the half-turn
  relations on the logarithmic plane (DLMF 6.4.6 and 6.4.7).
* `TauCeti.sinIntegralAuxF_neg_eq_pi_mul_exp_I_mul_sub` and its three companions: the half-turn
  relations on the principal branch, `f(−z) = π e^{∓iz} − f(z)` and `g(−z) = g(z) ∓ πi e^{∓iz}` for
  `±Im z < 0`. `TauCeti.tendsto_sinIntegralAuxF_neg_add_mul_I_nhdsGT` and its companions give the
  limits of `f` and `g` separately from the two banks of the cut.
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
* `TauCeti.hasLaplace_inv_sq_add_one`, `TauCeti.hasLaplace_mul_inv_sq_add_one`: the second integrals
  for `f` (`Re z ≥ 0`) and `g` (`Re z > 0`) as Laplace transforms, with absolute convergence.
* `TauCeti.sinIntegralAuxF_ofReal_re_pos`, `TauCeti.sinIntegralAuxG_ofReal_re_pos`: positivity on
  the positive real axis.
* `TauCeti.tendsto_mul_sinIntegralAuxF_ofReal_atTop`,
  `TauCeti.tendsto_sq_mul_sinIntegralAuxG_ofReal_atTop`: `x f(x) → 1` and `x² g(x) → 1` as
  `x → +∞`.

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

/-- **DLMF 6.2.19**: `Si(z) = π/2 − f(z) cos z − g(z) sin z`. -/
theorem sinIntegral_eq_sinIntegralAux (z : ℂ) :
    sinIntegral z =
      π / 2 - sinIntegralAuxF z * Complex.cos z - sinIntegralAuxG z * Complex.sin z := by
  linear_combination sinIntegralTail_eq_sinIntegralAux z - sinIntegralTail_def z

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

/-! ### Half-turns on the principal branch -/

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

/-! ### Laplace integrals -/

/-- Rotate the Kummer integral for `e^{−iz} E₁(−iz)` onto the positive imaginary axis. -/
private theorem auxG_add_I_mul_auxF_eq_integral {z : ℂ} (hz : 0 < z.re) :
    sinIntegralAuxG z + I * sinIntegralAuxF z =
      ∫ t in Ioi (0 : ℝ), cexp (-z * t) • ((t : ℂ) - I)⁻¹ := by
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
  rw [hkummer, hray, ← integral_const_mul]
  congr 1 with t
  have hker : (1 + t * I : ℂ) = (t - I) * I := by linear_combination I_sq
  have hexp : -(-I * z) * (t * I) = -z * t := by linear_combination z * t * I_sq
  rw [hker, hexp, smul_eq_mul]
  field_simp

/-- Both Laplace integrals on the open right half-plane: `g + i f` is the transform of
`1/(t − i)`, and conjugation gives `g − i f`. -/
private theorem auxG_eq_and_auxF_eq {z : ℂ} (hz : 0 < z.re) :
    sinIntegralAuxG z = ∫ t in Ioi (0 : ℝ), t * cexp (-(z * t)) / (t ^ 2 + 1) ∧
      sinIntegralAuxF z = ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) / (t ^ 2 + 1) := by
  have hz' : 0 < (conj z).re := by simpa using hz
  have h1 := auxG_add_I_mul_auxF_eq_integral hz
  have h2 := congrArg conj (auxG_add_I_mul_auxF_eq_integral hz')
  rw [integral_exp_neg_mul_smul_inv_sub_I_eq hz] at h1
  rw [integral_exp_neg_mul_smul_inv_sub_I_eq hz',
    sinIntegralAuxG_conj (Or.inl hz), sinIntegralAuxF_conj (Or.inl hz)] at h2
  simp only [map_add, map_mul, conj_conj, conj_I, ← integral_conj, map_div₀, ← Complex.exp_conj,
    map_neg, map_pow, conj_ofReal, map_one] at h2
  constructor
  · linear_combination (h1 + h2) / 2
  · linear_combination -I * (h1 - h2) / 2 +
      (sinIntegralAuxF z - ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) / (t ^ 2 + 1)) * I_sq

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
  exact eq_of_eqOn_lt_re hz
    (hasDerivAt_sinIntegralAuxF
      (mem_slitPlane_of_re_nonneg_of_ne_zero hz hz0)).continuousAt.continuousWithinAt
    (hF z hz) fun {_} hw ↦ (auxG_eq_and_auxF_eq hw).2

/-- **DLMF 6.7.14**, second integral: `g(z) = ∫₀^∞ t e^{−zt}/(t² + 1) dt` for `Re z > 0`, where the
integral converges absolutely. For `Re z = 0`, `z ≠ 0`, see
`TauCeti.tendsto_integral_mul_exp_neg_mul_div_sq_add_one_sinIntegralAuxG`. -/
theorem sinIntegralAuxG_eq_integral {z : ℂ} (hz : 0 < z.re) :
    sinIntegralAuxG z = ∫ t in Ioi (0 : ℝ), t * cexp (-(z * t)) / (t ^ 2 + 1) :=
  (auxG_eq_and_auxF_eq hz).1

/-- **DLMF 6.7.13**, second integral, with its absolute convergence: `f(z)` is the Laplace transform
of `1/(t² + 1)` at `z` for `Re z ≥ 0`. -/
theorem hasLaplace_inv_sq_add_one {z : ℂ} (hz : 0 ≤ z.re) :
    HasLaplace (fun t : ℝ ↦ ((t : ℂ) ^ 2 + 1)⁻¹) z (sinIntegralAuxF z) := by
  refine .intro ?_ ?_
  · simpa only [IntegrableOn, smul_eq_mul, neg_mul, div_eq_mul_inv] using
      integrableOn_exp_neg_mul_div_sq_add_one hz
  · simp only [sinIntegralAuxF_eq_integral hz, smul_eq_mul, neg_mul, div_eq_mul_inv]

/-- **DLMF 6.7.14**, second integral, with its absolute convergence: `g(z)` is the Laplace transform
of `t/(t² + 1)` at `z` for `Re z > 0`. -/
theorem hasLaplace_mul_inv_sq_add_one {z : ℂ} (hz : 0 < z.re) :
    HasLaplace (fun t : ℝ ↦ (t : ℂ) * ((t : ℂ) ^ 2 + 1)⁻¹) z (sinIntegralAuxG z) := by
  have hmul (t : ℝ) : cexp (-z * t) • ((t : ℂ) * ((t : ℂ) ^ 2 + 1)⁻¹) =
      t * cexp (-(z * t)) / (t ^ 2 + 1) := by
    rw [smul_eq_mul, neg_mul]
    ring
  refine .intro ?_ ?_
  · simpa only [IntegrableOn, hmul] using integrableOn_mul_exp_neg_mul_div_sq_add_one hz
  · simp only [hmul, sinIntegralAuxG_eq_integral hz]

/-- **DLMF 6.7.14**, second integral, on the closed half-plane: for `Re z ≥ 0` and `z ≠ 0`,
`g(z) = ∫₀^∞ t e^{−zt}/(t² + 1) dt` as an improper integral. On the imaginary axis it does not
converge absolutely. -/
theorem tendsto_integral_mul_exp_neg_mul_div_sq_add_one_sinIntegralAuxG {z : ℂ} (hz : 0 ≤ z.re)
    (hz0 : z ≠ 0) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, t * cexp (-(z * t)) / (t ^ 2 + 1)) atTop
      (𝓝 (sinIntegralAuxG z)) := by
  convert tendsto_integral_mul_exp_neg_mul_div_sq_add_one hz hz0 using 2
  have hq : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-0 * t) • ((1 - (t : ℂ) ^ 2) / ((t : ℂ) ^ 2 + 1) ^ 2)) (Ioi 0) := by
    simpa using integrable_one_sub_sq_div_sq_add_one_sq.integrableOn (s := Ioi 0)
  have hF : ContinuousOn
      (fun w : ℂ ↦ ∫ t in Ioi (0 : ℝ), cexp (-(w * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2))
      {w | 0 ≤ w.re} := by
    simpa only [smul_eq_mul, neg_mul] using continuousOn_setIntegral_cexp_neg_mul_smul hq
  refine eq_of_eqOn_lt_re hz
    (hasDerivAt_sinIntegralAuxG
      (mem_slitPlane_of_re_nonneg_of_ne_zero hz hz0)).continuousAt.continuousWithinAt
    ((continuousAt_inv₀ hz0).continuousWithinAt.mul (hF z hz)) fun {w} hw ↦ ?_
  rw [sinIntegralAuxG_eq_integral hw]
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_mul_exp_neg_mul_div_sq_add_one hw) tendsto_id)
    (tendsto_integral_mul_exp_neg_mul_div_sq_add_one (le_of_lt hw) (ne_zero_of_re_pos hw))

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
    (intervalIntegrable_div_add_of_mem_slitPlane hz
      (Continuous.intervalIntegrable (by fun_prop) _ _) hT)
    (intervalIntegrable_div_add_of_mem_slitPlane hz
      (Continuous.intervalIntegrable (by fun_prop) _ _) hT),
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
    (intervalIntegrable_div_add_of_mem_slitPlane hz
      (Continuous.intervalIntegrable (by fun_prop) _ _) hT)
    (intervalIntegrable_div_add_of_mem_slitPlane hz
      (Continuous.intervalIntegrable (by fun_prop) _ _) hT),
    ← intervalIntegral.integral_const_mul]
  congr 1 with t
  rw [mul_comm I, ← neg_mul, Complex.exp_mul_I, ← Complex.cos_sub_sin_I]
  ring

/-! ### The positive real axis -/

/-- `f` is real on the closed positive real axis. -/
@[simp]
theorem sinIntegralAuxF_ofReal_im {x : ℝ} (hx : 0 ≤ x) : (sinIntegralAuxF x).im = 0 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  exact Complex.conj_eq_iff_im.1 (by
    rw [← sinIntegralAuxF_conj (ofReal_mem_slitPlane.2 hx), Complex.conj_ofReal])

/-- `g` is real on the closed positive real axis; `g(0) = −γ` is a junk value. -/
@[simp]
theorem sinIntegralAuxG_ofReal_im {x : ℝ} (hx : 0 ≤ x) : (sinIntegralAuxG x).im = 0 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  exact Complex.conj_eq_iff_im.1 (by
    rw [← sinIntegralAuxG_conj (ofReal_mem_slitPlane.2 hx), Complex.conj_ofReal])

/-- On the closed positive real axis `f` is the real number `Re f(x)`. -/
theorem ofReal_re_sinIntegralAuxF {x : ℝ} (hx : 0 ≤ x) :
    ((sinIntegralAuxF x).re : ℂ) = sinIntegralAuxF x :=
  Complex.ext rfl (sinIntegralAuxF_ofReal_im hx).symm

/-- On the closed positive real axis `g` is the real number `Re g(x)`. -/
theorem ofReal_re_sinIntegralAuxG {x : ℝ} (hx : 0 ≤ x) :
    ((sinIntegralAuxG x).re : ℂ) = sinIntegralAuxG x :=
  Complex.ext rfl (sinIntegralAuxG_ofReal_im hx).symm

/-- `f(x) > 0` for `x ≥ 0`, from its Laplace integral DLMF 6.7.13. -/
theorem sinIntegralAuxF_ofReal_re_pos {x : ℝ} (hx : 0 ≤ x) : 0 < (sinIntegralAuxF x).re := by
  have hz : 0 ≤ (x : ℂ).re := by rwa [Complex.ofReal_re]
  rw [sinIntegralAuxF_eq_integral hz]
  have h := re_integral_mul_exp_neg_mul_pos (x := x)
    (fun t ↦ 1 / (t ^ 2 + 1)) (fun t _ ↦ by positivity) (by
      simpa only [ofReal_div, ofReal_add, ofReal_pow, ofReal_one, div_mul_eq_mul_div, one_mul] using
        integrableOn_exp_neg_mul_div_sq_add_one hz)
  simpa only [ofReal_div, ofReal_add, ofReal_pow, ofReal_one, div_mul_eq_mul_div, one_mul] using h

/-- `g(x) > 0` for `x > 0`, from its Laplace integral DLMF 6.7.14. -/
theorem sinIntegralAuxG_ofReal_re_pos {x : ℝ} (hx : 0 < x) : 0 < (sinIntegralAuxG x).re := by
  have hz : 0 < (x : ℂ).re := by rwa [Complex.ofReal_re]
  rw [sinIntegralAuxG_eq_integral hz]
  have h := re_integral_mul_exp_neg_mul_pos (x := x)
    (fun t ↦ t / (t ^ 2 + 1)) (fun t ht ↦ by positivity) (by
      simpa only [ofReal_div, ofReal_add, ofReal_pow, ofReal_one, div_mul_eq_mul_div] using
        integrableOn_mul_exp_neg_mul_div_sq_add_one hz)
  simpa only [ofReal_div, ofReal_add, ofReal_pow, ofReal_one, div_mul_eq_mul_div] using h

/-- `Ci(x) a(x) − si(x) b(x) → 0` as `x → +∞` when `a` and `b` are bounded by `1`. -/
private theorem tendsto_cosIntegral_mul_sub_sinIntegralTail_mul {a b : ℝ → ℂ}
    (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ x, ‖b x‖ ≤ 1) :
    Tendsto (fun x : ℝ ↦ cosIntegral x * a x - sinIntegralTail x * b x) atTop (𝓝 0) := by
  simpa using (tendsto_cosIntegral_ofReal_atTop.zero_mul_isBoundedUnder_le
    (isBoundedUnder_of ⟨1, ha⟩)).sub
      (tendsto_sinIntegralTail_ofReal_atTop.zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨1, hb⟩))

/-- `f(x) → 0` as `x → +∞`. -/
theorem tendsto_sinIntegralAuxF_ofReal_atTop :
    Tendsto (fun x : ℝ ↦ sinIntegralAuxF x) atTop (𝓝 0) := by
  simp only [sinIntegralAuxF_def]
  exact tendsto_cosIntegral_mul_sub_sinIntegralTail_mul
    (fun x ↦ by simpa using Complex.norm_sin_le_exp_abs_im x)
    fun x ↦ by simpa using Complex.norm_cos_le_exp_abs_im x

/-- `g(x) → 0` as `x → +∞`. -/
theorem tendsto_sinIntegralAuxG_ofReal_atTop :
    Tendsto (fun x : ℝ ↦ sinIntegralAuxG x) atTop (𝓝 0) := by
  simp only [sinIntegralAuxG_def, neg_mul_comm]
  exact tendsto_cosIntegral_mul_sub_sinIntegralTail_mul
    (fun x ↦ by simpa using Complex.norm_cos_le_exp_abs_im x)
    fun x ↦ by simpa using Complex.norm_sin_le_exp_abs_im x

/-- `f(x) ∼ 1/x` as `x → +∞`: `x f(x) → 1`. -/
theorem tendsto_mul_sinIntegralAuxF_ofReal_atTop :
    Tendsto (fun x : ℝ ↦ x * sinIntegralAuxF x) atTop (𝓝 1) := by
  have h := tendsto_pow_mul_integral_cexp_neg_mul_smul_pow_mul_inv_sq_add_one_atTop 0
  simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, pow_zero, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [(hasLaplace_inv_sq_add_one (by simpa using hx.le)).integral_eq]

/-- `g(x) ∼ 1/x²` as `x → +∞`: `x² g(x) → 1`. -/
theorem tendsto_sq_mul_sinIntegralAuxG_ofReal_atTop :
    Tendsto (fun x : ℝ ↦ (x : ℂ) ^ 2 * sinIntegralAuxG x) atTop (𝓝 1) := by
  have h := tendsto_pow_mul_integral_cexp_neg_mul_smul_pow_mul_inv_sq_add_one_atTop 1
  simp only [Nat.factorial_one, Nat.cast_one, one_add_one_eq_two, pow_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [(hasLaplace_mul_inv_sq_add_one (by simpa using hx)).integral_eq]

/-! ### Limits at the cut -/

/-- If `z → −x` along a filter and
`Ci(z) → Ci(x) + c`, then `g(z) + i f(z) → g(x) − i f(x) + (πi − c) e^{ix}`. -/
private theorem tendsto_auxG_add_I_mul_auxF_of_tendsto
    {α : Type*} {l : Filter α} {u : α → ℂ} {x c : ℂ}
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

/-- For `x > 0`, the limit of `g(z) + i f(z)` as `z → −x` from the upper half-plane
is the continuation at `ln x + πi` in DLMF 6.4.6–6.4.7. -/
theorem tendsto_sinIntegralAux_nhdsWithin_im_pos {x : ℝ} (hx : 0 < x) :
    Tendsto (fun z ↦ sinIntegralAuxG z + I * sinIntegralAuxF z)
      (𝓝[{z : ℂ | 0 < z.im}] (-(x : ℂ)))
      (𝓝 (sinIntegralAuxG x - I * sinIntegralAuxF x)) := by
  have h := tendsto_auxG_add_I_mul_auxF_of_tendsto (u := fun z : ℂ ↦ z) (x := (x : ℂ))
    (l := 𝓝[{z : ℂ | 0 < z.im}] (-(x : ℂ))) (c := (π * I))
    nhdsWithin_le_nhds (tendsto_cosIntegral_nhdsWithin_im_pos hx)
  convert h using 2
  ring

/-- The left side of DLMF 6.7.12 on the upper side of the cut: for `x > 0`,
`g(−x + iy) + i f(−x + iy) → g(x) − i f(x)` as `y → 0+`. By DLMF 6.4.6–6.4.7
(`TauCeti.sinIntegralAuxF_continuation_add_pi_mul_I` and
`TauCeti.sinIntegralAuxG_continuation_add_pi_mul_I`) this is the value of the continuation of
`g + i f` at `ln x + πi`. -/
theorem tendsto_sinIntegralAux_neg_add_mul_I {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ sinIntegralAuxG (-x + y * I) + I * sinIntegralAuxF (-x + y * I)) (𝓝[>] 0)
      (𝓝 (sinIntegralAuxG x - I * sinIntegralAuxF x)) := by
  have h := Real.tendsto_ofReal_add_mul_I_nhdsWithin_im_pos (-x)
  simp only [ofReal_neg] at h
  exact (tendsto_sinIntegralAux_nhdsWithin_im_pos hx).comp h

/-- For `x > 0`, the limit of `g(z) + i f(z)` as `z → −x` from the lower half-plane
is the continuation at `ln x − πi` in DLMF 6.4.6–6.4.7. -/
theorem tendsto_sinIntegralAux_nhdsWithin_im_neg {x : ℝ} (hx : 0 < x) :
    Tendsto (fun z ↦ sinIntegralAuxG z + I * sinIntegralAuxF z)
      (𝓝[{z : ℂ | z.im < 0}] (-(x : ℂ)))
      (𝓝 (sinIntegralAuxG x - I * sinIntegralAuxF x + 2 * π * I * cexp (I * x))) := by
  have h := tendsto_auxG_add_I_mul_auxF_of_tendsto (u := fun z : ℂ ↦ z) (x := (x : ℂ))
    (l := 𝓝[{z : ℂ | z.im < 0}] (-(x : ℂ))) (c := -(π * I))
    nhdsWithin_le_nhds
    (by simpa only [sub_eq_add_neg] using tendsto_cosIntegral_nhdsWithin_im_neg hx)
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
  have h := Real.tendsto_ofReal_sub_mul_I_nhdsWithin_im_neg (-x)
  simp only [ofReal_neg] at h
  exact (tendsto_sinIntegralAux_nhdsWithin_im_neg hx).comp h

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

/-- For `x > 0`, the horizontal-ray integral in DLMF 6.7.12 has the same limit as
`g(z) + i f(z)` when `z → −x` from the upper half-plane. -/
theorem tendsto_limUnder_integral_exp_div_nhdsWithin_im_pos_sinIntegralAux {x : ℝ} (hx : 0 < x) :
    Tendsto (fun z : ℂ ↦ limUnder atTop fun T : ℝ ↦ cexp (-(I * z)) *
        ∫ t in (0 : ℝ)..T, cexp (I * (z + t)) / (z + t))
      (𝓝[{z : ℂ | 0 < z.im}] (-(x : ℂ)))
      (𝓝 (sinIntegralAuxG x - I * sinIntegralAuxF x)) := by
  refine (tendsto_sinIntegralAux_nhdsWithin_im_pos hx).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (tendsto_exp_mul_integral_exp_div_add_sinIntegralAux (Or.inr hz.ne')).limUnder_eq.symm

/-- **DLMF 6.7.12** on the upper side of the cut: for `x > 0`, the limit as `y → 0+` of
`e^{−iz} ∫_z^∞ e^{it}/t dt` at `z = −x + iy` is `g(x) − i f(x)`, the limit of `g(z) + i f(z)` in
`TauCeti.tendsto_sinIntegralAux_neg_add_mul_I`. The integral is the improper integral along the
horizontal ray. -/
theorem tendsto_limUnder_integral_exp_div_neg_add_mul_I_sinIntegralAux {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ limUnder atTop fun T : ℝ ↦ cexp (-(I * (-x + y * I))) *
        ∫ t in (0 : ℝ)..T, cexp (I * (-x + y * I + t)) / (-x + y * I + t)) (𝓝[>] 0)
      (𝓝 (sinIntegralAuxG x - I * sinIntegralAuxF x)) := by
  have h := Real.tendsto_ofReal_add_mul_I_nhdsWithin_im_pos (-x)
  simp only [ofReal_neg] at h
  exact (tendsto_limUnder_integral_exp_div_nhdsWithin_im_pos_sinIntegralAux hx).comp h

/-- For `x > 0`, the horizontal-ray integral in DLMF 6.7.12 has the same limit as
`g(z) + i f(z)` when `z → −x` from the lower half-plane. -/
theorem tendsto_limUnder_integral_exp_div_nhdsWithin_im_neg_sinIntegralAux {x : ℝ} (hx : 0 < x) :
    Tendsto (fun z : ℂ ↦ limUnder atTop fun T : ℝ ↦ cexp (-(I * z)) *
        ∫ t in (0 : ℝ)..T, cexp (I * (z + t)) / (z + t))
      (𝓝[{z : ℂ | z.im < 0}] (-(x : ℂ)))
      (𝓝 (sinIntegralAuxG x - I * sinIntegralAuxF x + 2 * π * I * cexp (I * x))) := by
  refine (tendsto_sinIntegralAux_nhdsWithin_im_neg hx).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (tendsto_exp_mul_integral_exp_div_add_sinIntegralAux (Or.inr hz.ne)).limUnder_eq.symm

/-- **DLMF 6.7.12** on the lower side of the cut: for `x > 0`, the limit as `y → 0+` of
`e^{−iz} ∫_z^∞ e^{it}/t dt` at `z = −x − iy` is `g(x) − i f(x) + 2πi e^{ix}`, the limit of
`g(z) + i f(z)` in `TauCeti.tendsto_sinIntegralAux_neg_sub_mul_I`. The integral is the improper
integral along the horizontal ray. -/
theorem tendsto_limUnder_integral_exp_div_neg_sub_mul_I_sinIntegralAux {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ limUnder atTop fun T : ℝ ↦ cexp (-(I * (-x - y * I))) *
        ∫ t in (0 : ℝ)..T, cexp (I * (-x - y * I + t)) / (-x - y * I + t)) (𝓝[>] 0)
      (𝓝 (sinIntegralAuxG x - I * sinIntegralAuxF x + 2 * π * I * cexp (I * x))) := by
  have h := Real.tendsto_ofReal_sub_mul_I_nhdsWithin_im_neg (-x)
  simp only [ofReal_neg] at h
  exact (tendsto_limUnder_integral_exp_div_nhdsWithin_im_neg_sinIntegralAux hx).comp h

end TauCeti
