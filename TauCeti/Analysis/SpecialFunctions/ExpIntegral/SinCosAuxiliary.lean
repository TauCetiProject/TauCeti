/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.SinCosIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.LaplaceTransform.Elementary

/-!
# The auxiliary functions of the sine and cosine integrals

The auxiliary functions `f` and `g` of DLMF §6.2(iii),

`f(z) = Ci(z) sin z − si(z) cos z` and `g(z) = −Ci(z) cos z − si(z) sin z`,

in terms of which `si` and `Ci` are `sin` and `cos` with slowly varying amplitudes. They are
holomorphic on `slitPlane`, with `f′ = −g` and `g′ = f − 1/z`. In the closed right half-plane they
are Laplace integrals,

`f(z) = ∫₀^∞ e^{−zt}/(t² + 1) dt` and `g(z) = ∫₀^∞ t e^{−zt}/(t² + 1) dt`,

and on `slitPlane` they are the improper integrals `∫₀^∞ sin t/(t + z) dt` and
`∫₀^∞ cos t/(t + z) dt`.

The combination `g + i f = −e^{−iz} (Ci + i si)` carries the proofs. `Ci + i si` is a primitive of
`e^{iz}/z` which tends to `0` along horizontal rays, so `g + i f` is `e^{−iz} ∫_z^∞ e^{it}/t dt`.
The Laplace transform `K(z) = ∫₀^∞ e^{−zt}/(t − i) dt` satisfies `K′ = −1/z − i K`, so
`e^{iz} K(z)` is a primitive of `−e^{iz}/z` with the same limit on the real axis, and `K = g + i f`
for `Re z > 0`. The real and imaginary parts are separated by conjugation. On the imaginary axis the
integral for `g` converges only conditionally; it is treated by one integration by parts.

## Main definitions

* `TauCeti.sinIntegralAuxF`, `TauCeti.sinIntegralAuxG`: `f` and `g` (DLMF 6.2.17 and 6.2.18).

## Main results

* `TauCeti.sinIntegralTail_eq_sinIntegralAux`, `TauCeti.cosIntegral_eq_sinIntegralAux`: `si` and
  `Ci` in terms of `f` and `g` (DLMF 6.2.19 and 6.2.20).
* `TauCeti.hasDerivAt_sinIntegralAuxF`, `TauCeti.hasDerivAt_sinIntegralAuxG`: the derivatives
  (DLMF 6.2.21).
* `TauCeti.sinIntegralAuxF_continuation_add_pi_mul_I` and its three companions: the half-turn
  relations on the logarithmic plane (DLMF 6.4.6 and 6.4.7).
* `TauCeti.tendsto_exp_mul_integral_exp_div_add_atTop`: `g + i f` as an improper integral along a
  horizontal ray (DLMF 6.7.12), with the limits of both sides at the cut in
  `TauCeti.tendsto_sinIntegralAux_neg_add_mul_I`,
  `TauCeti.tendsto_limUnder_integral_exp_div_neg_add_mul_I` and their companions below the cut.
* `TauCeti.tendsto_integral_sin_div_add_sinIntegralAuxF` and `TauCeti.sinIntegralAuxF_eq_integral`:
  the two integrals for `f` (DLMF 6.7.13).
* `TauCeti.tendsto_integral_cos_div_add_sinIntegralAuxG`, `TauCeti.sinIntegralAuxG_eq_integral` and
  `TauCeti.tendsto_integral_mul_exp_neg_mul_div_sq_add_one`: the two integrals for `g`
  (DLMF 6.7.14), the second for `Re z > 0` and, as an improper integral, for `Re z ≥ 0`, `z ≠ 0`.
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

/-- On the principal sheet, `f(e^w) = Ci(w) sin e^w − si(e^w) cos e^w` for `−π < Im w ≤ π`, where
`Ci(w) = −Cin(e^w) + w + γ`; the right side continues `f` to the logarithmic plane. -/
theorem sinIntegralAuxF_exp {w : ℂ} (hw₁ : -π < w.im) (hw₂ : w.im ≤ π) :
    sinIntegralAuxF (cexp w) =
      (-cosIntegralCin (cexp w) + w + Real.eulerMascheroniConstant) * Complex.sin (cexp w) -
        sinIntegralTail (cexp w) * Complex.cos (cexp w) := by
  rw [sinIntegralAuxF_def, cosIntegral_exp hw₁ hw₂]

/-- On the principal sheet, `g(e^w) = −Ci(w) cos e^w − si(e^w) sin e^w` for `−π < Im w ≤ π`, where
`Ci(w) = −Cin(e^w) + w + γ`; the right side continues `g` to the logarithmic plane. -/
theorem sinIntegralAuxG_exp {w : ℂ} (hw₁ : -π < w.im) (hw₂ : w.im ≤ π) :
    sinIntegralAuxG (cexp w) =
      -(-cosIntegralCin (cexp w) + w + Real.eulerMascheroniConstant) * Complex.cos (cexp w) -
        sinIntegralTail (cexp w) * Complex.sin (cexp w) := by
  rw [sinIntegralAuxG_def, cosIntegral_exp hw₁ hw₂]

private theorem sinIntegralTail_neg (z : ℂ) : sinIntegralTail (-z) = -sinIntegralTail z - π := by
  rw [sinIntegralTail_def, sinIntegralTail_def, sinIntegral_neg]
  ring

private theorem exp_neg_I_mul (z : ℂ) : cexp (-(I * z)) = Complex.cos z - Complex.sin z * I := by
  rw [show -(I * z) = -z * I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

private theorem exp_I_mul (z : ℂ) : cexp (I * z) = Complex.cos z + Complex.sin z * I := by
  rw [mul_comm, Complex.exp_mul_I]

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
    Complex.cos_neg, exp_neg_I_mul]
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
    Complex.cos_neg, exp_I_mul]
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
    Complex.cos_neg, exp_neg_I_mul]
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
    Complex.cos_neg, exp_I_mul]
  linear_combination -(π * Complex.sin (cexp w)) * I_sq

/-! ### Laplace integrals -/

private theorem ofReal_sub_I_ne_zero (t : ℝ) : (t : ℂ) - I ≠ 0 := fun h ↦ by
  simpa using congrArg Complex.im h

private theorem norm_inv_ofReal_sub_I_le (t : ℝ) : ‖((t : ℂ) - I)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  refine inv_le_one_of_one_le₀ ?_
  simpa using Complex.abs_im_le_norm ((t : ℂ) - I)

private theorem continuous_inv_ofReal_sub_I : Continuous fun t : ℝ ↦ ((t : ℂ) - I)⁻¹ :=
  (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) - I).inv₀ ofReal_sub_I_ne_zero

/-- The Laplace transform of `1/(t − i)`, which is `g + i f` on the right half-plane. -/
private def auxK (z : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), cexp (-z * t) • ((t : ℂ) - I)⁻¹

private theorem hasLaplace_auxK {z : ℂ} (hz : 0 < z.re) :
    HasLaplace (fun t : ℝ ↦ ((t : ℂ) - I)⁻¹) z (auxK z) := by
  refine Integrable.hasLaplace ?_
  refine (hasLaplace_one hz).integrable.mono
    ((by fun_prop : Continuous fun t : ℝ ↦ cexp (-z * t)).smul
      continuous_inv_ofReal_sub_I).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [norm_smul, norm_smul, norm_one]
  exact mul_le_mul_of_nonneg_left (norm_inv_ofReal_sub_I_le t) (norm_nonneg _)

private theorem hasDerivAt_auxK {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt auxK (-z⁻¹ - I * auxK z) z := by
  refine hasDerivAt_of_hasLaplace (f := fun t : ℝ ↦ ((t : ℂ) - I)⁻¹) ?_ ?_
  · filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with w hw
    exact hasLaplace_auxK hw
  · convert (hasLaplace_one hz).neg.sub ((hasLaplace_auxK hz).const_smul I) using 1
    ext t
    have := ofReal_sub_I_ne_zero t
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

private theorem norm_auxK_le {z : ℂ} (hz : 0 < z.re) : ‖auxK z‖ ≤ 1 / z.re := by
  have hint := integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0
  refine (norm_integral_le_of_norm_le hint (ae_of_all _ fun t ↦ ?_)).trans_eq ?_
  · rw [norm_smul, Complex.norm_exp]
    refine (mul_le_mul_of_nonneg_left (norm_inv_ofReal_sub_I_le t) (Real.exp_nonneg _)).trans_eq ?_
    simp
  · rw [integral_exp_mul_Ioi (by linarith)]
    simp

/-- `Ci + i si` is a primitive of `e^{iz}/z` on `slitPlane`. -/
private theorem hasDerivAt_cosIntegral_add_I_mul_sinIntegralTail {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun z ↦ cosIntegral z + I * sinIntegralTail z) (cexp (I * z) / z) z := by
  refine ((hasDerivAt_cosIntegral hz).add
    ((hasDerivAt_sinIntegralTail (slitPlane_ne_zero hz)).const_mul I)).congr_deriv ?_
  rw [exp_I_mul]
  ring

/-- `g + i f` is the Laplace transform of `1/(t − i)` on the right half-plane. The function
`e^{iz} K(z) + Ci(z) + i si(z)` has derivative `0` there, and tends to `0` along the positive real
axis. -/
private theorem auxG_add_I_mul_auxF_eq_auxK {z : ℂ} (hz : 0 < z.re) :
    sinIntegralAuxG z + I * sinIntegralAuxF z = auxK z := by
  set U : ℂ → ℂ := fun z ↦ cexp (I * z) * auxK z + (cosIntegral z + I * sinIntegralTail z)
  have hd (w : ℂ) (hw : 0 < w.re) : HasDerivAt U 0 w := by
    refine ((((hasDerivAt_id w).const_mul I).cexp.mul (hasDerivAt_auxK hw)).add
      (hasDerivAt_cosIntegral_add_I_mul_sinIntegralTail (Or.inl hw))).congr_deriv ?_
    simp only [id_eq]
    ring
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  obtain ⟨c, hc⟩ := hopen.exists_is_const_of_deriv_eq_zero
    (convex_halfSpace_re_gt 0).isPreconnected
    (fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt) fun w hw ↦ (hd w hw).deriv
  have hK : Tendsto (fun x : ℝ ↦ cexp (I * x) * auxK x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul, ← one_div]
    simpa using norm_auxK_le (z := x) (by simpa using hx)
  have hlim : Tendsto (fun x : ℝ ↦ U x) atTop (𝓝 0) := by
    simpa [U] using hK.add (tendsto_cosIntegral_ofReal_atTop.add
      (tendsto_sinIntegralTail_ofReal_atTop.const_mul I))
  have hc0 : c = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_gt_atTop 0] with x hx using (hc x (by simpa using hx)).symm) hlim
  have h := hc z hz
  rw [hc0] at h
  rw [auxG_add_I_mul_auxF]
  have he : cexp (-(I * z)) * cexp (I * z) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination -cexp (-(I * z)) * h + auxK z * he

private theorem ofReal_sq_add_one_ne_zero (t : ℝ) : (t : ℂ) ^ 2 + 1 ≠ 0 := by
  exact_mod_cast (by positivity : t ^ 2 + 1 ≠ 0)

private theorem norm_ofReal_sq_add_one (t : ℝ) : ‖(t : ℂ) ^ 2 + 1‖ = 1 + t ^ 2 := by
  rw [show (t : ℂ) ^ 2 + 1 = ((1 + t ^ 2 : ℝ) : ℂ) by push_cast; ring, norm_real,
    Real.norm_of_nonneg (by positivity)]

private theorem norm_exp_neg_mul_le_one {z : ℂ} (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 < t) :
    ‖cexp (-(z * t))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff, neg_re, re_mul_ofReal, neg_nonpos]
  positivity

private theorem norm_exp_neg_mul_div_le {z : ℂ} (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 < t) :
    ‖cexp (-(z * t)) / (t ^ 2 + 1)‖ ≤ (1 + t ^ 2)⁻¹ := by
  rw [norm_div, norm_ofReal_sq_add_one, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (norm_exp_neg_mul_le_one hz ht)

private theorem continuous_exp_neg_mul_div (z : ℂ) :
    Continuous fun t : ℝ ↦ cexp (-(z * t)) / (t ^ 2 + 1) :=
  Continuous.div (by fun_prop) (by fun_prop) ofReal_sq_add_one_ne_zero

/-- `t ↦ e^{−zt}/(t² + 1)`, the integrand of `TauCeti.sinIntegralAuxF_eq_integral` (DLMF 6.7.13),
is integrable on `(0, ∞)` for `Re z ≥ 0`. -/
theorem integrableOn_exp_neg_mul_div_sq_add_one {z : ℂ} (hz : 0 ≤ z.re) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(z * t)) / (t ^ 2 + 1)) (Ioi 0) :=
  integrable_inv_one_add_sq.integrableOn.mono' (continuous_exp_neg_mul_div z).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 <| ae_of_all _ fun _ ht ↦ norm_exp_neg_mul_div_le hz ht)

/-- `t ↦ t e^{−zt}/(t² + 1)`, the integrand of `TauCeti.sinIntegralAuxG_eq_integral`
(DLMF 6.7.14), is integrable on `(0, ∞)` for `Re z > 0`. -/
theorem integrableOn_mul_exp_neg_mul_div_sq_add_one {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ t * cexp (-(z * t)) / (t ^ 2 + 1)) (Ioi 0) := by
  refine (hasLaplace_one hz).integrable.mono
    (Continuous.div (by fun_prop) (by fun_prop) ofReal_sq_add_one_ne_zero).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  rw [smul_eq_mul, mul_one, neg_mul, norm_div, norm_mul, norm_ofReal_sq_add_one, norm_real,
    Real.norm_eq_abs, div_le_iff₀ (by positivity), mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  nlinarith [sq_abs t, sq_nonneg (|t| - 1)]

private theorem auxK_eq {z : ℂ} (hz : 0 < z.re) :
    auxK z = (∫ t in Ioi (0 : ℝ), t * cexp (-(z * t)) / (t ^ 2 + 1)) +
      I * ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) / (t ^ 2 + 1) := by
  rw [auxK, ← integral_const_mul, ← integral_add (integrableOn_mul_exp_neg_mul_div_sq_add_one hz)
    ((integrableOn_exp_neg_mul_div_sq_add_one hz.le).const_mul I)]
  congr 1 with t
  have h1 := ofReal_sub_I_ne_zero t
  have h2 := ofReal_sq_add_one_ne_zero t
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

/-- The closed right half-plane without `0` lies in the closure of the open one, along which limits
at its points are taken. -/
private theorem neBot_nhdsWithin_re_pos {z : ℂ} (hz : 0 ≤ z.re) : (𝓝[{w | 0 < w.re}] z).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Complex.closure_setOfPred_lt_re]
  exact hz

/-- **DLMF 6.7.13**, second integral: `f(z) = ∫₀^∞ e^{−zt}/(t² + 1) dt` for `Re z ≥ 0`. -/
theorem sinIntegralAuxF_eq_integral {z : ℂ} (hz : 0 ≤ z.re) :
    sinIntegralAuxF z = ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) / (t ^ 2 + 1) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · have h := integral_Ioi_inv_one_add_sq (i := 0)
    rw [Real.arctan_zero, sub_zero] at h
    have h' := congrArg ((↑) : ℝ → ℂ) h
    rw [← integral_complex_ofReal] at h'
    simpa [add_comm] using h'.symm
  have := neBot_nhdsWithin_re_pos hz
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[{w | 0 < w.re}] z)
    ((hasDerivAt_sinIntegralAuxF
      (mem_slitPlane_of_re_nonneg_of_ne_zero hz hz0)).continuousAt.continuousWithinAt)
    (tendsto_integral_filter_of_dominated_convergence
      (F := fun w (t : ℝ) ↦ cexp (-(w * t)) / (t ^ 2 + 1)) (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) ?_ ?_
      integrable_inv_one_add_sq.integrableOn ?_) ?_
  · exact Eventually.of_forall fun w ↦ (continuous_exp_neg_mul_div w).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact (ae_restrict_iff' measurableSet_Ioi).2 <| ae_of_all _ fun t ht ↦
      norm_exp_neg_mul_div_le (le_of_lt hw) ht
  · refine ae_of_all _ fun t ↦ ((Continuous.tendsto ?_ z).mono_left nhdsWithin_le_nhds)
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact (auxG_eq_and_auxF_eq hw).2

/-- **DLMF 6.7.14**, second integral: `g(z) = ∫₀^∞ t e^{−zt}/(t² + 1) dt` for `Re z > 0`, where the
integral converges absolutely. For `Re z = 0`, `z ≠ 0`, see
`TauCeti.tendsto_integral_mul_exp_neg_mul_div_sq_add_one`. -/
theorem sinIntegralAuxG_eq_integral {z : ℂ} (hz : 0 < z.re) :
    sinIntegralAuxG z = ∫ t in Ioi (0 : ℝ), t * cexp (-(z * t)) / (t ^ 2 + 1) :=
  (auxG_eq_and_auxF_eq hz).1

/-- The integrand left over when `∫ t e^{−zt}/(t² + 1) dt` is integrated by parts once. -/
private theorem norm_byParts_le {z : ℂ} (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 < t) :
    ‖cexp (-(z * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2)‖ ≤ (1 + t ^ 2)⁻¹ := by
  rw [norm_mul, norm_div, norm_pow, norm_ofReal_sq_add_one,
    show (1 : ℂ) - t ^ 2 = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (by positivity) (norm_exp_neg_mul_le_one hz ht)).trans ?_
  rw [div_le_iff₀ (by positivity), pow_two (1 + t ^ 2), inv_mul_cancel_left₀ (by positivity),
    abs_le]
  constructor <;> nlinarith [sq_nonneg t]

private theorem continuous_byParts (z : ℂ) :
    Continuous fun t : ℝ ↦ cexp (-(z * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2) :=
  Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
    fun t ↦ pow_ne_zero 2 (ofReal_sq_add_one_ne_zero t))

/-- One integration by parts:
`∫₀ᵀ t e^{−zt}/(t² + 1) dt → z⁻¹ ∫₀^∞ e^{−zt} (1 − t²)/(t² + 1)² dt` for `Re z ≥ 0`, `z ≠ 0`. -/
private theorem tendsto_integral_byParts {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, t * cexp (-(z * t)) / (t ^ 2 + 1)) atTop
      (𝓝 (z⁻¹ * ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2))) := by
  have hcont := continuous_byParts z
  have hcont' : Continuous fun t : ℝ ↦ t * cexp (-(z * t)) / (t ^ 2 + 1) :=
    Continuous.div (by fun_prop) (by fun_prop) ofReal_sq_add_one_ne_zero
  have hint : IntegrableOn (fun t : ℝ ↦ cexp (-(z * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2))
      (Ioi 0) := integrable_inv_one_add_sq.integrableOn.mono' hcont.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 <| ae_of_all _ fun _ ht ↦ norm_byParts_le hz ht)
  have hparts (T : ℝ) : ∫ t in (0 : ℝ)..T, t * cexp (-(z * t)) / (t ^ 2 + 1) =
      z⁻¹ * (∫ t in (0 : ℝ)..T, cexp (-(z * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2)) -
        z⁻¹ * (cexp (-(z * T)) / (T ^ 2 + 1) * T) := by
    have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ cexp (-(z * t)) / (t ^ 2 + 1) * t)
        (cexp (-(z * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2) -
          z * (t * cexp (-(z * t)) / (t ^ 2 + 1))) t := by
      have h2 := ofReal_sq_add_one_ne_zero t
      have h1 : HasDerivAt (fun w : ℂ ↦ cexp (-(z * w))) (cexp (-(z * t)) * -z) t := by
        simpa using ((hasDerivAt_id (t : ℂ)).const_mul z).fun_neg.cexp
      have h3 : HasDerivAt (fun w : ℂ ↦ w ^ 2 + 1) (2 * (t : ℂ)) (t : ℂ) := by
        simpa using (hasDerivAt_pow 2 (t : ℂ)).add_const 1
      have h4 := ((h1.fun_div h3 h2).fun_mul (hasDerivAt_id' (t : ℂ))).comp_ofReal
      refine h4.congr_deriv ?_
      field_simp
      ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      ((hcont.sub (hcont'.const_mul z)).intervalIntegrable 0 T)
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
      ((hcont'.const_mul z).intervalIntegrable _ _), intervalIntegral.integral_const_mul] at h
    simp only [ofReal_zero, mul_zero, sub_zero] at h
    rw [← mul_sub, eq_inv_mul_iff_mul_eq₀ hz0]
    linear_combination -h
  have hbdry : Tendsto (fun T : ℝ ↦ cexp (-(z * T)) / (T ^ 2 + 1) * T) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [norm_mul, norm_real, Real.norm_of_nonneg hT.le]
    refine (mul_le_mul_of_nonneg_right (norm_exp_neg_mul_div_le hz hT) hT.le).trans ?_
    rw [inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ hT]
    nlinarith
  simp only [hparts]
  simpa using ((intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).const_mul z⁻¹).sub
    (hbdry.const_mul z⁻¹)

/-- **DLMF 6.7.14**, second integral, on the closed half-plane: for `Re z ≥ 0` and `z ≠ 0`,
`g(z) = ∫₀^∞ t e^{−zt}/(t² + 1) dt` as an improper integral. On the imaginary axis it does not
converge absolutely. -/
theorem tendsto_integral_mul_exp_neg_mul_div_sq_add_one {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, t * cexp (-(z * t)) / (t ^ 2 + 1)) atTop
      (𝓝 (sinIntegralAuxG z)) := by
  convert tendsto_integral_byParts hz hz0 using 2
  have := neBot_nhdsWithin_re_pos hz
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[{w | 0 < w.re}] z)
    ((hasDerivAt_sinIntegralAuxG
      (mem_slitPlane_of_re_nonneg_of_ne_zero hz hz0)).continuousAt.continuousWithinAt)
    (((continuousAt_inv₀ hz0).mono_left nhdsWithin_le_nhds).mul
      (tendsto_integral_filter_of_dominated_convergence
        (F := fun w (t : ℝ) ↦ cexp (-(w * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2))
        (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) ?_ ?_
        integrable_inv_one_add_sq.integrableOn ?_)) ?_
  · exact Eventually.of_forall fun w ↦ (continuous_byParts w).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact (ae_restrict_iff' measurableSet_Ioi).2 <| ae_of_all _ fun t ht ↦
      norm_byParts_le (le_of_lt hw) ht
  · refine ae_of_all _ fun t ↦ ((Continuous.tendsto ?_ z).mono_left nhdsWithin_le_nhds)
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with w hw
    rw [sinIntegralAuxG_eq_integral hw]
    exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_mul_exp_neg_mul_div_sq_add_one hw) tendsto_id)
      (tendsto_integral_byParts (le_of_lt hw) (ne_zero_of_re_pos hw))

/-! ### Integrals along horizontal rays -/

private theorem tendsto_cosIntegral_add_I_mul_sinIntegralTail (z : ℂ) :
    Tendsto (fun T : ℝ ↦ cosIntegral (z + T) + I * sinIntegralTail (z + T)) atTop (𝓝 0) := by
  simpa using (tendsto_cosIntegral_add_ofReal_atTop z).add
    ((tendsto_sinIntegralTail_add_ofReal_atTop z).const_mul I)

/-- **DLMF 6.7.12**: `g(z) + i f(z) = e^{−iz} ∫_z^∞ e^{it}/t dt` for `z ∈ slitPlane`, the integral
taken along the horizontal ray `z + t`, `t ≥ 0`, as an improper integral. The ray avoids the cut
and `0`. -/
theorem tendsto_exp_mul_integral_exp_div_add_atTop {z : ℂ} (hz : z ∈ slitPlane) :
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
  have h := (((tendsto_cosIntegral_add_I_mul_sinIntegralTail z).sub_const
    (cosIntegral z + I * sinIntegralTail z)).congr' hint).const_mul (cexp (-(I * z)))
  convert h using 2
  rw [auxG_add_I_mul_auxF]
  ring

/-- `∫₀^∞ e^{it}/(t + z) dt = g(z) + i f(z)`, and its conjugate. -/
private theorem tendsto_integral_exp_I_mul_div_add {z : ℂ} (hz : z ∈ slitPlane) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (I * t) / (t + z)) atTop
      (𝓝 (sinIntegralAuxG z + I * sinIntegralAuxF z)) := by
  refine (tendsto_exp_mul_integral_exp_div_add_atTop hz).congr fun T ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  congr 1 with t
  rw [← mul_div_assoc, ← Complex.exp_add, add_comm z, show -(I * z) + I * (t + z) = I * t by ring]

private theorem tendsto_integral_exp_neg_I_mul_div_add {z : ℂ} (hz : z ∈ slitPlane) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (-(I * t)) / (t + z)) atTop
      (𝓝 (sinIntegralAuxG z - I * sinIntegralAuxF z)) := by
  have hz' : conj z ∈ slitPlane := by
    rw [mem_slitPlane_iff] at hz ⊢
    simpa using hz
  have h := (continuous_conj.tendsto _).comp (tendsto_integral_exp_I_mul_div_add hz')
  simp only [Function.comp_def, sinIntegralAuxG_conj hz, sinIntegralAuxF_conj hz, map_add, map_mul,
    conj_conj, conj_I, neg_mul, ← sub_eq_add_neg] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT, ← integral_conj]
  congr 1 with t
  simp [← Complex.exp_conj]

private theorem intervalIntegrable_div_add {z : ℂ} (hz : z ∈ slitPlane) {h : ℝ → ℂ}
    (hh : Continuous h) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t : ℝ ↦ h t / (t + z)) volume 0 T := by
  refine ContinuousOn.intervalIntegrable (hh.continuousOn.div (by fun_prop) fun t ht ↦ ?_)
  rw [uIcc_of_le hT] at ht
  rw [add_comm]
  exact slitPlane_ne_zero (add_ofReal_mem_slitPlane hz ht.1)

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
  rw [← intervalIntegral.integral_sub (intervalIntegrable_div_add hz (by fun_prop) hT)
    (intervalIntegrable_div_add hz (by fun_prop) hT), ← intervalIntegral.integral_const_mul]
  congr 1 with t
  rw [exp_I_mul, exp_neg_I_mul]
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
  rw [← intervalIntegral.integral_add (intervalIntegrable_div_add hz (by fun_prop) hT)
    (intervalIntegrable_div_add hz (by fun_prop) hT), ← intervalIntegral.integral_const_mul]
  congr 1 with t
  rw [exp_I_mul, exp_neg_I_mul]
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
  · simp [sinIntegralAuxG_def, cosIntegral_def]
  exact Complex.conj_eq_iff_im.1 (by
    rw [← sinIntegralAuxG_conj (ofReal_mem_slitPlane.2 hx), Complex.conj_ofReal])

private theorem integral_Ioi_pos {h : ℝ → ℝ} (hh : ∀ t ∈ Ioi (0 : ℝ), 0 < h t)
    (hint : IntegrableOn h (Ioi 0)) : 0 < ∫ t in Ioi (0 : ℝ), h t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2 <| ae_of_all _ fun t ht ↦ (hh t ht).le) hint,
    inter_eq_right.2 fun t ht ↦ (hh t ht).ne']
  simp

/-- `f(x) > 0` for `x ≥ 0`, from its Laplace integral DLMF 6.7.13. -/
theorem sinIntegralAuxF_ofReal_re_pos {x : ℝ} (hx : 0 ≤ x) : 0 < (sinIntegralAuxF x).re := by
  have hint := integrableOn_exp_neg_mul_div_sq_add_one (z := x) (by simpa using hx)
  have hre (t : ℝ) : (cexp (-(x * t)) / (t ^ 2 + 1)).re = Real.exp (-(x * t)) / (t ^ 2 + 1) := by
    rw [← Complex.ofReal_re (Real.exp (-(x * t)) / (t ^ 2 + 1))]
    push_cast
    rfl
  rw [sinIntegralAuxF_eq_integral (by simpa using hx), ← reCLM_apply,
    ← reCLM.integral_comp_comm hint]
  simp only [reCLM_apply, hre]
  refine integral_Ioi_pos (fun t _ ↦ by positivity) ?_
  simpa only [IntegrableOn, reCLM_apply, hre] using reCLM.integrable_comp hint

/-- `g(x) > 0` for `x > 0`, from its Laplace integral DLMF 6.7.14. -/
theorem sinIntegralAuxG_ofReal_re_pos {x : ℝ} (hx : 0 < x) : 0 < (sinIntegralAuxG x).re := by
  have hint := integrableOn_mul_exp_neg_mul_div_sq_add_one (z := x) (by simpa using hx)
  have hre (t : ℝ) : (t * cexp (-(x * t)) / (t ^ 2 + 1)).re =
      t * Real.exp (-(x * t)) / (t ^ 2 + 1) := by
    rw [← Complex.ofReal_re (t * Real.exp (-(x * t)) / (t ^ 2 + 1))]
    push_cast
    rfl
  rw [sinIntegralAuxG_eq_integral (by simpa using hx), ← reCLM_apply,
    ← reCLM.integral_comp_comm hint]
  simp only [reCLM_apply, hre]
  refine integral_Ioi_pos (fun t ht ↦ ?_) ?_
  · have ht : 0 < t := ht
    positivity
  · simpa only [IntegrableOn, reCLM_apply, hre] using reCLM.integrable_comp hint

/-! ### Limits at the cut -/

/-- `Ci(−x + iy) → Ci(x) + πi` as `y → 0+`. -/
private theorem tendsto_cosIntegral_neg_add_mul_I {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ cosIntegral (-x + y * I)) (𝓝[>] 0) (𝓝 (cosIntegral x + π * I)) := by
  have hpt : Tendsto (fun y : ℝ ↦ (-x + y * I : ℂ)) (𝓝[>] 0) (𝓝 (-x)) := by
    have : Continuous fun y : ℝ ↦ (-x + y * I : ℂ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlog : Tendsto (fun y : ℝ ↦ log (-x + y * I)) (𝓝[>] 0) (𝓝 (log x + π * I)) := by
    have h := (tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := -x)
      (by simpa using hx) (by simp)).comp (tendsto_nhdsWithin_iff.2 ⟨hpt, by
        filter_upwards [self_mem_nhdsWithin] with y hy
        simpa using le_of_lt (mem_Ioi.1 hy)⟩)
    simpa [ofReal_log hx.le, abs_of_pos hx, Function.comp_def] using h
  have h := ((((differentiable_cosIntegralCin.continuous.tendsto _).comp hpt).neg).add
    hlog).add_const (Real.eulerMascheroniConstant : ℂ)
  simp only [Function.comp_def, cosIntegralCin_neg] at h
  simp only [cosIntegral_def]
  convert h using 2
  ring

/-- `Ci(−x − iy) → Ci(x) − πi` as `y → 0+`. -/
private theorem tendsto_cosIntegral_neg_sub_mul_I {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ cosIntegral (-x - y * I)) (𝓝[>] 0) (𝓝 (cosIntegral x - π * I)) := by
  have h := (continuous_conj.tendsto _).comp (tendsto_cosIntegral_neg_add_mul_I hx)
  rw [map_add, ← cosIntegral_conj (ofReal_mem_slitPlane.2 hx), map_mul, conj_ofReal, conj_ofReal,
    conj_I, mul_neg, ← sub_eq_add_neg] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hmem : (-x + y * I : ℂ) ∈ slitPlane := Or.inr (by simpa using (mem_Ioi.1 hy).ne')
  rw [Function.comp_apply, ← cosIntegral_conj hmem]
  congr 1
  simp [sub_eq_add_neg]

/-- If `z → −x` along a filter and
`Ci(z) → Ci(x) + c`, then `g(z) + i f(z) → g(x) − i f(x) + (πi − c) e^{ix}`. -/
private theorem tendsto_auxG_add_I_mul_auxF_of_tendsto {l : Filter ℝ} {u : ℝ → ℂ} {x c : ℂ}
    (hu : Tendsto u l (𝓝 (-x)))
    (hCi : Tendsto (fun y ↦ cosIntegral (u y)) l (𝓝 (cosIntegral x + c))) :
    Tendsto (fun y ↦ sinIntegralAuxG (u y) + I * sinIntegralAuxF (u y)) l
      (𝓝 (sinIntegralAuxG x - I * sinIntegralAuxF x + (π * I - c) * cexp (I * x))) := by
  have hsi : Continuous sinIntegralTail := by
    rw [funext sinIntegralTail_def]
    exact differentiable_sinIntegral.continuous.sub continuous_const
  have he : Continuous fun z : ℂ ↦ -cexp (-(I * z)) := by fun_prop
  have h := ((he.tendsto _).comp hu).mul (hCi.add (((hsi.tendsto _).comp hu).const_mul I))
  simp only [Function.comp_def, ← auxG_add_I_mul_auxF] at h
  convert h using 2
  rw [sinIntegralTail_neg, show -(I * -x) = I * x by ring, exp_I_mul, sinIntegralAuxF_def,
    sinIntegralAuxG_def]
  linear_combination -(Complex.sin x * sinIntegralTail x) * I_sq

/-- The left side of DLMF 6.7.12 on the upper side of the cut: for `x > 0`,
`g(−x + iy) + i f(−x + iy) → g(x) − i f(x)` as `y → 0+`. By DLMF 6.4.6–6.4.7
(`TauCeti.sinIntegralAuxF_continuation_add_pi_mul_I` and
`TauCeti.sinIntegralAuxG_continuation_add_pi_mul_I`) this is the value of the continuation of
`g + i f` at `ln x + πi`. -/
theorem tendsto_sinIntegralAux_neg_add_mul_I {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ sinIntegralAuxG (-x + y * I) + I * sinIntegralAuxF (-x + y * I)) (𝓝[>] 0)
      (𝓝 (sinIntegralAuxG x - I * sinIntegralAuxF x)) := by
  have hu : Continuous fun y : ℝ ↦ (-x + y * I : ℂ) := by fun_prop
  simpa using tendsto_auxG_add_I_mul_auxF_of_tendsto
    (by simpa using (hu.tendsto 0).mono_left nhdsWithin_le_nhds)
    (tendsto_cosIntegral_neg_add_mul_I hx)

/-- The left side of DLMF 6.7.12 on the lower side of the cut: for `x > 0`,
`g(−x − iy) + i f(−x − iy) → g(x) − i f(x) + 2πi e^{ix}` as `y → 0+`. By DLMF 6.4.6–6.4.7
(`TauCeti.sinIntegralAuxF_continuation_sub_pi_mul_I` and
`TauCeti.sinIntegralAuxG_continuation_sub_pi_mul_I`) this is the value of the continuation of
`g + i f` at `ln x − πi`. -/
theorem tendsto_sinIntegralAux_neg_sub_mul_I {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ sinIntegralAuxG (-x - y * I) + I * sinIntegralAuxF (-x - y * I)) (𝓝[>] 0)
      (𝓝 (sinIntegralAuxG x - I * sinIntegralAuxF x + 2 * π * I * cexp (I * x))) := by
  have hu : Continuous fun y : ℝ ↦ (-x - y * I : ℂ) := by fun_prop
  have h := tendsto_auxG_add_I_mul_auxF_of_tendsto (l := 𝓝[>] 0)
    (by simpa using (hu.tendsto 0).mono_left nhdsWithin_le_nhds)
    (by simpa only [sub_eq_add_neg] using tendsto_cosIntegral_neg_sub_mul_I hx)
  convert h using 2
  ring

/-- **DLMF 6.7.12** on the upper side of the cut: for `x > 0`, the limit as `y → 0+` of
`e^{−iz} ∫_z^∞ e^{it}/t dt` at `z = −x + iy` is `g(x) − i f(x)`, the limit of `g(z) + i f(z)` in
`TauCeti.tendsto_sinIntegralAux_neg_add_mul_I`. The integral is the improper integral along the
horizontal ray. -/
theorem tendsto_limUnder_integral_exp_div_neg_add_mul_I {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ limUnder atTop fun T : ℝ ↦ cexp (-(I * (-x + y * I))) *
        ∫ t in (0 : ℝ)..T, cexp (I * (-x + y * I + t)) / (-x + y * I + t)) (𝓝[>] 0)
      (𝓝 (sinIntegralAuxG x - I * sinIntegralAuxF x)) := by
  refine (tendsto_sinIntegralAux_neg_add_mul_I hx).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (tendsto_exp_mul_integral_exp_div_add_atTop
    (Or.inr (by simpa using (mem_Ioi.1 hy).ne'))).limUnder_eq.symm

/-- **DLMF 6.7.12** on the lower side of the cut: for `x > 0`, the limit as `y → 0+` of
`e^{−iz} ∫_z^∞ e^{it}/t dt` at `z = −x − iy` is `g(x) − i f(x) + 2πi e^{ix}`, the limit of
`g(z) + i f(z)` in `TauCeti.tendsto_sinIntegralAux_neg_sub_mul_I`. The integral is the improper
integral along the horizontal ray. -/
theorem tendsto_limUnder_integral_exp_div_neg_sub_mul_I {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ limUnder atTop fun T : ℝ ↦ cexp (-(I * (-x - y * I))) *
        ∫ t in (0 : ℝ)..T, cexp (I * (-x - y * I + t)) / (-x - y * I + t)) (𝓝[>] 0)
      (𝓝 (sinIntegralAuxG x - I * sinIntegralAuxF x + 2 * π * I * cexp (I * x))) := by
  refine (tendsto_sinIntegralAux_neg_sub_mul_I hx).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (tendsto_exp_mul_integral_exp_div_add_atTop
    (Or.inr (by simpa using (mem_Ioi.1 hy).ne'))).limUnder_eq.symm

end TauCeti
