/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.Asymptotics
import TauCeti.Analysis.Contour.HorizontalLineShift
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Analysis.SpecialFunctions.Beta.Trigonometric
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.Complex.HorizontalStrip

/-!
# Strip integrals with subcritical exponential growth

The two boundary integrals recover the value at the center. The real exponential
weight must have rate strictly between `-π` and `π`. The centered identity also
permits functions growing at any exponential rate strictly below `π`.

Shift the horizontal contour for `(F z - F 0) / (2 sinh (π z))`.
The singularity at zero is removable. The horizontal edges give a sum
weighted by the hyperbolic secant, while the integrals on the vertical
sides decay exponentially as their distance from the origin grows.

Adapted from Bora Basa's `integral_centered_strip_eq_zero` in
`ModularTheory.TomitaTakesaki.Commutation`. A bound by `M exp(b |Re z|)`
for `b < π` suffices on the closed strip. For bounded F, applying this identity to
`exp (-θ z) F(z)` reproduces `F 0` from the two edges for `|θ| < π`.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, Lemma 4.6.
-/

namespace TauCeti.Contour

open MeasureTheory Set Filter
open scoped Real Topology

namespace CenteredStrip

noncomputable section

private abbrev a : ℝ := 1 / 2
private abbrev k : ℂ := (Real.pi : ℂ)
private def closedStrip : Set ℂ := {z | -a ≤ z.im ∧ z.im ≤ a}
private def openStrip : Set ℂ := {z | -a < z.im ∧ z.im < a}

private def denom : ℂ → ℂ := fun z => Complex.exp (k * z) - Complex.exp (-(k * z))

/-- The two slopes fill in the quotient at its removable singularity. -/
private def regularized (F : ℂ → ℂ) (z : ℂ) : ℂ := dslope F 0 z / dslope denom 0 z

private def zline (t y : ℝ) : ℂ := (t : ℂ) + (y : ℂ) * Complex.I

private def weight (t : ℝ) : ℂ := (Real.cosh (π * t) : ℂ)

private def edgeSum (F : ℂ → ℂ) : ℝ → ℂ :=
  fun t => (F (zline t a) + F (zline t (-a)) - (F 0 + F 0)) / weight t

private theorem twice_pi_ne : k + k ≠ 0 := by
  rw [← two_mul]
  exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')

private theorem hasDerivAt_denom (z : ℂ) : HasDerivAt denom
    (Complex.exp (k * z) * k - Complex.exp (-(k * z)) * (-k)) z := by
  have hlin := (hasDerivAt_id z).const_mul k
  unfold denom
  simpa [Function.comp_def, Pi.neg_def, Pi.sub_def] using
    ((Complex.hasDerivAt_exp _).comp z hlin).sub
    ((Complex.hasDerivAt_exp _).comp z hlin.neg)

private theorem denom_zero : denom 0 = 0 := by simp [denom]

private theorem denom_ne : ∀ z ∈ closedStrip, z ≠ 0 → denom z ≠ 0 := by
  intro z hz hz0 hZ
  have he : Complex.exp (k * z) = Complex.exp (-(k * z)) := sub_eq_zero.mp hZ
  have hb : -(π / 2) ≤ (k * z).im ∧ (k * z).im ≤ π / 2 := by
    simp only [k, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    simp only [closedStrip, Set.mem_ofPred_eq, a] at hz
    constructor <;> nlinarith [Real.pi_pos, hz.1, hz.2]
  have eq := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (by linarith [hb.1, Real.pi_pos]) (by linarith [hb.2, Real.pi_pos])
    (by rw [Complex.neg_im]; linarith [hb.2, Real.pi_pos])
    (by rw [Complex.neg_im]; linarith [hb.1, Real.pi_pos]) he
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') hz0) (neg_eq_self.mp eq.symm)

private theorem regularized_of_ne (F : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    regularized F z = (F z - F 0) / denom z := by
  rw [regularized, dslope_of_ne _ hz, dslope_of_ne _ hz, slope_def_field,
    slope_def_field, sub_zero, denom_zero, sub_zero, div_div_div_cancel_right₀ hz]

private theorem dslope_denom_ne (z : ℂ) (hz : z ∈ closedStrip) : dslope denom 0 z ≠ 0 := by
  by_cases h : z = 0
  · have hd : HasDerivAt denom (k + k) 0 := by simpa using hasDerivAt_denom 0
    rw [h, dslope_same, hd.deriv]
    exact twice_pi_ne
  rw [dslope_of_ne _ h, slope_def_field, sub_zero, denom_zero, sub_zero]
  exact div_ne_zero (denom_ne z hz h) h

private theorem regularized_on_strip {F : ℂ → ℂ} (hc : ContinuousOn F closedStrip)
    (hd : DifferentiableOn ℂ F openStrip) :
    ContinuousOn (regularized F) closedStrip ∧ DifferentiableOn ℂ (regularized F) openStrip := by
  have ho : IsOpen openStrip := by
    simpa only [openStrip, abs_lt] using TauCeti.isOpen_setOf_abs_im_lt a
  have op := ho.mem_nhds (by simp [openStrip] : (0 : ℂ) ∈ openStrip)
  have sub : openStrip ⊆ closedStrip := fun _ hz => ⟨hz.1.le, hz.2.le⟩
  have cl := mem_of_superset op sub
  have de : Differentiable ℂ denom := fun z => (hasDerivAt_denom z).differentiableAt
  exact ⟨((continuousOn_dslope cl).mpr ⟨hc, hd.differentiableAt op⟩).div
    ((continuousOn_dslope cl).mpr ⟨de.continuous.continuousOn, de 0⟩) dslope_denom_ne,
    ((Complex.differentiableOn_dslope op).mpr hd).div
      ((Complex.differentiableOn_dslope op).mpr de.differentiableOn)
      (fun z hz => dslope_denom_ne z (sub hz))⟩

private theorem zline_im (t y : ℝ) : (zline t y).im = y := by simp [zline]

private theorem zline_re (t y : ℝ) : (zline t y).re = t := by simp [zline]

private theorem zline_mem (t y : ℝ) (hy : y ∈ Set.Icc (-a) a) : zline t y ∈ closedStrip := by
  simpa only [closedStrip, Set.mem_ofPred_eq, zline_im, Set.mem_Icc] using hy

private theorem continuous_horizontal {F : ℂ → ℂ} (hc : ContinuousOn F closedStrip)
    {y : ℝ} (hy : y ∈ Set.Icc (-a) a) : Continuous (fun t : ℝ => F (zline t y)) := by
  have cz : Continuous (fun t : ℝ => zline t y) := Complex.continuous_ofReal.add continuous_const
  exact continuousOn_univ.mp (hc.comp cz.continuousOn (fun t _ => zline_mem t y hy))

private theorem weight_ne (t : ℝ) : weight t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'

/-- The opposite signs on the two edges turn a contour difference into a sum. -/
private theorem denominator_edges (t : ℝ) :
    denom (zline t a) = Complex.I * (weight t + weight t) ∧
      denom (zline t (-a)) = -Complex.I * (weight t + weight t) := by
  have h (z : ℂ) : denom z = 2 * Complex.sinh (k * z) := (Complex.two_sinh _).symm
  have hp : k * zline t a = k * t + k * Complex.I / 2 := by
    unfold zline a
    push_cast
    ring
  have hm : k * zline t (-a) = k * zline t a - k * Complex.I := by
    rw [hp]
    unfold zline a
    push_cast
    ring
  rw [h, h, hm, Complex.sinh_sub_pi_mul_I, hp, Complex.sinh_add_pi_mul_I_div_two,
    weight, Complex.ofReal_cosh, Complex.ofReal_mul]
  unfold k
  constructor <;> ring

private theorem horizontal (F : ℂ → ℂ) (t : ℝ) :
    regularized F (zline t (-a)) - regularized F (zline t a) = (Complex.I / 2) * edgeSum F t := by
  have htn : zline t a ≠ 0 :=
    fun h => (one_half_pos (α := ℝ)).ne (by simpa [zline_im] using congrArg Complex.im h.symm)
  have hbn : zline t (-a) ≠ 0 :=
    fun h => (one_half_pos (α := ℝ)).ne (by simpa [zline_im] using congrArg Complex.im h)
  simp only [regularized_of_ne F htn, regularized_of_ne F hbn,
    (denominator_edges t).1, (denominator_edges t).2, edgeSum]
  have hCC : weight t + weight t ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero (by norm_num) (weight_ne t)
  field_simp [weight_ne t, hCC, Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

section Growth

variable {F : ℂ → ℂ} {b M : ℝ} (hb0 : 0 ≤ b)
    (hM : ∀ z ∈ closedStrip, ‖F z‖ ≤ M * Real.exp (b * |z.re|))

include hM in
private theorem bound_line (t y : ℝ) (hz : zline t y ∈ closedStrip) :
    ‖F (zline t y)‖ ≤ M * Real.exp (b * |t|) := by
  simpa only [zline_re] using hM (zline t y) hz

include hM in
private theorem bound_zero : ‖F 0‖ ≤ M := by
  simpa using hM 0 (by simp [closedStrip])

include hb0 hM in
private theorem bound_zero_exp (t : ℝ) : ‖F 0‖ ≤ M * Real.exp (b * |t|) :=
  (bound_zero hM).trans (le_mul_of_one_le_right ((norm_nonneg _).trans (bound_zero hM))
    (Real.one_le_exp (mul_nonneg hb0 (abs_nonneg _))))

include hM in
private theorem growth_max (z : ℂ) (hz : z ∈ closedStrip) :
    ‖F z‖ ≤ M * Real.exp (max 0 b * |z.re|) :=
  (hM z hz).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))
    ((norm_nonneg _).trans (bound_zero hM)))

private theorem norm_denom (t y : ℝ) : Real.exp (Real.pi * |t|) - Real.exp (-(Real.pi * |t|)) ≤
    ‖denom (zline t y)‖ := by
  have hr : (k * zline t y).re = Real.pi * t := by simp [k, Complex.mul_re, zline_re]
  rcases le_total 0 t with ht | ht
  · simpa [denom, abs_of_nonneg ht, Complex.norm_exp, Complex.neg_re, hr] using
      norm_sub_norm_le (Complex.exp (k * zline t y)) (Complex.exp (-(k * zline t y)))
  · simpa [denom, abs_of_nonpos ht, mul_neg, Complex.norm_exp, Complex.neg_re, hr,
      norm_sub_rev] using
      norm_sub_norm_le (Complex.exp (-(k * zline t y))) (Complex.exp (k * zline t y))

include hb0 hM in
private theorem norm_regularized_le (t y : ℝ) (ht : 1 / Real.pi ≤ |t|) (hy : y ∈ Set.Icc (-a) a) :
    ‖regularized F (zline t y)‖ ≤ (4 * M) * Real.exp (-((Real.pi - b) * |t|)) := by
  have hx : 1 ≤ Real.pi * |t| := by
    simpa [mul_comm] using (div_le_iff₀ Real.pi_pos).mp ht
  have hbig : 2 ≤ Real.exp (Real.pi * |t|) := by
    linarith [Real.add_one_le_exp (Real.pi * |t|)]
  have hsmall : Real.exp (-(Real.pi * |t|)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hDlb : Real.exp (Real.pi * |t|) / 2 ≤ ‖denom (zline t y)‖ := by
    linarith [norm_denom t y]
  have hDp : 0 < ‖denom (zline t y)‖ :=
    (half_pos (Real.exp_pos _)).trans_le hDlb
  have hne : zline t y ≠ 0 := by
    intro he
    simp [he, denom_zero] at hDp
  rw [regularized_of_ne F hne]
  rw [norm_div]
  apply (div_le_iff₀ hDp).mpr
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (bound_zero hM)
  calc
    _ ≤ 2 * M * Real.exp (b * |t|) := (norm_sub_le _ _).trans
      (by linarith [bound_line hM _ _ (zline_mem t y hy), bound_zero_exp hb0 hM t])
    _ = ((4 * M) * Real.exp (-((Real.pi - b) * |t|))) * (Real.exp (Real.pi * |t|) / 2) := by
      rw [show b * |t| = -((Real.pi - b) * |t|) + Real.pi * |t| by ring, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hDlb
      (mul_nonneg (mul_nonneg (by norm_num) hM0) (Real.exp_pos _).le)

include hb0 hM in
private theorem integrable_horizontal (hc : ContinuousOn (regularized F) closedStrip)
    (hb : b < π) {y : ℝ} (hy : y ∈ Icc (-a) a) :
    Integrable fun t : ℝ => regularized F (zline t y) := by
  refine (continuous_horizontal hc hy).locallyIntegrable.integrable_of_isBigO_cocompact ?_
    ((TauCeti.integrable_exp_neg_mul_abs (sub_pos.mpr hb)).integrableAtFilter _)
  refine Asymptotics.isBigO_iff.mpr ⟨4 * M, ?_⟩
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (1 / π))]
    with t ht
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact norm_regularized_le hb0 hM t y ht hy

include hb0 hM in
private theorem edge_identity (hc : ContinuousOn F closedStrip)
    (hd : DifferentiableOn ℂ F openStrip) (hb : b < π) :
    Integrable (edgeSum F) ∧ (∫ t, edgeSum F t) = 0 := by
  have ha : -a ≤ a := neg_le_self one_half_pos.le
  obtain ⟨cc, cd⟩ := regularized_on_strip hc hd
  have lo := integrable_horizontal hb0 hM cc hb ⟨le_rfl, ha⟩
  have hi := integrable_horizontal hb0 hM cc hb ⟨ha, le_rfl⟩
  let B (t : ℝ) := (4 * M) * Real.exp (-((π - b) * |t|))
  have lim : Tendsto B atTop (𝓝 0) := by
    have he : Tendsto (fun t : ℝ => Real.exp (-((π - b) * |t|))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_abs_atTop_atTop.const_mul_atTop (sub_pos.mpr hb)))
    simpa [B] using he.const_mul (4 * M)
  have eq := integral_horizontal_eq_of_norm_le ha cc cd lo hi lim (by
    filter_upwards [tendsto_abs_atTop_atTop.eventually (eventually_ge_atTop (1 / π))]
      with t ht y hy
    refine ⟨norm_regularized_le hb0 hM t y ht hy, ?_⟩
    simpa only [abs_neg, B, zline] using
      norm_regularized_le hb0 hM (-t) y (by rwa [abs_neg]) hy)
  have ne := div_ne_zero Complex.I_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0)
  have pair := And.intro (lo.sub hi)
    ((integral_sub lo hi).trans (sub_eq_zero.mpr eq.symm))
  simp only [Pi.sub_def, horizontal, integral_const_mul] at pair
  exact ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr ne) _).mp pair.1,
    (mul_eq_zero.mp pair.2).resolve_left ne⟩

end Growth

end

end CenteredStrip

open CenteredStrip

/-- Integrate the two horizontal edges against the hyperbolic secant, allowing
exponential growth strictly below that of the denominator. -/
public theorem integral_centered_strip_eq_zero (F : ℂ → ℂ)
    (hc : ContinuousOn F {z : ℂ | -(1 / 2 : ℝ) ≤ z.im ∧ z.im ≤ 1 / 2})
    (hd : DifferentiableOn ℂ F {z : ℂ | -(1 / 2 : ℝ) < z.im ∧ z.im < 1 / 2})
    {b : ℝ} (hb : b < π)
    (hbound : ∃ M : ℝ, ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.im ∧ z.im ≤ 1 / 2 →
      ‖F z‖ ≤ M * Real.exp (b * |z.re|)) :
    let f := fun t : ℝ => (F ((t : ℂ) + Complex.I / 2) + F ((t : ℂ) - Complex.I / 2) -
      (F 0 + F 0)) / (Real.cosh (π * t) : ℂ)
    Integrable f ∧ (∫ t : ℝ, f t) = 0 := by
  obtain ⟨M, hM⟩ := hbound
  obtain ⟨hfi, hfin⟩ :=
    edge_identity (le_max_left _ _) (growth_max hM) hc hd (max_lt Real.pi_pos hb)
  have hzedge : Complex.I / 2 = (a : ℂ) * Complex.I := by
    unfold a
    push_cast
    ring
  unfold edgeSum zline weight at hfi hfin
  simpa only [hzedge, Complex.ofReal_neg, neg_mul, sub_eq_add_neg] using
    And.intro hfi hfin

section

variable (F : ℂ → ℂ)
    (hc : ContinuousOn F {z : ℂ | -(1 / 2 : ℝ) ≤ z.im ∧ z.im ≤ 1 / 2})
    (hb : Bornology.IsBounded (F '' {z : ℂ | -(1 / 2 : ℝ) ≤ z.im ∧ z.im ≤ 1 / 2}))
    (hd : DifferentiableOn ℂ F {z : ℂ | -(1 / 2 : ℝ) < z.im ∧ z.im < 1 / 2})
    (θ : ℝ) (hθ : |θ| < π)

include hc hb hd hθ

private theorem integral_weighted_strip_sub_center_eq_zero :
    let f := fun t : ℝ => (Complex.exp (-(θ : ℂ) * t) *
      (Complex.exp (-(θ : ℂ) * Complex.I / 2) * F ((t : ℂ) + Complex.I / 2) +
        Complex.exp ((θ : ℂ) * Complex.I / 2) * F ((t : ℂ) - Complex.I / 2)) -
      2 * F 0) / (Real.cosh (π * t) : ℂ)
    Integrable f ∧ (∫ t : ℝ, f t) = 0 := by
  let G (z : ℂ) := Complex.exp (-(θ : ℂ) * z) * F z
  have hGc : ContinuousOn G {z : ℂ | -(1 / 2 : ℝ) ≤ z.im ∧ z.im ≤ 1 / 2} :=
    (continuousOn_const.mul continuousOn_id).cexp.mul hc
  have hGd : DifferentiableOn ℂ G {z : ℂ | -(1 / 2 : ℝ) < z.im ∧ z.im < 1 / 2} :=
    (differentiableOn_id.const_mul (-(θ : ℂ))).cexp.mul hd
  have hgrowth : ∃ M : ℝ, ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.im ∧ z.im ≤ 1 / 2 →
      ‖G z‖ ≤ M * Real.exp (|θ| * |z.re|) := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hb
    refine ⟨M, fun z hz => ?_⟩
    have hF : ‖F z‖ ≤ M := hM _ ⟨z, hz, rfl⟩
    have h0 : 0 ≤ M := (norm_nonneg _).trans hF
    unfold G
    rw [norm_mul, mul_comm, Complex.norm_exp]
    refine mul_le_mul hF (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le h0
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    simpa only [abs_mul, abs_neg] using le_abs_self (-θ * z.re)
  have htop (t : ℝ) : G ((t : ℂ) + Complex.I / 2) = Complex.exp (-(θ : ℂ) * t) *
      (Complex.exp (-(θ : ℂ) * Complex.I / 2) * F ((t : ℂ) + Complex.I / 2)) := by
    unfold G
    rw [mul_add, ← mul_div_assoc, Complex.exp_add, mul_assoc]
  have hbot (t : ℝ) : G ((t : ℂ) - Complex.I / 2) = Complex.exp (-(θ : ℂ) * t) *
      (Complex.exp ((θ : ℂ) * Complex.I / 2) * F ((t : ℂ) - Complex.I / 2)) := by
    unfold G
    rw [mul_sub, ← mul_div_assoc, neg_mul (θ : ℂ) Complex.I, neg_div, sub_neg_eq_add,
      Complex.exp_add, mul_assoc]
  have hzero : G 0 = F 0 := by simp [G]
  simpa only [htop, hbot, hzero, ← mul_add, ← two_mul] using
    integral_centered_strip_eq_zero G hGc hGd hθ hgrowth

/-- For a bounded holomorphic function continuous up to both edges of the strip,
the weighted boundary integral converges absolutely and gives the central value. -/
public theorem integral_weighted_strip_eq_center :
    let f := fun t : ℝ => Complex.exp (-(θ : ℂ) * t) *
      (Complex.exp (-(θ : ℂ) * Complex.I / 2) * F ((t : ℂ) + Complex.I / 2) +
        Complex.exp ((θ : ℂ) * Complex.I / 2) * F ((t : ℂ) - Complex.I / 2)) /
      (2 * (Real.cosh (π * t) : ℂ))
    Integrable f ∧ (∫ t : ℝ, f t) = F 0 := by
  let s (t : ℝ) : ℂ := ((Real.cosh (π * t))⁻¹ : ℝ)
  have hsi : (∫ t, s t) = 1 := by
    -- With p = 1 the beta integral gives the mass of the unscaled kernel.
    have mass : (∫ t : ℝ, (Real.cosh t)⁻¹) = π := by
      simpa only [Real.rpow_neg_one, ProbabilityTheory.beta_one_half_one_half] using
        TauCeti.integral_cosh_rpow_neg (p := 1) one_pos
    unfold s
    rw [integral_complex_ofReal, Measure.integral_comp_mul_left (fun t => (Real.cosh t)⁻¹) π,
      mass, abs_of_pos (inv_pos.mpr Real.pi_pos), smul_eq_mul, inv_mul_cancel₀ Real.pi_pos.ne',
      Complex.ofReal_one]
  have hs : Integrable s := Integrable.of_integral_ne_zero (hsi.trans_ne one_ne_zero)
  let g (t : ℝ) := Complex.exp (-(θ : ℂ) * t) *
      (Complex.exp (-(θ : ℂ) * Complex.I / 2) * F ((t : ℂ) + Complex.I / 2) +
        Complex.exp ((θ : ℂ) * Complex.I / 2) * F ((t : ℂ) - Complex.I / 2))
  let c (t : ℝ) := (g t - 2 * F 0) / (Real.cosh (π * t) : ℂ)
  have hc' : Integrable c ∧ (∫ t, c t) = 0 :=
    integral_weighted_strip_sub_center_eq_zero F hc hb hd θ hθ
  have hfun : (fun t : ℝ => g t / (2 * (Real.cosh (π * t) : ℂ))) =
      (fun t => (c t + (2 * F 0) * s t) / 2) := by
    funext t
    unfold c s
    rw [Complex.ofReal_inv, div_eq_mul_inv, mul_inv_rev]
    ring
  -- Use the common numerator to compare the two kernel normalizations.
  change Integrable (fun t => g t / (2 * (Real.cosh (π * t) : ℂ))) ∧
    (∫ t, g t / (2 * (Real.cosh (π * t) : ℂ))) = F 0
  rw [hfun]
  refine ⟨(hc'.1.add (hs.const_mul _)).div_const _, ?_⟩
  rw [integral_div, integral_add hc'.1 (hs.const_mul _), hc'.2, integral_const_mul, hsi]
  ring

end

end TauCeti.Contour
