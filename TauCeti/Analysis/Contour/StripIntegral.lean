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
import TauCeti.Analysis.Complex.HorizontalStrip
import TauCeti.Analysis.Complex.VerticalStrip.PoissonKernel.Basic
import TauCeti.Analysis.Contour.HorizontalLineShift
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Bounds
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Boundary integrals on a horizontal strip

Let `F` take values in a complex Banach space, be continuous on `|Im z| ≤ 1/2`,
and be holomorphic in the interior. Suppose `‖F(z)‖ ≤ M exp(b |Re z|)` on the closed strip.
For complex `θ` with `|Re θ| + b < π`, the boundary values recover the central value by

`F(0) = ∫ exp(-θt) (exp(-iθ/2) F(t+i/2) + exp(iθ/2) F(t-i/2)) / (2 cosh(πt)) dt`

over the real line. For bounded scalar functions (`b = 0`) and real `θ` this gives the
matrix coefficient integral in the bounded operator approach to Tomita–Takesaki theory.

## Main results

* `TauCeti.Contour.integral_boundary_strip_sub_center_eq_zero` gives a vanishing
  integral after subtracting `F(0)` from each edge value when `b < π`.
* `TauCeti.Contour.integral_weighted_boundary_strip_eq_center` gives the weighted
  formula above. Both results include absolute integrability.

## Proof

Apply each continuous linear functional to `(F z - F 0) / (2 sinh (π z))`
and shift the horizontal contour.
The singularity at zero is removable. The horizontal edges give a sum
weighted by the hyperbolic secant, while the integrals on the vertical
sides decay exponentially. Applying this identity to `exp(-θ z) F(z)` gives
the two phases. The Poisson kernel at the midpoint of the unit strip has
mass `1/2` on each edge, which fixes the normalization.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, Lemma 4.6.
* The contour argument adapts Bora Basa's earlier unpublished Lean proof of
  the unweighted boundary identity.
-/

namespace TauCeti.Contour

open MeasureTheory Set Filter
open scoped Real Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace CenteredStrip

noncomputable section

private abbrev a : ℝ := 1 / 2
private abbrev k : ℂ := (Real.pi : ℂ)
private def closedStrip : Set ℂ := {z | -a ≤ z.im ∧ z.im ≤ a}
private def openStrip : Set ℂ := {z | -a < z.im ∧ z.im < a}

private def denom (z : ℂ) : ℂ := 2 * Complex.sinh (k * z)

/-- The two slopes fill in the quotient at its removable singularity. -/
private def regularized (F : ℂ → E) (z : ℂ) : E := (dslope denom 0 z)⁻¹ • dslope F 0 z

private def zline (t y : ℝ) : ℂ := (t : ℂ) + (y : ℂ) * Complex.I

private def weight (t : ℝ) : ℂ := (Real.cosh (π * t) : ℂ)

private def edgeSum (F : ℂ → E) : ℝ → E :=
  fun t => (weight t)⁻¹ • (F (zline t a) + F (zline t (-a)) - (F 0 + F 0))

private theorem hasDerivAt_denom (z : ℂ) :
    HasDerivAt denom (2 * (Complex.cosh (k * z) * k)) z := by
  unfold denom
  simpa only [id_eq, mul_one] using (((hasDerivAt_id z).const_mul k).csinh).const_mul 2

private theorem denom_zero : denom 0 = 0 := by simp [denom]

private theorem regularized_of_ne (F : ℂ → E) {z : ℂ} (hz : z ≠ 0) :
    regularized F z = (denom z)⁻¹ • (F z - F 0) := by
  simp only [regularized, dslope_of_ne _ hz, slope_def_module, sub_zero, denom_zero]
  rw [smul_eq_mul, mul_inv_rev, inv_inv, smul_smul, mul_inv_cancel_right₀ hz]

private theorem dslope_denom_ne (z : ℂ) (hz : z ∈ closedStrip) : dslope denom 0 z ≠ 0 := by
  have hk : k ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases h : z = 0
  · rw [h, dslope_same, (hasDerivAt_denom 0).deriv]
    simp [hk]
  have him : |z.im| ≤ 1 / 2 := abs_le.mpr hz
  have hπ : |(k * z).im| < π := by
    simpa [k, Complex.mul_im, abs_mul, abs_of_pos Real.pi_pos] using
      mul_lt_of_lt_one_right Real.pi_pos (him.trans_lt one_half_lt_one)
  rw [dslope_of_ne _ h, slope_def_field, sub_zero, denom_zero, sub_zero, denom]
  exact div_ne_zero (mul_ne_zero two_ne_zero
    (Complex.sinh_ne_zero_of_abs_im_lt_pi (mul_ne_zero hk h) hπ)) h

private theorem openStrip_mem_nhds : openStrip ∈ 𝓝 (0 : ℂ) := by
  have ho : IsOpen openStrip := by
    simpa only [openStrip, abs_lt] using TauCeti.isOpen_setOf_abs_im_lt a
  exact ho.mem_nhds (by simp [openStrip])

private theorem openStrip_subset : openStrip ⊆ closedStrip := fun _ hz => ⟨hz.1.le, hz.2.le⟩

private theorem continuousOn_regularized {F : ℂ → E} (hc : ContinuousOn F closedStrip)
    (hd : DifferentiableAt ℂ F 0) : ContinuousOn (regularized F) closedStrip := by
  have cl := mem_of_superset openStrip_mem_nhds openStrip_subset
  have de : Differentiable ℂ denom := fun z => (hasDerivAt_denom z).differentiableAt
  have hden := (continuousOn_dslope cl).mpr ⟨de.continuous.continuousOn, de 0⟩
  exact (hden.inv₀ dslope_denom_ne).smul ((continuousOn_dslope cl).mpr ⟨hc, hd⟩)

private theorem differentiableOn_regularized [CompleteSpace E] {F : ℂ → E}
    (hd : DifferentiableOn ℂ F openStrip) : DifferentiableOn ℂ (regularized F) openStrip := by
  have de : Differentiable ℂ denom := fun z => (hasDerivAt_denom z).differentiableAt
  have hden := (Complex.differentiableOn_dslope openStrip_mem_nhds).mpr de.differentiableOn
  exact (hden.inv (fun z hz => dslope_denom_ne z (openStrip_subset hz))).smul
    ((Complex.differentiableOn_dslope openStrip_mem_nhds).mpr hd)

private theorem zline_im (t y : ℝ) : (zline t y).im = y := by simp [zline]

private theorem zline_re (t y : ℝ) : (zline t y).re = t := by simp [zline]

private theorem zline_mem (t y : ℝ) (hy : y ∈ Set.Icc (-a) a) : zline t y ∈ closedStrip := by
  simpa only [closedStrip, Set.mem_ofPred_eq, zline_im, Set.mem_Icc] using hy

/-- The opposite signs on the two edges turn a contour difference into a sum. -/
private theorem denominator_edges (t : ℝ) :
    denom (zline t a) = Complex.I * (weight t + weight t) ∧
      denom (zline t (-a)) = -Complex.I * (weight t + weight t) := by
  have hp : k * zline t a = k * t + k * Complex.I / 2 := by
    unfold zline a
    push_cast
    ring
  have hm : k * zline t (-a) = k * zline t a - k * Complex.I := by
    rw [hp]
    unfold zline a
    push_cast
    ring
  rw [denom, denom, hm, Complex.sinh_sub_pi_mul_I, hp, Complex.sinh_add_pi_mul_I_div_two,
    weight, Complex.ofReal_cosh, Complex.ofReal_mul]
  unfold k
  constructor <;> ring

private theorem horizontal (F : ℂ → E) (t : ℝ) :
    regularized F (zline t (-a)) - regularized F (zline t a) = (Complex.I / 2) • edgeSum F t := by
  have htn : zline t a ≠ 0 :=
    fun h => (one_half_pos (α := ℝ)).ne (by simpa [zline_im] using congrArg Complex.im h.symm)
  have hbn : zline t (-a) ≠ 0 :=
    fun h => (one_half_pos (α := ℝ)).ne (by simpa [zline_im] using congrArg Complex.im h)
  simp only [regularized_of_ne F htn, regularized_of_ne F hbn,
    (denominator_edges t).1, (denominator_edges t).2, edgeSum]
  simp only [← two_mul, mul_inv_rev, inv_neg, Complex.inv_I]
  module

section Growth

variable {F : ℂ → E} {b M : ℝ} (hb0 : 0 ≤ b)
    (hM : ∀ z ∈ closedStrip, ‖F z‖ ≤ M * Real.exp (b * |z.re|))

section

omit [NormedSpace ℂ E]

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

end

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
    have hs := Complex.abs_sinh_re_le_norm_sinh (k * zline t y)
    have hr : (k * zline t y).re = π * t := by simp [k, Complex.mul_re, zline_re]
    rw [hr, Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos, Real.sinh_eq] at hs
    rw [denom, norm_mul, Complex.norm_two]
    linarith only [hs, hbig, hsmall]
  have hDp : 0 < ‖denom (zline t y)‖ :=
    (half_pos (Real.exp_pos _)).trans_le hDlb
  have hne : zline t y ≠ 0 := by
    intro he
    simp [he, denom_zero] at hDp
  rw [regularized_of_ne F hne, norm_smul, norm_inv, ← div_eq_inv_mul]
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
  have cz : Continuous (fun t : ℝ => zline t y) := Complex.continuous_ofReal.add continuous_const
  have c := hc.comp_continuous cz (fun t => zline_mem t y hy)
  refine c.locallyIntegrable.integrable_of_isBigO_cocompact ?_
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
  have cc := continuousOn_regularized hc (hd.differentiableAt openStrip_mem_nhds)
  have lo := integrable_horizontal hb0 hM cc hb ⟨le_rfl, ha⟩
  have hi := integrable_horizontal hb0 hM cc hb ⟨ha, le_rfl⟩
  have eq : (∫ t, regularized F (zline t a)) = ∫ t, regularized F (zline t (-a)) := by
    by_cases h : CompleteSpace E
    case neg => rw [integral_of_not_completeSpace h, integral_of_not_completeSpace h]
    -- Continuous linear functionals turn the vector contour into a scalar one.
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun ℓ => ?_
    rw [← ℓ.integral_comp_comm hi, ← ℓ.integral_comp_comm lo]
    let B (t : ℝ) := (‖ℓ‖ * (4 * M)) * Real.exp (-((π - b) * |t|))
    have lim : Tendsto B atTop (𝓝 0) :=
      (Real.tendsto_const_mul_exp_neg_mul_atTop _ (sub_pos.mpr hb)).comp tendsto_abs_atTop_atTop
    refine integral_horizontal_eq_of_norm_le ha (ℓ.continuous.comp_continuousOn cc)
      (ℓ.comp_differentiableOn (differentiableOn_regularized hd))
      (ℓ.integrable_comp lo) (ℓ.integrable_comp hi) lim ?_
    filter_upwards [tendsto_abs_atTop_atTop.eventually (eventually_ge_atTop (1 / π))]
      with t ht y hy
    have bound (s : ℝ) (hs : 1 / π ≤ |s|) : ‖ℓ (regularized F (zline s y))‖ ≤ B s := by
      unfold B
      rw [mul_assoc]
      exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (norm_regularized_le hb0 hM s y hs hy) (norm_nonneg _))
    refine ⟨bound t ht, ?_⟩
    simpa only [abs_neg, B, zline, Function.comp_apply] using bound (-t) (by rwa [abs_neg])
  have ne := div_ne_zero Complex.I_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0)
  have pair := And.intro (lo.sub hi)
    ((integral_sub lo hi).trans (sub_eq_zero.mpr eq.symm))
  simp only [Pi.sub_def, horizontal, integral_smul] at pair
  exact ⟨(integrable_smul_iff ne _).mp pair.1, (smul_eq_zero.mp pair.2).resolve_left ne⟩

end Growth

end

end CenteredStrip

open CenteredStrip

/-- If `F` is continuous on `|Im z| ≤ 1/2`, holomorphic in the interior, and bounded by
`M exp(b |Re z|)` on the closed strip for `b < π`, then
`(F(t+i/2) + F(t-i/2) - 2 F(0)) / cosh(πt)` is integrable over `ℝ` with integral zero.
For incomplete target spaces the integral is zero by convention. -/
public theorem integral_boundary_strip_sub_center_eq_zero (F : ℂ → E)
    (hc : ContinuousOn F {z : ℂ | -(1 / 2 : ℝ) ≤ z.im ∧ z.im ≤ 1 / 2})
    (hd : DifferentiableOn ℂ F {z : ℂ | -(1 / 2 : ℝ) < z.im ∧ z.im < 1 / 2})
    {b : ℝ} (hb : b < π)
    (hbound : ∃ M : ℝ, ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.im ∧ z.im ≤ 1 / 2 →
      ‖F z‖ ≤ M * Real.exp (b * |z.re|)) :
    let f := fun t : ℝ => (Real.cosh (π * t) : ℂ)⁻¹ •
      (F ((t : ℂ) + Complex.I / 2) + F ((t : ℂ) - Complex.I / 2) - (F 0 + F 0))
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

open TauCeti.Complex.HadamardThreeLines

variable [CompleteSpace E] (F : ℂ → E)
    (hc : ContinuousOn F {z : ℂ | -(1 / 2 : ℝ) ≤ z.im ∧ z.im ≤ 1 / 2})
    (hd : DifferentiableOn ℂ F {z : ℂ | -(1 / 2 : ℝ) < z.im ∧ z.im < 1 / 2})
    (θ : ℂ) {b : ℝ} (hbθ : |θ.re| + b < π)
    (hbound : ∃ M : ℝ, ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.im ∧ z.im ≤ 1 / 2 →
      ‖F z‖ ≤ M * Real.exp (b * |z.re|))

include hc hd hbθ hbound

omit [CompleteSpace E] in
private theorem integral_weighted_boundary_strip_sub_center_eq_zero :
    let f := fun t : ℝ => (Real.cosh (π * t) : ℂ)⁻¹ •
      (Complex.exp (-θ * t) •
        (Complex.exp (-θ * Complex.I / 2) • F ((t : ℂ) + Complex.I / 2) +
          Complex.exp (θ * Complex.I / 2) • F ((t : ℂ) - Complex.I / 2)) - (F 0 + F 0))
    Integrable f ∧ (∫ t : ℝ, f t) = 0 := by
  let G (z : ℂ) := Complex.exp (-θ * z) • F z
  have hGc : ContinuousOn G {z : ℂ | -(1 / 2 : ℝ) ≤ z.im ∧ z.im ≤ 1 / 2} :=
    (continuousOn_const.mul continuousOn_id).cexp.smul hc
  have hGd : DifferentiableOn ℂ G {z : ℂ | -(1 / 2 : ℝ) < z.im ∧ z.im < 1 / 2} :=
    (differentiableOn_id.const_mul (-θ)).cexp.smul hd
  have hgrowth : ∃ M : ℝ, ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.im ∧ z.im ≤ 1 / 2 →
      ‖G z‖ ≤ M * Real.exp ((|θ.re| + b) * |z.re|) := by
    obtain ⟨M, hM⟩ := hbound
    refine ⟨Real.exp (|θ.im| / 2) * M, fun z hz => ?_⟩
    have hr : (-θ * z).re ≤ |θ.im| / 2 + |θ.re| * |z.re| := by
      rw [neg_mul, Complex.neg_re, Complex.mul_re, neg_sub, sub_eq_add_neg]
      refine add_le_add ?_ (by simpa only [abs_mul] using neg_le_abs (θ.re * z.re))
      have h := mul_le_mul_of_nonneg_left (abs_le.mpr hz) (abs_nonneg θ.im)
      exact (le_abs_self _).trans (by simpa only [abs_mul, mul_one_div] using h)
    unfold G
    rw [norm_smul, Complex.norm_exp, add_mul, Real.exp_add, mul_mul_mul_comm, ← Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr hr) (hM z hz) (norm_nonneg _) (Real.exp_pos _).le
  have htop (t : ℝ) : G ((t : ℂ) + Complex.I / 2) = Complex.exp (-θ * t) •
      (Complex.exp (-θ * Complex.I / 2) • F ((t : ℂ) + Complex.I / 2)) := by
    unfold G
    rw [mul_add, ← mul_div_assoc, Complex.exp_add, mul_smul]
  have hbot (t : ℝ) : G ((t : ℂ) - Complex.I / 2) = Complex.exp (-θ * t) •
      (Complex.exp (θ * Complex.I / 2) • F ((t : ℂ) - Complex.I / 2)) := by
    unfold G
    rw [mul_sub, ← mul_div_assoc, neg_mul θ Complex.I, neg_div, sub_neg_eq_add,
      Complex.exp_add, mul_smul]
  have hzero : G 0 = F 0 := by simp [G]
  simpa only [htop, hbot, hzero, ← smul_add] using
    integral_boundary_strip_sub_center_eq_zero G hGc hGd hbθ hgrowth

/-- Suppose a Banach-valued function `F` is continuous on `|Im z| ≤ 1/2`, holomorphic in
the interior, and bounded by `M exp(b |Re z|)` on the closed strip. For complex `θ` with
`|Re θ| + b < π` the weighted boundary integral converges absolutely and equals `F(0)`.
For bounded `F`, take `b = 0`. -/
public theorem integral_weighted_boundary_strip_eq_center :
    let f := fun t : ℝ => (Complex.exp (-θ * t) / (2 * (Real.cosh (π * t) : ℂ))) •
      (Complex.exp (-θ * Complex.I / 2) • F ((t : ℂ) + Complex.I / 2) +
        Complex.exp (θ * Complex.I / 2) • F ((t : ℂ) - Complex.I / 2))
    Integrable f ∧ (∫ t : ℝ, f t) = F 0 := by
  intro f
  let p (t : ℝ) : ℂ := stripPoissonKernel (1 / 2) t
  have hp : Integrable p := (integrable_stripPoissonKernel (1 / 2)).ofReal
  have mass : (∫ t, p t) = 1 / 2 := by
    unfold p
    rw [integral_complex_ofReal,
      integral_stripPoissonKernel (u := 1 / 2) ⟨by norm_num, by norm_num⟩]
    norm_num
  let c (t : ℝ) := (Real.cosh (π * t) : ℂ)⁻¹ •
      (Complex.exp (-θ * t) •
        (Complex.exp (-θ * Complex.I / 2) • F ((t : ℂ) + Complex.I / 2) +
          Complex.exp (θ * Complex.I / 2) • F ((t : ℂ) - Complex.I / 2)) - (F 0 + F 0))
  have hc' : Integrable c ∧ (∫ t, c t) = 0 :=
    integral_weighted_boundary_strip_sub_center_eq_zero F hc hd θ hbθ hbound
  have hfun : f = fun t => (2 : ℂ)⁻¹ • c t + p t • (F 0 + F 0) := by
    funext t
    unfold f c p
    rw [stripPoissonKernel_def, mul_one_div, Real.sin_pi_div_two, Real.cos_pi_div_two, sub_zero]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    module
  rw [hfun]
  have hi : Integrable (fun t => (2 : ℂ)⁻¹ • c t) := hc'.1.smul _
  have hj := hp.smul_const (F 0 + F 0)
  refine ⟨hi.add hj, ?_⟩
  rw [integral_add hi hj, integral_smul, hc'.2, integral_smul_const, mass]
  module

end

end TauCeti.Contour
