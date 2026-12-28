/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Extension
public import TauCeti.MeasureTheory.Integral.EReal.Truncation
import TauCeti.Analysis.Calculus.Gradient.ParametricIntegral
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling

/-!
# Riesz gas potentials and their extensions

The extended-real potential of a measure is the convolution of the gas kernel with that measure,
computed through lower truncations. The mass-weighted offset makes the potential scale linearly
with the source, including the zero measure.

For the extension, let the source be a finite measure on the trace plane. At each point off that
plane where the extended potential converges absolutely, both partial derivatives are integrals of
the corresponding point-kernel derivatives, and both derivative kernels are integrable. These
formulas hold for every real exponent, including the logarithmic case. They identify the gradient
in the weak Caffarelli–Silvestre equation for a distributed source.

## Main definitions

* `TauCeti.gasPotential s μ`: the extended-real potential `h^μ = g_s ∗ μ`.

## Main statements

* `TauCeti.gasPotential_smul`: scaling a source scales its potential, with zero source giving zero.

## References

* S. Serfaty, *Lectures on Coulomb and Riesz gases*, arXiv:2407.21194v1, (2.2.6), p. 40.
-/

public section

noncomputable section

open Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {E : Type*}

/-- The extended-real potential `h^μ = g_s ∗ μ`, defined by lower-truncated integration against
the source measure. -/
def gasPotential [SeminormedAddGroup E] [MeasurableSpace E]
    (s : ℝ) (μ : Measure E) (x : E) : EReal :=
  truncatedIntegral (fun y ↦ gasKernel s (x - y)) μ

/-- Evaluate the gas potential as a lower-truncated integral. -/
theorem gasPotential_apply [SeminormedAddGroup E] [MeasurableSpace E]
    (s : ℝ) (μ : Measure E) (x : E) :
    gasPotential s μ x = truncatedIntegral (fun y ↦ gasKernel s (x - y)) μ := (rfl)

/-- The zero measure has zero gas potential. -/
@[simp]
theorem gasPotential_zero_measure [SeminormedAddGroup E] [MeasurableSpace E]
    (s : ℝ) (x : E) : gasPotential s (0 : Measure E) x = 0 := by
  rw [gasPotential_apply, truncatedIntegral_zero_measure]

/-- Scaling a source measure scales its gas potential. -/
@[simp]
theorem gasPotential_smul [SeminormedAddGroup E] [MeasurableSpace E]
    (s : ℝ) (μ : Measure E) (c : ℝ≥0) (x : E) :
    gasPotential s (c • μ) x = ((c : ℝ) : EReal) * gasPotential s μ x := by
  rw [gasPotential_apply, gasPotential_apply, truncatedIntegral_smul_measure]

/-- The real extension potential of a measure. The point kernel has value zero at its
pole, and the Bochner integral is zero where the integrand is not integrable. -/
def gasKernelExtensionPotential [SeminormedAddGroup E] [MeasurableSpace E]
    (s : ℝ) (μ : Measure E) (p : E × ℝ) : ℝ :=
  ∫ a, gasKernelExtension s (p.1 - a, p.2) ∂μ

/-- Evaluate the potential as the integral of the translated kernel. -/
theorem gasKernelExtensionPotential_apply [SeminormedAddGroup E] [MeasurableSpace E]
    (s : ℝ) (μ : Measure E) (p : E × ℝ) :
    gasKernelExtensionPotential s μ p = ∫ a, gasKernelExtension s (p.1 - a, p.2) ∂μ := (rfl)

/-- The zero measure has zero potential. -/
@[simp]
theorem gasKernelExtensionPotential_zero_measure [SeminormedAddGroup E] [MeasurableSpace E]
    (s : ℝ) (p : E × ℝ) : gasKernelExtensionPotential s (0 : Measure E) p = 0 := by
  rw [gasKernelExtensionPotential_apply, integral_zero_measure]

/-- Scaling the source scales its potential by the real value of the coefficient. -/
@[simp]
theorem gasKernelExtensionPotential_smul_measure [SeminormedAddGroup E] [MeasurableSpace E]
    (s : ℝ) (μ : Measure E) (c : ℝ≥0∞) (p : E × ℝ) :
    gasKernelExtensionPotential s (c • μ) p = c.toReal * gasKernelExtensionPotential s μ p := by
  simp only [gasKernelExtensionPotential_apply, integral_smul_measure, smul_eq_mul]

/-- Potentials add at every point where both source integrals converge absolutely. -/
theorem gasKernelExtensionPotential_add_measure [SeminormedAddGroup E] [MeasurableSpace E]
    {s : ℝ} {μ ν : Measure E} {p : E × ℝ}
    (hμ : Integrable (fun a ↦ gasKernelExtension s (p.1 - a, p.2)) μ)
    (hν : Integrable (fun a ↦ gasKernelExtension s (p.1 - a, p.2)) ν) :
    gasKernelExtensionPotential s (μ + ν) p =
      gasKernelExtensionPotential s μ p + gasKernelExtensionPotential s ν p := by
  simp only [gasKernelExtensionPotential_apply, integral_add_measure hμ hν]

/-- Reflection across the trace plane preserves the potential. -/
@[simp]
theorem gasKernelExtensionPotential_neg_snd [SeminormedAddGroup E] [MeasurableSpace E]
    (s : ℝ) (μ : Measure E) (x : E) (y : ℝ) :
    gasKernelExtensionPotential s μ (x, -y) = gasKernelExtensionPotential s μ (x, y) := by
  simp only [gasKernelExtensionPotential_apply, gasKernelExtension_neg_snd]

/-- A point source gives the horizontally translated extension of the kernel. -/
@[simp]
theorem gasKernelExtensionPotential_dirac [SeminormedAddGroup E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (s : ℝ) (a : E) (p : E × ℝ) :
    gasKernelExtensionPotential s (Measure.dirac a) p =
      gasKernelExtension s (p.1 - a, p.2) := by
  rw [gasKernelExtensionPotential_apply, integral_dirac]

/-- As a function, the potential of a unit point mass at zero is the extended kernel. -/
@[simp]
theorem gasKernelExtensionPotential_dirac_zero [SeminormedAddGroup E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (s : ℝ) :
    gasKernelExtensionPotential s (Measure.dirac (0 : E)) = gasKernelExtension s := by
  funext p
  simp only [gasKernelExtensionPotential_dirac, sub_zero, Prod.mk.eta]

variable [MeasurableSpace E] {s : ℝ} {μ : Measure E} [IsFiniteMeasure μ] {p : E × ℝ}

-- Near p the squared radius is between 1/12 and 6 times its value at p.
-- Comparing these radii controls both derivatives for either sign of the exponent.
private theorem exists_integrable_derivative_bound [SeminormedAddGroup E] (hy : p.2 ≠ 0)
    (hp : Integrable (fun a ↦ gasKernelExtension s (p.1 - a, p.2)) μ) :
    ∃ B : E → ℝ, Integrable B μ ∧ ∀ (a x : E) (y u : ℝ),
      ‖x - p.1‖ ≤ |p.2| → |p.2| / 2 ≤ |y| → |y| ≤ 2 * |p.2| →
      u ^ 2 ≤ ‖x - a‖ ^ 2 + y ^ 2 → ‖-((‖x - a‖ ^ 2 + y ^ 2) ^ (-s / 2 - 1))‖ * u ≤ B a := by
  let R (a : E) := ‖p.1 - a‖ ^ 2 + p.2 ^ 2
  let c := |p.2| / 2
  have hc : 0 < c := half_pos (abs_pos.mpr hy)
  have hi : Integrable (fun a ↦ R a ^ (-s / 2)) μ := by
    by_cases hs : s = 0
    · simp [hs]
    simpa only [gasKernelExtension_of_ne_zero hs, div_mul_cancel₀ _ hs, R] using hp.mul_const s
  let C := max ((1 / 12 : ℝ) ^ (-s / 2)) ((6 : ℝ) ^ (-s / 2))
  refine ⟨_, (hi.const_mul C).div_const c, ?_⟩
  intro a x y u hx hy₁ hy₂ hu
  let r := ‖x - a‖ ^ 2 + y ^ 2
  have hcy : c ^ 2 ≤ y ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hc.le hy₁ 2
  have hc' := hcy.trans (le_add_of_nonneg_left (sq_nonneg ‖x - a‖))
  have hr : 0 < r := (sq_pos_of_pos hc).trans_le hc'
  have hx' : ‖x - p.1‖ ^ 2 ≤ p.2 ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hlo : (1 / 12) * R a ≤ r := by
    have h := norm_sub_sq_le_two_mul p.1 a x
    rw [norm_sub_rev p.1 x, norm_sub_rev a x] at h
    dsimp [c] at hcy
    rw [div_pow, sq_abs] at hcy
    dsimp [r, R]
    linarith only [h, hx', hcy, sq_nonneg ‖x - a‖]
  have hhi : r ≤ 6 * R a := by
    have h := norm_sub_sq_le_two_mul x a p.1
    rw [norm_sub_rev a p.1] at h
    have hy' := pow_le_pow_left₀ (abs_nonneg y) hy₂ 2
    rw [sq_abs, mul_pow, sq_abs] at hy'
    dsimp [r, R]
    linarith only [h, hx', hy', sq_nonneg ‖p.1 - a‖]
  have huc : u * c ≤ r := by linarith only [two_mul_le_add_sq u c, hu, hc']
  rw [norm_neg, Real.norm_of_nonneg (by positivity), Real.rpow_sub_one hr.ne',
    le_div_iff₀ hc, mul_assoc]
  refine (mul_le_mul_of_nonneg_left huc (by positivity)).trans ?_
  rw [div_mul_cancel₀ _ hr.ne']
  exact Real.rpow_le_max_mul_rpow (by norm_num) (by unfold R; positivity) hlo hhi (-s / 2)

/-- At a point of absolute convergence off the trace plane, the translated horizontal
gradients are Bochner integrable with respect to the source measure. -/
theorem integrable_gradient_gasKernelExtension [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (hy : p.2 ≠ 0)
    (hp : Integrable (fun a ↦ gasKernelExtension s (p.1 - a, p.2)) μ) :
    Integrable (fun a ↦ gradient (fun u ↦ gasKernelExtension s (u, p.2)) (p.1 - a)) μ := by
  obtain ⟨B, hi, hB⟩ := exists_integrable_derivative_bound hy hp
  simp_rw [gradient_gasKernelExtension]
  refine hi.mono' ?_ (ae_of_all _ fun a ↦ ?_)
  · have h : Continuous (fun a ↦ p.1 - a) := continuous_const.sub continuous_id
    apply AEStronglyMeasurable.smul _ h.aestronglyMeasurable
    have h' := h.norm.measurable
    apply Measurable.aestronglyMeasurable
    fun_prop
  · rw [norm_smul]
    exact hB _ _ _ _ (by simp) (half_le_self (abs_nonneg _)) (lt_two_mul_self (abs_pos.mpr hy)).le
      (le_add_of_nonneg_right (sq_nonneg _))

/-- Off the trace plane, the horizontal gradient of the potential is the integral of the
translated horizontal gradients. It suffices that the potential integral converge at `p`. -/
theorem hasGradientAt_gasKernelExtensionPotential [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (hy : p.2 ≠ 0)
    (hp : Integrable (fun a ↦ gasKernelExtension s (p.1 - a, p.2)) μ) :
    HasGradientAt (fun x ↦ gasKernelExtensionPotential s μ (x, p.2))
      (∫ a, gradient (fun u ↦ gasKernelExtension s (u, p.2)) (p.1 - a) ∂μ) p.1 := by
  let K (x a : E) := gasKernelExtension s (x - a, p.2)
  let X (x a : E) := -((‖x - a‖ ^ 2 + p.2 ^ 2) ^ (-s / 2 - 1)) • (x - a)
  have hK (x : E) : AEStronglyMeasurable (K x) μ := by
    unfold K
    simp_rw [gasKernelExtension_apply]
    have h : Measurable (fun a ↦ ‖x - a‖) :=
      (continuous_const.sub continuous_id).norm.measurable
    split <;> apply Measurable.aestronglyMeasurable <;> fun_prop
  have hX : AEStronglyMeasurable (X p.1) μ := by
    simpa only [gradient_gasKernelExtension, X] using
      (integrable_gradient_gasKernelExtension (p := p) hy hp).aestronglyMeasurable
  obtain ⟨B, hi, hB⟩ := exists_integrable_derivative_bound hy hp
  simp_rw [gradient_gasKernelExtension, gasKernelExtensionPotential_apply]
  refine hasGradientAt_integral_of_dominated_of_gradient_le (F := K) (F' := X) (bound := B)
    (ball_mem_nhds _ (abs_pos.mpr hy)) (Eventually.of_forall hK) hp hX
    (ae_of_all _ fun a x hx ↦ ?_) hi (ae_of_all _ fun a x _ ↦ ?_)
  · unfold X
    rw [norm_smul]
    rw [mem_ball, dist_eq_norm] at hx
    exact hB _ _ _ _ hx.le (half_le_self (abs_nonneg _)) (lt_two_mul_self (abs_pos.mpr hy)).le
      (le_add_of_nonneg_right (sq_nonneg _))
  · rw [hasGradientAt_iff_hasFDerivAt]
    exact (hasFDerivAt_comp_sub (f := fun u ↦ gasKernelExtension s (u, p.2)) a).2
      (hasGradientAt_gasKernelExtension s (x := x - a) (y := p.2)
        (fun he ↦ hy (congrArg Prod.snd he))).hasFDerivAt

omit [IsFiniteMeasure μ] in
private theorem aemeasurable_norm_sub_sq_of_gasKernelExtension [SeminormedAddGroup E]
    (hy : p.2 ≠ 0) (hp : AEMeasurable (fun a ↦ gasKernelExtension s (p.1 - a, p.2)) μ) :
    AEMeasurable (fun a ↦ ‖p.1 - a‖ ^ 2) μ := by
  -- Each profile is invertible as a function of the positive squared radius.
  have hR : AEMeasurable (fun a ↦ ‖p.1 - a‖ ^ 2 + p.2 ^ 2) μ := by
    have hpos (a : E) : 0 < ‖p.1 - a‖ ^ 2 + p.2 ^ 2 := by positivity
    by_cases hs : s = 0
    · have h := (hp.mul_const (-2)).exp
      simpa only [hs, gasKernelExtension_zero, div_mul_eq_mul_div, neg_mul_neg,
        mul_div_cancel_right₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), fun a ↦ Real.exp_log (hpos a)] using h
    have ht : -s / 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hs) two_ne_zero
    simpa only [gasKernelExtension_of_ne_zero hs, div_mul_cancel₀ _ hs,
      fun a ↦ Real.rpow_rpow_inv (hpos a).le ht] using
      (hp.mul_const s).pow (aemeasurable_const (b := (-s / 2)⁻¹))
  simpa only [add_sub_cancel_right] using hR.sub_const (p.2 ^ (2 : ℕ))

/-- At a point of absolute convergence off the trace plane, the translated vertical
derivatives are integrable with respect to the source measure. -/
theorem integrable_deriv_gasKernelExtension [SeminormedAddGroup E] (hy : p.2 ≠ 0)
    (hp : Integrable (fun a ↦ gasKernelExtension s (p.1 - a, p.2)) μ) :
    Integrable (fun a ↦ deriv (fun t ↦ gasKernelExtension s (p.1 - a, t)) p.2) μ := by
  have hd (a : E) : deriv (fun t ↦ gasKernelExtension s (p.1 - a, t)) p.2 =
      -((‖p.1 - a‖ ^ 2 + p.2 ^ 2) ^ (-s / 2 - 1)) * p.2 := by
    simpa only [gasKernelExtension_apply, Real.norm_eq_abs, abs_norm] using
      deriv_gasKernelExtension s ‖p.1 - a‖ p.2
  simp_rw [hd]
  obtain ⟨B, hi, hB⟩ := exists_integrable_derivative_bound hy hp
  refine hi.mono' ?_ (ae_of_all _ fun a ↦ ?_)
  · have h := aemeasurable_norm_sub_sq_of_gasKernelExtension (p := p) hy hp.aemeasurable
    apply AEMeasurable.aestronglyMeasurable
    fun_prop
  · rw [norm_mul, Real.norm_eq_abs p.2]
    exact hB _ _ _ _ (by simp) (half_le_self (abs_nonneg _)) (lt_two_mul_self (abs_pos.mpr hy)).le
      (by rw [sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _))

/-- Off the trace plane, the vertical derivative of the potential is the integral of the
translated vertical derivatives. Absolute convergence at `p` suffices even on a seminormed
base with an arbitrary measurable space. -/
theorem hasDerivAt_gasKernelExtensionPotential [SeminormedAddGroup E] (hy : p.2 ≠ 0)
    (hp : Integrable (fun a ↦ gasKernelExtension s (p.1 - a, p.2)) μ) :
    HasDerivAt (fun y ↦ gasKernelExtensionPotential s μ (p.1, y))
      (∫ a, deriv (fun t ↦ gasKernelExtension s (p.1 - a, t)) p.2 ∂μ) p.2 := by
  let K (y : ℝ) (a : E) := gasKernelExtension s (p.1 - a, y)
  let Y (y : ℝ) (a : E) := -((‖p.1 - a‖ ^ 2 + y ^ 2) ^ (-s / 2 - 1)) * y
  have h := aemeasurable_norm_sub_sq_of_gasKernelExtension (p := p) hy hp.aemeasurable
  have hK (y : ℝ) : AEStronglyMeasurable (K y) μ := by
    unfold K
    simp_rw [gasKernelExtension_apply]
    split <;> apply AEMeasurable.aestronglyMeasurable <;> fun_prop
  obtain ⟨B, hi, hB⟩ := exists_integrable_derivative_bound hy hp
  have hy' := abs_pos.mpr hy
  have hmem : {y : ℝ | |p.2| / 2 < |y| ∧ |y| < 2 * |p.2|} ∈ 𝓝 p.2 :=
    ((isOpen_lt continuous_const continuous_abs).inter
      (isOpen_lt continuous_abs continuous_const)).mem_nhds
        ⟨half_lt_self hy', lt_two_mul_self hy'⟩
  have hd (a : E) (y : ℝ) (hy₀ : y ≠ 0) :
      HasDerivAt (fun t ↦ gasKernelExtension s (p.1 - a, t)) (Y y a) y := by
    simpa only [gasKernelExtension_apply, Y, Real.norm_eq_abs, abs_norm] using
      hasDerivAt_gasKernelExtension s (x := ‖p.1 - a‖) (y := y)
        (fun he ↦ hy₀ (congrArg Prod.snd he))
  have hY : AEStronglyMeasurable (Y p.2) μ := by
    simpa only [fun a ↦ (hd a p.2 hy).deriv] using
      (integrable_deriv_gasKernelExtension (p := p) hy hp).aestronglyMeasurable
  simp_rw [fun a ↦ (hd a p.2 hy).deriv, gasKernelExtensionPotential_apply]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K) (F' := Y) (bound := B)
    hmem (Eventually.of_forall hK) hp hY (ae_of_all _ fun a y hcy ↦ ?_) hi
    (ae_of_all _ fun a y hcy ↦ ?_)).2
  · unfold Y
    rw [norm_mul, Real.norm_eq_abs y]
    exact hB _ _ _ _ (by simp) hcy.1.le hcy.2.le
      (by rw [sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _))
  · exact hd a y (abs_pos.mp ((half_pos hy').trans hcy.1))

end TauCeti
