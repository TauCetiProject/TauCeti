/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Extension
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Normed.Group.Prod
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Translations of the weighted point-source pairing

Translating `div_weight_grad_gasKernel` moves the point source from the origin to `(a, 0)`.
For a fixed compactly supported `C¹` test and `d - 2 < s`, the translated pairing has an
`L¹` bound independent of the pole. This gives joint integrability against any finite
source measure and volume, so the point-source identity can be integrated by Fubini.
Off the trace plane, the source integral acts on the test derivative through the
integrated horizontal gradient and vertical derivative of the kernel.

This is the superposition step from (2.2.5) toward (2.2.6) in S. Serfaty,
*Lectures on Coulomb and Riesz gases*, arXiv:2407.21194v1.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set

namespace TauCeti.RieszGasKernel

variable {E : Type*} [NormedAddCommGroup E]

section Bounds

variable [NormedSpace ℝ E]

private def kernelDirection (s : ℝ) (p : E × ℝ) : E × ℝ :=
  -((‖p.1‖ ^ 2 + p.2 ^ 2) ^ (-s / 2 - 1)) • p

private theorem norm_kernelDirection_le (s : ℝ) (p : E × ℝ) :
    ‖kernelDirection s p‖ ≤ (Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2)) ^ (-s - 1) := by
  let r := Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2)
  by_cases h : p = 0
  · simp only [h, kernelDirection, smul_zero, norm_zero]
    positivity
  have hr : 0 < r := Real.sqrt_pos.2 (by
    simpa only [Real.norm_eq_abs, sq_abs] using Prod.norm_fst_pow_add_norm_snd_pow_pos h 2)
  have hr2 : r ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
  calc
    ‖kernelDirection s p‖ = (‖p.1‖ ^ 2 + p.2 ^ 2) ^ (-s / 2 - 1) * ‖p‖ := by
      rw [kernelDirection, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
    _ ≤ (‖p.1‖ ^ 2 + p.2 ^ 2) ^ (-s / 2 - 1) * r := by
      gcongr
      apply Real.le_sqrt_of_sq_le
      simpa only [min_self, one_mul, Real.norm_eq_abs, sq_abs] using
        p.min_mul_norm_pow_le_add 2 (a := 1) (b := 1) (by simp)
    _ = r ^ (-s - 1) := by
      rw [← hr2, ← Real.rpow_two, ← Real.rpow_mul hr.le, ← Real.rpow_add_one hr.ne']
      congr 1
      ring

private theorem norm_kernelDirection_le_abs_rpow {s : ℝ} (hs : -1 ≤ s) {p : E × ℝ}
    (hy : p.2 ≠ 0) : ‖kernelDirection s p‖ ≤ |p.2| ^ (-s - 1) :=
  (norm_kernelDirection_le s p).trans <| Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hy)
    (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))) (by linarith)

-- Split the radial power between the two coordinates, with both exponents nonpositive.
private theorem weighted_kernelDirection_le {s d ε : ℝ} (hεd : ε ≤ d)
    (hεγ : -ε ≤ s + 1 - d) (p : E × ℝ) (hx : p.1 ≠ 0) (hy : p.2 ≠ 0) :
    |p.2| ^ (s + 1 - d) * ‖kernelDirection s p‖ ≤ ‖p.1‖ ^ (ε - d) * |p.2| ^ (-ε) := by
  let γ := s + 1 - d
  let r := Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2)
  have hx' := norm_pos_iff.mpr hx
  have hy' := abs_pos.mpr hy
  have hxr : ‖p.1‖ ≤ r := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hyr : |p.2| ≤ r := Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hr := hx'.trans_le hxr
  have hsplit : r ^ (-s - 1) = r ^ (ε - d) * r ^ (-ε - γ) := by
    rw [← Real.rpow_add hr]
    congr 1
    simp only [γ]
    ring
  calc
    _ ≤ |p.2| ^ γ * r ^ (-s - 1) :=
      mul_le_mul_of_nonneg_left (norm_kernelDirection_le s p) (by positivity)
    _ ≤ |p.2| ^ γ * (‖p.1‖ ^ (ε - d) * |p.2| ^ (-ε - γ)) := by
      rw [hsplit]
      have h₁ := Real.rpow_le_rpow_of_nonpos hx' hxr (sub_nonpos.mpr hεd)
      have h₂ := Real.rpow_le_rpow_of_nonpos hy' hyr (sub_nonpos.mpr hεγ)
      exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity) (by positivity))
        (by positivity)
    _ = _ := by rw [mul_left_comm, ← Real.rpow_add hy']; ring_nf

end Bounds

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The weighted point-source pairing for a pole at `(a, 0)`. -/
def translatedPairing (s : ℝ) (φ : E × ℝ → ℝ) (a : E) (p : E × ℝ) : ℝ :=
  gasKernelExtensionPairing s (fun q ↦ φ (q + (a, 0))) (p - (a, 0))

/-- Translate the test and the evaluation point in opposite directions. -/
theorem translatedPairing_apply (s : ℝ) (φ : E × ℝ → ℝ) (a : E) (p : E × ℝ) :
    translatedPairing s φ a p =
      gasKernelExtensionPairing s (fun q ↦ φ (q + (a, 0))) (p - (a, 0)) := (rfl)

/-- A pole at the origin gives the original point-source pairing. -/
@[simp] theorem translatedPairing_zero (s : ℝ) (φ : E × ℝ → ℝ) :
    translatedPairing s φ 0 = gasKernelExtensionPairing s φ := by
  funext p
  simp only [translatedPairing_apply, Prod.mk_zero_zero, add_zero, sub_zero]

/-- The translated pairing vanishes at its pole for every test function. -/
@[simp] theorem translatedPairing_self (s : ℝ) (φ : E × ℝ → ℝ) (a : E) :
    translatedPairing s φ a (a, 0) = 0 := by
  rw [translatedPairing_apply, sub_self, gasKernelExtensionPairing_zero]

/-- The translated pairing uses the derivative of the original test at `p` in the
direction from the pole `(a, 0)` to `p`. The formula also holds at the pole. -/
theorem translatedPairing_eq_fderiv (s : ℝ) {φ : E × ℝ → ℝ} (a : E)
    {p : E × ℝ} (hφ : DifferentiableAt ℝ φ p) :
    translatedPairing s φ a p =
      -(|p.2| ^ (s + 1 - (finrank ℝ E : ℝ)) *
        ((‖p.1 - a‖ ^ 2 + p.2 ^ 2) ^ (-s / 2 - 1) * fderiv ℝ φ p (p.1 - a, p.2))) := by
  have hq : DifferentiableAt ℝ (fun q : E × ℝ ↦ φ (q + (a, 0))) (p - (a, 0)) := by
    rwa [differentiableAt_comp_add_right, sub_add_cancel]
  rw [translatedPairing_apply, gasKernelExtensionPairing_eq_fderiv s hq,
    fderiv_comp_add_right, sub_add_cancel, show p - (a, 0) = (p.1 - a, p.2) by ext <;> simp]

private theorem translatedPairing_eq (s : ℝ) {φ : E × ℝ → ℝ}
    (a : E) (p : E × ℝ) (hφ : DifferentiableAt ℝ φ p) :
    translatedPairing s φ a p =
      |p.2| ^ (s + 1 - (finrank ℝ E : ℝ)) *
        fderiv ℝ φ p (kernelDirection s (p.1 - a, p.2)) := by
  rw [translatedPairing_eq_fderiv s a hφ]
  simp only [kernelDirection, map_smul, smul_eq_mul, neg_mul, mul_neg]

variable [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- For a differentiable test, the translated pairing is jointly measurable in the pole and
the evaluation point. -/
theorem measurable_translatedPairing (s : ℝ) {φ : E × ℝ → ℝ} (hφ : Differentiable ℝ φ) :
    Measurable (Function.uncurry (translatedPairing s φ)) := by
  refine Measurable.mono ?_ OpensMeasurableSpace.borel_le le_rfl
  let := borel E
  have : BorelSpace E := ⟨rfl⟩
  rw [← BorelSpace.measurable_eq (X := E × (E × ℝ))]
  have hP : Function.uncurry (translatedPairing s φ) = fun z : E × (E × ℝ) ↦
      |z.2.2| ^ (s + 1 - (finrank ℝ E : ℝ)) *
        fderiv ℝ φ z.2 (kernelDirection s (z.2.1 - z.1, z.2.2)) :=
    funext fun z ↦ translatedPairing_eq s z.1 z.2 (hφ _)
  rw [hP]
  have hD : Measurable (fun z : E × (E × ℝ) ↦ kernelDirection s (z.2.1 - z.1, z.2.2)) := by
    unfold kernelDirection
    fun_prop
  exact (by fun_prop : Measurable fun z : E × (E × ℝ) ↦ |z.2.2| ^
    (s + 1 - (finrank ℝ E : ℝ))).mul
      ((measurable_fderiv_apply ℝ φ).comp (measurable_snd.prodMk hD))

-- On the support use the operator norm bound, and off it the derivative vanishes.
private theorem norm_translatedPairing_le {s B R ε : ℝ} {φ : E × ℝ → ℝ}
    (hεd : ε ≤ finrank ℝ E) (hεγ : -ε ≤ s + 1 - (finrank ℝ E : ℝ)) {a : E} {p : E × ℝ}
    (hφ : DifferentiableAt ℝ φ p) (hR : tsupport φ ⊆ ball 0 R)
    (hM : ∀ q ∈ tsupport φ, ‖fderiv ℝ φ q‖ ≤ B) (hx : p.1 ≠ a) (hy : p.2 ≠ 0) :
    ‖translatedPairing s φ a p‖ ≤ |B| *
      (‖a - p.1‖ ^ (ε - (finrank ℝ E : ℝ)) *
        ‖(ball (0 : E) R).indicator (fun _ ↦ (1 : ℝ)) p.1‖ *
          (ball (0 : ℝ) R).indicator (fun y ↦ ‖y‖ ^ (-ε)) p.2) := by
  rw [translatedPairing_eq s a p hφ]
  by_cases hp : p ∈ tsupport φ
  case neg =>
    simp only [fderiv_of_notMem_tsupport ℝ hp, zero_apply, mul_zero, norm_zero]
    exact mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity)
      (indicator_nonneg (fun _ _ ↦ by positivity) _))
  have hp' := mem_ball_zero_iff.mp (hR hp)
  have hx' := mem_ball_zero_iff.mpr ((norm_fst_le p).trans_lt hp')
  have hy' := mem_ball_zero_iff.mpr ((norm_snd_le p).trans_lt hp')
  have hB := (hM p hp).trans (le_abs_self _)
  rw [indicator_of_mem hx', indicator_of_mem hy', norm_sub_rev, norm_one, mul_one]
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.norm_eq_abs]
  have hL := ((fderiv ℝ φ p).le_opNorm (kernelDirection s (p.1 - a, p.2))).trans
    (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left hL (by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (weighted_kernelDirection_le hεd hεγ (p.1 - a, p.2) (sub_ne_zero.mpr hx) hy)
    (abs_nonneg _)

variable [MeasurableSpace E]

section Volume

variable [BorelSpace E]

/-- For a fixed exponent and compactly supported `C¹` test, the translated pairings are
integrable with a common `L¹` bound independent of the pole `a`. -/
theorem exists_bound_translatedPairing {s : ℝ}
    (hs : (finrank ℝ E : ℝ) - 2 < s) {φ : E × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∃ C, ∀ a, Integrable (translatedPairing s φ a) ∧
      (∫ p, ‖translatedPairing s φ a p‖) ≤ C := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨∫ p, ‖gasKernelExtensionPairing s φ p‖, fun a ↦ ?_⟩
    rw [Subsingleton.eq_zero a, translatedPairing_zero]
    exact ⟨integrable_gasKernelExtensionPairing hs hφ hc, le_rfl⟩
  -- We need 0 < ε < 1 and -ε ≤ s + 1 - d, even when s ≥ d.
  let ε := max (1 / 2) (((finrank ℝ E : ℝ) - s) / 2)
  have hε : 0 < ε := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _)
  have hε₁ : ε < 1 := max_lt (by norm_num) (by linarith)
  have hεγ : -ε ≤ s + 1 - (finrank ℝ E : ℝ) :=
    (neg_le_neg (le_max_right _ _)).trans (by linarith)
  have hd : 1 ≤ finrank ℝ E := Module.finrank_pos
  have hεd : ε ≤ (finrank ℝ E : ℝ) := hε₁.le.trans (by exact_mod_cast hd)
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball (0 : E × ℝ)
  obtain ⟨M, hM⟩ := hc.isCompact.exists_bound_of_continuousOn (f := fderiv ℝ φ)
    (hφ.continuous_fderiv (by simp)).continuousOn
  let w := (ball (0 : E) R).indicator (fun _ ↦ (1 : ℝ))
  let v := (ball (0 : ℝ) R).indicator (fun y ↦ ‖y‖ ^ (-ε))
  let u (a x : E) := ‖a - x‖ ^ (ε - (finrank ℝ E : ℝ)) * ‖w x‖
  have hw : Integrable w volume :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hv : Integrable v volume :=
    (integrableOn_norm_rpow_ball (by simpa using neg_lt_neg hε₁)).integrable_indicator
      measurableSet_ball
  have hw₁ : ∀ᵐ x ∂(volume : Measure E), ‖w x‖ ≤ 1 := ae_of_all _ fun _ ↦
    (norm_indicator_le_norm_self ..).trans_eq (norm_one (α := ℝ))
  -- The horizontal integrals admit one bound for all poles.
  obtain ⟨C, h⟩ : ∃ C, ∀ a, Integrable (u a) volume ∧ (∫ x, u a x) ≤ C :=
    ⟨_, fun a ↦ integrable_norm_sub_rpow_mul_norm_and_integral_le hw hw₁
      (sub_nonpos.mpr hεd) (by linarith) a⟩
  refine ⟨|M| * (C * ∫ y, v y), fun a ↦ ?_⟩
  have hdom := ((h a).1.mul_prod hv).const_mul |M|
  have hle : ∀ᵐ p : E × ℝ, ‖translatedPairing s φ a p‖ ≤ |M| * (u a p.1 * v p.2) := by
    filter_upwards [ae_of_ae_fst (volume.ae_ne a), ae_of_ae_snd (volume.ae_ne (0 : ℝ))]
      with p hx hy
    exact norm_translatedPairing_le hεd hεγ (hφ.differentiable_one p) hR hM hx hy
  have hm := (measurable_translatedPairing s hφ.differentiable_one).comp
    (measurable_prodMk_left (x := a))
  have hi : Integrable (translatedPairing s φ a) := hdom.mono' hm.aestronglyMeasurable hle
  refine ⟨hi, (integral_mono_ae hi.norm hdom hle).trans ?_⟩
  rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h a).2
    (integral_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) _)) (abs_nonneg _)

/-- The translated pairing is integrable jointly in the pole and test point. -/
theorem integrable_translatedPairing (μ : Measure E) [IsFiniteMeasure μ]
    {s : ℝ} (hs : (finrank ℝ E : ℝ) - 2 < s) {φ : E × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Integrable (Function.uncurry (translatedPairing s φ)) (μ.prod volume) := by
  obtain ⟨C, h⟩ := exists_bound_translatedPairing hs hφ hc
  have hm := (measurable_translatedPairing s hφ.differentiable_one).aestronglyMeasurable
    (μ := μ.prod volume)
  exact (integrable_norm_iff hm).mp
    (integrable_and_integral_prod_le hm.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
      (integrable_const C) (ae_of_all _ fun a ↦ ⟨(h a).1.norm, (h a).2⟩)).1

/-- The point-source identity for a pole at any horizontal position. -/
theorem integral_translatedPairing {s : ℝ} (hs : (finrank ℝ E : ℝ) - 2 < s)
    {φ : E × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (a : E) :
    (∫ p, translatedPairing s φ a p) = gasKernelExtensionConstant (finrank ℝ E) s * φ (a, 0) := by
  let ψ (q : E × ℝ) := φ (q + (a, 0))
  have hψ : ContDiff ℝ 1 ψ := by unfold ψ; fun_prop
  have hcψ : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.addRight (a, 0))
  have : (volume : Measure (E × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  simp_rw [translatedPairing_apply]
  rw [integral_sub_right_eq_self (gasKernelExtensionPairing s ψ) (a, 0),
    div_weight_grad_gasKernel hs hψ hcψ]
  simp [ψ]

end Volume

variable [OpensMeasurableSpace E]

/-- Off the trace plane, integrate a translated pairing against its source measure. -/
theorem integral_translatedPairing_source {s : ℝ} (hs : -1 ≤ s)
    {μ : Measure E} [IsFiniteMeasure μ] {p : E × ℝ} (hy : p.2 ≠ 0)
    {φ : E × ℝ → ℝ} (hφ : DifferentiableAt ℝ φ p) :
    (∫ a, translatedPairing s φ a p ∂μ) =
      |p.2| ^ (s + 1 - (finrank ℝ E : ℝ)) * fderiv ℝ φ p
        (∫ a, gradient (fun u ↦ gasKernelExtension s (u, p.2)) (p.1 - a) ∂μ,
          ∫ a, deriv (fun t ↦ gasKernelExtension s (p.1 - a, t)) p.2 ∂μ) := by
  have hcont : Continuous (fun a ↦ kernelDirection s (p.1 - a, p.2)) := by
    unfold kernelDirection
    refine Continuous.smul (Continuous.neg (Continuous.rpow_const ?_ ?_)) (by fun_prop)
    · fun_prop
    · exact fun _ ↦ Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)).ne'
  have hD : Integrable (fun a ↦ kernelDirection s (p.1 - a, p.2)) μ :=
    (integrable_const (|p.2| ^ (-s - 1))).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun a ↦ norm_kernelDirection_le_abs_rpow (p := (p.1 - a, p.2)) hs hy)
  simp_rw [gradient_gasKernelExtension, deriv_gasKernelExtension,
    fun a ↦ translatedPairing_eq s a p hφ]
  rw [integral_const_mul, (fderiv ℝ φ p).integral_comp_comm hD]
  rw [← Prod.mk.eta (p := ∫ a, kernelDirection s (p.1 - a, p.2) ∂μ),
    fst_integral hD, snd_integral hD]
  simp only [kernelDirection, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]

end TauCeti.RieszGasKernel
