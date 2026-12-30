/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# The increment of a function along a segment

This file bounds the increment of a function between `x` and `x + h` by the integral of its
directional derivative along the segment joining them. It is the multi-dimensional form of the
one-dimensional estimate for the composite with the affine parametrization `t ↦ x + t • h` of the
segment.

The first estimate needs only differentiability of the function at each point of the closed
segment, with no continuity of its derivative. The normalized real-valued estimate instead assumes
continuity of the function along the unit-speed parameterized segment, differentiability at
interior parameters, and interval integrability of the norm of the full Fréchet derivative; for a
zero-length segment these hypotheses hold trivially.

## Main declarations

* `TauCeti.enorm_sub_le_lintegral_enorm_fderiv_apply`: the segment increment estimate.
* `TauCeti.norm_sub_le_integral_norm_fderiv_along_segment`: the corresponding normalized
  real-integral estimate.
* `TauCeti.enorm_sub_le_lintegral_fderiv_smul`: for a `C¹` function, the increment between two
  points `a • ω` and `b • ω` of the line through a unit vector `ω`.
* `TauCeti.enorm_apply_smul_le_lintegral_Ici`, `TauCeti.enorm_apply_smul_le_lintegral_Ioc`: the
  bounds of a `C¹` function along a ray by the integral of the norm of its derivative.
* `TauCeti.enorm_apply_smul_eq_lintegral_Ici_of_antitone_norm`,
  `TauCeti.enorm_apply_smul_eq_lintegral_Ioc_of_monotone_norm`: these bounds are equalities for a
  differentiable real function that is monotone in the norm.
* `HasFDerivAt.hasDerivAt_comp_smul`: the derivative along the line through a vector `ω`.

## References

L. C. Evans, *Partial Differential Equations*, Chapter 5, where this is the starting point of the
difference-quotient characterization of Sobolev functions.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set
open scoped ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F}

/-- **The segment increment estimate**: the norm of `u (x + h) - u x` is at most the integral
along the segment from `x` to `x + h` of the norm of the directional derivative
`Du(x + t • h) h`. -/
theorem enorm_sub_le_lintegral_enorm_fderiv_apply (x h : E)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ u (x + t • h)) :
    ‖u (x + h) - u x‖ₑ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • h) h‖ₑ := by
  set G : ℝ → F := fun s => u (x + s • h)
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ G t :=
    fun t ht => (hd t ht).comp t (by fun_prop)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, deriv G t = fderiv ℝ u (x + t • h) h := fun t ht =>
    (hd t ht).deriv_comp_add_smul
  by_cases hJ : ∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • h) h‖ₑ = ∞
  · rw [hJ]
    exact le_top
  -- Measurability of the derivative is checked in the completion of `F`.
  obtain ⟨Gc, hGcdef⟩ : ∃ Gc : ℝ → UniformSpace.Completion F,
      Gc = ((↑) : F → UniformSpace.Completion F) ∘ G := ⟨_, rfl⟩
  have hGc : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv Gc t‖ = ‖fderiv ℝ u (x + t • h) h‖ := by
    intro t ht
    have hcoe : HasFDerivAt (𝕜 := ℝ) ((↑) : F → UniformSpace.Completion F)
        UniformSpace.Completion.toComplL (G t) := by
      rw [← UniformSpace.Completion.coe_toComplL (S := ℝ)]
      exact (UniformSpace.Completion.toComplL (α := F) (S := ℝ)).hasFDerivAt
    rw [hGcdef, (hcoe.comp_hasDerivAt t (hline t ht).hasDerivAt).deriv,
      UniformSpace.Completion.coe_toComplL, UniformSpace.Completion.norm_coe, hderiv t ht]
  have hmeas : AEStronglyMeasurable (fun t : ℝ => ‖deriv Gc t‖) volume :=
    (aestronglyMeasurable_deriv Gc volume).norm
  have hint : IntegrableOn (fun t : ℝ => ‖fderiv ℝ u (x + t • h) h‖) (Ioc (0 : ℝ) 1) := by
    have hnorm : IntegrableOn (fun t : ℝ => ‖deriv Gc t‖) (Ioc (0 : ℝ) 1) := by
      refine ⟨hmeas.restrict, ?_⟩
      simp only [HasFiniteIntegral, eNorm_norm]
      refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.2 hJ)
      refine (lintegral_mono_set Ioc_subset_Icc_self).trans_eq' ?_
      exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => by
        rw [← ofReal_norm, ← ofReal_norm (deriv Gc t), hGc t (Ioc_subset_Icc_self ht)]
    exact hnorm.congr_fun (fun t ht => hGc t (Ioc_subset_Icc_self ht)) measurableSet_Ioc
  have hmain := norm_sub_le_integral_of_norm_deriv_le_of_le (f := G) (a := 0) (b := 1)
    (B := fun t => ‖fderiv ℝ u (x + t • h) h‖) zero_le_one
    (fun t ht => (hline t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hline t (Ioo_subset_Icc_self ht)).differentiableWithinAt)
    (.of_forall fun t ht => by rw [hderiv t (Ioo_subset_Icc_self ht)])
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hint)
  rw [intervalIntegral.integral_of_le zero_le_one] at hmain
  calc ‖u (x + h) - u x‖ₑ = ENNReal.ofReal ‖G 1 - G 0‖ := by simp [G]
    _ ≤ ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • h) h‖) :=
        ENNReal.ofReal_le_ofReal hmain
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • h) h‖ₑ := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun t => norm_nonneg _)]
        simp only [ofReal_norm]
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • h) h‖ₑ :=
        lintegral_mono_set Ioc_subset_Icc_self

/-- The oscillation of a function along a segment is bounded by the integrated norm of its
Fréchet derivative along that segment, traversed at unit speed: the function is continuous along
the closed parameter interval, differentiable at its interior parameters, and the operator-norm
bound is interval-integrable. For a zero-length segment these hypotheses hold trivially.

This is adapted from Scott Armstrong and Julia Kempe's Apache-2.0
`scottnarmstrong/DeGiorgi/DeGiorgi/Poincare.lean`, commit
`4c1b3077d3782b24065184df4ba59501b2e56fc7`, lines 382--431. -/
theorem norm_sub_le_integral_norm_fderiv_along_segment (x y : E)
    (hd : ∀ t ∈ Ioo (0 : ℝ) ‖x - y‖,
      DifferentiableAt ℝ u (x + t • (‖x - y‖⁻¹ • (y - x))))
    (hc : ContinuousOn (fun t : ℝ => u (x + t • (‖x - y‖⁻¹ • (y - x)))) (Icc 0 ‖x - y‖))
    (hBi : IntervalIntegrable (fun t : ℝ => ‖fderiv ℝ u (x + t • (‖x - y‖⁻¹ • (y - x)))‖)
      volume 0 ‖x - y‖) :
    ‖u x - u y‖ ≤ ∫ t in (0 : ℝ)..‖x - y‖,
      ‖fderiv ℝ u (x + t • (‖x - y‖⁻¹ • (y - x)))‖ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  set L : ℝ := ‖x - y‖
  set ω : E := L⁻¹ • (y - x) with hω_def
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hω_norm : ‖ω‖ = 1 := by
    rw [hω_def, norm_smul, norm_inv, norm_norm, norm_sub_rev y x, inv_mul_cancel₀ hL.ne']
  have hfB : ∀ᵐ t : ℝ, t ∈ Ioo 0 L →
      ‖deriv (fun s : ℝ => u (x + s • ω)) t‖ ≤ ‖fderiv ℝ u (x + t • ω)‖ :=
    .of_forall fun t ht => by
      rw [(hd t ht).deriv_comp_add_smul]
      simpa only [hω_norm, mul_one] using (fderiv ℝ u (x + t • ω)).le_opNorm ω
  have hkey := norm_sub_le_integral_of_norm_deriv_le_of_le hL.le hc
    (fun t ht => ((hd t ht).comp t (by fun_prop)).differentiableWithinAt) hfB hBi
  rw [norm_sub_rev]
  simpa [hω_def, smul_smul, hL.ne'] using hkey

/-- Along a unit vector `ω`, the increment of a `C¹` function between `a • ω` and `b • ω` is at
most the integral of the norm of its derivative over `(a, b]`. -/
theorem enorm_sub_le_lintegral_fderiv_smul {ω : E} (hu : ContDiff ℝ 1 u) (hω : ‖ω‖ = 1)
    {a b : ℝ} (hab : a ≤ b) :
    ‖u (b • ω) - u (a • ω)‖ₑ ≤ ∫⁻ t in Ioc a b, ‖fderiv ℝ u (t • ω)‖ₑ := by
  have hγ : ContDiff ℝ 1 fun t : ℝ ↦ u (t • ω) := hu.comp (contDiff_id.smul contDiff_const)
  refine ((eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hγ.contDiffOn hab).trans_eq
    (by rw [restrict_Ioc_eq_restrict_Icc])).trans (lintegral_mono fun t ↦ ?_)
  have hd : deriv (fun t : ℝ ↦ u (t • ω)) t = fderiv ℝ u (t • ω) ω := by
    simpa only [zero_add] using (hu.differentiable one_ne_zero (0 + t • ω)).deriv_comp_add_smul
  simpa only [hd, ← ofReal_norm, hω, ENNReal.ofReal_one, mul_one] using
    (fderiv ℝ u (t • ω)).le_opENorm ω

open Filter Metric Topology

variable {ω : E}

/-- Along a unit vector, a compactly supported `C¹` function is bounded by the tail integral of
the norm of its derivative. -/
theorem enorm_apply_smul_le_lintegral_Ici (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hω : ‖ω‖ = 1) (r : ℝ) : ‖u (r • ω)‖ₑ ≤ ∫⁻ t in Ici r, ‖fderiv ℝ u (t • ω)‖ₑ := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hb : u (max r (R + 1) • ω) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
    have h := mem_closedBall_zero_iff.1 (hR hm)
    rw [norm_smul, hω, mul_one, Real.norm_eq_abs] at h
    linarith [le_abs_self (max r (R + 1)), le_max_right r (R + 1)]
  calc ‖u (r • ω)‖ₑ = ‖u (max r (R + 1) • ω) - u (r • ω)‖ₑ := by rw [hb, zero_sub, eNorm_neg]
    _ ≤ ∫⁻ t in Ioc r (max r (R + 1)), ‖fderiv ℝ u (t • ω)‖ₑ :=
        enorm_sub_le_lintegral_fderiv_smul hu hω (le_max_left _ _)
    _ ≤ _ := lintegral_mono_set (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self)

/-- Along a unit vector, a `C¹` function vanishing at the origin is bounded by the integral of
the norm of its derivative from the origin. -/
theorem enorm_apply_smul_le_lintegral_Ioc (hu : ContDiff ℝ 1 u) (h0 : u 0 = 0)
    (hω : ‖ω‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    ‖u (r • ω)‖ₑ ≤ ∫⁻ t in Ioc 0 r, ‖fderiv ℝ u (t • ω)‖ₑ := by
  calc ‖u (r • ω)‖ₑ = ‖u (r • ω) - u ((0 : ℝ) • ω)‖ₑ := by rw [zero_smul, h0, sub_zero]
    _ ≤ _ := enorm_sub_le_lintegral_fderiv_smul hu hω hr

/-- The chain rule along the line through `ω`: if `u` has derivative `u'` at `t • ω`, then
`s ↦ u (s • ω)` has derivative `u' ω` at `t`. -/
theorem _root_.HasFDerivAt.hasDerivAt_comp_smul {u' : E →L[ℝ] F} {t : ℝ}
    (hu : HasFDerivAt u u' (t • ω)) : HasDerivAt (fun s : ℝ ↦ u (s • ω)) (u' ω) t := by
  simpa [Function.comp_def] using hu.comp_hasDerivAt t ((hasDerivAt_id t).smul_const ω)

private theorem inv_norm_smul_smul (hω : ‖ω‖ = 1) {t : ℝ} (ht : 0 < t) :
    ‖t • ω‖⁻¹ • t • ω = ω :=
  (NormedSpace.normalize_smul_of_pos ht ω).trans (NormedSpace.normalize_eq_self_of_norm_eq_one hω)

/-- Along a unit vector `ω`, a differentiable real function that is nonincreasing in the norm and
tends to zero is the tail integral of the norm of its derivative. This is the equality case of
`TauCeti.enorm_apply_smul_le_lintegral_Ici`. -/
theorem enorm_apply_smul_eq_lintegral_Ici_of_antitone_norm {u : E → ℝ} (hu : Differentiable ℝ u)
    (hanti : ∀ x y, ‖x‖ ≤ ‖y‖ → u y ≤ u x) (hω : ‖ω‖ = 1)
    (hlim : Tendsto (fun t : ℝ ↦ u (t • ω)) atTop (𝓝 0)) {r : ℝ} (hr : 0 ≤ r) :
    ‖u (r • ω)‖ₑ = ∫⁻ t in Ici r, ‖fderiv ℝ u (t • ω)‖ₑ := by
  have hnorm {t : ℝ} (ht : t ∈ Ioi r) : ‖fderiv ℝ u (t • ω)‖ = -fderiv ℝ u (t • ω) ω := by
    rw [norm_fderiv_eq_neg_fderiv_of_antitone_norm hanti,
      inv_norm_smul_smul hω (hr.trans_lt ht)]
  have hneg (t : ℝ) (ht : t ∈ Ioi r) : fderiv ℝ u (t • ω) ω ≤ 0 :=
    neg_nonneg.1 ((norm_nonneg _).trans_eq (hnorm ht))
  have hderiv (t : ℝ) (_ : t ∈ Ici r) := (hu (t • ω)).hasFDerivAt.hasDerivAt_comp_smul
  have hint := integrableOn_Ioi_deriv_of_nonpos' hderiv hneg hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonpos' hderiv hneg hlim
  have hu0 : 0 ≤ u (r • ω) := by
    linarith [setIntegral_nonpos (μ := volume) measurableSet_Ioi hneg]
  calc ‖u (r • ω)‖ₑ = ENNReal.ofReal (∫ t in Ioi r, -fderiv ℝ u (t • ω) ω) := by
        rw [integral_neg, hval, zero_sub, neg_neg, Real.eNorm_of_nonneg hu0]
    _ = ∫⁻ t in Ioi r, ENNReal.ofReal (-fderiv ℝ u (t • ω) ω) :=
        ofReal_integral_eq_lintegral_ofReal hint.neg
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ neg_nonneg.2 (hneg t ht))
    _ = ∫⁻ t in Ioi r, ‖fderiv ℝ u (t • ω)‖ₑ :=
        setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [← ofReal_norm, hnorm ht]
    _ = _ := by rw [restrict_Ioi_eq_restrict_Ici]

/-- Along a unit vector `ω`, a differentiable real function that vanishes at the origin and is
nondecreasing in the norm is the integral of the norm of its derivative from the origin. This is
the equality case of `TauCeti.enorm_apply_smul_le_lintegral_Ioc`. -/
theorem enorm_apply_smul_eq_lintegral_Ioc_of_monotone_norm {u : E → ℝ} (hu : Differentiable ℝ u)
    (hmono : ∀ x y, ‖x‖ ≤ ‖y‖ → u x ≤ u y) (h0 : u 0 = 0) (hω : ‖ω‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    ‖u (r • ω)‖ₑ = ∫⁻ t in Ioc 0 r, ‖fderiv ℝ u (t • ω)‖ₑ := by
  have hnorm {t : ℝ} (ht : 0 < t) : ‖fderiv ℝ u (t • ω)‖ = fderiv ℝ u (t • ω) ω := by
    rw [norm_fderiv_eq_fderiv_of_monotone_norm hmono, inv_norm_smul_smul hω ht]
  have hpos {t : ℝ} (ht : 0 < t) : 0 ≤ fderiv ℝ u (t • ω) ω := (norm_nonneg _).trans_eq (hnorm ht)
  have hderiv (t : ℝ) := (hu (t • ω)).hasFDerivAt.hasDerivAt_comp_smul
  have hint : IntegrableOn (fun t : ℝ ↦ fderiv ℝ u (t • ω) ω) (Ioc 0 r) :=
    intervalIntegral.integrableOn_deriv_of_nonneg
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv t)
      fun t ht ↦ hpos ht.1
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).2 hint)
  calc ‖u (r • ω)‖ₑ = ENNReal.ofReal (∫ t in Ioc 0 r, fderiv ℝ u (t • ω) ω) := by
        rw [← intervalIntegral.integral_of_le hr, hval, zero_smul, h0, sub_zero,
          Real.eNorm_of_nonneg (h0.symm.trans_le (hmono _ _ (by simp)))]
    _ = ∫⁻ t in Ioc 0 r, ENNReal.ofReal (fderiv ℝ u (t • ω) ω) :=
        ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hpos ht.1)
    _ = _ := setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [← ofReal_norm, hnorm ht.1]

end TauCeti
