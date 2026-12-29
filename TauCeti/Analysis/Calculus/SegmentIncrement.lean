/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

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
* `ContDiff.enorm_toLp_add_sub_le_lintegral_fderiv`: for a `C¹` function on `WithLp p (ℝ × E)`, the
  increment between `(a, y)` and `(a + r, y)`.
* `TauCeti.enorm_apply_smul_le_lintegral_Ici`, `TauCeti.enorm_apply_smul_le_lintegral_Ioc`: the
  bounds of a `C¹` function along a ray by the integral of the norm of its derivative.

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

/-- A `C¹` function on `WithLp p (ℝ × E)` moves along the segment from `(a, y)` to `(a + r, y)` in
the first coordinate by at most the integral of the norm of its derivative there. -/
theorem _root_.ContDiff.enorm_toLp_add_sub_le_lintegral_fderiv {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : WithLp p (ℝ × E) → F} (hu : ContDiff ℝ 1 u) (a : ℝ) {r : ℝ} (hr : 0 ≤ r) (y : E) :
    ‖u (WithLp.toLp p (a + r, y)) - u (WithLp.toLp p (a, y))‖ₑ ≤
      ∫⁻ t in Ioc 0 r, ‖fderiv ℝ u (WithLp.toLp p (a + t, y))‖ₑ := by
  have h := enorm_sub_le_lintegral_fderiv_smul (u := fun z ↦ u (WithLp.toLp p (a, y) + z))
    (hu.comp (contDiff_const.add contDiff_id)) (ω := WithLp.toLp p (1, (0 : E))) (by simp) hr
  simpa [fderiv_comp_add_left, ← WithLp.toLp_smul, ← WithLp.toLp_add] using h

open Metric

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

end TauCeti
