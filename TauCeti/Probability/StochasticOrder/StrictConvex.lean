/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticOrder.Convex
import Mathlib.Analysis.Convex.Piecewise
import TauCeti.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Integral.StopLoss

/-!
# Equality in convex order from a strictly convex test

For two finite measures ordered in convex order, equal expectations of one strictly convex
function integrable under the upper measure imply equality of the measures.

Subtract a supporting line from the test function at each threshold. The parts of the
remainder on either side of the threshold are both convex, so each has the same expectation
under the two laws. Differences of the right parts at nearby thresholds bound the stop-loss
transforms in the reverse direction. The stop-loss transforms determine the law.

## Main result

* `TauCeti.eq_of_convexOrderLE_of_integral_eq`: a single strictly convex test suffices
  for equality of measures comparable in convex order.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Theorem 3.A.43, p. 133.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {μ ν : Measure ℝ} {φ : ℝ → ℝ}

private noncomputable def gap (φ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  φ x - derivWithin φ (Ioi t) t * x - (φ t - derivWithin φ (Ioi t) t * t)

private noncomputable def rightGap (φ : ℝ → ℝ) (t : ℝ) : ℝ → ℝ :=
  (Iic t).piecewise 0 (gap φ t)

private theorem gap_nonneg (hc : ConvexOn ℝ univ φ) (t x : ℝ) : 0 ≤ gap φ t x := by
  unfold gap
  linarith only [hc.add_rightDeriv_mul_sub_le (x := t) (by simp) (mem_univ x)]

private theorem gap_convex (hc : ConvexOn ℝ univ φ) (t : ℝ) : ConvexOn ℝ univ (gap φ t) := by
  let ℓ := derivWithin φ (Ioi t) t • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  exact (hc.sub (ℓ.concaveOn convex_univ)).sub
    (concaveOn_const (φ t - derivWithin φ (Ioi t) t * t) convex_univ)

private theorem gap_antitone (hc : ConvexOn ℝ univ φ) (t : ℝ) :
    AntitoneOn (gap φ t) (Iic t) := by
  intro x _ y hy hxy
  have h := (gap_convex hc t).le_max_of_mem_Icc (mem_univ x) (mem_univ t) ⟨hxy, hy⟩
  rwa [show gap φ t t = 0 by simp [gap], max_eq_left (gap_nonneg hc t x)] at h

private theorem gap_monotone (hc : ConvexOn ℝ univ φ) (t : ℝ) :
    MonotoneOn (gap φ t) (Ici t) := by
  intro x hx y _ hxy
  have h := (gap_convex hc t).le_max_of_mem_Icc (mem_univ t) (mem_univ y) ⟨hx, hxy⟩
  rwa [show gap φ t t = 0 by simp [gap], max_eq_right (gap_nonneg hc t y)] at h

private theorem gap_integrable [IsFiniteMeasure μ] (hi : Integrable id μ) (hφ : Integrable φ μ)
    (t : ℝ) : Integrable (gap φ t) μ :=
  (hφ.sub (hi.const_mul _)).sub (integrable_const _)

private theorem rightGap_integrable [IsFiniteMeasure μ] (hi : Integrable id μ)
    (hφ : Integrable φ μ) (t : ℝ) : Integrable (rightGap φ t) μ :=
  Integrable.piecewise measurableSet_Iic.nullMeasurableSet (integrable_const (0 : ℝ)).integrableOn
    (gap_integrable hi hφ t).integrableOn

private theorem integral_rightGap_eq [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ConvexOrderLE μ ν) (hc : ConvexOn ℝ univ φ) (hμ : Integrable φ μ)
    (hν : Integrable φ ν) (he : ∫ x, φ x ∂μ = ∫ x, φ x ∂ν) (t : ℝ) :
    ∫ x, rightGap φ t x ∂μ = ∫ x, rightGap φ t x ∂ν := by
  let L := (Iic t).piecewise (gap φ t) (fun _ ↦ 0)
  have hL : ConvexOn ℝ univ L :=
    convexOn_univ_piecewise_Iic_of_antitoneOn_Iic_monotoneOn_Ici
      ((gap_convex hc t).subset (subset_univ _) (convex_Iic _))
      (convexOn_const 0 (convex_Ici _)) (gap_antitone hc t) monotoneOn_const (by simp [gap])
  have hR : ConvexOn ℝ univ (rightGap φ t) :=
    convexOn_univ_piecewise_Iic_of_antitoneOn_Iic_monotoneOn_Ici
      (convexOn_const 0 (convex_Iic _))
      ((gap_convex hc t).subset (subset_univ _) (convex_Ici _)) antitoneOn_const
      (gap_monotone hc t) (by simp [gap])
  have hi {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hi : Integrable id ρ)
      (hp : Integrable φ ρ) : Integrable L ρ :=
    Integrable.piecewise measurableSet_Iic.nullMeasurableSet (gap_integrable hi hp t).integrableOn
      (integrable_const (0 : ℝ)).integrableOn
  have hs {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hiρ : Integrable id ρ)
      (hp : Integrable φ ρ) :
      (∫ x, L x ∂ρ) + ∫ x, rightGap φ t x ∂ρ =
        (∫ x, φ x ∂ρ) - derivWithin φ (Ioi t) t * (∫ x, x ∂ρ) -
          (φ t - derivWithin φ (Ioi t) t * t) := by
    have ha (x : ℝ) : L x + rightGap φ t x = gap φ t x := by
      by_cases hx : x ≤ t <;> simp [L, rightGap, hx]
    rw [← integral_add (hi hiρ hp) (rightGap_integrable hiρ hp t)]
    simp_rw [ha, gap]
    have hd : Integrable (fun x ↦ derivWithin φ (Ioi t) t * x) ρ := hiρ.const_mul _
    have hd' : Integrable (fun x ↦ φ x - derivWithin φ (Ioi t) t * x) ρ := hp.sub hd
    rw [integral_sub hd' (integrable_const _), integral_sub hp hd,
      integral_const_mul, integral_const, probReal_univ, one_smul]
  refine (h.integral_le hR (rightGap_integrable h.integrable_left hμ t)
    (rightGap_integrable h.integrable_right hν t)).antisymm ?_
  have hm := hs h.integrable_left hμ
  rw [h.integral_id_eq, he] at hm
  linarith only [hm, hs h.integrable_right hν,
    h.integral_le hL (hi h.integrable_left hμ) (hi h.integrable_right hν)]

private theorem rightDeriv_sub_pos (hφ : StrictConvexOn ℝ univ φ) {t u : ℝ} (htu : t < u) :
    0 < derivWithin φ (Ioi u) u - derivWithin φ (Ioi t) t := by
  let ℓ := derivWithin φ (Ioi t) t • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  have hl : ∀ z ∈ (univ : Set ℝ), φ t + ℓ (z - t) ≤ φ z :=
    fun _ hz ↦ hφ.convexOn.add_rightDeriv_mul_sub_le (by simp) hz
  have he := hφ.add_lt_of_forall_add_le (mem_univ t) hl (mem_univ u) htu.ne'
  change φ t + derivWithin φ (Ioi t) t * (u - t) < φ u at he
  have hu := hφ.convexOn.add_rightDeriv_mul_sub_le (x := u) (by simp) (mem_univ t)
  apply pos_of_mul_pos_left _ (sub_nonneg.mpr htu.le)
  linarith only [he, hu]

private theorem rightGap_sub_bounds (hc : ConvexOn ℝ univ φ) {t u : ℝ} (htu : t < u)
    (x : ℝ) :
    let d := derivWithin φ (Ioi u) u - derivWithin φ (Ioi t) t
    d * max (x - u) 0 ≤ rightGap φ t x - rightGap φ u x ∧
      rightGap φ t x - rightGap φ u x ≤ d * max (x - t) 0 := by
  dsimp only
  rcases le_or_gt x t with hx | hx
  · simp [rightGap, hx, hx.trans htu.le]
  rw [max_eq_left (sub_nonneg.mpr hx.le)]
  rcases le_or_gt x u with hu | hu
  · simp only [rightGap, piecewise_eq_of_notMem _ _ _ (notMem_Iic.mpr hx),
      piecewise_eq_of_mem _ _ _ (mem_Iic.mpr hu), Pi.zero_apply, sub_zero,
      max_eq_right (sub_nonpos.mpr hu), mul_zero]
    refine ⟨gap_nonneg hc t x, ?_⟩
    have h₁ := gap_antitone hc u (mem_Iic.mpr htu.le) (mem_Iic.mpr hu) hx.le
    unfold gap at *
    linarith
  · rw [max_eq_left (sub_nonneg.mpr hu.le)]
    simp only [rightGap, piecewise_eq_of_notMem _ _ _ (notMem_Iic.mpr hx),
      piecewise_eq_of_notMem _ _ _ (notMem_Iic.mpr hu)]
    have h₁ := gap_nonneg hc t u
    have h₂ := gap_nonneg hc u t
    unfold gap at *
    constructor <;> linarith

private theorem stopLoss_le_of_lt [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ConvexOrderLE μ ν) (hφ : StrictConvexOn ℝ univ φ) (hμ : Integrable φ μ)
    (hν : Integrable φ ν) (he : ∫ x, φ x ∂μ = ∫ x, φ x ∂ν) {t u : ℝ} (htu : t < u) :
    ∫ x, max (x - u) 0 ∂ν ≤ ∫ x, max (x - t) 0 ∂μ := by
  let d := derivWithin φ (Ioi u) u - derivWithin φ (Ioi t) t
  have ha := rightGap_integrable h.integrable_left hμ
  have hb := rightGap_integrable h.integrable_right hν
  apply le_of_mul_le_mul_left _ (show 0 < d from rightDeriv_sub_pos hφ htu)
  rw [← integral_const_mul, ← integral_const_mul]
  calc
    _ ≤ ∫ x, rightGap φ t x - rightGap φ u x ∂ν :=
      integral_mono ((h.integrable_right.max_sub_zero (measure_ne_top _ _)).const_mul d)
        ((hb t).sub (hb u)) fun x ↦ (rightGap_sub_bounds hφ.convexOn htu x).1
    _ = ∫ x, rightGap φ t x - rightGap φ u x ∂μ := by
      rw [integral_sub (ha t) (ha u), integral_sub (hb t) (hb u),
        integral_rightGap_eq h hφ.convexOn hμ hν he t,
        integral_rightGap_eq h hφ.convexOn hμ hν he u]
    _ ≤ _ := integral_mono ((ha t).sub (ha u))
      ((h.integrable_left.max_sub_zero (measure_ne_top _ _)).const_mul d)
      fun x ↦ (rightGap_sub_bounds hφ.convexOn htu x).2

private theorem eq_of_convexOrderLE_prob [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ConvexOrderLE μ ν) (hφ : StrictConvexOn ℝ univ φ) (hν : Integrable φ ν)
    (he : ∫ x, φ x ∂μ = ∫ x, φ x ∂ν) : μ = ν := by
  have hμ := (h.integrable_and_integral_le hφ.convexOn hν).1
  refine eq_of_integral_max_sub_zero_eq h.integrable_left h.integrable_right fun t ↦ ?_
  refine (h.integral_max_sub_zero_le t).antisymm ?_
  by_contra! hlt
  obtain ⟨ε, hε, hε'⟩ := exists_between (sub_pos.mpr hlt)
  have hrev := stopLoss_le_of_lt h hφ hμ hν he (lt_add_of_pos_right t hε)
  have hi (x : ℝ) : Integrable (fun y ↦ max (y - x) 0) ν :=
    h.integrable_right.max_sub_zero (measure_ne_top _ _)
  have hpt (x : ℝ) : max (x - t) 0 ≤ max (x - (t + ε)) 0 + ε := by
    apply max_le <;> linarith [le_max_left (x - (t + ε)) 0, le_max_right (x - (t + ε)) 0]
  have hi' : Integrable (fun x ↦ max (x - (t + ε)) 0 + ε) ν :=
    (hi (t + ε)).add (integrable_const ε)
  have hbound := integral_mono (hi t) hi' hpt
  rw [integral_add (hi (t + ε)) (integrable_const ε), integral_const, probReal_univ,
    one_smul] at hbound
  linarith only [hrev, hε', hbound]

/-- **Equality in convex order.** Suppose two finite measures are in convex order and give
the same integral to one strictly convex function integrable for the upper measure. Then
the measures agree. No integrability assumption on the lower measure is needed. -/
theorem eq_of_convexOrderLE_of_integral_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ConvexOrderLE μ ν) (hφ : StrictConvexOn ℝ univ φ) (hν : Integrable φ ν)
    (he : ∫ x, φ x ∂μ = ∫ x, φ x ∂ν) : μ = ν := by
  have hm : μ univ = ν univ := by
    have h₁ := h.integral_le (convexOn_const (1 : ℝ) convex_univ)
      (integrable_const _) (integrable_const _)
    have h₂ := h.integral_le (convexOn_const (-1 : ℝ) convex_univ)
      (integrable_const _) (integrable_const _)
    simp only [integral_const, smul_eq_mul, mul_one, mul_neg, neg_le_neg_iff] at h₁ h₂
    simpa using congrArg ENNReal.ofReal (h₁.antisymm h₂)
  by_cases h0 : μ univ = 0
  · exact (Measure.measure_univ_eq_zero.mp h0).trans
      (Measure.measure_univ_eq_zero.mp (hm.symm.trans h0)).symm
  let c := (μ univ)⁻¹
  have hc : c ≠ ⊤ := ENNReal.inv_ne_top.mpr h0
  have htop := measure_ne_top μ univ
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr htop
  have : IsProbabilityMeasure (c • μ) :=
    ⟨by simp [c, ENNReal.inv_mul_cancel h0 htop]⟩
  have : IsProbabilityMeasure (c • ν) :=
    ⟨by simp [c, ← hm, ENNReal.inv_mul_cancel h0 htop]⟩
  have h' : ConvexOrderLE (c • μ) (c • ν) := by
    rw [convexOrderLE_def]
    refine ⟨h.integrable_left.smul_measure hc, h.integrable_right.smul_measure hc, ?_⟩
    intro ψ hψ h₁ h₂
    rw [integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h.integral_le hψ
      ((integrable_smul_measure hc0 hc).mp h₁) ((integrable_smul_measure hc0 hc).mp h₂))
      ENNReal.toReal_nonneg
  have hc' := eq_of_convexOrderLE_prob h' hφ (hν.smul_measure hc)
    (by rw [integral_smul_measure, integral_smul_measure, he])
  simpa [c, smul_smul, ENNReal.mul_inv_cancel h0 htop] using
    congrArg (fun ρ : Measure ℝ ↦ μ univ • ρ) hc'

end TauCeti
