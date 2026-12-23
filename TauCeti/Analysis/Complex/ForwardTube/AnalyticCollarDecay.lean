/-
Copyright (c) 2026 Mischa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mischa
-/
module

public import TauCeti.Analysis.Complex.ForwardTube.RealAxisGluing
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Exponential decay from an analytic real collar

Pure complex-analysis theorem proving that neighborhood analyticity across a real-axis collar
upgrades off-axis exponential decay.

## Implementation Notes

Applying Phragmen-Lindelof on the full half-pi strip fails at real cut endpoints, requiring
interior substrip bounds.
-/

@[expose] public section

noncomputable section
open Complex Set Filter
open scoped Topology

namespace PhysProof.AnalyticCollarDecay
open RealAxisGluing

/-- Defines `sineMap` (sine Map) in Exponential decay from an analytic real collar. -/
def sineMap (r : ℝ) (w : ℂ) : ℂ := r * Complex.sin w

/-- Establishes `sineMap_re` (sine Map re) in Exponential decay from an analytic real collar. -/
theorem sineMap_re (r : ℝ) (w : ℂ) :
    (sineMap r w).re = r * Real.sin w.re * Real.cosh w.im := by
  rw [sineMap, Complex.sin_eq]
  simp [mul_re, mul_im, Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.sinh_ofReal_re]
  ring

/-- Establishes `sineMap_im` (sine Map im) in Exponential decay from an analytic real collar. -/
theorem sineMap_im (r : ℝ) (w : ℂ) :
    (sineMap r w).im = r * Real.cos w.re * Real.sinh w.im := by
  rw [sineMap, Complex.sin_eq]
  simp [mul_re, mul_im, Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.sinh_ofReal_re]
  ring

/-- Establishes `cos_re` (cos re) in Exponential decay from an analytic real collar. -/
theorem cos_re (w : ℂ) : (Complex.cos w).re = Real.cos w.re * Real.cosh w.im := by
  rw [Complex.cos_eq]
  simp [mul_re, mul_im, Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.sinh_ofReal_re]

/-- Establishes `sineMap_mem` (sine Map mem) in Exponential decay from an analytic real collar. -/
theorem sineMap_mem {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : |w.re| < Real.pi / 2) :
    sineMap r w ∈ collarDomain r := by
  have hc : 0 < Real.cos w.re := Real.cos_pos_of_mem_Ioo (abs_lt.mp hw)
  by_cases hy : w.im = 0
  · right
    rw [sineMap_re, hy, Real.cosh_zero, mul_one, abs_mul, abs_of_pos hr]
    have hs : |Real.sin w.re| < 1 := by
      have hs := Real.sin_sq_add_cos_sq w.re
      have ha := sq_abs (Real.sin w.re)
      have hb := abs_nonneg (Real.sin w.re)
      nlinarith [sq_pos_of_pos hc]
    nlinarith
  · left
    rw [sineMap_im]
    exact mul_ne_zero (mul_ne_zero hr.ne' hc.ne') (Real.sinh_eq_zero.not.mpr hy)

/-- Establishes `hyperbolic_excess`. -/
theorem hyperbolic_excess (y : ℝ) :
    Real.cosh y - |Real.sinh y| = Real.exp (-|y|) := by
  rw [Real.abs_sinh, ← Real.cosh_abs, Real.cosh_sub_sinh]

/-- Defines `weighted` (weighted) in Exponential decay from an analytic real collar. -/
def weighted (F : ℂ → ℂ) (r μ : ℝ) (w : ℂ) : ℂ :=
  F (sineMap r w) * Complex.exp ((μ * r : ℝ) * Complex.cos w)

/-- Establishes `norm_weighted_le`. -/
theorem norm_weighted_le {F : ℂ → ℂ} {r μ C : ℝ}
    (hr : 0 < r)
    (hbound : ∀ z ∈ collarDomain r, ‖F z‖ ≤ C * Real.exp (-μ * |z.im|))
    {w : ℂ} (hw : |w.re| < Real.pi / 2) :
    ‖weighted F r μ w‖ ≤
      C * Real.exp (μ * r * Real.cos w.re * Real.exp (-|w.im|)) := by
  have hc : 0 ≤ Real.cos w.re := (Real.cos_pos_of_mem_Ioo (abs_lt.mp hw)).le
  have hi : |(sineMap r w).im| = r * Real.cos w.re * |Real.sinh w.im| := by
    rw [sineMap_im, abs_mul, abs_of_nonneg (mul_nonneg hr.le hc)]
  have he : (((μ * r : ℝ) : ℂ) * Complex.cos w).re =
      μ * r * (Real.cos w.re * Real.cosh w.im) := by simp [mul_re, cos_re]
  rw [weighted, norm_mul, Complex.norm_exp, he]
  calc
    _ ≤ (C * Real.exp (-μ * |(sineMap r w).im|)) *
        Real.exp (μ * r * (Real.cos w.re * Real.cosh w.im)) :=
      mul_le_mul_of_nonneg_right (hbound _ (sineMap_mem hr hw)) (Real.exp_pos _).le
    _ = C * Real.exp (μ * r * Real.cos w.re * Real.exp (-|w.im|)) := by
      rw [hi, mul_assoc, ← Real.exp_add, ← hyperbolic_excess]
      congr 2
      ring

/-- Establishes `norm_weighted_le_uniform`. -/
theorem norm_weighted_le_uniform {F : ℂ → ℂ} {r μ C : ℝ}
    (hr : 0 < r) (hμ : 0 ≤ μ) (hC : 0 ≤ C)
    (hbound : ∀ z ∈ collarDomain r, ‖F z‖ ≤ C * Real.exp (-μ * |z.im|))
    {w : ℂ} (hw : |w.re| < Real.pi / 2) :
    ‖weighted F r μ w‖ ≤ C * Real.exp (μ * r) := by
  apply (norm_weighted_le hr hbound hw).trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
  have hc := (Real.cos_pos_of_mem_Ioo (abs_lt.mp hw)).le
  have hc1 := Real.cos_le_one w.re
  have he : Real.exp (-|w.im|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have hmr := mul_nonneg hμ hr.le
  calc
    _ ≤ μ * r * Real.cos w.re := mul_le_of_le_one_right (mul_nonneg hmr hc) he
    _ ≤ μ * r := mul_le_of_le_one_right hmr hc1

/-- Establishes `analyticAt_weighted`. -/
theorem analyticAt_weighted {F : ℂ → ℂ} {r μ : ℝ}
    (hr : 0 < r) (hF : AnalyticOnNhd ℂ F (collarDomain r))
    {w : ℂ} (hw : |w.re| < Real.pi / 2) : AnalyticAt ℂ (weighted F r μ) w := by
  have hs : AnalyticAt ℂ (sineMap r) w := analyticAt_const.mul Complex.analyticAt_sin
  exact ((hF _ (sineMap_mem hr hw)).comp hs).mul
    ((analyticAt_const.mul Complex.analyticAt_cos).cexp)

/-- Establishes `substrip_estimate`. -/
theorem substrip_estimate {F : ℂ → ℂ} {r μ C a : ℝ}
    (hr : 0 < r) (hμ : 0 ≤ μ) (hC : 0 ≤ C)
    (hF : AnalyticOnNhd ℂ F (collarDomain r))
    (hbound : ∀ z ∈ collarDomain r, ‖F z‖ ≤ C * Real.exp (-μ * |z.im|))
    (ha : 0 < a) (haπ : a < Real.pi / 2) :
    ‖F 0‖ * Real.exp (μ * r) ≤ C * Real.exp (μ * r * Real.cos a) := by
  have inside {w : ℂ} (hw : w.re ∈ Icc (-a) a) : |w.re| < Real.pi / 2 :=
    lt_of_le_of_lt (abs_le.mpr hw) haπ
  have hcl : closure (Complex.re ⁻¹' Ioo (-a) a) ⊆ Complex.re ⁻¹' Icc (-a) a :=
    closure_minimal (fun _ hw => ⟨hw.1.le, hw.2.le⟩) (isClosed_Icc.preimage Complex.continuous_re)
  have hd : DiffContOnCl ℂ (weighted F r μ) (Complex.re ⁻¹' Ioo (-a) a) := by
    apply DifferentiableOn.diffContOnCl
    intro w hw
    exact (analyticAt_weighted hr hF (inside (hcl hw))).differentiableAt.differentiableWithinAt
  have growth : ∃ c < Real.pi / (a - -a), ∃ B,
      weighted F r μ =O[comap (abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo (-a) a)]
        fun z : ℂ => Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨0, div_pos Real.pi_pos (by linarith), 0, ?_⟩
    apply Asymptotics.isBigO_iff.mpr
    refine ⟨C * Real.exp (μ * r), ?_⟩
    apply Filter.Eventually.filter_mono inf_le_right
    apply Filter.eventually_principal.mpr
    intro w hw
    simpa using norm_weighted_le_uniform hr hμ hC hbound (inside ⟨hw.1.le, hw.2.le⟩)
  have hb (w : ℂ) (hw : w.re = -a ∨ w.re = a) :
      ‖weighted F r μ w‖ ≤ C * Real.exp (μ * r * Real.cos a) := by
    have he : |w.re| = a := by rcases hw with h | h <;> simp [h, abs_of_pos ha]
    apply (norm_weighted_le hr hbound (by rwa [he])).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
    have hc : Real.cos w.re = Real.cos a := by rcases hw with h | h <;> simp [h]
    rw [hc]
    exact mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg hμ hr.le)
        (Real.cos_pos_of_mem_Ioo ⟨by linarith, haπ⟩).le)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
  have h := PhragmenLindelof.vertical_strip hd growth
    (fun w hw => hb w (Or.inl hw)) (fun w hw => hb w (Or.inr hw))
    (z := 0) (by simpa using ha.le) (by simpa using ha.le)
  simpa [weighted, sineMap, norm_mul, Complex.norm_exp] using h

/-- Establishes `collar_decay` (collar decay) in Exponential decay from an analytic real collar. -/
theorem collar_decay {F : ℂ → ℂ} {r μ C : ℝ}
    (hr : 0 < r) (hμ : 0 ≤ μ) (hC : 0 ≤ C)
    (hF : AnalyticOnNhd ℂ F (collarDomain r))
    (hbound : ∀ z ∈ collarDomain r, ‖F z‖ ≤ C * Real.exp (-μ * |z.im|)) :
    ‖F 0‖ ≤ C * Real.exp (-μ * r) := by
  have hlim : ‖F 0‖ * Real.exp (μ * r) ≤ C := by
    have he : ∀ᶠ a : ℝ in 𝓝[<] (Real.pi / 2),
        ‖F 0‖ * Real.exp (μ * r) ≤ C * Real.exp (μ * r * Real.cos a) := by
      filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with a ha
      exact substrip_estimate hr hμ hC hF hbound ha.1 ha.2
    have hc : Tendsto (fun a : ℝ => C * Real.exp (μ * r * Real.cos a))
        (𝓝[<] (Real.pi / 2)) (𝓝 C) := by
      have : ContinuousAt (fun a : ℝ => C * Real.exp (μ * r * Real.cos a)) (Real.pi / 2) :=
        by fun_prop
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hc he
  have h := mul_le_mul_of_nonneg_right hlim (Real.exp_pos (-μ * r)).le
  simpa only [mul_assoc, ← Real.exp_add, show μ * r + -μ * r = 0 by ring,
    Real.exp_zero, mul_one] using h

/-- Establishes `radicand_mem_slitPlane`. -/
theorem radicand_mem_slitPlane {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ collarDomain r) : (r : ℂ)^2 - z^2 ∈ Complex.slitPlane := by
  have hre : ((r : ℂ)^2 - z^2).re = r^2 - z.re^2 + z.im^2 := by
    simp [pow_two, Complex.mul_re]
    ring
  have him : ((r : ℂ)^2 - z^2).im = -2 * z.re * z.im := by
    simp [pow_two, Complex.mul_im]
    ring
  rcases hz with hy | hx
  · by_cases hx : z.re = 0
    · left
      rw [hre, hx]
      nlinarith [sq_nonneg z.im, sq_pos_of_pos hr]
    · right
      rw [him]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hx) hy
  · left
    rw [hre]
    have hx' := abs_lt.mp hx
    nlinarith [sq_nonneg z.im, mul_pos (sub_pos.mpr hx'.2) (by linarith : 0 < r + z.re)]

/-- Establishes `sqrt_height_le`. -/
theorem sqrt_height_le (r : ℝ) (z : ℂ) :
    |z.im| ≤ (Complex.sqrt ((r : ℂ)^2 - z^2)).re := by
  rw [Complex.sqrt, Complex.cpow_inv_two_re]
  apply Real.le_sqrt_of_sq_le
  have hre : ((r : ℂ)^2 - z^2).re = r^2 - z.re^2 + z.im^2 := by
    simp [pow_two, Complex.mul_re]
    ring
  have hn := norm_sub_norm_le (z^2) ((r : ℂ)^2)
  rw [norm_sub_rev, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hn
  rw [sq_abs, hre]
  nlinarith [Complex.sq_norm_sub_sq_re z]

/-- Defines `sharp` (sharp) in Exponential decay from an analytic real collar. -/
def sharp (r μ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(μ : ℂ) * Complex.sqrt ((r : ℂ)^2 - z^2))

/-- Establishes `analyticOnNhd_sharp`. -/
theorem analyticOnNhd_sharp {r μ : ℝ} (hr : 0 < r) :
    AnalyticOnNhd ℂ (sharp r μ) (collarDomain r) := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_collarDomain r)
  intro z hz
  have hd : DifferentiableAt ℂ (fun w : ℂ => (r : ℂ)^2 - w^2) z := by fun_prop
  have hs := (Complex.differentiableAt_sqrt (radicand_mem_slitPlane hr hz)).comp z hd
  exact ((differentiableAt_const (-(μ : ℂ))).mul hs).cexp.differentiableWithinAt

/-- Establishes `norm_sharp_le`. -/
theorem norm_sharp_le (r : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (z : ℂ) :
    ‖sharp r μ z‖ ≤ Real.exp (-μ * |z.im|) := by
  rw [sharp, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simpa [Complex.mul_re] using
    mul_le_mul_of_nonpos_left (sqrt_height_le r z) (neg_nonpos.mpr hμ)

/-- Establishes `sharp_zero` (sharp zero) in Exponential decay from an analytic real collar. -/
theorem sharp_zero {r : ℝ} (hr : 0 < r) (μ : ℝ) :
    sharp r μ 0 = (Real.exp (-μ * r) : ℂ) := by
  rw [sharp, zero_pow (by decide : 2 ≠ 0), sub_zero, Complex.sqrt,
    Complex.sq_cpow_two_inv (by simpa using hr)]
  norm_cast

/-- Establishes `sharp_ne_zero`. -/
theorem sharp_ne_zero (r μ : ℝ) (z : ℂ) : sharp r μ z ≠ 0 := Complex.exp_ne_zero _

/-- Establishes `sharp_control`. -/
theorem sharp_control {r μ : ℝ} (hr : 0 < r) (hμ : 0 ≤ μ) :
    AnalyticOnNhd ℂ (sharp r μ) (collarDomain r) ∧
      (∀ z : ℂ, ‖sharp r μ z‖ ≤ Real.exp (-μ * |z.im|)) ∧
      (∀ z : ℂ, sharp r μ z ≠ 0) ∧
      ‖sharp r μ 0‖ = Real.exp (-μ * r) := by
  refine ⟨analyticOnNhd_sharp hr, norm_sharp_le r hμ, sharp_ne_zero r μ, ?_⟩
  rw [sharp_zero hr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- Defines `nonanalyticProfile`. -/
def nonanalyticProfile (z : ℂ) : ℂ := (Real.exp (-|z.im|) : ℂ)

/-- Establishes `nonanalytic_control`. -/
theorem nonanalytic_control :
    Continuous nonanalyticProfile ∧
      (∀ z : ℂ, ‖nonanalyticProfile z‖ = Real.exp (-|z.im|)) ∧
      ¬ ‖nonanalyticProfile 0‖ ≤ Real.exp (-1) ∧
      ¬ AnalyticOnNhd ℂ nonanalyticProfile (collarDomain 1) := by
  have he (z : ℂ) : ‖nonanalyticProfile z‖ = Real.exp (-|z.im|) := by
    simp only [nonanalyticProfile, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hn : ¬ ‖nonanalyticProfile 0‖ ≤ Real.exp (-1) := by
    rw [he]
    simp only [Complex.zero_im, abs_zero, neg_zero, Real.exp_zero, not_le]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨by unfold nonanalyticProfile; fun_prop, he, hn, ?_⟩
  intro ha
  apply hn
  simpa using collar_decay (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 1) ha (fun z _ => by simp [he z])

example : ‖sharp 1 1 0‖ = Real.exp (-1) := by
  simpa using (sharp_control (r := 1) (μ := 1) (by norm_num) (by norm_num)).2.2.2

end PhysProof.AnalyticCollarDecay

end
