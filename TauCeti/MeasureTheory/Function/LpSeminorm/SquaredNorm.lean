/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Continuity of squared norms from L² to L¹

The squared pointwise norms of L²-convergent functions converge in L¹, not just after
integration. The quantitative bound factors the difference of squares and applies Hölder.
It is useful when the squares are subsequently integrated over varying sets, as with
quadratic-energy clocks of stochastic integrands. No finiteness of the measure is required.

On a product of s-finite measures, `L²` convergence implies `L¹` convergence of the first-factor
squared-norm section integrals (`MeasureTheory.tendsto_eLpNorm_one_integral_norm_sq_sub`).
-/

public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

variable {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  {μ : Measure α} {f g : α → E}

/-- The L¹ distance between squared norms is controlled by the L² distance times the sum
of the L² norms. -/
theorem eLpNorm_norm_sq_sub_le :
    eLpNorm (fun x ↦ ‖f x‖ ^ 2 - ‖g x‖ ^ 2) 1 μ ≤
      eLpNorm (f - g) 2 μ * (eLpNorm f 2 μ + eLpNorm g 2 μ) := by
  by_cases hfg : eLpNorm (f - g) 2 μ = 0
  · have heq := (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).1 hfg
    rw [eLpNorm_eq_zero_of_ae_zero (p := 1) (f := fun x ↦ ‖f x‖ ^ 2 - ‖g x‖ ^ 2) ?_]
    · exact zero_le
    filter_upwards [heq] with x hx
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hx ⊢
    rw [hx]
  by_cases! hf : ¬ AEStronglyMeasurable f μ
  · simp [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top hfg]
  by_cases! hg : ¬ AEStronglyMeasurable g μ
  · simp [eLpNorm_of_not_aestronglyMeasurable hg, ENNReal.mul_top hfg]
  have hpoint (x : α) : ‖‖f x‖ ^ 2 - ‖g x‖ ^ 2‖ ≤
      ‖‖f x - g x‖ * (‖f x‖ + ‖g x‖)‖ := by
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))), Real.norm_eq_abs, sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
  calc
    _ ≤ eLpNorm (fun x ↦ ‖f x - g x‖ * (‖f x‖ + ‖g x‖)) 1 μ :=
      eLpNorm_mono_ae
        ((hf.norm.pow 2).sub (hg.norm.pow 2))
        (.of_forall hpoint)
    _ ≤ eLpNorm (fun x ↦ ‖f x - g x‖) 2 μ *
        eLpNorm (fun x ↦ ‖f x‖ + ‖g x‖) 2 μ := by
      simpa only [Pi.smul_def, smul_eq_mul, Pi.mul_def, Pi.add_def, Pi.sub_apply] using
        (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
          (hf.sub hg).norm (hf.norm.add hg.norm))
    _ ≤ _ := by
      simp_rw [← Pi.sub_apply]
      rw [eLpNorm_norm _ (hf.sub hg)]
      gcongr
      simpa only [Pi.add_def, eLpNorm_norm _ hf, eLpNorm_norm _ hg] using
        (eLpNorm_add_le (f := fun x ↦ ‖f x‖) (g := fun x ↦ ‖g x‖)
          (μ := μ) (by norm_num : (1 : ℝ≥0∞) ≤ 2))

/-- L² convergence implies L¹ convergence of squared pointwise norms, for any measure
and any normed additive commutative group of values. -/
theorem tendsto_eLpNorm_norm_sq_sub {F : ι → α → E} {l : Filter ι}
    (hf : MemLp f 2 μ) (hlim : Tendsto (fun i ↦ eLpNorm (F i - f) 2 μ) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ ‖F i x‖ ^ 2 - ‖f x‖ ^ 2) 1 μ) l (𝓝 0) := by
  have hn : Tendsto (fun i ↦ eLpNorm (F i - f) 2 μ + eLpNorm f 2 μ + eLpNorm f 2 μ)
      l (𝓝 (eLpNorm f 2 μ + eLpNorm f 2 μ)) := by
    simpa only [zero_add] using (hlim.add_const (eLpNorm f 2 μ)).add_const (eLpNorm f 2 μ)
  have hb := ENNReal.Tendsto.mul hlim
    (Or.inr (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hf.eLpNorm_ne_top⟩))
    hn (Or.inr (by simp))
  simp only [zero_mul] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (.of_forall fun _ ↦ zero_le) (.of_forall fun i ↦ eLpNorm_norm_sq_sub_le.trans ?_)
  have hFi : eLpNorm (F i) 2 μ ≤ eLpNorm (F i - f) 2 μ + eLpNorm f 2 μ := by
    simpa only [sub_add_cancel] using
      (eLpNorm_add_le (f := F i - f) (g := f) (μ := μ) (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  gcongr

/-- On a product of s-finite measures, `L²` convergence `eLpNorm (f i - g) 2 (μ.prod ν) → 0`
implies `L¹(ν)` convergence of the squared-norm section integrals `y ↦ ∫ x, ‖f i (x, y)‖ ^ 2 ∂μ` to
`y ↦ ∫ x, ‖g (x, y)‖ ^ 2 ∂μ`. -/
theorem tendsto_eLpNorm_one_integral_norm_sq_sub {β : Type*} [MeasurableSpace β]
    {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : ι → α × β → E} {g : α × β → E} {l : Filter ι}
    (hg : MemLp g 2 (μ.prod ν))
    (hlim : Tendsto (fun i ↦ eLpNorm (f i - g) 2 (μ.prod ν)) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (fun y ↦ (∫ x, ‖f i (x, y)‖ ^ 2 ∂μ) - ∫ x, ‖g (x, y)‖ ^ 2 ∂μ) 1 ν)
      l (𝓝 0) := by
  have hg_sq : Integrable (fun p ↦ ‖g p‖ ^ 2) (μ.prod ν) := hg.norm.integrable_sq
  have hg_ae : ∀ᵐ y ∂ν, Integrable (fun x ↦ ‖g (x, y)‖ ^ 2) μ := hg_sq.prod_left_ae
  have hmem : ∀ᶠ i in l, MemLp (f i) 2 (μ.prod ν) :=
    (hlim.eventually_lt_const ENNReal.zero_lt_top).mono fun i (hi : MemLp (f i - g) 2 (μ.prod ν)) ↦
      by simpa only [sub_add_cancel] using hi.add hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_eLpNorm_norm_sq_sub hg hlim) (.of_forall fun _ ↦ bot_le) (hmem.mono fun i hfi ↦ ?_)
  have hfi_sq : Integrable (fun p ↦ ‖f i p‖ ^ 2) (μ.prod ν) := hfi.norm.integrable_sq
  have hcongr : (fun y ↦ (∫ x, ‖f i (x, y)‖ ^ 2 ∂μ) - ∫ x, ‖g (x, y)‖ ^ 2 ∂μ) =ᵐ[ν]
      fun y ↦ ∫ x, (‖f i (x, y)‖ ^ 2 - ‖g (x, y)‖ ^ 2) ∂μ := by
    filter_upwards [hfi_sq.prod_left_ae, hg_ae] with y hfy hgy
    exact (integral_sub hfy hgy).symm
  have hφ : AEStronglyMeasurable (fun p ↦ ‖f i p‖ ^ 2 - ‖g p‖ ^ 2) (μ.prod ν) :=
    (hfi_sq.sub hg_sq).aestronglyMeasurable
  rw [eLpNorm_congr_ae hcongr]
  calc eLpNorm (fun y ↦ ∫ x, (‖f i (x, y)‖ ^ 2 - ‖g (x, y)‖ ^ 2) ∂μ) 1 ν
      ≤ ∫⁻ x, eLpNorm (fun y ↦ ‖f i (x, y)‖ ^ 2 - ‖g (x, y)‖ ^ 2) 1 ν ∂μ :=
        TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top
          (F := fun y x ↦ ‖f i (x, y)‖ ^ 2 - ‖g (x, y)‖ ^ 2)
          (hφ.prod_swap.congr (.of_forall fun _ ↦ rfl)) le_rfl ENNReal.one_ne_top
    _ = ∫⁻ x, ∫⁻ y, ‖‖f i (x, y)‖ ^ 2 - ‖g (x, y)‖ ^ 2‖ₑ ∂ν ∂μ :=
        lintegral_congr_ae (hφ.prodMk_left.mono fun _ hx ↦ eLpNorm_one_eq_lintegral_eNorm hx)
    _ = eLpNorm (fun p ↦ ‖f i p‖ ^ 2 - ‖g p‖ ^ 2) 1 (μ.prod ν) := by
        rw [eLpNorm_one_eq_lintegral_eNorm hφ, lintegral_prod _ hφ.eNorm]

end MeasureTheory
