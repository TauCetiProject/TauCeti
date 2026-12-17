/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# From scalar norm-power limits to norm limits

Convergence of scalar integrals of powers of pointwise norms gives convergence of the `Lᵖ`
norms of products to the product of the factor norms. The result requires only eventual
almost-everywhere strong measurability and applies to arbitrary measures and index filters.
It separates the norm calculation from the regularity assumptions used to prove an averaging
limit.
-/

public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

/-- Convergence of scalar norm-power integrals to the product of the factor integrals gives
convergence of the `Lᵖ` norm of a scalar multiple of a composed function to the product of the
factor norms. Only eventual strong measurability of the products is required. -/
theorem tendsto_lpNorm_smul_comp_of_tendsto_integral {α β ι 𝕜 X : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {μ : Measure α} {ν : Measure β} {l : Filter ι}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {w : α → 𝕜} {f : β → X} {φ : ι → α → β}
    (hw : AEStronglyMeasurable w μ) (hf : AEStronglyMeasurable f ν)
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (fun x ↦ w x • f (φ i x)) μ)
    (hlim : Tendsto (fun i ↦ ∫ x, ‖w x‖ ^ p.toReal * ‖f (φ i x)‖ ^ p.toReal ∂μ) l
      (𝓝 ((∫ z, ‖f z‖ ^ p.toReal ∂ν) * ∫ x, ‖w x‖ ^ p.toReal ∂μ))) :
    Tendsto (fun i ↦ lpNorm (fun x ↦ w x • f (φ i x)) p μ) l
      (𝓝 (lpNorm w p μ * lpNorm f p ν)) := by
  have hroot := (Real.continuous_rpow_const (q := p.toReal⁻¹) (by positivity)).tendsto
    ((∫ z, ‖f z‖ ^ p.toReal ∂ν) * ∫ x, ‖w x‖ ^ p.toReal ∂μ) |>.comp hlim
  have hvalue : ((∫ z, ‖f z‖ ^ p.toReal ∂ν) * ∫ x, ‖w x‖ ^ p.toReal ∂μ) ^ p.toReal⁻¹ =
      lpNorm w p μ * lpNorm f p ν := by
    rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hp hw,
      lpNorm_eq_integral_norm_rpow_toReal hp0 hp hf,
      Real.mul_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_comm _ _
  rw [hvalue] at hroot
  apply hroot.congr'
  filter_upwards [hm] with i hi
  simp only [Function.comp_apply]
  rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hp hi]
  congr 1
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp only [norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)])

end MeasureTheory
