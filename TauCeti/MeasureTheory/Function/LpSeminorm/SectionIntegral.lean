/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LpSeminorm.SquaredNorm
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Section-integral convergence from product L² convergence

On a product of s-finite measures, `L²(μ.prod ν)` convergence implies `L¹(ν)` convergence of the
first-factor squared-norm section integrals
(`MeasureTheory.tendsto_eLpNorm_one_integral_norm_sq_sub`).
-/

public section

namespace MeasureTheory

open Filter
open scoped ENNReal Topology

/-- On a product of s-finite measures, `L²` convergence `eLpNorm (f i - g) 2 (μ.prod ν) → 0`
implies `L¹(ν)` convergence of the squared-norm section integrals `y ↦ ∫ x, ‖f i (x, y)‖ ^ 2 ∂μ` to
`y ↦ ∫ x, ‖g (x, y)‖ ^ 2 ∂μ`. -/
theorem tendsto_eLpNorm_one_integral_norm_sq_sub {α β E ι : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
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
  have hbound : ∀ᵐ y ∂ν, ‖(∫ x, ‖f i (x, y)‖ ^ 2 ∂μ) - ∫ x, ‖g (x, y)‖ ^ 2 ∂μ‖ₑ ≤
      ∫⁻ x, ‖‖f i (x, y)‖ ^ 2 - ‖g (x, y)‖ ^ 2‖ₑ ∂μ := by
    filter_upwards [hfi_sq.prod_left_ae, hg_ae] with y hfy hgy
    exact TauCeti.MeasureTheory.enorm_integral_sub_integral_le_lintegral_enorm_sub
      hfy.aestronglyMeasurable hgy.aestronglyMeasurable
  have hφ : AEStronglyMeasurable (fun p ↦ ‖f i p‖ ^ 2 - ‖g p‖ ^ 2) (μ.prod ν) :=
    (hfi_sq.sub hg_sq).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm
      (f := fun y ↦ (∫ x, ‖f i (x, y)‖ ^ 2 ∂μ) - ∫ x, ‖g (x, y)‖ ^ 2 ∂μ)
      (hfi_sq.integral_prod_right.sub hg_sq.integral_prod_right).aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hφ, lintegral_prod_symm _ hφ.eNorm]
  exact lintegral_mono_ae hbound

end MeasureTheory
