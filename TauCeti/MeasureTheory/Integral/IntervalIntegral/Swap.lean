/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Exchanging an interval integral with a Bochner integral

Mathlib's `MeasureTheory.intervalIntegral_integral_swap` exchanges an interval integral with a
Bochner integral of a jointly integrable function. For a jointly continuous integrand that vanishes
off a fixed compact set in the second variable, joint integrability is automatic.

## Main results

* `TauCeti.intervalIntegral_integral_swap_of_continuous`: the exchange for such an integrand.
* `TauCeti.integral_smul_intervalIntegral_swap`: the exchange of two weighted averages of a
  continuous function, one over an interval and one with a compactly supported weight.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {Y E : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
  [OpensMeasurableSpace (Y × ℝ)] {μ : Measure Y} [SFinite μ] [IsFiniteMeasureOnCompacts μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The integrals `∫ t in a..b, ∫ y, φ t y` of a jointly continuous function `φ` may be exchanged
if `φ t` vanishes off a fixed compact set for every `t` between `a` and `b`. -/
theorem intervalIntegral_integral_swap_of_continuous
    {φ : ℝ → Y → E} (hφ : Continuous (Function.uncurry φ)) {a b : ℝ} {K : Set Y} (hK : IsCompact K)
    (h : ∀ t ∈ uIcc a b, ∀ y ∉ K, φ t y = 0) :
    ∫ t in a..b, ∫ y, φ t y ∂μ = ∫ y, (∫ t in a..b, φ t y) ∂μ := by
  have hi : Integrable (fun p : Y × ℝ ↦ φ p.2 p.1) (μ.prod (volume.restrict (uIcc a b))) :=
    integrable_prod_restrict_of_continuous (hφ.comp continuous_swap) hK isCompact_uIcc
      fun y t ht hy ↦ h t ht y hy
  exact intervalIntegral_integral_swap (hi.swap.mono_measure
    (Measure.prod_mono (Measure.restrict_mono uIoc_subset_uIcc le_rfl) le_rfl))

/-- Averaging a jointly continuous function `Φ` over `t` between `a` and `b` with a continuous
weight `k`, and over `y` with a continuous weight `f` that vanishes off a compact set, may be done
in either order. -/
theorem integral_smul_intervalIntegral_swap {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] {k : ℝ → 𝕜} (hk : Continuous k) {f : Y → 𝕜} (hf : Continuous f)
    {K : Set Y} (hK : IsCompact K) (hfK : ∀ y ∉ K, f y = 0) {Φ : ℝ → Y → E}
    (hΦ : Continuous (Function.uncurry Φ)) {a b : ℝ} :
    ∫ y, f y • (∫ t in a..b, k t • Φ t y) ∂μ = ∫ t in a..b, k t • ∫ y, f y • Φ t y ∂μ := by
  simp_rw [← MeasureTheory.integral_smul, ← intervalIntegral.integral_smul]
  rw [intervalIntegral_integral_swap_of_continuous
    (by unfold Function.uncurry at hΦ ⊢; fun_prop) hK fun t _ y hy ↦ by simp [hfK y hy]]
  exact integral_congr_ae (.of_forall fun y ↦ intervalIntegral.integral_congr fun t _ ↦
    smul_comm _ _ _)

end TauCeti

namespace MeasureTheory.AEStronglyMeasurable

open Set

variable {X E : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
  [NormedAddCommGroup E] {B : ℝ}
  [NormedSpace ℝ E]

variable {μ : Measure ℝ} {v : ℝ → X → E} {a t : ℝ}
  [IsFiniteMeasure (μ.restrict (Ioc a t))]
  (hv : AEStronglyMeasurable (Function.uncurry v) ((μ.restrict (Ioc a t)).prod ν))
  (hB : ∀ᵐ z ∂((μ.restrict (Ioc a t)).prod ν), ‖v z.1 z.2‖ ≤ B)

include hv hB

/-- Exchange the time and space integrals over `(s, t]` for an integrable weight and a
function that is measurable and essentially bounded on `(a, t] × X`. -/
theorem intervalIntegral_sub_intervalIntegral_eq_integral_smul_setIntegral
    {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    {k : X → 𝕜} (hk : Integrable k ν) {s : ℝ} (hs : a ≤ s) (hst : s ≤ t) :
    (∫ τ in a..t, (∫ x, k x • v τ x ∂ν) ∂μ) - ∫ τ in a..s, (∫ x, k x • v τ x ∂ν) ∂μ =
      ∫ x, k x • (∫ τ in Ioc s t, v τ x ∂μ) ∂ν := by
  have hi := hv.integrable_smul_prod hB hk
  have hint : IntegrableOn (fun τ ↦ ∫ x, k x • v τ x ∂ν) (Ioc a t) μ :=
    hi.integral_prod_left
  rw [intervalIntegral.integral_interval_sub_left
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hs.trans hst)).2 hint)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2
      (hint.mono_set (Ioc_subset_Ioc le_rfl hst))),
    intervalIntegral.integral_of_le hst]
  have hle := Measure.restrict_mono (Ioc_subset_Ioc_left (b := t) hs) (le_refl μ)
  have := isFiniteMeasure_of_le _ hle
  refine (integral_integral_swap (hi.mono_measure (Measure.prod_mono hle le_rfl))).trans ?_
  refine integral_congr_ae ?_
  filter_upwards [hv.ae_integrable_prodMk_right hB] with x hx
  exact (hx.mono_measure hle).integral_smul (k x)

end MeasureTheory.AEStronglyMeasurable
