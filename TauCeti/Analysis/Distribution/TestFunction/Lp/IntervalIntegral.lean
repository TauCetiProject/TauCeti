/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Distribution.TestFunction.Lp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Interval integrals of scalar-multiplied test functions in `Lᵖ`

For a test function `φ` on an open set `Ω ⊆ E` and a scalar kernel `K : E → ℝ → ℝ` jointly
continuous on `Ω × ℝ`, multiplying `φ` by `x ↦ ∫ t in a..b, K x t` defines an element of `Lᵖ(μ; F)`
for every measure `μ` finite on compact sets. When `1 ≤ p < ∞` and `F` is complete, the Bochner
interval integral in `Lᵖ(μ; F)` of the continuous curve `t ↦ [K(·, t) φ]` equals the class of
`x ↦ (∫ t in a..b, K x t) • φ x`.

## Main declarations

* `TestFunction.memLp_intervalIntegral_smul`: multiplying a test function by the interval integral
  of a jointly continuous scalar kernel on `Ω × ℝ` stays in `Lᵖ(μ)`.
* `TestFunction.intervalIntegral_toLp_smul`: for `1 ≤ p < ∞`, the Bochner interval integral of
  `t ↦ [K(·, t) φ]` in `Lᵖ(μ; F)` equals `[(∫ t in a..b, K(·, t)) φ]`.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Filter Set Metric
open scoped ENNReal Distributions Topology

namespace TestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞}
  {p : ℝ≥0∞} {μ : Measure Ω}

/-- Multiplying a test function on `Ω` by the interval integral of a scalar kernel jointly
continuous on `Ω × ℝ` lies in `Lᵖ(μ)` for every measure `μ` on `Ω` that is finite on compact
sets. -/
theorem memLp_intervalIntegral_smul [IsFiniteMeasureOnCompacts μ] {K : E → ℝ → ℝ}
    (hK : Continuous fun p : Ω × ℝ => K p.1 p.2) (a b : ℝ) (φ : 𝓓^{n}(Ω, F)) :
    MemLp (fun x : Ω => (∫ t in a..b, K x t) • φ x) p μ :=
  memLp_smul_of_continuous
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : Ω) (t : ℝ) => K x t) hK a b) φ

/-- For a jointly continuous scalar kernel `K : E → ℝ → ℝ` on `Ω × ℝ` and `1 ≤ p < ∞`, integrating
`t ↦ [K(·, t) φ]` in `Lᵖ(μ; F)` over `a..b` equals `[(∫ t in a..b, K(·, t)) φ]`. -/
theorem intervalIntegral_toLp_smul [Fact (1 ≤ p)] [IsFiniteMeasureOnCompacts μ] [CompleteSpace F]
    (hp : p ≠ ∞) {K : E → ℝ → ℝ} (hK : Continuous fun q : Ω × ℝ => K q.1 q.2)
    (a b : ℝ) (φ : 𝓓^{n}(Ω, F)) :
    ∫ t in a..b,
        (memLp_smul_of_continuous (p := p) (μ := μ)
          (c := fun x : Ω => K x t) (hK.comp (continuous_id.prodMk continuous_const)) φ).toLp
          (fun x : Ω => K x t • φ x) =
      (memLp_intervalIntegral_smul (p := p) (μ := μ) hK a b φ).toLp _ := by
  let J (s : ℝ) (x : Ω) : ℝ := ∫ t in a..s, K x t
  have hcont_t (x : Ω) : Continuous fun t : ℝ => K x t :=
    hK.comp (continuous_const.prodMk continuous_id)
  let hmem (s : ℝ) := memLp_intervalIntegral_smul (p := p) (μ := μ) hK a s φ
  let q (s : ℝ) : Lp F p μ := (hmem s).toLp _
  have hderiv_q (s : ℝ) : HasDerivAt q ((memLp_smul_of_continuous (p := p) (μ := μ)
      (c := fun x : Ω => K x s) (hK.comp (continuous_id.prodMk continuous_const)) φ).toLp
      (fun x : Ω => K x s • φ x)) s := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hmem_sl (h : ℝ) : MemLp (fun x : Ω => (h⁻¹ * (J (s + h) x - J s x)) • φ x) p μ :=
      (((hmem (s + h)).sub (hmem s)).const_smul h⁻¹).ae_eq
        (ae_of_all _ fun x => by simp [J, sub_smul, mul_smul])
    have hq_sl (h : ℝ) : h⁻¹ • (q (s + h) - q s) = (hmem_sl h).toLp _ := by
      rw [← MemLp.toLp_sub, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
      exact ae_of_all _ fun x => by simp [J, sub_smul, mul_smul]
    simp_rw [hq_sl]
    obtain ⟨M, hM⟩ := exists_abs_le_on_tsupport_Icc hK φ s
    refine tendsto_toLp_smul_of_dominated hp hmem_sl (memLp_smul_of_continuous
        (c := fun x : Ω => K x s) (hK.comp (continuous_id.prodMk continuous_const)) φ)
      (M + M) ?_ fun x _ => ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
          (Ioo_mem_nhds (a := (-1 : ℝ)) (b := 1) (by norm_num) (by norm_num)),
        self_mem_nhdsWithin] with h hh hh0 x hx
      have hC : ∀ t ∈ Set.uIoc s (s + h), ‖K x t‖ ≤ M := fun t ht => by
        simpa only [Real.norm_eq_abs] using hM x hx t (by
          rcases Set.mem_uIoc.1 ht with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith [hh.1, hh.2])
      have hslope := TauCeti.intervalIntegral.norm_slope_intervalIntegral_sub_le
        ((hcont_t x).intervalIntegrable a s) ((hcont_t x).intervalIntegrable s (s + h))
        hC (mem_compl_singleton_iff.1 hh0); simp only [Real.norm_eq_abs, smul_eq_mul] at hslope
      exact hslope.trans (add_le_add le_rfl (hM x hx s ⟨by linarith, by linarith⟩))
    · simpa only [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.1 <|
        intervalIntegral.integral_hasDerivAt_right ((hcont_t x).intervalIntegrable a s)
          ((hcont_t x).stronglyMeasurableAtFilter volume (𝓝 s)) (hcont_t x).continuousAt
  have hqa : q a = 0 := by rw [← norm_eq_zero, Lp.norm_toLp]; simp
  simpa [q, hqa] using intervalIntegral.integral_eq_sub_of_hasDerivAt (f := q)
    (fun s _ => hderiv_q s) ((continuous_toLp_smul hp hK φ).intervalIntegrable a b)

end TestFunction
