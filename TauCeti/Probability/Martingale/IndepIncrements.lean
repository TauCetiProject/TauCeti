/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.CondExp

/-!
# Multiplicative martingales of processes with independent increments

Let `X` be a process adapted to a filtration `ℱ` such that every increment `X t - X s`, `s ≤ t`, is
independent of `ℱ s`, and let `f` be a measurable scalar function with `f (x + y) = f x * f y`, for
instance a real exponential `x ↦ exp (u x)` or a character `x ↦ exp (i u x)`. If no mean
`E[f (X t)]` vanishes, then `f (X t) / E[f (X t)]` is an `ℱ`-martingale
(`MeasureTheory.Adapted.martingale_comp_div_integral_of_indep_sub`). It is the
multiplicative counterpart of
`MeasureTheory.StronglyAdapted.martingale_sub_integral_of_indep_sub`, by which `X t - E[X t]` is a
martingale when `X` takes values in a Banach space and is strongly adapted and integrable. The
exponential martingales of Lévy processes are instances of the multiplicative theorem.
-/

public section

open MeasureTheory

namespace MeasureTheory

/-- If `U - V` is independent of `V` and `f (x + y) = f x * f y`, then
`E[f U] = E[f (U - V)] E[f V]`. The subtraction of `E` need not be measurable: `f (U - V)` is the
quotient `f U / f V` unless `f` vanishes identically. -/
private theorem _root_.ProbabilityTheory.IndepFun.integral_comp_eq_mul {Ω E 𝕜 : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [RCLike 𝕜] [AddGroup E] [MeasurableSpace E]
    {U V : Ω → E}
    (hUV : ProbabilityTheory.IndepFun (U - V) V μ) (hU : AEMeasurable U μ) (hV : AEMeasurable V μ)
    {f : E → 𝕜} (hf : Measurable f) (hadd : ∀ x y, f (x + y) = f x * f y) :
    ∫ ω, f (U ω) ∂μ = (∫ ω, f (U ω - V ω) ∂μ) * ∫ ω, f (V ω) ∂μ := by
  have hmul (ω : Ω) : f (U ω) = f (U ω - V ω) * f (V ω) := by rw [← hadd, sub_add_cancel]
  by_cases h0 : ∃ y, f y = 0
  · obtain ⟨y, hy⟩ := h0
    have hz (x : E) : f x = 0 := by rw [← sub_add_cancel x y, hadd, hy, mul_zero]
    simp [hz]
  have hdiv : (fun ω ↦ f (U ω) / f (V ω)) = fun ω ↦ f (U ω - V ω) :=
    funext fun ω ↦ (div_eq_iff fun h ↦ h0 ⟨_, h⟩).2 (hmul ω)
  have hinc : AEStronglyMeasurable (fun ω ↦ f (U ω - V ω)) μ :=
    hdiv ▸ ((hf.comp_aemeasurable hU).div (hf.comp_aemeasurable hV)).aestronglyMeasurable
  exact (integral_congr_ae (.of_forall hmul)).trans <|
    (hUV.comp hf hf).integral_fun_mul_eq_mul_integral hinc
      (hf.comp_aemeasurable hV).aestronglyMeasurable

/-- The conditional expectation identity of the multiplicative martingale at one pair of times. -/
private theorem Adapted.condExp_comp_div_eq_of_indep_sub {Ω ι E 𝕜 : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Preorder ι] [RCLike 𝕜]
    [AddGroup E] [MeasurableSpace E]
    {ℱ : Filtration ι mΩ} {X : ι → Ω → E} (hX : Adapted ℱ X)
    (hindep : ∀ ⦃s t⦄, s ≤ t →
      ProbabilityTheory.Indep (.comap (X t - X s) inferInstance) (ℱ s) μ)
    {f : E → 𝕜} (hf : Measurable f) (hadd : ∀ x y, f (x + y) = f x * f y)
    (hne : ∀ t, ∫ ω, f (X t ω) ∂μ ≠ 0) {s t : ι} (hst : s ≤ t) :
    μ[fun ω ↦ f (X t ω) / ∫ ω', f (X t ω') ∂μ | ℱ s] =ᵐ[μ]
      fun ω ↦ f (X s ω) / ∫ ω', f (X s ω') ∂μ := by
  have hfs : StronglyMeasurable[ℱ s] (fun ω ↦ f (X s ω)) :=
    hf.stronglyMeasurable.comp_measurable (hX s)
  let ct : 𝕜 := ∫ ω, f (X t ω) ∂μ
  let cs : 𝕜 := ∫ ω, f (X s ω) ∂μ
  let A : 𝕜 := ∫ ω, f (X t ω - X s ω) ∂μ
  have hmul (ω : Ω) : f (X t ω) = f (X t ω - X s ω) * f (X s ω) := by
    rw [← hadd, sub_add_cancel]
  have hXY : ProbabilityTheory.IndepFun (X t - X s) (X s) μ := by
    rw [ProbabilityTheory.IndepFun_iff_Indep]
    exact ProbabilityTheory.indep_of_indep_of_le (hindep hst) le_rfl (hX s).comap_le
  have hct : ct = A * cs := hXY.integral_comp_eq_mul
    ((hX t).mono (ℱ.le t) le_rfl).aemeasurable ((hX s).mono (ℱ.le s) le_rfl).aemeasurable hf hadd
  have hct_ne : ct ≠ 0 := hne t
  have hA_ne : A ≠ 0 := left_ne_zero_of_mul (hct ▸ hct_ne)
  have hA_int : Integrable (fun ω ↦ f (X t ω - X s ω)) μ :=
    Integrable.of_integral_ne_zero hA_ne
  have hfg : (fun ω ↦ ContinuousLinearMap.mul ℝ 𝕜 (f (X s ω))
      (f (X t ω - X s ω) / ct)) = fun ω ↦ f (X t ω) / ct := by
    funext ω
    rw [ContinuousLinearMap.mul_apply', ← mul_div_assoc, mul_comm (f (X s ω)), ← hmul ω]
  have hpull := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ 𝕜)
    hfs (by rw [hfg]; exact (Integrable.of_integral_ne_zero (hne t)).div_const ct)
    (hA_int.div_const ct)
  have hcond := (hindep hst).condExp_ae_eq_integral (ℱ.le s)
    (((hf.comp (comap_measurable (fun ω ↦ X t ω - X s ω))).div_const ct).stronglyMeasurable
      |>.aestronglyMeasurable)
  simp only [Function.comp_apply] at hcond
  have hk : A / ct = cs⁻¹ := by
    rw [hct, div_mul_cancel_left₀ hA_ne]
  have hpull' : μ[fun ω ↦ f (X t ω) / ct | ℱ s] =ᵐ[μ]
      fun ω ↦ ContinuousLinearMap.mul ℝ 𝕜 (f (X s ω))
        (μ[fun ω ↦ f (X t ω - X s ω) / ct | ℱ s] ω) := by
    rw [← hfg]
    exact hpull
  filter_upwards [hpull', hcond] with ω h₁ h₂
  have hmean : μ[fun ω' ↦ f (X t ω' - X s ω') / ct | ℱ s] ω = cs⁻¹ := by
    rw [h₂, integral_div, hk]
  rw [h₁, hmean, ContinuousLinearMap.mul_apply', div_eq_mul_inv]

/-- **Independent increments give a multiplicative martingale.** Let `X` be an adapted process such
that every increment `X t - X s`, `s ≤ t`, is independent of `ℱ s`, and let `f` be a measurable
function with `f (x + y) = f x * f y`. If `E[f (X t)] ≠ 0` for every `t`, then
`f (X t) / E[f (X t)]` is a martingale. The condition on the means contains the integrability of
`f (X t)`, since the integral of a function that is not integrable is `0` by convention. -/
theorem Adapted.martingale_comp_div_integral_of_indep_sub {Ω ι E 𝕜 : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Preorder ι] [RCLike 𝕜]
    [AddGroup E] [MeasurableSpace E]
    {ℱ : Filtration ι mΩ} {X : ι → Ω → E} (hX : Adapted ℱ X)
    (hindep : ∀ ⦃s t⦄, s ≤ t →
      ProbabilityTheory.Indep (.comap (X t - X s) inferInstance) (ℱ s) μ)
    {f : E → 𝕜} (hf : Measurable f) (hadd : ∀ x y, f (x + y) = f x * f y)
    (hne : ∀ t, ∫ ω, f (X t ω) ∂μ ≠ 0) :
    Martingale (fun t ω ↦ f (X t ω) / ∫ ω', f (X t ω') ∂μ) ℱ μ := by
  have hmeas_fX (t : ι) : StronglyMeasurable[ℱ t] (fun ω ↦ f (X t ω)) :=
    hf.stronglyMeasurable.comp_measurable (hX t)
  refine ⟨fun t ↦ (hmeas_fX t).div stronglyMeasurable_const,
    fun {s t} hst ↦ condExp_comp_div_eq_of_indep_sub hX hindep hf hadd hne hst⟩

end MeasureTheory
