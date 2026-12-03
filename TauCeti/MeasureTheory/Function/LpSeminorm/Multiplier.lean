/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Essential bounds from multiplier estimates

Multiplication by a function `φ` with `‖φ‖ ≤ C` almost everywhere increases `Lᵖ` seminorms by
at most a factor `C` (`MeasureTheory.eLpNorm_smul_le_of_ae_norm_le`). Dually, multiplication by
a function with `R ≤ ‖φ‖` almost everywhere on the support of `f` increases the `Lᵖ` seminorm of
`f` by at least a factor `R` (`MeasureTheory.ofReal_mul_eLpNorm_le_eLpNorm_smul`).

Conversely, if multiplication by a function `a` increases `Lᵖ` norms by at most a factor `C`, for
some exponent `p ≠ 0`, then `a` is essentially bounded by `C`. This file proves two forms of
this multiplier criterion on a sigma-finite measure space:

* `MeasureTheory.eLpNorm_top_le_of_forall_eLpNorm_indicator_le`: it suffices to test the
  estimate on indicators of sets of finite measure, that is, to know
  `‖a 𝟙_s‖_p ≤ C μ(s) ^ (1 / p)` for all such sets `s` (read as `‖a 𝟙_s‖_∞ ≤ C` when `p = ∞`);
* `MeasureTheory.eLpNorm_top_le_of_dense_of_eLpNorm_mul_le`: it suffices to test the estimate
  `‖a f‖_p ≤ C ‖f‖_p` on a dense set of functions `f` in `Lᵖ`, for `1 ≤ p ≤ ∞`.

No integrability of `a` is assumed beyond almost-everywhere strong measurability, and in the
second form not even that: when `C < ∞` it follows from the estimate. In the second form, an
indicator is approximated in `Lᵖ` by test functions, a subsequence converges almost everywhere,
and Fatou's lemma for `Lᵖ` seminorms passes the estimate to the indicator.

A typical application is to trigonometric polynomials on the circle: a function whose
multiplication operator is bounded on trigonometric polynomials in `L²` is essentially bounded.
This identifies the operators on circle `L²` commuting with the bilateral shift as the
multiplication operators by essentially bounded symbols.
-/

public section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

/-- A function that is almost everywhere inseparable from `0` is almost everywhere strongly
measurable: it agrees almost everywhere with a function all of whose values are inseparable from
`0`, and that function is the pointwise limit of the zero simple function. -/
private theorem aestronglyMeasurable_of_ae_inseparable_zero {F : Type*} [TopologicalSpace F]
    [Zero F] {g : α → F} (h : ∀ᵐ x ∂μ, Inseparable (g x) 0) : AEStronglyMeasurable g μ := by
  classical
  refine ⟨fun x ↦ if Inseparable (g x) 0 then g x else 0, ⟨fun _ ↦ 0, fun x ↦ ?_⟩, ?_⟩
  · simp only [FunLike.coe_zero, Pi.zero_apply]
    split_ifs with hx
    · rw [hx.nhds_eq]
      exact tendsto_const_nhds
    · exact tendsto_const_nhds
  · filter_upwards [h] with x hx
    simp [hx]

/-- **Multiplication by an essentially bounded factor.** If `‖φ‖ ≤ C` almost everywhere, then
multiplying by `φ` scales the `Lᵖ` seminorm by at most `C`. This is the easy converse of the
multiplier criteria below. -/
theorem eLpNorm_smul_le_of_ae_norm_le {𝕜 F : Type*} [SeminormedAddGroup 𝕜]
    [SeminormedAddGroup F] [SMulZeroClass 𝕜 F] [IsBoundedSMul 𝕜 F] {φ : α → 𝕜}
    (hφ : AEStronglyMeasurable φ μ) {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) (f : α → F)
    (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ φ x • f x) p μ ≤ ENNReal.ofReal C * eLpNorm f p μ := by
  have hle : ∀ᵐ x ∂μ, ‖φ x • f x‖ₑ ≤ ENNReal.ofReal C * ‖f x‖ₑ := by
    filter_upwards [hC] with x hx
    grw [eNorm_smul_le, ← ofReal_norm (φ x), ENNReal.ofReal_le_ofReal hx]
  by_cases hf : AEStronglyMeasurable f μ
  · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (hφ.smul hf) hle
  rw [eLpNorm_of_not_aestronglyMeasurable hf]
  rcases lt_or_ge 0 C with hC0 | hC0
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 hC0).ne']
    exact le_top
  -- For `C ≤ 0` the products are a.e. inseparable from `0`, so they are a.e. strongly measurable
  -- and have vanishing seminorm.
  rw [ENNReal.ofReal_of_nonpos hC0] at hle ⊢
  have h0 : ∀ᵐ x ∂μ, Inseparable (φ x • f x) 0 := by
    filter_upwards [hle] with x hx
    rw [zero_mul, nonpos_iff_eq_zero, ← ofReal_norm, ENNReal.ofReal_eq_zero] at hx
    exact inseparable_zero_iff_norm.2 (hx.antisymm (norm_nonneg _))
  simpa using eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
    (aestronglyMeasurable_of_ae_inseparable_zero h0) hle

/-- **Multiplication by a factor bounded below on the support.** If `R ≤ ‖φ‖` almost everywhere
on the set where `f` does not vanish, then multiplying by `φ` scales the `Lᵖ` seminorm of `f` by
at least `R`. No measurability of `f` is assumed: where `f` does not vanish (and `R > 0`),
`f = φ⁻¹ • (φ • f)`. -/
theorem ofReal_mul_eLpNorm_le_eLpNorm_smul {𝕜 F : Type*} [NormedDivisionRing 𝕜]
    [NormedAddCommGroup F] [Module 𝕜 F] [NormSMulClass 𝕜 F] {φ : α → 𝕜}
    (hφ : AEStronglyMeasurable φ μ) {f : α → F} {R : ℝ} (hR : ∀ᵐ x ∂μ, f x ≠ 0 → R ≤ ‖φ x‖)
    (p : ℝ≥0∞) :
    ENNReal.ofReal R * eLpNorm f p μ ≤ eLpNorm (fun x ↦ φ x • f x) p μ := by
  rcases le_or_gt R 0 with hR0 | hR0
  · simp [ENNReal.ofReal_of_nonpos hR0]
  by_cases hg : AEStronglyMeasurable (fun x ↦ φ x • f x) μ
  swap
  · simp [eLpNorm_of_not_aestronglyMeasurable hg]
  have hφ0 : ∀ᵐ x ∂μ, f x ≠ 0 → φ x ≠ 0 := by
    filter_upwards [hR] with x hx hfx
    exact norm_pos_iff.1 (hR0.trans_le (hx hfx))
  have hf : AEStronglyMeasurable f μ := by
    refine (hφ.inv₀.smul hg).congr ?_
    filter_upwards [hφ0] with x hx
    by_cases hfx : f x = 0
    · simp [hfx]
    · simp [smul_smul, inv_mul_cancel₀ (hx hfx)]
  have hle : eLpNorm f p μ ≤ ENNReal.ofReal R⁻¹ * eLpNorm (fun x ↦ φ x • f x) p μ := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf ?_ p
    filter_upwards [hR] with x hx
    by_cases hfx : f x = 0
    · simp [hfx]
    · rw [norm_smul, ← mul_assoc, le_mul_iff_one_le_left (norm_pos_iff.2 hfx),
        le_inv_mul_iff₀ hR0, mul_one]
      exact hx hfx
  calc ENNReal.ofReal R * eLpNorm f p μ
      ≤ ENNReal.ofReal R * (ENNReal.ofReal R⁻¹ * eLpNorm (fun x ↦ φ x • f x) p μ) := by gcongr
    _ = eLpNorm (fun x ↦ φ x • f x) p μ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hR0.le, mul_inv_cancel₀ hR0.ne', ENNReal.ofReal_one,
          one_mul]

/-- **Multiplier criterion, indicator form.** On a sigma-finite measure space, if for some
exponent `p ≠ 0` every set `s` of finite measure satisfies `‖a 𝟙_s‖_p ≤ C μ(s) ^ (1 / p)`,
then `a` is essentially bounded by `C`. For `p = ∞` the hypothesis reads `‖a 𝟙_s‖_∞ ≤ C`. -/
theorem eLpNorm_top_le_of_forall_eLpNorm_indicator_le {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] [SigmaFinite μ] {a : α → ε} (ha : AEStronglyMeasurable a μ)
    (hp : p ≠ 0) {C : ℝ≥0∞}
    (h : ∀ s, MeasurableSet s → μ s < ∞ →
      eLpNorm (s.indicator a) p μ ≤ C * μ s ^ (1 / p.toReal)) :
    eLpNorm a ∞ μ ≤ C := by
  rw [eLpNorm_exponent_top ha]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  rcases eq_or_ne p ∞ with rfl | hp_top
  · -- For `p = ∞`, the hypothesis bounds `‖a‖ₑ` almost everywhere on each set of finite measure.
    refine ae_of_forall_measure_lt_top_ae_restrict _ fun s hs hμs ↦ ?_
    have hs' : eLpNormEssSup a (μ.restrict s) ≤ C := by
      simpa [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
        eLpNorm_exponent_top ha.restrict] using h s hs hμs
    filter_upwards [ae_le_eLpNormEssSup (f := a) (μ := μ.restrict s)] with x hx
    exact hx.trans hs'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp hp_top
  -- Integrating `‖a‖ₑ ^ p` over each set of finite measure compares it with the constant `C ^ p`.
  have hle : (fun x ↦ ‖a x‖ₑ ^ p.toReal) ≤ᵐ[μ] fun _ ↦ C ^ p.toReal := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ (ha.eNorm.pow_const _)
      fun s hs hμs ↦ ?_
    have hs' := h s hs hμs
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp_top ha.restrict] at hs'
    rw [setLIntegral_const]
    calc ∫⁻ x in s, ‖a x‖ₑ ^ p.toReal ∂μ
        = ((∫⁻ x in s, ‖a x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)) ^ p.toReal := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
      _ ≤ (C * μ s ^ (1 / p.toReal)) ^ p.toReal := by gcongr
      _ = C ^ p.toReal * μ s := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  filter_upwards [hle] with x hx
  exact (ENNReal.rpow_le_rpow_iff hp_pos).1 hx

variable {𝕜 : Type*} [NormedRing 𝕜] [NormOneClass 𝕜]

/-- **Multiplier criterion.** On a sigma-finite measure space, if for some exponent `1 ≤ p ≤ ∞`
multiplication by `a` satisfies `‖a f‖_p ≤ C ‖f‖_p` for all `f` in a dense subset of `Lᵖ`, then
`a` is essentially bounded by `C`. No measurability of `a` is assumed: when `C < ∞`, the estimate
makes `a` almost everywhere strongly measurable. -/
theorem eLpNorm_top_le_of_dense_of_eLpNorm_mul_le [SigmaFinite μ] [Fact (1 ≤ p)] {a : α → 𝕜}
    {D : Set (Lp 𝕜 p μ)} (hD : Dense D) {C : ℝ≥0∞}
    (h : ∀ f ∈ D, eLpNorm (a * ⇑f) p μ ≤ C * eLpNorm f p μ) :
    eLpNorm a ∞ μ ≤ C := by
  rcases eq_or_ne C ∞ with rfl | hC
  · exact le_top
  have hp : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  -- Each product `a f` with `f ∈ D` has finite seminorm, so it is a.e. strongly measurable.
  have hD_meas : ∀ f ∈ D, AEStronglyMeasurable (a * ⇑f) μ := fun f hf ↦
    aestronglyMeasurable_of_eLpNorm_ne_top <|
      ((h f hf).trans_lt (ENNReal.mul_lt_top hC.lt_top (Lp.eLpNorm_lt_top f))).ne
  -- On each set `s` of finite measure, approximate the indicator `g = 𝟙_s` by test functions,
  -- along a subsequence converging a.e.; the limit `a 𝟙_s` inherits measurability and the bound.
  have key (s : Set α) (hs : MeasurableSet s) (hμs : μ s < ∞) :
      AEStronglyMeasurable (s.indicator a) μ ∧
        eLpNorm (s.indicator a) p μ ≤ C * μ s ^ (1 / p.toReal) := by
    set g := indicatorConstLp p hs hμs.ne (1 : 𝕜)
    obtain ⟨f, hfD, hfg⟩ := mem_closure_iff_seq_limit.1 (hD.closure_eq ▸ Set.mem_univ g)
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hp
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' f g).1 hfg)).exists_seq_tendsto_ae
    have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ (a * ⇑(f (ns n))) x) atTop (𝓝 (s.indicator a x)) := by
      filter_upwards [hae, indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs.ne)
        (c := (1 : 𝕜))] with x hx hgx
      have hax : s.indicator a x = a x * g x := by
        rw [hgx]
        by_cases hxs : x ∈ s <;> simp [hxs]
      rw [hax]
      exact hx.const_mul (a x)
    have hmeas := fun n ↦ hD_meas _ (hfD (ns n))
    have hnorm : Tendsto (fun n ↦ C * eLpNorm (f (ns n)) p μ) atTop (𝓝 (C * eLpNorm g p μ)) := by
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr hC)
      simp_rw [← Lp.eNorm_def]
      exact (continuous_eNorm.tendsto g).comp (hfg.comp hns.tendsto_atTop)
    have hsa : AEStronglyMeasurable (s.indicator a) μ :=
      aestronglyMeasurable_of_tendsto_ae _ hmeas hlim
    refine ⟨hsa, ?_⟩
    calc eLpNorm (s.indicator a) p μ
        ≤ atTop.liminf fun n ↦ eLpNorm (a * ⇑(f (ns n))) p μ :=
          Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas _ hsa hlim
      _ ≤ atTop.liminf fun n ↦ C * eLpNorm (f (ns n)) p μ :=
          liminf_le_liminf (Eventually.of_forall fun n ↦ h _ (hfD _))
      _ = C * eLpNorm g p μ := hnorm.liminf_eq
      _ ≤ C * μ s ^ (1 / p.toReal) := by
          rw [eLpNorm_congr_ae indicatorConstLp_coeFn]
          grw [eLpNorm_indicator_const_le (1 : 𝕜) p hs.nullMeasurableSet, eNorm_one, one_mul]
  -- `a` is a.e. strongly measurable on each of the spanning sets of `μ`, which cover `α`.
  have ha : AEStronglyMeasurable a μ := by
    rw [← Measure.restrict_univ (μ := μ), ← iUnion_spanningSets μ, aestronglyMeasurable_iUnion_iff]
    exact fun n ↦ (aestronglyMeasurable_indicator_iff (measurableSet_spanningSets μ n)).1
      (key _ (measurableSet_spanningSets μ n) (measure_spanningSets_lt_top μ n)).1
  exact eLpNorm_top_le_of_forall_eLpNorm_indicator_le ha hp fun s hs hμs ↦ (key s hs hμs).2

end MeasureTheory
