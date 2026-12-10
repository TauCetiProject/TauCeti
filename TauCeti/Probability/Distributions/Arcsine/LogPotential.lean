/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.Logarithmic
public import TauCeti.Probability.Distributions.Arcsine.Geometry
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.LogAbsCosSubCos
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet

/-!
# The arcsine law is the logarithmic equilibrium measure of the unit interval

The arcsine law `arcsineMeasure` on `[0, 1]` has constant logarithmic potential there:
`∫ log |x - y| d arcsineMeasure (y) = -log 4` for every `x ∈ [0, 1]`. Writing `x = (1 + cos φ) / 2`
and `y = (1 + cos θ) / 2` with `θ` uniform on the circle, this is the classical integral
`∫₀^{2π} log |cos φ - cos θ| dθ = -2π log 2` (`Real.integral_log_abs_cos_sub_cos`), transported
to the arcsine law by `integral_arcsineMeasure_eq_intervalIntegral`.

Consequently `∫∫ log |x - y| = -log 4` for the arcsine law, and by the conditional positive
definiteness of the logarithmic kernel (`integral_log_abs_sub_add_le`) every atomless probability
measure on `[0, 1]` with integrable logarithmic kernel has `∫∫ log |x - y| ≤ -log 4`, with
equality only for the arcsine law. In the language of potential theory, the arcsine law is the
equilibrium measure of `[0, 1]`, whose logarithmic capacity is `exp (-log 4) = 1 / 4`
(Anderson–Guionnet–Zeitouni, the capacity Check of §2.6; Ransford, *Potential Theory in the
Complex Plane*, Theorem 5.3.5).

## Main results

* `TauCeti.Probability.integral_log_abs_sub_arcsineMeasure`: the potential of the arcsine law is
  `-log 4` on `[0, 1]`.
* `TauCeti.Probability.integrable_log_abs_sub_prod_arcsineMeasure`: the logarithmic kernel is
  integrable against `μ ⊗ arcsineMeasure` for every finite measure `μ` carried by `[0, 1]`.
* `TauCeti.Probability.integral_log_abs_sub_prod_arcsineMeasure`: the logarithmic energy
  identity `∫∫ log |x - y| = -log 4`.
* `TauCeti.Probability.integral_log_abs_sub_prod_le_neg_log_four` and
  `TauCeti.Probability.integral_log_abs_sub_prod_eq_neg_log_four_iff`: the extremal property and
  its uniqueness.

## References

* T. Ransford, *Potential Theory in the Complex Plane*, Cambridge University Press, 1995, §5.3.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, §2.6.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter

namespace TauCeti.Probability

/-- **The logarithmic potential of the arcsine law.** For `x ∈ [0, 1]`,
`∫ log |x - y| d arcsineMeasure (y) = -log 4`. -/
theorem integral_log_abs_sub_arcsineMeasure {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ y, Real.log |x - y| ∂arcsineMeasure = -Real.log 4 := by
  set φ := arccos (2 * x - 1)
  have hφ : cos φ = 2 * x - 1 := Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2])
  have hmeas : Measurable fun y : ℝ ↦ Real.log |x - y| := by fun_prop
  have hint : IntervalIntegrable (fun θ ↦ Real.log |cos φ - cos θ|) volume 0 (2 * π) := by
    by_contra h
    have := integral_log_abs_cos_sub_cos φ
    rw [intervalIntegral.integral_undef h] at this
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    nlinarith [pi_pos]
  have hae : ∀ᵐ θ : ℝ, cos θ ≠ cos φ := by
    simpa only [ae_iff, ne_eq, not_not] using volume_setOf_cos_eq (cos φ)
  rw [integral_arcsineMeasure_eq_intervalIntegral _ hmeas.aestronglyMeasurable]
  have hcongr : ∫ θ in 0..2 * π, Real.log |x - (cos θ + 1) / 2| =
      ∫ θ in 0..2 * π, (Real.log |cos φ - cos θ| - Real.log 2) := by
    refine intervalIntegral.integral_congr_ae (hae.mono fun θ hθ _ ↦ ?_)
    have hne : cos φ - cos θ ≠ 0 := sub_ne_zero.2 hθ.symm
    -- Substituting `2 * x - 1 = cos φ` halves the cosine difference.
    have hhalf : x - (cos θ + 1) / 2 = (cos φ - cos θ) / 2 := by rw [hφ]; ring
    rw [hhalf, abs_div, abs_two, Real.log_div (abs_ne_zero.2 hne) two_ne_zero]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    norm_num
  rw [hcongr, intervalIntegral.integral_sub hint intervalIntegrable_const,
    integral_log_abs_cos_sub_cos, intervalIntegral.integral_const, smul_eq_mul, hlog4]
  field_simp
  ring

/-- The logarithmic kernel at a point of `[0, 1]` is integrable against the arcsine law. -/
theorem integrable_log_abs_sub_arcsineMeasure {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Integrable (fun y ↦ Real.log |x - y|) arcsineMeasure := by
  by_contra h
  have := integral_log_abs_sub_arcsineMeasure hx
  rw [integral_undef h] at this
  have : 0 < Real.log 4 := Real.log_pos (by norm_num)
  linarith

/-- For `x ∈ [0, 1]` the absolute logarithmic kernel has integral `log 4` against the arcsine
law, since `log |x - y| ≤ 0` on the unit square. -/
private theorem integral_norm_log_abs_sub_arcsineMeasure {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ y, ‖Real.log |x - y|‖ ∂arcsineMeasure = Real.log 4 := by
  have hae : (fun y ↦ ‖Real.log |x - y|‖) =ᵐ[arcsineMeasure] fun y ↦ -Real.log |x - y| := by
    filter_upwards [ae_mem_Ioo_arcsineMeasure] with y hy
    rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos (abs_nonneg _) ?_)]
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  rw [integral_congr_ae hae, integral_neg, integral_log_abs_sub_arcsineMeasure hx, neg_neg]

/-- The logarithmic kernel is integrable against `μ ⊗ arcsineMeasure` for every finite measure
`μ` carried by `[0, 1]`. -/
theorem integrable_log_abs_sub_prod_arcsineMeasure {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) :
    Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod arcsineMeasure) := by
  have hmeas : Measurable fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2| := by fun_prop
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨hμ.mono fun x hx ↦ integrable_log_abs_sub_arcsineMeasure hx, ?_⟩
  refine (integrable_const (Real.log 4)).congr ?_
  filter_upwards [hμ] with x hx
  exact (integral_norm_log_abs_sub_arcsineMeasure hx).symm

/-- Against a probability measure carried by `[0, 1]`, the arcsine potential integrates to
`-log 4`. -/
private theorem integral_log_abs_sub_prod_arcsineMeasure_of_ae {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) :
    ∫ z, Real.log |z.1 - z.2| ∂μ.prod arcsineMeasure = -Real.log 4 := by
  rw [integral_prod _ (integrable_log_abs_sub_prod_arcsineMeasure hμ)]
  rw [integral_congr_ae (hμ.mono fun x hx ↦ integral_log_abs_sub_arcsineMeasure hx)]
  simp

/-- The arcsine law is carried by `[0, 1]`. -/
private theorem ae_mem_Icc_arcsineMeasure : ∀ᵐ x ∂arcsineMeasure, x ∈ Icc (0 : ℝ) 1 :=
  ae_mem_Ioo_arcsineMeasure.mono fun _ hx ↦ Ioo_subset_Icc_self hx

/-- **The logarithmic energy of the arcsine law.** `∫∫ log |x - y| = -log 4`. -/
theorem integral_log_abs_sub_prod_arcsineMeasure :
    ∫ z, Real.log |z.1 - z.2| ∂arcsineMeasure.prod arcsineMeasure = -Real.log 4 :=
  integral_log_abs_sub_prod_arcsineMeasure_of_ae ae_mem_Icc_arcsineMeasure

/-- **The arcsine law maximizes `∫∫ log |x - y|` on `[0, 1]`.** Every atomless probability measure
carried by `[0, 1]` whose logarithmic kernel is integrable has `∫∫ log |x - y| ≤ -log 4`. -/
theorem integral_log_abs_sub_prod_le_neg_log_four {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1)
    (hint : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ)) :
    ∫ z, Real.log |z.1 - z.2| ∂μ.prod μ ≤ -Real.log 4 := by
  have h := integral_log_abs_sub_add_le (by simp) hint
    (integrable_log_abs_sub_prod_arcsineMeasure ae_mem_Icc_arcsineMeasure)
    (integrable_log_abs_sub_prod_arcsineMeasure hμ)
  rw [integral_log_abs_sub_prod_arcsineMeasure,
    integral_log_abs_sub_prod_arcsineMeasure_of_ae hμ] at h
  linarith

/-- **Uniqueness of the equilibrium measure of `[0, 1]`.** Among atomless probability measures
carried by `[0, 1]`, the arcsine law is the only one with `∫∫ log |x - y| = -log 4`. A measure
whose logarithmic kernel is not integrable has `∫∫ log |x - y| = 0` by convention. -/
theorem integral_log_abs_sub_prod_eq_neg_log_four_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) :
    ∫ z, Real.log |z.1 - z.2| ∂μ.prod μ = -Real.log 4 ↔ μ = arcsineMeasure := by
  by_cases hint : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ)
  swap
  · have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    rw [integral_undef hint]
    refine ⟨fun h ↦ by linarith, ?_⟩
    rintro rfl
    exact absurd (integrable_log_abs_sub_prod_arcsineMeasure ae_mem_Icc_arcsineMeasure) hint
  rw [← integral_log_abs_sub_add_eq_iff (by simp) hint
    (integrable_log_abs_sub_prod_arcsineMeasure ae_mem_Icc_arcsineMeasure)
    (integrable_log_abs_sub_prod_arcsineMeasure hμ), integral_log_abs_sub_prod_arcsineMeasure,
    integral_log_abs_sub_prod_arcsineMeasure_of_ae hμ]
  constructor <;> intro h <;> linarith

end TauCeti.Probability
