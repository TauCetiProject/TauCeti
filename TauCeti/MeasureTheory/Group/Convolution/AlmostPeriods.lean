/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.Group.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.AverageProduct
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.Probability.ConditionalProbability

/-!
# Normalised indicator convolutions and averaging

Let `G` be a group carrying a measure `μ`, and let `μ_A = (μ.real A)⁻¹ • A.indicator 1` be the
normalised indicator of a null-measurable set `A` with `0 < μ A < ∞`. Convolving `μ_A` with `f`
averages the left translates `x ↦ f (a⁻¹ * x)` over `a ∈ A` with respect to Mathlib's conditional
measure `μ[|A] = (μ A)⁻¹ • μ.restrict A`.

This file provides:

* **Normalised indicator convolution as conditional expectation.**
  `MeasureTheory.measureReal_inv_smul_indicator_one_mconvolution_apply` and its pointwise
  a.e.-representative form
  `MeasureTheory.measureReal_inv_smul_indicator_one_mconvolution_apply_of_ae_eq` (needing only
  left invariance and `s`-finiteness of `μ`, no inversion invariance).
* **Averaging identity and bounds.** For a null-measurable set `X` with `0 < μ X < ∞`, if the
  translated slice `x ↦ h (x⁻¹ * y)` is integrable on `X`, then `(μ_X ⋆ₘ[μ] h) y - h y` equals the
  average of `h (x⁻¹ * y) - h y` over `x ∈ X`
  (`MeasureTheory.measureReal_inv_smul_indicator_one_mconvolution_sub_eq_integral`). If that slice
  is merely almost everywhere strongly measurable on `X`, an a.e. bound on `‖h (x⁻¹ * y) - h y‖`
  controls `μ_X ⋆ₘ[μ] h - h` in pointwise norm
  (`MeasureTheory.norm_measureReal_inv_smul_indicator_one_mconvolution_sub_le`). For an almost
  everywhere strongly measurable `h` and `1 ≤ p`, it controls `μ_X ⋆ₘ[μ] h - h` in `Lᵖ` norm
  (`MeasureTheory.eLpNorm_measureReal_inv_smul_indicator_one_mconvolution_sub_le`).

## References

* T. Sanders, *The structure theory of set addition revisited*, Bull. Amer. Math. Soc. 50 (2013),
  93–127, §§7–8.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Pointwise ProbabilityTheory

namespace MeasureTheory

open Measure

variable {G E 𝕜 : Type*} {mG : MeasurableSpace G} [RCLike 𝕜]

/-- Convolving a normalised indicator `μ_A = (μ.real A)⁻¹ • A.indicator 1` with `f` computes the
expectation of `y ↦ f (y⁻¹ * x)` under the conditional measure `μ[|A]`. -/
theorem measureReal_inv_smul_indicator_one_mconvolution_apply {μ : Measure G} [Mul G] [Inv G]
    {A : Set G} (hA : NullMeasurableSet A μ) (f : G → 𝕜) (x : G) :
    ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x = ∫ y, f (y⁻¹ * x) ∂μ[|A] := by
  rw [mconvolution_def, ProbabilityTheory.integral_cond_eq_setAverage, setAverage_eq,
    ← integral_indicator₀ hA, ← integral_smul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ A <;> simp [hy, Algebra.smul_def]

/-- Pointwise conditional-expectation formula for `μ_A ⋆ₘ[μ] f` using any `μ`-a.e. equal
representative `f₀` of `f`. This needs only left invariance and `s`-finiteness of `μ` (no
inversion invariance). -/
theorem measureReal_inv_smul_indicator_one_mconvolution_apply_of_ae_eq [Group G]
    [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]
    {A : Set G} (hA : NullMeasurableSet A μ) {f f₀ : G → 𝕜} (hff₀ : f =ᵐ[μ] f₀) (x : G) :
    ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x = ∫ y, f₀ (y⁻¹ * x) ∂μ[|A] := by
  rw [measureReal_inv_smul_indicator_one_mconvolution_apply hA]
  have hqmp : QuasiMeasurePreserving (fun y : G ↦ y⁻¹ * x) μ μ := by
    simpa only [Function.comp_def, mul_inv_rev, inv_inv] using
      (quasiMeasurePreserving_inv μ).comp (measurePreserving_mul_left μ x⁻¹).quasiMeasurePreserving
  exact integral_congr_ae (cond_absolutelyContinuous.ae_le (hqmp.ae hff₀))

/-- **Averaging identity.** For a null-measurable set `X` with `0 < μ X < ∞` and `h` such that the
translated slice `x ↦ h (x⁻¹ * y)` is integrable on `X`, the difference `(μ_X ⋆ₘ[μ] h) y - h y`
is the average over `x ∈ X` of `h (x⁻¹ * y) - h y`. -/
theorem measureReal_inv_smul_indicator_one_mconvolution_sub_eq_integral [Mul G] [Inv G]
    {μ : Measure G} {X : Set G} (hX : NullMeasurableSet X μ) (hX₀ : μ X ≠ 0) (hX₁ : μ X ≠ ∞)
    {h : G → 𝕜} {y : G} (hh : IntegrableOn (fun x ↦ h (x⁻¹ * y)) X μ) :
    ((μ.real X)⁻¹ • X.indicator (1 : G → 𝕜) ⋆ₘ[μ] h) y - h y =
      (μ.real X)⁻¹ • ∫ x in X, (h (x⁻¹ * y) - h y) ∂μ := by
  rw [measureReal_inv_smul_indicator_one_mconvolution_apply hX,
    ProbabilityTheory.integral_cond_eq_setAverage,
    ← setAverage_eq, setAverage_fun_sub hh (integrableOn_const hX₁), setAverage_const hX₀ hX₁]

/-- Pointwise bound from averaging over almost periods: if `x ↦ h (x⁻¹ * y)` is almost everywhere
strongly measurable on `X` and `‖h (x⁻¹ * y) - h y‖ ≤ δ` for `μ`-almost every `x ∈ X`, then
`‖(μ_X ⋆ₘ[μ] h) y - h y‖ ≤ δ`. -/
theorem norm_measureReal_inv_smul_indicator_one_mconvolution_sub_le [Mul G] [Inv G] {μ : Measure G}
    {X : Set G} (hX : NullMeasurableSet X μ) (hX₀ : μ X ≠ 0) (hX₁ : μ X ≠ ∞) {h : G → 𝕜} {y : G}
    (hh : AEStronglyMeasurable (fun x ↦ h (x⁻¹ * y)) (μ.restrict X)) {δ : ℝ}
    (hδ : ∀ᵐ x ∂μ.restrict X, ‖h (x⁻¹ * y) - h y‖ ≤ δ) :
    ‖((μ.real X)⁻¹ • X.indicator (1 : G → 𝕜) ⋆ₘ[μ] h) y - h y‖ ≤ δ := by
  have : NeZero (μ.restrict X) := ⟨by simpa [Measure.restrict_eq_zero] using hX₀⟩
  have : IsFiniteMeasure (μ.restrict X) := ⟨by simp [hX₁.lt_top]⟩
  have hh_int : IntegrableOn (fun x ↦ h (x⁻¹ * y)) X μ :=
    Integrable.of_bound hh (δ + ‖h y‖) (hδ.mono fun x hx ↦
      (norm_le_insert' (h (x⁻¹ * y)) (h y)).trans
        ((add_le_add_right hx _).trans_eq (add_comm _ _)))
  obtain ⟨x₀, hx₀⟩ := hδ.exists
  rw [measureReal_inv_smul_indicator_one_mconvolution_sub_eq_integral hX hX₀ hX₁ hh_int,
    ← setAverage_eq]
  exact TauCeti.norm_setAverage_le_of_norm_le_const_ae' ((norm_nonneg _).trans hx₀)
    ((ae_restrict_iff'₀ hX).1 hδ)

section Iteration

variable [Group G]

/-- `Lᵖ` bound from averaging over almost periods: for `1 ≤ p`, almost everywhere strongly
measurable `h`, and a null-measurable set `X` with `0 < μ X < ∞`, if `‖L_x h - h‖_p ≤ δ` for
`μ`-almost every `x ∈ X`, then `‖μ_X ⋆ₘ[μ] h - h‖_p ≤ δ`. Only left invariance and `s`-finiteness
of `μ` are required. -/
theorem eLpNorm_measureReal_inv_smul_indicator_one_mconvolution_sub_le [MeasurableMul₂ G]
    [MeasurableInv G] {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]
    {X : Set G} (hX : NullMeasurableSet X μ) (hX₀ : μ X ≠ 0) (hX₁ : μ X ≠ ∞)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {h : G → 𝕜} (hh : AEStronglyMeasurable h μ) {δ : ℝ≥0∞}
    (hδ : ∀ᵐ x ∂μ.restrict X, eLpNorm (fun y ↦ h (x⁻¹ * y) - h y) p μ ≤ δ) :
    eLpNorm (fun y ↦ ((μ.real X)⁻¹ • X.indicator (1 : G → 𝕜) ⋆ₘ[μ] h) y - h y) p μ ≤ δ := by
  by_cases hδ_top : δ = ∞
  · simp [hδ_top]
  have : IsProbabilityMeasure μ[|X] := cond_isProbabilityMeasure_of_finite hX₀ hX₁
  have hmeas_q : AEStronglyMeasurable (fun q : G × G ↦ h (q.2⁻¹ * q.1) - h q.1) (μ.prod μ[|X]) :=
    (hh.comp_quasiMeasurePreserving (quasiMeasurePreserving_inv_mul_swap μ μ[|X])).sub
      (hh.comp_quasiMeasurePreserving quasiMeasurePreserving_fst)
  have hprod_le : eLpNorm (fun q : G × G ↦ h (q.2⁻¹ * q.1) - h q.1) p (μ.prod μ[|X]) ≤ δ := by
    rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hmeas_q]
    simpa only [measure_univ, ENNReal.one_rpow, smul_eq_mul, mul_one] using
      eLpNorm_le_of_ae_eNorm_bound (μ := μ[|X]) (p := p) hmeas_q.eLpNorm_prod_left
        (ae_smul_measure hδ _)
  have hmem_q : MemLp (fun q : G × G ↦ h (q.2⁻¹ * q.1) - h q.1) p (μ.prod μ[|X]) :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
      (hprod_le.trans_lt (lt_top_iff_ne_top.mpr hδ_top))
  have hdiff_ae : (fun y ↦ ((μ.real X)⁻¹ • X.indicator (1 : G → 𝕜) ⋆ₘ[μ] h) y - h y) =ᵐ[μ]
      fun y ↦ ∫ x, (h (x⁻¹ * y) - h y) ∂μ[|X] := by
    filter_upwards [hmem_q.ae_memLp_prod_right] with y hys
    have hsub_int : Integrable (fun x ↦ h (x⁻¹ * y) - h y) μ[|X] := hys.integrable hp
    have hshift_int : Integrable (fun x ↦ h (x⁻¹ * y)) μ[|X] :=
      (hsub_int.add (integrable_const (h y))).congr (.of_forall fun x ↦ sub_add_cancel _ _)
    rw [measureReal_inv_smul_indicator_one_mconvolution_apply hX,
      integral_sub hshift_int (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [eLpNorm_congr_ae hdiff_ae]
  exact (eLpNorm_integral_prod_left_le hp (fun q : G × G ↦ h (q.2⁻¹ * q.1) - h q.1)).trans
    hprod_le

end Iteration

end MeasureTheory
