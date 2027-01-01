/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.Group.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.AverageProduct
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
* **Averaging against a weight.** If `∫ w = 1` and `h (y⁻¹ * x)` is within `δ` of `h x` for almost
  every `y` with `w y ≠ 0`, then `(w ⋆ₘ[μ] h) x` is within `δ * ∫ ‖w‖` of `h x`
  (`MeasureTheory.norm_mconvolution_sub_le`). The normalised indicator `μ_X` is such a weight
  (`MeasureTheory.integral_measureReal_inv_smul_indicator_one`).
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

/-- The normalised indicator `μ_A = (μ.real A)⁻¹ • A.indicator 1` of a null-measurable set `A` with
`0 < μ A < ∞` has integral one. -/
theorem integral_measureReal_inv_smul_indicator_one {μ : Measure G} {A : Set G}
    (hA : NullMeasurableSet A μ) (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) :
    ∫ x, ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜)) x ∂μ = 1 := by
  simp [integral_smul, integral_indicator₀ hA, (measureReal_ne_zero_iff hA₁).2 hA₀]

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
    ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x = ∫ y, f₀ (y⁻¹ * x) ∂μ[|A] :=
  (mconvolution_congr_ae_right hff₀ x).trans
    (measureReal_inv_smul_indicator_one_mconvolution_apply hA f₀ x)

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

/-- **Averaging against a weight of integral one.** If `∫ w = 1` and `‖h (y⁻¹ * x) - h x‖ ≤ δ` for
`μ`-almost every `y` with `w y ≠ 0`, then `‖(w ⋆ₘ[μ] h) x - h x‖ ≤ δ * ∫ ‖w‖`. The weight `w` may be
an iterated convolution of normalised indicators, supported in a set of almost periods of `h`. -/
theorem norm_mconvolution_sub_le [Mul G] [Inv G] {μ : Measure G} {w h : G → 𝕜} {x : G} {δ : ℝ}
    (hw : Integrable w μ) (hw₁ : ∫ y, w y ∂μ = 1)
    (hwh : AEStronglyMeasurable (fun y ↦ w y * h (y⁻¹ * x)) μ)
    (hδ : ∀ᵐ y ∂μ, w y ≠ 0 → ‖h (y⁻¹ * x) - h x‖ ≤ δ) :
    ‖(w ⋆ₘ[μ] h) x - h x‖ ≤ δ * ∫ y, ‖w y‖ ∂μ := by
  have hbound : ∀ᵐ y ∂μ, ‖w y * h (y⁻¹ * x) - w y * h x‖ ≤ δ * ‖w y‖ := by
    filter_upwards [hδ] with y hy
    rw [← mul_sub, norm_mul, mul_comm δ]
    by_cases hwy : w y = 0
    · simp [hwy]
    · gcongr
      exact hy hwy
  have hconst : Integrable (fun y ↦ w y * h x) μ := hw.mul_const _
  have hint : Integrable (fun y ↦ w y * h (y⁻¹ * x)) μ :=
    ((hw.norm.const_mul δ).mono' (hwh.sub hconst.1) hbound).add hconst |>.congr
      (.of_forall fun y ↦ sub_add_cancel _ _)
  have heq : (w ⋆ₘ[μ] h) x - h x = ∫ y, (w y * h (y⁻¹ * x) - w y * h x) ∂μ := by
    rw [integral_sub hint hconst, integral_mul_const, hw₁, one_mul, mconvolution_def]
  rw [heq, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hw.norm.const_mul δ) hbound

/-- Pointwise bound from averaging over almost periods: if `x ↦ h (x⁻¹ * y)` is almost everywhere
strongly measurable on `X` and `‖h (x⁻¹ * y) - h y‖ ≤ δ` for `μ`-almost every `x ∈ X`, then
`‖(μ_X ⋆ₘ[μ] h) y - h y‖ ≤ δ`. -/
theorem norm_measureReal_inv_smul_indicator_one_mconvolution_sub_le [Mul G] [Inv G] {μ : Measure G}
    {X : Set G} (hX : NullMeasurableSet X μ) (hX₀ : μ X ≠ 0) (hX₁ : μ X ≠ ∞) {h : G → 𝕜} {y : G}
    (hh : AEStronglyMeasurable (fun x ↦ h (x⁻¹ * y)) (μ.restrict X)) {δ : ℝ}
    (hδ : ∀ᵐ x ∂μ.restrict X, ‖h (x⁻¹ * y) - h y‖ ≤ δ) :
    ‖((μ.real X)⁻¹ • X.indicator (1 : G → 𝕜) ⋆ₘ[μ] h) y - h y‖ ≤ δ := by
  have hnorm : ∫ y, ‖((μ.real X)⁻¹ • X.indicator (1 : G → 𝕜)) y‖ ∂μ = 1 := by
    rw [← integral_measureReal_inv_smul_indicator_one (𝕜 := ℝ) hX hX₀ hX₁]
    simp [norm_smul, norm_indicator_eq_indicator_norm, Pi.one_def, abs_of_nonneg]
  refine (norm_mconvolution_sub_le (((integrableOn_const hX₁).integrable_indicator₀ hX).smul _)
    (integral_measureReal_inv_smul_indicator_one hX hX₀ hX₁) ?_ ?_).trans_eq
    (by rw [hnorm, mul_one])
  · refine (((aestronglyMeasurable_indicator_iff₀ hX).2 hh).const_smul (μ.real X)⁻¹).congr
      (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ X <;> simp [hy]
  · filter_upwards [(ae_restrict_iff'₀ hX).1 hδ] with y hy hwy
    exact hy (by by_contra hyX; simp [hyX] at hwy)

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
