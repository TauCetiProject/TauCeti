/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.MaximumMeanDiscrepancy
public import TauCeti.MeasureTheory.Measure.TotalVariation.Integral
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# The maximum mean discrepancy against transport costs and total variation

Let `k` be a real positive-definite kernel with canonical feature map `Φ = hk.kolmogorovFeature`
and kernel mean embedding `m μ = ∫ Φ dμ`. This file bounds the maximum mean discrepancy
`MMD(μ, ν) = ‖m μ - m ν‖` using coupling costs, Wasserstein distance and total variation.

* **Couplings.** If `π` couples `μ` and `ν` and `Φ` is integrable for both, then
  `m μ - m ν = ∫ (Φ x - Φ y) dπ(x, y)`, hence `MMD(μ, ν) ≤ ∫ ‖Φ x - Φ y‖ dπ(x, y)`.
* **Wasserstein distance.** If `μ` and `ν` have equal mass and `Φ` is `L`-Lipschitz and
  integrable for both measures, then
  `MMD(μ, ν) ≤ L W₁(μ, ν)`, with `W₁ = TauCeti.wassersteinEDist 1` (an inequality in `ℝ≥0∞`).
* **Total variation.** If `μ` and `ν` are finite, `Φ` is a.e. strongly measurable for both,
  and `k x x ≤ C` almost everywhere for both, then
  `MMD(μ, ν) ≤ √C · tvDist μ ν`, where Mathlib's `tvDist` is the total mass of `|μ - ν|`.

## Main results

Under the respective hypotheses above, we prove the following results.

* `Matrix.PosSemidef.kernelMeanEmbedding_sub_eq_integral`: `m μ - m ν = ∫ (Φ x - Φ y) dπ`.
* `Matrix.PosSemidef.mmd_le_integral_norm_sub`: the MMD is at most the transport cost
  `∫ ‖Φ x - Φ y‖ dπ` of every coupling.
* `Matrix.PosSemidef.ofReal_mmd_le_mul_wassersteinEDist`: `MMD(μ, ν) ≤ L W₁(μ, ν)` for an
  `L`-Lipschitz feature map integrable for both measures of equal mass.
* `Matrix.PosSemidef.mmd_le_sqrt_mul_tvDist`: `MMD(μ, ν) ≤ √C · tvDist μ ν` for finite measures
  with `Φ` a.e. strongly measurable and `k x x ≤ C` a.e. for both.
* `Matrix.PosSemidef.mmd_le`: the three bounds together, for finite measures of the same total
  mass on a pseudometric space and `Φ` integrable for both. The Lipschitz condition is
  `‖Φ x - Φ y‖ ≤ L * dist x y`.

## References

* B. K. Sriperumbudur, K. Fukumizu, A. Gretton, B. Schölkopf and G. R. G. Lanckriet, *On the
  empirical estimation of integral probability metrics*, Electron. J. Stat. 6 (2012), 1550--1599.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace Matrix.PosSemidef

variable {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}

/-- For a coupling `π` of `μ` and `ν` and a feature map integrable for both, the difference of the
mean embeddings is the integral of `Φ x - Φ y` against `π`. -/
theorem kernelMeanEmbedding_sub_eq_integral (hk : Matrix.PosSemidef k) {μ ν : Measure X}
    {π : Measure (X × X)} (hπ : TauCeti.IsCoupling π μ ν)
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν) :
    hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν =
      ∫ z, (hk.kolmogorovFeature z.1 - hk.kolmogorovFeature z.2) ∂π := by
  rw [integral_sub (hπ.integrable_comp_fst hμ) (hπ.integrable_comp_snd hν),
    hπ.integral_comp_fst hμ.aestronglyMeasurable, hπ.integral_comp_snd hν.aestronglyMeasurable,
    kernelMeanEmbedding_def, kernelMeanEmbedding_def]

/-- **The MMD is bounded by coupling costs.** For every coupling `π` of `μ` and `ν` and a feature
map integrable for both, `MMD(μ, ν) ≤ ∫ ‖Φ x - Φ y‖ dπ(x, y)`. -/
theorem mmd_le_integral_norm_sub (hk : Matrix.PosSemidef k) {μ ν : Measure X}
    {π : Measure (X × X)} (hπ : TauCeti.IsCoupling π μ ν)
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν) :
    hk.mmd μ ν ≤ ∫ z, ‖hk.kolmogorovFeature z.1 - hk.kolmogorovFeature z.2‖ ∂π := by
  rw [mmd_def, hk.kernelMeanEmbedding_sub_eq_integral hπ hμ hν]
  exact norm_integral_le_integral_norm _

/-- **The MMD is bounded by the Wasserstein distance.** If the feature map is `L`-Lipschitz and
integrable for two measures of the same total mass, then `MMD(μ, ν) ≤ L W₁(μ, ν)` in `ℝ≥0∞`. When
`L ≠ 0` and no coupling exists the right side is `∞`. -/
theorem ofReal_mmd_le_mul_wassersteinEDist [PseudoEMetricSpace X] (hk : Matrix.PosSemidef k)
    {μ ν : Measure X} (hμν : μ Set.univ = ν Set.univ) (hμ : Integrable hk.kolmogorovFeature μ)
    (hν : Integrable hk.kolmogorovFeature ν) {L : ℝ≥0}
    (hL : LipschitzWith L hk.kolmogorovFeature) :
    ENNReal.ofReal (hk.mmd μ ν) ≤ L * TauCeti.wassersteinEDist 1 μ ν := by
  rcases eq_or_ne L 0 with rfl | hL₀
  · -- A `0`-Lipschitz feature map is constant, and two measures of equal mass embed alike.
    obtain ⟨c, hΦ⟩ := Function.isConst_iff_exists_eq_const.mp ((LipschitzWith.zero_iff _).mp hL)
    have h0 : hk.mmd μ ν = 0 := by
      rw [mmd_def, kernelMeanEmbedding_def, kernelMeanEmbedding_def, hΦ]
      simp [Function.const_apply, Measure.real, hμν]
    simp [h0]
  have hL₀' : (L : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hL₀
  -- For every coupling, the MMD is at most `L` times its `L¹` transport cost.
  have hπ : ∀ π, TauCeti.IsCoupling π μ ν →
      ENNReal.ofReal (hk.mmd μ ν) ≤ L * eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π := by
    intro π hπ
    refine le_trans ?_ (mul_le_mul_right (lintegral_eNorm_le_eLpNorm_one
      (μ := π) (f := fun z : X × X ↦ edist z.1 z.2)) (L : ℝ≥0∞))
    rw [mmd_def, hk.kernelMeanEmbedding_sub_eq_integral hπ hμ hν, ofReal_norm,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z ↦ ?_)
    rw [← eDist_eq_eNorm_sub, eNorm_eq_self]
    exact hL.edist_le_mul z.1 z.2
  rw [← ENNReal.mul_div_cancel hL₀' ENNReal.coe_ne_top (b := ENNReal.ofReal (hk.mmd μ ν))]
  gcongr
  exact TauCeti.le_wassersteinEDist fun π hπ' ↦ ENNReal.div_le_of_le_mul' (hπ π hπ')

/-- **The MMD is bounded by total variation.** For finite measures `μ`, `ν`, a feature map almost
everywhere strongly measurable for both, and a kernel with `k x x ≤ C` almost everywhere for both,
`MMD(μ, ν) ≤ √C · tvDist μ ν`. -/
theorem mmd_le_sqrt_mul_tvDist (hk : Matrix.PosSemidef k) {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : AEStronglyMeasurable hk.kolmogorovFeature μ)
    (hν : AEStronglyMeasurable hk.kolmogorovFeature ν) {C : ℝ} (hCμ : ∀ᵐ x ∂μ, k x x ≤ C)
    (hCν : ∀ᵐ x ∂ν, k x x ≤ C) :
    hk.mmd μ ν ≤ √C * tvDist μ ν := by
  have hle : ∀ x, k x x ≤ C → ‖hk.kolmogorovFeature x‖ ≤ √C := fun x hx ↦ by
    rw [hk.norm_kolmogorovFeature, RCLike.re_to_real]
    exact Real.sqrt_le_sqrt hx
  rw [mmd_def, kernelMeanEmbedding_def, kernelMeanEmbedding_def]
  exact norm_integral_sub_integral_le_mul_tvDist hμ hν (hCμ.mono hle) (hCν.mono hle)

/-- **The MMD against coupling costs, `W₁` and total variation.** For two finite measures of the
same total mass on a pseudometric space, for example two probability measures, and a feature map
integrable for both: the MMD is at most the transport cost `∫ ‖Φ x - Φ y‖ dπ` of every coupling `π`;
it is at most `L W₁(μ, ν)` when `‖Φ x - Φ y‖ ≤ L d(x, y)`; and it is at most `√C · tvDist μ ν`
when `k x x ≤ C`. -/
theorem mmd_le [PseudoMetricSpace X] (hk : Matrix.PosSemidef k) {μ ν : Measure X}
    [IsFiniteMeasure μ] (hμν : μ Set.univ = ν Set.univ) (hμ : Integrable hk.kolmogorovFeature μ)
    (hν : Integrable hk.kolmogorovFeature ν) :
    (∀ π : Measure (X × X), TauCeti.IsCoupling π μ ν →
      hk.mmd μ ν ≤ ∫ z, ‖hk.kolmogorovFeature z.1 - hk.kolmogorovFeature z.2‖ ∂π) ∧
    (∀ L : ℝ≥0, (∀ x y, ‖hk.kolmogorovFeature x - hk.kolmogorovFeature y‖ ≤ L * dist x y) →
      ENNReal.ofReal (hk.mmd μ ν) ≤ L * TauCeti.wassersteinEDist 1 μ ν) ∧
    (∀ C : ℝ, (∀ x, k x x ≤ C) → hk.mmd μ ν ≤ √C * tvDist μ ν) := by
  have : IsFiniteMeasure ν := ⟨hμν ▸ measure_lt_top μ Set.univ⟩
  exact ⟨fun _ hπ ↦ hk.mmd_le_integral_norm_sub hπ hμ hν,
    fun _ hL ↦ hk.ofReal_mmd_le_mul_wassersteinEDist hμν hμ hν
      (.of_dist_le_mul fun x y ↦ by simpa only [dist_eq_norm] using hL x y),
    fun _ hC ↦ hk.mmd_le_sqrt_mul_tvDist hμ.aestronglyMeasurable hν.aestronglyMeasurable
      (.of_forall hC) (.of_forall hC)⟩

end Matrix.PosSemidef
