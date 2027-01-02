/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.Gaussian
public import TauCeti.Analysis.PositiveDefinite.Kernel.MaximumMeanDiscrepancy
public import TauCeti.MeasureTheory.Measure.TotalVariation.Integral
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# The maximum mean discrepancy against transport costs and total variation

Let `k` be a real positive-definite kernel with canonical feature map `Φ = hk.kolmogorovFeature`
and kernel mean embedding `m μ = ∫ Φ dμ`. This file bounds the maximum mean discrepancy
`MMD(μ, ν) = ‖m μ - m ν‖` using coupling costs, Wasserstein distance and total variation.

* **Couplings.** If `π` couples `μ` and `ν` and `Φ` is integrable for both, then
  `m μ - m ν = ∫ (Φ x - Φ y) dπ(x, y)`, hence `MMD(μ, ν) ≤ ∫ ‖Φ x - Φ y‖ dπ(x, y)`.
  In `ℝ≥0∞` this bound needs only that `Φ` is a.e. strongly measurable for both: if the cost is
  finite, then `Φ` is integrable for both measures or for neither, and in the second case both mean
  embeddings are `0`.
* **Wasserstein distance.** If `μ` and `ν` have equal mass and `Φ` is `L`-Lipschitz and
  a.e. strongly measurable for both measures, then
  `MMD(μ, ν) ≤ L W₁(μ, ν)`, with `W₁ = TauCeti.wassersteinEDist 1` (an inequality in `ℝ≥0∞`).
* **Total variation.** If `μ` and `ν` are finite, `Φ` is a.e. strongly measurable for both,
  and `k x x ≤ C` almost everywhere for both, then
  `MMD(μ, ν) ≤ √C · tvDist μ ν`, where Mathlib's `tvDist` is the total mass of `|μ - ν|`.

## Main results

Under the respective hypotheses above, we prove the following results.

* `Matrix.PosSemidef.kernelMeanEmbedding_sub_eq_integral`: `m μ - m ν = ∫ (Φ x - Φ y) dπ`.
* `Matrix.PosSemidef.mmd_le_integral_norm_sub`: the MMD is at most the transport cost
  `∫ ‖Φ x - Φ y‖ dπ` of every coupling.
* `Matrix.PosSemidef.ofReal_mmd_le_lintegral_eNorm_sub`: the same bound in `ℝ≥0∞`.
* `Matrix.PosSemidef.ofReal_mmd_le_mul_wassersteinEDist`: `MMD(μ, ν) ≤ L W₁(μ, ν)` for an
  `L`-Lipschitz feature map a.e. strongly measurable for both measures of equal mass.
* `Matrix.PosSemidef.mmd_le_sqrt_mul_tvDist`: `MMD(μ, ν) ≤ √C · tvDist μ ν` for finite measures
  with `Φ` a.e. strongly measurable and `k x x ≤ C` a.e. for both.
* `Matrix.PosSemidef.mmd_le`: the three bounds together, for finite measures of the same total
  mass on a pseudometric space and `Φ` integrable for both. The Lipschitz condition is
  `‖Φ x - Φ y‖ ≤ L * dist x y`.
* `TauCeti.ofReal_mmd_gaussianKernel_le`: `MMD(μ, ν) ≤ |σ|⁻¹ W₁(μ, ν)` for the Gaussian kernel and
  measures of the same mass.

## References

* B. K. Sriperumbudur, K. Fukumizu, A. Gretton, B. Schölkopf and G. R. G. Lanckriet, *On the
  empirical estimation of integral probability metrics*, Electron. J. Stat. 6 (2012), 1550--1599.
* B. K. Sriperumbudur, A. Gretton, K. Fukumizu, B. Schölkopf and G. R. G. Lanckriet, *Hilbert
  space embeddings and metrics on probability measures*, J. Mach. Learn. Res. 11 (2010),
  1517--1561, Theorem 21.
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
  rw [kernelMeanEmbedding_def, kernelMeanEmbedding_def]
  exact hπ.integral_sub_integral_eq hμ hν

/-- **The MMD is bounded by coupling costs.** For every coupling `π` of `μ` and `ν` and a feature
map integrable for both, `MMD(μ, ν) ≤ ∫ ‖Φ x - Φ y‖ dπ(x, y)`. -/
theorem mmd_le_integral_norm_sub (hk : Matrix.PosSemidef k) {μ ν : Measure X}
    {π : Measure (X × X)} (hπ : TauCeti.IsCoupling π μ ν)
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν) :
    hk.mmd μ ν ≤ ∫ z, ‖hk.kolmogorovFeature z.1 - hk.kolmogorovFeature z.2‖ ∂π := by
  rw [mmd_def, hk.kernelMeanEmbedding_sub_eq_integral hπ hμ hν]
  exact norm_integral_le_integral_norm _

/-- **The MMD is bounded by coupling costs**, in `ℝ≥0∞`. The feature map need only be a.e. strongly
measurable: if it is integrable for one marginal only, the cost is infinite. -/
theorem ofReal_mmd_le_lintegral_eNorm_sub (hk : Matrix.PosSemidef k) {μ ν : Measure X}
    {π : Measure (X × X)} (hπ : TauCeti.IsCoupling π μ ν)
    (hμ : AEStronglyMeasurable hk.kolmogorovFeature μ)
    (hν : AEStronglyMeasurable hk.kolmogorovFeature ν) :
    ENNReal.ofReal (hk.mmd μ ν) ≤
      ∫⁻ z, ‖hk.kolmogorovFeature z.1 - hk.kolmogorovFeature z.2‖ₑ ∂π := by
  rw [mmd_def, kernelMeanEmbedding_def, kernelMeanEmbedding_def, ← hπ.integral_comp_fst hμ,
    ← hπ.integral_comp_snd hν, ofReal_norm]
  exact TauCeti.MeasureTheory.enorm_integral_sub_integral_le_lintegral_enorm_sub
    (hμ.comp_measurePreserving hπ.measurePreserving_fst)
    (hν.comp_measurePreserving hπ.measurePreserving_snd)

/-- **The MMD is bounded by the Wasserstein distance.** If the feature map is `L`-Lipschitz and
a.e. strongly measurable for two measures of the same total mass, finite or not, then
`MMD(μ, ν) ≤ L W₁(μ, ν)` in `ℝ≥0∞`. When `L ≠ 0` and no coupling exists the right side is `∞`. -/
theorem ofReal_mmd_le_mul_wassersteinEDist [PseudoEMetricSpace X] (hk : Matrix.PosSemidef k)
    {μ ν : Measure X} (hμν : μ Set.univ = ν Set.univ)
    (hμ : AEStronglyMeasurable hk.kolmogorovFeature μ)
    (hν : AEStronglyMeasurable hk.kolmogorovFeature ν) {L : ℝ≥0}
    (hL : LipschitzWith L hk.kolmogorovFeature) :
    ENNReal.ofReal (hk.mmd μ ν) ≤ L * TauCeti.wassersteinEDist 1 μ ν := by
  rw [mmd_def, kernelMeanEmbedding_def, kernelMeanEmbedding_def]
  exact hL.ofReal_norm_integral_sub_integral_le_mul_wassersteinEDist_one hμν hμ hν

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
    fun _ hL ↦ hk.ofReal_mmd_le_mul_wassersteinEDist hμν hμ.aestronglyMeasurable
      hν.aestronglyMeasurable (.of_dist_le_mul fun x y ↦ by simpa only [dist_eq_norm] using hL x y),
    fun _ hC ↦ hk.mmd_le_sqrt_mul_tvDist hμ.aestronglyMeasurable hν.aestronglyMeasurable
      (.of_forall hC) (.of_forall hC)⟩

end Matrix.PosSemidef

namespace TauCeti

/-! ### Gaussian kernels -/

section Gaussian

variable {d : ℕ}

/-- **The Gaussian MMD is bounded by the `1`-Wasserstein distance**:
`MMD(μ, ν) ≤ |σ|⁻¹ W₁(μ, ν)`, for Borel measures `μ` and `ν` of the same mass on `ℝᵈ`. -/
theorem ofReal_mmd_gaussianKernel_le (σ : ℝ) {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (h : μ Set.univ = ν Set.univ) :
    ENNReal.ofReal ((posSemidef_gaussianKernel σ).mmd μ ν) ≤
      (‖σ‖₊⁻¹ : ℝ≥0) * wassersteinEDist 1 μ ν := by
  have hL := lipschitzWith_kolmogorovFeature_gaussianKernel (d := d) σ
  exact (posSemidef_gaussianKernel σ).ofReal_mmd_le_mul_wassersteinEDist h
    hL.continuous.aestronglyMeasurable hL.continuous.aestronglyMeasurable hL

end Gaussian

end TauCeti
