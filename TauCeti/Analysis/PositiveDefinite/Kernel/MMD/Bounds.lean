/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.Analysis.PositiveDefinite.Kernel.Gaussian
public import TauCeti.Analysis.PositiveDefinite.Kernel.MaximumMeanDiscrepancy
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral

/-!
# Upper bounds on the maximum mean discrepancy

Let `k` be a positive-definite kernel on `X` with canonical feature map `Φ`. The maximum mean
discrepancy `MMD(μ, ν) = ‖∫ Φ dμ - ∫ Φ dν‖` is bounded by three classical distances of measures:

* the cost `∫ ‖Φ x - Φ y‖ dπ(x, y)` of every coupling `π` of `μ` and `ν`, since
  `∫ Φ dμ - ∫ Φ dν = ∫ (Φ x - Φ y) dπ`;
* the `1`-Wasserstein distance, `MMD(μ, ν) ≤ L W₁(μ, ν)`, when `Φ` is `L`-Lipschitz;
* the total variation distance, `MMD(μ, ν) ≤ √C tvDist μ ν`, when `k x x ≤ C`.

So a bound for a sampler in `W₁` or in total variation is a bound for the discrepancy that is
estimated from samples. The feature map of the Gaussian kernel `exp (-‖x - y‖² / (2σ²))` is
`|σ|⁻¹`-Lipschitz, since `‖Φ x - Φ y‖² = 2 - 2 exp (-‖x - y‖² / (2σ²)) ≤ ‖x - y‖² / σ²`.

The bounds in `ℝ≥0∞` need no integrability, only measurability of `Φ`: if the cost of a
coupling is finite, then `Φ` is integrable for both marginals or for neither, and in the second
case both mean embeddings are `0`.

## Main results

* `Matrix.PosSemidef.mmd_le_integral_norm_sub`: the bound by the cost of a coupling.
* `Matrix.PosSemidef.ofReal_mmd_le_lintegral_eNorm_sub`: the same bound in `ℝ≥0∞`.
* `Matrix.PosSemidef.ofReal_mmd_le_mul_wassersteinEDist`: the bound by the `1`-Wasserstein distance.
* `Matrix.PosSemidef.mmd_le_sqrt_mul_tvDist`: the bound by the total variation distance.
* `Matrix.PosSemidef.lipschitzWith_kolmogorovFeature`: a criterion on the kernel for a Lipschitz
  feature map.
* `TauCeti.lipschitzWith_kolmogorovFeature_exp_neg_mul_sq_norm` and
  `TauCeti.lipschitzWith_kolmogorovFeature_gaussianKernel`: the feature maps of Gaussian kernels
  are Lipschitz.
* `TauCeti.ofReal_mmd_gaussianKernel_le`: `MMD(μ, ν) ≤ |σ|⁻¹ W₁(μ, ν)` for the Gaussian kernel.

## References

* B. K. Sriperumbudur, K. Fukumizu, A. Gretton, B. Schölkopf and G. R. G. Lanckriet, *On the
  empirical estimation of integral probability metrics*, Electron. J. Stat. 6 (2012), 1550--1599.
* B. K. Sriperumbudur, A. Gretton, K. Fukumizu, B. Schölkopf and G. R. G. Lanckriet, *Hilbert
  space embeddings and metrics on probability measures*, J. Mach. Learn. Res. 11 (2010),
  1517--1561, Theorem 21.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Matrix.PosSemidef

variable {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {μ ν : Measure X}

/-! ### Couplings -/

/-- **The MMD is at most the cost of every coupling** for the distance `‖Φ x - Φ y‖` of the
feature vectors, if the feature map `Φ` is integrable for both measures. -/
theorem mmd_le_integral_norm_sub (hk : Matrix.PosSemidef k)
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν)
    {π : Measure (X × X)} (hπ : TauCeti.IsCoupling π μ ν) :
    hk.mmd μ ν ≤ ∫ z, ‖hk.kolmogorovFeature z.1 - hk.kolmogorovFeature z.2‖ ∂π := by
  rw [mmd_def, kernelMeanEmbedding_def, kernelMeanEmbedding_def,
    ← hπ.integral_comp_fst hμ.aestronglyMeasurable, ← hπ.integral_comp_snd hν.aestronglyMeasurable,
    ← integral_sub (hπ.integrable_comp_fst hμ) (hπ.integrable_comp_snd hν)]
  exact norm_integral_le_integral_norm _

/-- **The MMD is at most the cost of every coupling**, in `ℝ≥0∞`. The feature map need only be a.e.
strongly measurable: if it is integrable for one marginal only, the cost is infinite. -/
theorem ofReal_mmd_le_lintegral_eNorm_sub (hk : Matrix.PosSemidef k)
    (hμ : AEStronglyMeasurable hk.kolmogorovFeature μ)
    (hν : AEStronglyMeasurable hk.kolmogorovFeature ν)
    {π : Measure (X × X)} (hπ : TauCeti.IsCoupling π μ ν) :
    ENNReal.ofReal (hk.mmd μ ν) ≤
      ∫⁻ z, ‖hk.kolmogorovFeature z.1 - hk.kolmogorovFeature z.2‖ₑ ∂π := by
  have hf := hμ.comp_measurePreserving hπ.measurePreserving_fst
  have hg := hν.comp_measurePreserving hπ.measurePreserving_snd
  rcases eq_or_ne (∫⁻ z, ‖hk.kolmogorovFeature z.1 - hk.kolmogorovFeature z.2‖ₑ ∂π) ∞ with h | h
  · simp [h]
  -- The difference is integrable, so the two feature maps are integrable together.
  have hd : Integrable (hk.kolmogorovFeature ∘ Prod.fst - hk.kolmogorovFeature ∘ Prod.snd) π :=
    ⟨hf.sub hg, h.lt_top⟩
  have hiff : Integrable hk.kolmogorovFeature μ ↔ Integrable hk.kolmogorovFeature ν := by
    rw [← hπ.measurePreserving_fst.integrable_comp hμ,
      ← hπ.measurePreserving_snd.integrable_comp hν]
    exact ⟨fun hi ↦ by simpa using hi.sub hd, fun hi ↦ by simpa using hd.add hi⟩
  by_cases hi : Integrable hk.kolmogorovFeature μ
  · refine (ENNReal.ofReal_le_ofReal
      (hk.mmd_le_integral_norm_sub hi (hiff.mp hi) hπ)).trans_eq ?_
    exact ofReal_integral_norm_eq_lintegral_eNorm hd
  · simp [mmd_def, kernelMeanEmbedding_def, integral_undef hi, integral_undef (hiff.not.mp hi)]

/-! ### The Wasserstein distance -/

/-- The feature map of a kernel is `L`-Lipschitz if
`k x x - 2 k x y + k y y ≤ (L d(x, y))²` for all `x` and `y`. -/
theorem lipschitzWith_kolmogorovFeature {α : Type*} [PseudoMetricSpace α] {k : α → α → ℝ}
    (hk : Matrix.PosSemidef k) {L : ℝ≥0}
    (h : ∀ x y, k x x - 2 * k x y + k y y ≤ (L * dist x y) ^ 2) :
    LipschitzWith L hk.kolmogorovFeature := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ le_of_sq_le_sq ?_ (by positivity)
  rw [dist_eq_norm, hk.norm_kolmogorovFeature_sub_sq]
  exact h x y

/-- **The MMD of a Lipschitz feature map is bounded by the `1`-Wasserstein distance**: if
`‖Φ x - Φ y‖ ≤ L d(x, y)`, then `MMD(μ, ν) ≤ L W₁(μ, ν)` for measures of the same mass, finite or
not. The feature map need only be a.e. strongly measurable, not integrable. -/
theorem ofReal_mmd_le_mul_wassersteinEDist [PseudoEMetricSpace X]
    (hk : Matrix.PosSemidef k) (h : μ Set.univ = ν Set.univ)
    (hμ : AEStronglyMeasurable hk.kolmogorovFeature μ)
    (hν : AEStronglyMeasurable hk.kolmogorovFeature ν) {L : ℝ≥0}
    (hL : LipschitzWith L hk.kolmogorovFeature) :
    ENNReal.ofReal (hk.mmd μ ν) ≤ L * TauCeti.wassersteinEDist 1 μ ν := by
  have key (π : Measure (X × X)) (hπ : TauCeti.IsCoupling π μ ν) : ENNReal.ofReal (hk.mmd μ ν) ≤
      L * eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π := by
    calc ENNReal.ofReal (hk.mmd μ ν)
        ≤ ∫⁻ z, ‖hk.kolmogorovFeature z.1 - hk.kolmogorovFeature z.2‖ₑ ∂π :=
          hk.ofReal_mmd_le_lintegral_eNorm_sub hμ hν hπ
      _ ≤ ∫⁻ z, L * edist z.1 z.2 ∂π := lintegral_mono fun z ↦ by
          simpa only [eDist_eq_eNorm_sub] using hL z.1 z.2
      _ = L * ∫⁻ z, ‖edist z.1 z.2‖ₑ ∂π := by
          simp only [eNorm_eq_self]
          exact lintegral_const_mul' _ _ ENNReal.coe_ne_top
      _ ≤ _ := by
          gcongr
          exact lintegral_eNorm_le_eLpNorm_one
  rcases eq_or_ne L 0 with rfl | hL0
  · -- The feature map is constant, so equal masses give equal embeddings.
    have hc (x y : X) : hk.kolmogorovFeature x = hk.kolmogorovFeature y := by
      simpa using hL x y
    rcases isEmpty_or_nonempty X with hX | ⟨⟨a⟩⟩
    · simp [Measure.eq_zero_of_isEmpty]
    · simp [mmd_def, kernelMeanEmbedding_def, hc _ a, Measure.real, h]
  rw [mul_comm, ← ENNReal.div_le_iff (by simpa using hL0) ENNReal.coe_ne_top]
  refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
  rw [ENNReal.div_le_iff (by simpa using hL0) ENNReal.coe_ne_top, mul_comm]
  exact key π hπ

/-! ### The total variation distance -/

/-- **The MMD of a bounded kernel is bounded by the total variation distance**: if `k x x ≤ C`
almost everywhere for two finite measures and the feature map is a.e. strongly measurable, then
`MMD(μ, ν) ≤ √C * tvDist μ ν`. -/
theorem mmd_le_sqrt_mul_tvDist [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hk : Matrix.PosSemidef k)
    (hμ : AEStronglyMeasurable hk.kolmogorovFeature μ)
    (hν : AEStronglyMeasurable hk.kolmogorovFeature ν) {C : ℝ}
    (hCμ : ∀ᵐ x ∂μ, k x x ≤ C) (hCν : ∀ᵐ x ∂ν, k x x ≤ C) :
    hk.mmd μ ν ≤ √C * tvDist μ ν := by
  have h (x : X) (hx : k x x ≤ C) : ‖hk.kolmogorovFeature x‖ ≤ √C := by
    rw [hk.norm_kolmogorovFeature]
    exact Real.sqrt_le_sqrt hx
  rw [mmd_def, kernelMeanEmbedding_def, kernelMeanEmbedding_def]
  exact norm_integral_sub_integral_le_mul_tvDist hμ hν (hCμ.mono h) (hCν.mono h)

end Matrix.PosSemidef

namespace TauCeti

/-! ### Gaussian kernels -/

section Gaussian

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {c : ℝ}

/-- The feature map of the Gaussian kernel `exp (-c ‖x - y‖²)`, `0 ≤ c`, is `√(2c)`-Lipschitz. -/
theorem lipschitzWith_kolmogorovFeature_exp_neg_mul_sq_norm (hc : 0 ≤ c) :
    LipschitzWith (√(2 * c)).toNNReal
      (posSemidef_exp_neg_mul_sq_norm (V := E) hc).kolmogorovFeature := by
  refine Matrix.PosSemidef.lipschitzWith_kolmogorovFeature _ fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm, mul_pow,
    Real.sq_sqrt (by positivity)]
  have h := Real.add_one_le_exp (-(c * ‖x - y‖ ^ 2))
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    neg_zero, Real.exp_zero]
  linarith

variable {d : ℕ}

/-- The feature map of the Gaussian kernel `exp (-‖x - y‖² / (2σ²))` is `|σ|⁻¹`-Lipschitz. At
`σ = 0` the kernel is the constant `1` and the constant is `0`. -/
theorem lipschitzWith_kolmogorovFeature_gaussianKernel (σ : ℝ) :
    LipschitzWith ‖σ‖₊⁻¹ (posSemidef_gaussianKernel (d := d) σ).kolmogorovFeature := by
  refine Matrix.PosSemidef.lipschitzWith_kolmogorovFeature _ fun x y ↦ ?_
  rw [NNReal.coe_inv, coe_nnNorm, Real.norm_eq_abs, dist_eq_norm, mul_pow, inv_pow, sq_abs,
    gaussianKernel_self, gaussianKernel_self, gaussianKernel_eq_exp_neg_mul, mul_inv]
  have h := Real.add_one_le_exp (-(2⁻¹ * (σ ^ 2)⁻¹ * ‖x - y‖ ^ 2))
  linarith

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
