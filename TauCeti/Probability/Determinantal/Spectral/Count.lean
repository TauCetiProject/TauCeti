/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.GeneratingFunction
public import TauCeti.Probability.Determinantal.Restrict
public import TauCeti.Probability.Determinantal.SecondMoment
public import TauCeti.Probability.Determinantal.Spectral.Fredholm
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Probability.GeneratingFunction
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# The count of a determinantal point process on a window with a spectral form

Let `K` have a spectral form on a measurable window `W`: on a carrier of full measure in `W`,
`K x y = ∑ₖ λₖ φₖ(x) conj (φₖ(y))` with nonnegative summable eigenvalues `λₖ` and eigenfunctions
`φₖ` orthonormal in `L²(μ|W)` where `λₖ ≠ 0`. The spectral Fredholm determinant and
Hilbert–Schmidt identity give the law of the count `N(W)`
of a determinantal point process `N` with kernel `K` for a window `W` with compact closure.

## Main results

* `TauCeti.IsDeterminantal.integral_pow_count_eq_tprod`: the generating function
  `𝔼 z ^ N(W) = ∏ₖ (1 - (1 - z) λₖ)`, for every `z` in `𝕜`.
* `TauCeti.IsDeterminantal.eigenvalue_le_one`: every eigenvalue of a spectral form of the kernel
  of a determinantal point process on a window with compact closure is at most `1`.
* `TauCeti.IsDeterminantal.integral_real_pow_count_eq_tprod`,
  `TauCeti.IsDeterminantal.lintegral_count_eq_tsum`,
  `TauCeti.IsDeterminantal.variance_count_eq_tsum`,
  `TauCeti.IsDeterminantal.measureReal_count_eq_zero_eq_tprod`: the count has, for real `z`, the
  generating function `∏ₖ (1 - λₖ + λₖ z)` of a sum of independent Bernoulli variables with means
  `λₖ`, mean `∑ₖ λₖ`, variance `∑ₖ λₖ (1 - λₖ)` and void probability `∏ₖ (1 - λₖ)`.
* `TauCeti.IsDeterminantal.count_determinantal`: these five statements together.

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS University Lecture Series 51 (2009), Theorem 4.5.3 (p. 67).
* F. Lavancier, J. Møller and E. Rubak, *Determinantal point process models and statistical
  inference*, J. R. Stat. Soc. B 77 (2015), Theorem 2 and (2.10) (p. 859).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

namespace IsDeterminantal

variable {Ω S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  {P : Measure Ω} {N : Ω → PointMeasure S} {K : S → S → 𝕜} {μ : Measure S} {W : Set S}
  [SigmaFinite (μ.restrict W)]

/-- **The generating function of the count of a window with a spectral form**: for a
determinantal point process with kernel `K` and a spectral form of `K` on a measurable window `W`
with compact closure, `𝔼 z ^ N(W) = ∏ₖ (1 - (1 - z) λₖ)` for every `z`. -/
theorem integral_pow_count_eq_tprod (h : IsDeterminantal P N K μ) (hW : MeasurableSet W)
    (hWc : IsCompact (closure W)) (F : SpectralForm K μ W) (z : 𝕜) :
    ∫ ω, z ^ ((N ω).count W).toNat ∂P = ∏' k, (1 - (1 - z) * F.eigenvalue k) := by
  have hWW : (μ.restrict W).restrict W = μ.restrict W :=
    Measure.restrict_restrict_of_subset subset_rfl
  have := (h.restrict hW).integral_pow_count_eq_fredholmDet (F.isAEPSDKernel_restrict hW) hW hWc
    (by rw [hWW]; exact (F.lintegral_re_apply_self_lt_top hW).ne) z
  simp only [PointMeasure.count_restrict_self, hWW] at this
  rw [this, F.fredholmDet_mul_eq_tprod hW]

/-- **The generating function of the count of a window with a spectral form, real form**: for
every real `z`, `𝔼 z ^ N(W) = ∏ₖ (1 - λₖ + λₖ z)`, the generating function of a sum of
independent Bernoulli variables with means `λₖ` when every `λₖ` is at most `1`. -/
theorem integral_real_pow_count_eq_tprod (h : IsDeterminantal P N K μ) (hW : MeasurableSet W)
    (hWc : IsCompact (closure W)) (F : SpectralForm K μ W) (z : ℝ) :
    ∫ ω, z ^ ((N ω).count W).toNat ∂P = ∏' k, (1 - F.eigenvalue k + F.eigenvalue k * z) := by
  have hm : Multipliable fun k ↦ 1 - F.eigenvalue k + F.eigenvalue k * z :=
    (Real.multipliable_one_add_of_summable (F.summable_eigenvalue.mul_right (z - 1))).congr
      fun k ↦ by ring
  have hg : Continuous (RCLike.ofRealAm : ℝ →ₐ[ℝ] 𝕜) := by
    rw [RCLike.ofRealAm_coe]
    exact RCLike.continuous_ofReal
  have hmap := hm.map_tprod _ hg
  simp only [RCLike.ofRealAm_coe] at hmap
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [← integral_ofReal, hmap]
  push_cast
  rw [h.integral_pow_count_eq_tprod hW hWc F]
  exact tprod_congr fun k ↦ by ring

/-- **Eigenvalues of a determinantal kernel are at most one**: every eigenvalue of a spectral form
of the kernel of a determinantal point process on a measurable window with compact closure is at
most `1`. -/
theorem eigenvalue_le_one (h : IsDeterminantal P N K μ) (hW : MeasurableSet W)
    (hWc : IsCompact (closure W)) (F : SpectralForm K μ W) (k : ℕ) : F.eigenvalue k ≤ 1 := by
  by_contra! hk
  have := h.isProbabilityMeasure
  -- At `z = 1 - λₖ⁻¹ ∈ (0, 1)` the `k`-th factor of the generating function vanishes, while
  -- `𝔼 z ^ N(W) > 0`.
  set z : ℝ := 1 - (F.eigenvalue k)⁻¹
  have hz : 0 < z := sub_pos.2 (inv_lt_one_of_one_lt₀ hk)
  have h0 := h.integral_real_pow_count_eq_tprod hW hWc F z
  have hk0 : F.eigenvalue k ≠ 0 := (zero_lt_one.trans hk).ne'
  rw [tprod_of_exists_eq_zero ⟨k, by simp only [z, mul_sub, mul_one, mul_inv_cancel₀ hk0]; ring⟩]
    at h0
  have hm : Measurable fun ω ↦ ((N ω).count W).toNat :=
    (PointMeasure.measurable_comp_toNat_count hW id).comp h.measurable
  have hint := Probability.integrable_pow_of_abs_le_one (μ := P) hm.aemeasurable
    (t := z) (by rw [abs_of_pos hz]; exact sub_le_self _ (inv_nonneg.2 (zero_le_one.trans hk.le)))
  have hpos := (integral_pos_iff_support_of_nonneg (fun ω ↦ by positivity) hint).2
  simp only [Function.support, ne_eq, pow_eq_zero_iff', hz.ne', false_and, not_false_eq_true,
    ofPred_true, measure_univ, zero_lt_one, forall_const] at hpos
  exact hpos.ne' h0

/-- **The mean count of a window with a spectral form** is the sum of the eigenvalues. -/
theorem lintegral_count_eq_tsum (h : IsDeterminantal P N K μ) (hW : MeasurableSet W)
    (hWc : IsCompact (closure W)) (F : SpectralForm K μ W) :
    ∫⁻ ω, (((N ω).count W).toNat : ℝ≥0∞) ∂P = ∑' k, ENNReal.ofReal (F.eigenvalue k) := by
  have hWW : (μ.restrict W).restrict W = μ.restrict W :=
    Measure.restrict_restrict_of_subset subset_rfl
  have := (h.restrict hW).lintegral_count hW hWc
  simp only [PointMeasure.count_restrict_self, hWW] at this
  simp_rw [(N _).natCast_toNat_count hWc, this, F.lintegral_re_apply_self hW]

/-- **The variance of the count of a window with a spectral form** is `∑ₖ λₖ (1 - λₖ)`. -/
theorem variance_count_eq_tsum (h : IsDeterminantal P N K μ) (hW : MeasurableSet W)
    (hWc : IsCompact (closure W)) (F : SpectralForm K μ W) :
    variance (fun ω ↦ (((N ω).count W).toNat : ℝ)) P =
      ∑' k, F.eigenvalue k * (1 - F.eigenvalue k) := by
  have hWW : (μ.restrict W).restrict W = μ.restrict W :=
    Measure.restrict_restrict_of_subset subset_rfl
  have := (h.restrict hW).variance_count (F.isAEPSDKernel_restrict hW) hW hWc
    (by rw [IntegrableOn, hWW]; exact F.integrable_re_apply_self hW)
  simp only [PointMeasure.count_restrict_self, hWW] at this
  rw [this, F.setIntegral_re_apply_self hW, F.setIntegral_setIntegral_norm_sq hW,
    ← F.summable_eigenvalue.tsum_sub F.summable_eigenvalue.sq]
  exact tsum_congr fun k ↦ by ring

/-- **The void probability of a window with a spectral form** is `∏ₖ (1 - λₖ)`. -/
theorem measureReal_count_eq_zero_eq_tprod (h : IsDeterminantal P N K μ) (hW : MeasurableSet W)
    (hWc : IsCompact (closure W)) (F : SpectralForm K μ W) :
    P.real {ω | (N ω).count W = 0} = ∏' k, (1 - F.eigenvalue k) := by
  have hm : Measurable fun ω ↦ ((N ω).count W).toNat :=
    (PointMeasure.measurable_comp_toNat_count hW id).comp h.measurable
  have hpgf := h.integral_real_pow_count_eq_tprod hW hWc F 0
  rw [← Probability.pgf_def, ← Probability.pgf_map hm.aemeasurable, Probability.pgf_zero,
    map_measureReal_apply hm (measurableSet_singleton _)] at hpgf
  simpa only [preimage, mem_singleton_iff, ENat.toNat_eq_zero, ((N _).count_lt_top hWc).ne,
    or_false, mul_zero, add_zero] using hpgf

/-- **The count on a window has the law of a sum of independent Bernoulli variables**: for a
determinantal point process with kernel `K` and a spectral form of `K` on a measurable window `W`
with compact closure, every eigenvalue is at most `1`, and the count `N(W)` has generating
function `∏ₖ (1 - λₖ + λₖ z)` on `[0, 1]`, mean `∑ₖ λₖ`, variance `∑ₖ λₖ (1 - λₖ)` and void
probability `∏ₖ (1 - λₖ)`. -/
theorem count_determinantal (h : IsDeterminantal P N K μ) (hW : MeasurableSet W)
    (hWc : IsCompact (closure W)) (F : SpectralForm K μ W) :
    (∀ k, F.eigenvalue k ≤ 1) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, ∫ ω, z ^ ((N ω).count W).toNat ∂P =
        ∏' k, (1 - F.eigenvalue k + F.eigenvalue k * z)) ∧
      ∫⁻ ω, (((N ω).count W).toNat : ℝ≥0∞) ∂P = ∑' k, ENNReal.ofReal (F.eigenvalue k) ∧
      variance (fun ω ↦ (((N ω).count W).toNat : ℝ)) P =
        ∑' k, F.eigenvalue k * (1 - F.eigenvalue k) ∧
      (P {ω | (N ω).count W = 0}).toReal = ∏' k, (1 - F.eigenvalue k) :=
  ⟨h.eigenvalue_le_one hW hWc F, fun z _ ↦ h.integral_real_pow_count_eq_tprod hW hWc F z,
    h.lintegral_count_eq_tsum hW hWc F, h.variance_count_eq_tsum hW hWc F,
    by simpa only [measureReal_def] using h.measureReal_count_eq_zero_eq_tprod hW hWc F⟩

end IsDeterminantal

end TauCeti
