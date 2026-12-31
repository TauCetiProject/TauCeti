/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.Gaussian
public import TauCeti.Analysis.PositiveDefinite.Kernel.MaximumMeanDiscrepancy
import TauCeti.Analysis.Bochner.CharFun.CompactSupport
import TauCeti.Analysis.Bochner.CharFun.Energy
import TauCeti.Analysis.Bochner.CharFun.PositiveDefinite
import TauCeti.MeasureTheory.Covering.Vitali
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.CramerWold
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Map
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.NegInvariant
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.WithDensity

/-!
# Characteristic kernels and the spectral form of the maximum mean discrepancy

A positive-definite kernel is characteristic if its mean embedding is injective on the probability
measures with integrable feature map, so that the maximum mean discrepancy (MMD) vanishes only
between equal laws among them. Let
`k (x, y) = ∫ exp (i ⟪q, x - y⟫) dΛ(q)` for a finite measure `Λ`, the spectral measure of `k`; by
Bochner's theorem these are the continuous translation-invariant kernels on a finite-dimensional
space. Fubini's theorem gives

`MMD(μ, ν)² = ∫ ‖φ_μ(q) - φ_ν(q)‖² dΛ(q)`

for the characteristic functions `φ_μ` and `φ_ν`, and on a nonzero
finite-dimensional real inner product space `k` is characteristic exactly when `Λ` charges every
nonempty open set.

If `Λ` charges every nonempty open set and the MMD is `0`, the continuous functions `φ_μ` and `φ_ν`
agree everywhere. Conversely let `Λ` miss a ball around `q₀ ≠ 0`. The normalized autocorrelation
of a bump function is the characteristic function `φ` of a law `P`, and `φ` vanishes off a small
ball around `0`. The law `(1 + cos ⟪x, q₀⟫) P(dx)` has the characteristic function
`φ(t) + (φ(t + q₀) + φ(t - q₀)) / 2`. It differs from `φ` only near `q₀` and `-q₀`, where `Λ`
vanishes, as `Λ` is symmetric.

## Main definitions

* `Matrix.PosSemidef.IsCharacteristic`: characteristic kernels.

## Main results

* `Matrix.PosSemidef.mmd_sq_eq_integral_charFun`: the spectral form of the MMD.
* `Matrix.PosSemidef.kernelMeanEmbedding_inj_of_isOpenPosMeasure`: injectivity of the mean
  embedding on finite measures, if the spectral measure charges every nonempty open set.
* `Matrix.PosSemidef.isCharacteristic_iff_isOpenPosMeasure`: the Fourier criterion.
* `Matrix.PosSemidef.isCharacteristic_of_isUniversalKernel` and
  `TauCeti.isCharacteristic_exp_neg_mul_sq_norm`: universal kernels on compact spaces whose
  closed sets have outer approximations (`HasOuterApproxClosed`), for instance on compact metrizable
  spaces, and the Gaussian kernels `exp (-c ‖x - y‖²)` with `c > 0` are characteristic.

## References

* B. K. Sriperumbudur, A. Gretton, K. Fukumizu, B. Schölkopf and G. R. G. Lanckriet, *Hilbert
  space embeddings and metrics on probability measures*, J. Mach. Learn. Res. 11 (2010),
  1517--1561, Corollary 4 and Theorem 9.
-/

public section

open Complex Filter MeasureTheory
open scoped RealInnerProductSpace

namespace Matrix.PosSemidef

/-- A positive-definite kernel is **characteristic** if a probability measure with integrable
feature map is determined by its mean embedding. -/
def IsCharacteristic {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) : Prop :=
  ∀ ⦃μ ν : Measure X⦄, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    Integrable hk.kolmogorovFeature μ → Integrable hk.kolmogorovFeature ν →
    hk.kernelMeanEmbedding μ = hk.kernelMeanEmbedding ν → μ = ν

section Basic

variable {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}

/-- The defining property of a characteristic kernel. -/
theorem isCharacteristic_iff (hk : Matrix.PosSemidef k) :
    hk.IsCharacteristic ↔ ∀ ⦃μ ν : Measure X⦄, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      Integrable hk.kolmogorovFeature μ → Integrable hk.kolmogorovFeature ν →
      hk.kernelMeanEmbedding μ = hk.kernelMeanEmbedding ν → μ = ν :=
  Iff.rfl

/-- The MMD of a characteristic kernel vanishes only between equal laws, among the probability
measures with integrable feature map. -/
theorem IsCharacteristic.mmd_eq_zero_iff {hk : Matrix.PosSemidef k} (h : hk.IsCharacteristic)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν) :
    hk.mmd μ ν = 0 ↔ μ = ν := by
  rw [Matrix.PosSemidef.mmd_eq_zero_iff]
  exact ⟨h inferInstance inferInstance hμ hν, fun h ↦ h ▸ rfl⟩

/-- A universal kernel is characteristic on a compact space whose closed sets have outer
approximations by continuous functions (`HasOuterApproxClosed`), for instance on a compact
metrizable space. -/
theorem isCharacteristic_of_isUniversalKernel [TopologicalSpace X] [CompactSpace X]
    [BorelSpace X] [HasOuterApproxClosed X] (hk : Matrix.PosSemidef k)
    (hku : TauCeti.IsUniversalKernel k) : hk.IsCharacteristic :=
  fun _ _ _ _ hμ hν h ↦ hku.ext_of_forall_integral_eq fun x ↦ by
    rw [← hk.inner_kolmogorovFeature_kernelMeanEmbedding hμ, h,
      hk.inner_kolmogorovFeature_kernelMeanEmbedding hν]

end Basic

section Spectral

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [SecondCountableTopology E] {μ ν Λ : Measure E} {k : E → E → ℝ}

/-- The feature map of a kernel with spectral measure `Λ` is integrable for every finite
measure. -/
theorem integrable_kolmogorovFeature_of_charFun [OpensMeasurableSpace E]
    (hk : Matrix.PosSemidef k)
    (hΛ : ∀ x y, (k x y : ℂ) = charFun Λ (x - y)) (μ : Measure E) [IsFiniteMeasure μ] :
    Integrable hk.kolmogorovFeature μ :=
  hk.integrable_kolmogorovFeature_of_le (TauCeti.continuous_uncurry_of_charFun hΛ)
    (C := Λ.real Set.univ) (fun x ↦ le_of_eq (by
      have := hΛ x x
      rw [sub_self, charFun_zero] at this
      exact_mod_cast this)) μ

/-- **The spectral form of the MMD**: `MMD(μ, ν)² = ∫ ‖φ_μ - φ_ν‖² dΛ` for the characteristic
functions and the spectral measure `Λ` of the kernel. -/
theorem mmd_sq_eq_integral_charFun [OpensMeasurableSpace E] [IsFiniteMeasure Λ]
    (hk : Matrix.PosSemidef k) (hΛ : ∀ x y, (k x y : ℂ) = charFun Λ (x - y))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hk.mmd μ ν ^ 2 = ∫ q, ‖charFun μ q - charFun ν q‖ ^ 2 ∂Λ := by
  have hi (α : Measure E) [IsFiniteMeasure α] := hk.integrable_kolmogorovFeature_of_charFun hΛ α
  have hkc := TauCeti.continuous_uncurry_of_charFun hΛ
  have hd (α β : Measure E) [IsFiniteMeasure α] [IsFiniteMeasure β] :
      ∫ z, charFun Λ (z.1 - z.2) ∂α.prod β = ((∫ y, ∫ x, k x y ∂α ∂β : ℝ) : ℂ) := by
    have hint : Integrable (Function.uncurry k) (α.prod β) := by
      refine (integrable_const (Λ.real Set.univ)).mono' hkc.aestronglyMeasurable
        (.of_forall fun z ↦ ?_)
      rw [Function.uncurry, ← Complex.norm_real, hΛ]
      exact norm_charFun_le _
    have h := integral_prod_symm _ hint
    simp only [Function.uncurry] at h
    rw [← h, ← integral_complex_ofReal]
    exact integral_congr_ae (.of_forall fun z ↦ (hΛ z.1 z.2).symm)
  have hswap : ∫ y, ∫ x, k x y ∂ν ∂μ = ∫ y, ∫ x, k x y ∂μ ∂ν := by
    rw [← inner_kernelMeanEmbedding hk (hi ν) (hi μ), real_inner_comm,
      inner_kernelMeanEmbedding hk (hi μ) (hi ν)]
  rw [mmd_def, hk.norm_kernelMeanEmbedding_sub_sq (hi μ) (hi ν), ← Complex.ofReal_inj,
    Measure.integral_norm_charFun_sub_sq, hd, hd, hd, hd, hswap]
  push_cast
  ring

end Spectral

section Separation

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {μ ν Λ : Measure E} [IsFiniteMeasure Λ] {k : E → E → ℝ}

/-- **A kernel whose spectral measure charges every nonempty open set separates finite
measures.** -/
theorem kernelMeanEmbedding_inj_of_isOpenPosMeasure [Λ.IsOpenPosMeasure]
    (hk : Matrix.PosSemidef k) (hΛ : ∀ x y, (k x y : ℂ) = charFun Λ (x - y)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : hk.kernelMeanEmbedding μ = hk.kernelMeanEmbedding ν ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  -- A finite measure that charges every nonempty open set lives on a second-countable space.
  have := TauCeti.secondCountableTopology_of_measure_ball_ne_top (μ := Λ)
    fun _ _ ↦ measure_ne_top Λ _
  have h0 : ∫ q, ‖charFun μ q - charFun ν q‖ ^ 2 ∂Λ = 0 := by
    rw [← hk.mmd_sq_eq_integral_charFun hΛ, hk.mmd_eq_zero_iff.mpr h, zero_pow two_ne_zero]
  have hc : Continuous fun q ↦ ‖charFun μ q - charFun ν q‖ ^ 2 :=
    ((TauCeti.continuous_charFun_of_opensMeasurableSpace.sub
      TauCeti.continuous_charFun_of_opensMeasurableSpace).norm.pow 2)
  have hz := (integral_eq_zero_iff_of_nonneg (fun q ↦ by positivity)
    (TauCeti.integrable_norm_charFun_sub_sq μ ν Λ)).mp h0
  have hz' := (hc.ae_eq_iff_eq Λ continuous_zero).mp hz
  refine Measure.ext_of_map_inner fun q ↦ Measure.ext_of_charFun (funext fun s ↦ ?_)
  rw [charFun_map_inner, charFun_map_inner]
  simpa [sub_eq_zero] using congrFun hz' (s • q)

/-- A kernel whose spectral measure charges every nonempty open set is characteristic. -/
theorem isCharacteristic_of_isOpenPosMeasure [Λ.IsOpenPosMeasure]
    (hk : Matrix.PosSemidef k) (hΛ : ∀ x y, (k x y : ℂ) = charFun Λ (x - y)) :
    hk.IsCharacteristic :=
  fun _ _ _ _ _ _ h ↦ (hk.kernelMeanEmbedding_inj_of_isOpenPosMeasure hΛ).mp h

end Separation

/-- **The Fourier criterion for characteristic kernels.** On a nonzero finite-dimensional space
a kernel with finite spectral measure `Λ` is characteristic exactly when `Λ` charges every
nonempty open set. -/
theorem isCharacteristic_iff_isOpenPosMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] {Λ : Measure E} [IsFiniteMeasure Λ] {k : E → E → ℝ} (hk : Matrix.PosSemidef k)
    (hΛ : ∀ x y, (k x y : ℂ) = charFun Λ (x - y)) :
    hk.IsCharacteristic ↔ Λ.IsOpenPosMeasure := by
  refine ⟨fun h ↦ ⟨fun U hU hne hU0 ↦ ?_⟩, fun h ↦ hk.isCharacteristic_of_isOpenPosMeasure hΛ⟩
  have := Module.punctured_nhds_neBot ℝ E 0
  obtain ⟨q₀, hqU, hq0⟩ := (dense_compl_singleton (0 : E)).inter_open_nonempty U hU hne
  obtain ⟨s, hs, hsU⟩ := Metric.isOpen_iff.mp hU q₀ hqU
  have hq0' : 0 < ‖q₀‖ := norm_pos_iff.mpr hq0
  obtain ⟨P, hP, hP0⟩ :=
    TauCeti.exists_isProbabilityMeasure_charFun_eq_zero (E := E) (lt_min hs hq0')
  let Q := P.withDensity fun x ↦ ENNReal.ofReal (1 + Real.cos ⟪x, q₀⟫)
  have hQ (t : E) : charFun Q t = charFun P t + (charFun P (t + q₀) + charFun P (t - q₀)) / 2 :=
    charFun_withDensity_one_add_cos P q₀ t
  -- The spectral measure is symmetric, so it does not charge `-U` either.
  have hΛneg : Λ.IsNegInvariant := isNegInvariant_iff_forall_charFun_im_eq_zero.mpr fun t ↦ by
    rw [← sub_zero t, ← hΛ, Complex.ofReal_im]
  have hneg : Λ (Neg.neg ⁻¹' U) = 0 := by rw [Measure.measure_preimage_neg, hU0]
  have hQP : IsProbabilityMeasure Q := by
    refine isProbabilityMeasure_iff_real.mpr ?_
    have h0 := hQ 0
    rw [charFun_zero, charFun_zero, zero_add, zero_sub, hP0 q₀ (min_le_right _ _),
      hP0 (-q₀) (by rw [norm_neg]; exact min_le_right _ _)] at h0
    simpa using h0
  have hQne : Q ≠ P := by
    intro he
    have h1 := hQ q₀
    rw [he, sub_self, charFun_zero, hP0 (q₀ + q₀) ?_] at h1
    · simp at h1
    · rw [← two_smul ℝ q₀, norm_smul]
      exact (min_le_right _ _).trans (by norm_num; linarith)
  refine hQne (h hQP hP (hk.integrable_kolmogorovFeature_of_charFun hΛ _)
    (hk.integrable_kolmogorovFeature_of_charFun hΛ _) (hk.mmd_eq_zero_iff.mp ?_))
  rw [← sq_eq_zero_iff, hk.mmd_sq_eq_integral_charFun hΛ]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hU0, measure_eq_zero_iff_ae_notMem.mp hneg]
    with q h1 h2
  have h3 : charFun P (q - q₀) = 0 := hP0 _ <| by
    by_contra! hc
    exact h1 (hsU (mem_ball_iff_norm.mpr (hc.trans_le (min_le_left _ _))))
  have h4 : charFun P (q + q₀) = 0 := hP0 _ <| by
    by_contra! hc
    refine h2 (hsU (mem_ball_iff_norm.mpr ?_))
    rw [← neg_add', norm_neg]
    exact hc.trans_le (min_le_left _ _)
  simp [hQ q, h3, h4]

end Matrix.PosSemidef

namespace TauCeti

/-- The Gaussian kernel `exp (-c ‖x - y‖²)`, `c > 0`, is characteristic on every second-countable
real inner product space. -/
theorem isCharacteristic_exp_neg_mul_sq_norm {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {c : ℝ}
    (hc : 0 < c) : (posSemidef_exp_neg_mul_sq_norm (V := E) hc.le).IsCharacteristic :=
  fun _ _ _ _ _ _ h ↦ (kernelMeanEmbedding_exp_neg_mul_sq_norm_inj hc).mp h

end TauCeti
