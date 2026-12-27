/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.Gaussian
public import TauCeti.Analysis.PositiveDefinite.Kernel.MaximumMeanDiscrepancy
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.Bochner.CharFun.Bochner
import TauCeti.Analysis.Bochner.CharFun.Energy
import TauCeti.Analysis.Bochner.CharFun.PositiveDefinite
import TauCeti.Analysis.PositiveDefinite.Function.Autocorrelation
import TauCeti.Analysis.PositiveDefinite.RealValued

/-!
# Characteristic kernels and the spectral form of the maximum mean discrepancy

A positive-definite kernel is characteristic if its mean embedding is injective on probability
measures, so that the maximum mean discrepancy (MMD) vanishes only between equal laws. Let
`k (x, y) = ∫ exp (i ⟪q, x - y⟫) dΛ(q)` for a finite measure `Λ`, the spectral measure of `k`; by
Bochner's theorem these are the continuous translation-invariant kernels on a finite-dimensional
space. Fubini's theorem gives

`MMD(μ, ν)² = ∫ ‖φ_μ(q) - φ_ν(q)‖² dΛ(q)`

for the characteristic functions `φ_μ` and `φ_ν`, and `k` is characteristic exactly when `Λ`
charges every nonempty open set.

If `Λ` charges every open set and the MMD is `0`, the continuous functions `φ_μ` and `φ_ν` agree
everywhere. Conversely let `Λ` miss a ball around `q₀ ≠ 0`. The normalized autocorrelation of a
bump function is the characteristic function `φ` of a law `P`, and `φ` vanishes off a small ball
around `0`. The law `(1 + cos ⟪x, q₀⟫) P(dx)` has the characteristic function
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
  `TauCeti.isCharacteristic_exp_neg_mul_sq_norm`: continuous universal kernels on compact spaces
  and the Gaussian kernels `exp (-c ‖x - y‖²)` with `c > 0` are characteristic.

## References

* B. K. Sriperumbudur, A. Gretton, K. Fukumizu, B. Schölkopf and G. R. G. Lanckriet, *Hilbert
  space embeddings and metrics on probability measures*, J. Mach. Learn. Res. 11 (2010),
  1517--1561, Corollary 4 and Theorem 9.
-/

public section

open Complex Filter MeasureTheory
open scoped ComplexConjugate Convolution RealInnerProductSpace

section Law

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- There is a probability measure whose characteristic function vanishes off a given ball around
`0`: by Bochner's theorem, the normalized autocorrelation of a bump function is a characteristic
function. -/
private theorem exists_isProbabilityMeasure_charFun_eq_zero [FiniteDimensional ℝ E] {r : ℝ}
    (hr : 0 < r) :
    ∃ P : Measure E, IsProbabilityMeasure P ∧ ∀ t, r ≤ ‖t‖ → charFun P t = 0 := by
  let f : ContDiffBump (0 : E) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hL : MemLp f 2 (volume : Measure E) := f.continuous.memLp_of_hasCompactSupport
    f.hasCompactSupport
  let F (x : E) : ℝ := (⇑f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun t ↦ f (-t)) x
  have hF (x : E) : F x = ∫ s, f (s + x) * f s := by
    simpa using TauCeti.convolution_comp_neg_sub_eq_integral (μ := (volume : Measure E)) f x 0
  have hFc : Continuous F := f.hasCompactSupport.continuous_convolution_left _ f.continuous
    (f.continuous.comp continuous_neg).locallyIntegrable
  have hF0 : 0 < F 0 := by
    rw [hF]
    have h1 : f 0 = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
    refine (f.continuous.comp (by fun_prop) |>.mul
      f.continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      f.hasCompactSupport.mul_left (fun s ↦ mul_nonneg f.nonneg f.nonneg) (x := 0) ?_
    simp [h1]
  have hpd := hL.isPositiveDefiniteSub_convolution_neg.real_smul (inv_nonneg.mpr hF0.le)
  obtain ⟨P, ⟨hP, hPF⟩, -⟩ := (TauCeti.bochner_charFun_probabilityMeasure
    (fun x ↦ (F 0)⁻¹ • (F x : ℂ))).mp ⟨by fun_prop, hpd, by simp [hF0.ne']⟩
  refine ⟨P, hP, fun t ht ↦ ?_⟩
  have h0 : F t = 0 := by
    rw [hF]
    refine integral_eq_zero_of_ae (.of_forall fun s ↦ mul_eq_zero.mpr ?_)
    by_contra! h
    have h1 := f.support_eq ▸ (Function.mem_support.mpr h.1)
    have h2 := f.support_eq ▸ (Function.mem_support.mpr h.2)
    rw [mem_ball_zero_iff] at h1 h2
    have h3 := norm_sub_le (s + t) s
    rw [add_sub_cancel_left] at h3
    have h4 : f.rOut = r / 2 := rfl
    linarith
  simp [hPF, h0]

/-- The law `P` weighted by `1 + cos ⟪x, q₀⟫` has the characteristic function
`φ(t) + (φ(t + q₀) + φ(t - q₀)) / 2`. -/
private theorem charFun_withDensity_one_add_cos (P : Measure E)
    [IsFiniteMeasure P] (q₀ t : E) :
    charFun (P.withDensity fun x ↦ ENNReal.ofReal (1 + Real.cos ⟪x, q₀⟫)) t =
      charFun P t + (charFun P (t + q₀) + charFun P (t - q₀)) / 2 := by
  have hi (v : E) : Integrable (fun x : E ↦ cexp (⟪x, v⟫ * I)) P := by
    refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun x ↦ ?_)
    simp [Complex.norm_exp]
  have hn (x : E) : 0 ≤ 1 + Real.cos ⟪x, q₀⟫ := by linarith [Real.neg_one_le_cos ⟪x, q₀⟫]
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun x ↦ ENNReal.ofReal_lt_top), charFun_apply, charFun_apply, charFun_apply,
    ← integral_add (hi _) (hi _), ← integral_div,
    ← integral_add (hi _) (by exact ((hi _).add (hi _)).div_const 2)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [ENNReal.toReal_ofReal (hn x), real_smul, ofReal_add, ofReal_one, ofReal_cos,
    Complex.cos, inner_add_right, inner_sub_right, ofReal_sub, add_mul, sub_mul, Complex.exp_add,
    Complex.exp_sub, neg_mul, Complex.exp_neg]
  ring

end Law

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

/-- A continuous universal kernel on a compact space is characteristic. -/
theorem isCharacteristic_of_isUniversalKernel [TopologicalSpace X] [CompactSpace X]
    [BorelSpace X] [HasOuterApproxClosed X] (hk : Matrix.PosSemidef k)
    (hkc : Continuous (Function.uncurry k)) (hku : TauCeti.IsUniversalKernel k) :
    hk.IsCharacteristic :=
  fun _ _ _ _ _ _ h ↦ (hk.kernelMeanEmbedding_inj hkc hku).mp h

end Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {μ ν Λ : Measure E} {k : E → E → ℝ}

/-- A real kernel with a spectral measure is positive definite. -/
theorem of_charFun (hΛ : ∀ x y, (k x y : ℂ) = charFun Λ (x - y)) :
    Matrix.PosSemidef k := by
  have h : (fun h ↦ ((k h 0 : ℝ) : ℂ)) = charFun Λ := by
    ext h
    rw [hΛ, sub_zero]
  refine (congrArg Matrix.PosSemidef ?_).mp
    (TauCeti.isPositiveDefiniteSub_ofReal_iff_posSemidef.mp
      (h ▸ TauCeti.isPositiveDefiniteSub_charFun))
  ext x y
  rw [Matrix.of_apply, ← Complex.ofReal_inj, hΛ, hΛ, sub_zero]

/-- A kernel with spectral measure `Λ` is jointly continuous. -/
theorem continuous_uncurry_of_charFun (hΛ : ∀ x y, (k x y : ℂ) = charFun Λ (x - y)) :
    Continuous (Function.uncurry k) := by
  have h : Function.uncurry k = fun z : E × E ↦ (charFun Λ (z.1 - z.2)).re := by
    ext z
    rw [← hΛ, ofReal_re, Function.uncurry]
  rw [h]
  exact continuous_re.comp
    (TauCeti.continuous_charFun_of_opensMeasurableSpace.comp (by fun_prop))

variable [SecondCountableTopology E]

/-- The feature map of a kernel with spectral measure `Λ` is integrable for every finite
measure. -/
theorem integrable_kolmogorovFeature_of_charFun (hk : Matrix.PosSemidef k)
    (hΛ : ∀ x y, (k x y : ℂ) = charFun Λ (x - y)) (μ : Measure E) [IsFiniteMeasure μ] :
    Integrable hk.kolmogorovFeature μ :=
  hk.integrable_kolmogorovFeature_of_le (continuous_uncurry_of_charFun hΛ) (C := Λ.real Set.univ)
    (fun x ↦ le_of_eq (by have := hΛ x x; rw [sub_self, charFun_zero] at this; exact_mod_cast this))
    μ

variable [IsFiniteMeasure Λ]

/-- **The spectral form of the MMD**: `MMD(μ, ν)² = ∫ ‖φ_μ - φ_ν‖² dΛ` for the characteristic
functions and the spectral measure `Λ` of the kernel. -/
theorem mmd_sq_eq_integral_charFun (hk : Matrix.PosSemidef k)
    (hΛ : ∀ x y, (k x y : ℂ) = charFun Λ (x - y)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hk.mmd μ ν ^ 2 = ∫ q, ‖charFun μ q - charFun ν q‖ ^ 2 ∂Λ := by
  have hi (α : Measure E) [IsFiniteMeasure α] := hk.integrable_kolmogorovFeature_of_charFun hΛ α
  have hkc := continuous_uncurry_of_charFun hΛ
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
    TauCeti.integral_norm_charFun_sub_sq, hd, hd, hd, hd, hswap]
  push_cast
  ring

/-- The spectral measure of a real positive-definite kernel is symmetric. -/
theorem map_neg_eq_of_charFun [CompleteSpace E]
    (hk : Matrix.PosSemidef k) (hΛ : ∀ x y, (k x y : ℂ) = charFun Λ (x - y)) :
    Λ.map Neg.neg = Λ := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have h1 : charFun Λ (-t) = charFun Λ t := by
    rw [← zero_sub, ← hΛ, ← sub_zero t, ← hΛ, sub_zero]
    exact congrArg _ (hk.isHermitian.apply t 0)
  rw [← h1, charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp

/-- **A kernel whose spectral measure charges every nonempty open set separates finite
measures.** -/
theorem kernelMeanEmbedding_inj_of_isOpenPosMeasure [CompleteSpace E] [Λ.IsOpenPosMeasure]
    (hk : Matrix.PosSemidef k) (hΛ : ∀ x y, (k x y : ℂ) = charFun Λ (x - y)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : hk.kernelMeanEmbedding μ = hk.kernelMeanEmbedding ν ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h0 : ∫ q, ‖charFun μ q - charFun ν q‖ ^ 2 ∂Λ = 0 := by
    rw [← hk.mmd_sq_eq_integral_charFun hΛ, hk.mmd_eq_zero_iff.mpr h, zero_pow two_ne_zero]
  have hc : Continuous fun q ↦ ‖charFun μ q - charFun ν q‖ ^ 2 :=
    ((TauCeti.continuous_charFun_of_opensMeasurableSpace.sub
      TauCeti.continuous_charFun_of_opensMeasurableSpace).norm.pow 2)
  have hz := (integral_eq_zero_iff_of_nonneg (fun q ↦ by positivity)
    (TauCeti.integrable_norm_charFun_sub_sq μ ν Λ)).mp h0
  have hz' := (hc.ae_eq_iff_eq Λ continuous_zero).mp hz
  refine Measure.ext_of_charFun (funext fun q ↦ ?_)
  simpa [sub_eq_zero] using congrFun hz' q

/-- A kernel whose spectral measure charges every nonempty open set is characteristic. -/
theorem isCharacteristic_of_isOpenPosMeasure [CompleteSpace E] [Λ.IsOpenPosMeasure]
    (hk : Matrix.PosSemidef k) (hΛ : ∀ x y, (k x y : ℂ) = charFun Λ (x - y)) :
    hk.IsCharacteristic :=
  fun _ _ _ _ _ _ h ↦ (hk.kernelMeanEmbedding_inj_of_isOpenPosMeasure hΛ).mp h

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
  obtain ⟨P, hP, hP0⟩ := exists_isProbabilityMeasure_charFun_eq_zero (E := E) (lt_min hs hq0')
  let Q := P.withDensity fun x ↦ ENNReal.ofReal (1 + Real.cos ⟪x, q₀⟫)
  have hQ (t : E) := charFun_withDensity_one_add_cos P q₀ t
  -- The spectral measure is symmetric, so it does not charge `-U` either.
  have hneg : Λ (Neg.neg ⁻¹' U) = 0 := by
    rw [← Measure.map_apply measurable_neg hU.measurableSet, hk.map_neg_eq_of_charFun hΛ, hU0]
  have hQP : IsProbabilityMeasure Q := by
    refine isProbabilityMeasure_iff_real.mpr ?_
    have h0 := hQ 0
    rw [charFun_zero, charFun_zero, zero_add, zero_sub, hP0 q₀ (min_le_right _ _),
      hP0 (-q₀) (by rw [norm_neg]; exact min_le_right _ _)] at h0
    simpa using h0
  have hQne : Q ≠ P := by
    intro he
    have h1 := hQ q₀
    rw [show P.withDensity _ = P from he, sub_self, charFun_zero, hP0 (q₀ + q₀) ?_] at h1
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
  simp [Q, hQ q, h3, h4]

end Matrix.PosSemidef

namespace TauCeti

/-- The Gaussian kernel `exp (-c ‖x - y‖²)`, `c > 0`, is characteristic on every second-countable
real inner product space. -/
theorem isCharacteristic_exp_neg_mul_sq_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {c : ℝ}
    (hc : 0 < c) : (posSemidef_exp_neg_mul_sq_norm (V := E) hc.le).IsCharacteristic :=
  fun _ _ _ _ _ _ h ↦ (kernelMeanEmbedding_exp_neg_mul_sq_norm_inj hc).mp h

end TauCeti
