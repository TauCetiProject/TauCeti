/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.Analysis.PositiveDefinite.FourierAtom
public import TauCeti.Analysis.PositiveDefinite.Kernel.MaximumMeanDiscrepancy
import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.NegInvariant

/-!
# Characteristic kernels

A real positive-definite kernel `k` on a measurable space is *characteristic* when its kernel mean
embedding `m μ = ∫ Φ dμ` is injective on the probability measures whose canonical feature map `Φ`
is integrable (`Matrix.PosSemidef.IsCharacteristic`); equivalently, the maximum mean discrepancy
separates those probability measures. Jointly continuous universal kernels on compact metrizable
spaces are characteristic (`Matrix.PosSemidef.isCharacteristic_of_isUniversalKernel`).

On a second-countable real inner product space `E` with its Borel `σ`-algebra, consider a
translation-invariant kernel with a finite spectral measure `Λ` in the `2π` Fourier convention,
`k x y = ∫ q, exp (-2πi ⟪x - y, q⟫) dΛ(q)`. For finite measures `μ` and `ν` its feature map is
integrable, and the squared maximum mean discrepancy is the `Λ`-integral of the squared distance of
the characteristic functions, `MMD(μ, ν)² = ∫ ‖φ_μ(2πq) - φ_ν(2πq)‖² dΛ(q)`. If `E` is moreover
complete, a spectral measure charging every nonempty open set therefore gives a characteristic
kernel, by continuity and uniqueness of characteristic functions. Conversely, on a nontrivial
finite-dimensional space, a spectral measure missing a nonempty open set `U` also misses `-U`,
because a real kernel has a symmetric spectral measure; an even smooth bump supported in `U ∪ -U`
and vanishing at `0` is then, up to a positive factor, the difference of the characteristic
functions at `2πq` of two distinct probability measures with zero MMD. So such a kernel is
characteristic exactly when its spectral measure has full support.

## Main definitions

* `Matrix.PosSemidef.IsCharacteristic`: the mean embedding is injective on probability measures
  with integrable feature map.

## Main results

* `Matrix.PosSemidef.isCharacteristic_iff_mmd_eq_zero`: the characteristic property in terms of
  the maximum mean discrepancy.
* `Matrix.PosSemidef.mmd_sq_eq_integral_charFun`: on a second-countable real inner product space,
  the squared MMD of a translation-invariant kernel, between finite measures, is the integral
  against the finite spectral measure of the squared distance of characteristic functions.
* `Matrix.PosSemidef.isCharacteristic_of_isOpenPosMeasure`: on a complete second-countable real
  inner product space, full support of the finite spectral measure makes the kernel characteristic.
* `Matrix.PosSemidef.isCharacteristic_iff_isOpenPosMeasure`: on a nontrivial finite-dimensional
  space the kernel is characteristic exactly when the spectral measure has full support.

## References

* B. K. Sriperumbudur, A. Gretton, K. Fukumizu, B. Schölkopf and G. R. G. Lanckriet, *Hilbert
  space embeddings and metrics on probability measures*, J. Mach. Learn. Res. 11 (2010),
  1517--1561, Theorems 9 and 10.
* H. Wendland, *Scattered Data Approximation*, Cambridge University Press, 2005, Theorem 6.6.
* The proofs are adapted from B. Braams, `lean-CKSD`, file
  `CKSD/Geometry/Kernels/Spectral.lean` (`squaredMMD_spectralKernel_eq_integral`,
  `isCharacteristicKernel_spectral_iff`), <https://github.com/bjbraams/lean-CKSD>.
-/

public section

noncomputable section

open MeasureTheory Complex Function
open scoped Real ComplexConjugate

namespace Matrix.PosSemidef

section Basic

variable {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}

/-- A positive-definite kernel is *characteristic* when its kernel mean embedding is injective on
the probability measures whose canonical feature map is integrable. -/
def IsCharacteristic (hk : Matrix.PosSemidef k) : Prop :=
  ∀ μ ν : Measure X, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    Integrable hk.kolmogorovFeature μ → Integrable hk.kolmogorovFeature ν →
    hk.kernelMeanEmbedding μ = hk.kernelMeanEmbedding ν → μ = ν

/-- The defining property of a characteristic kernel. -/
theorem isCharacteristic_def (hk : Matrix.PosSemidef k) :
    hk.IsCharacteristic ↔ ∀ μ ν : Measure X, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      Integrable hk.kolmogorovFeature μ → Integrable hk.kolmogorovFeature ν →
      hk.kernelMeanEmbedding μ = hk.kernelMeanEmbedding ν → μ = ν :=
  Iff.rfl

/-- A kernel is characteristic exactly when its mean embedding is injective on the set of
probability measures with integrable feature map. -/
theorem isCharacteristic_iff_injOn (hk : Matrix.PosSemidef k) :
    hk.IsCharacteristic ↔ Set.InjOn hk.kernelMeanEmbedding
      {μ : Measure X | IsProbabilityMeasure μ ∧ Integrable hk.kolmogorovFeature μ} := by
  rw [isCharacteristic_def]
  constructor
  · rintro h μ ⟨hμ, hiμ⟩ ν ⟨hν, hiν⟩
    exact h μ ν hμ hν hiμ hiν
  · exact fun h μ ν hμ hν hiμ hiν ↦ @h μ ⟨hμ, hiμ⟩ ν ⟨hν, hiν⟩

/-- A kernel is characteristic exactly when the maximum mean discrepancy vanishes only on equal
probability measures with integrable feature map. -/
theorem isCharacteristic_iff_mmd_eq_zero (hk : Matrix.PosSemidef k) :
    hk.IsCharacteristic ↔ ∀ μ ν : Measure X, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      Integrable hk.kolmogorovFeature μ → Integrable hk.kolmogorovFeature ν →
      hk.mmd μ ν = 0 → μ = ν := by
  simp only [isCharacteristic_def, mmd_eq_zero_iff]

/-- A jointly continuous universal kernel on a compact Borel space with outer approximation
of closed sets is characteristic. -/
theorem isCharacteristic_of_isUniversalKernel [TopologicalSpace X] [CompactSpace X]
    [BorelSpace X] [HasOuterApproxClosed X] (hk : Matrix.PosSemidef k)
    (hkc : Continuous (uncurry k)) (hku : TauCeti.IsUniversalKernel k) : hk.IsCharacteristic :=
  fun _ _ _ _ _ _ h ↦ (hk.kernelMeanEmbedding_inj hkc hku).1 h

end Basic

section TranslationInvariant

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {k : E → E → ℝ}

/-- **The squared MMD of a translation-invariant kernel.** On a second-countable real inner product
space with its Borel `σ`-algebra, let `k x y = ∫ exp (-2πi ⟪x - y, q⟫) dΛ(q)` for a finite
measure `Λ`. Then the feature map of `k` is integrable for all finite measures `μ`
and `ν`, and `MMD(μ, ν)² = ∫ ‖φ_μ(2πq) - φ_ν(2πq)‖² dΛ(q)`, where `φ_μ` and `φ_ν` are the
characteristic functions. -/
theorem mmd_sq_eq_integral_charFun [SecondCountableTopology E] (hk : Matrix.PosSemidef k)
    (Λ : Measure E) [IsFiniteMeasure Λ]
    (hΛ : ∀ x y, (k x y : ℂ) = ∫ q, TauCeti.fourierAtom (x - y) q ∂Λ) (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable hk.kolmogorovFeature μ ∧ Integrable hk.kolmogorovFeature ν ∧
      hk.mmd μ ν ^ 2 =
        ∫ q, ‖charFun μ ((2 * π) • q) - charFun ν ((2 * π) • q)‖ ^ 2 ∂Λ := by
  set Λ' := Λ.map ((2 * π) • ·)
  have hk' (x y : E) : k x y = (charFun Λ' (x - y)).re := by
    simpa only [TauCeti.integral_fourierAtom_eq_conj_charFun_map, ofReal_re, conj_re] using
      congrArg Complex.re (hΛ x y)
  have hkc : Continuous (uncurry k) := by
    rw [show uncurry k = fun z : E × E ↦ (charFun Λ' (z.1 - z.2)).re from funext fun z ↦ hk' _ _]
    exact continuous_re.comp (TauCeti.continuous_charFun_of_opensMeasurableSpace.comp
      (by fun_prop))
  have hint (ρ : Measure E) [IsFiniteMeasure ρ] : Integrable hk.kolmogorovFeature ρ :=
    hk.integrable_kolmogorovFeature_of_le hkc (C := Λ'.real Set.univ)
      (fun x ↦ by simp [hk', charFun_zero]) ρ
  -- Each iterated kernel integral is the integral of the real kernel against a product measure.
  have hprod (α β : Measure E) [IsFiniteMeasure α] [IsFiniteMeasure β] :
      ∫ y, ∫ x, k x y ∂α ∂β = ∫ z, (charFun Λ' (z.1 - z.2)).re ∂β.prod α := by
    have hre := (TauCeti.integrable_charFun_sub Λ' (β.prod α)).re
    simp only [RCLike.re_to_complex] at hre
    rw [integral_prod _ hre]
    refine integral_congr_ae (.of_forall fun y ↦ integral_congr_ae (.of_forall fun x ↦ ?_))
    simp only [hk', ← neg_sub x y, charFun_neg, conj_re]
  have hmap : ∫ q, ‖charFun μ ((2 * π) • q) - charFun ν ((2 * π) • q)‖ ^ 2 ∂Λ =
      ∫ ξ, ‖charFun ν ξ - charFun μ ξ‖ ^ 2 ∂Λ' := by
    rw [integral_map (measurable_const_smul _).aemeasurable (by fun_prop)]
    simp_rw [norm_sub_rev (charFun μ _)]
  refine ⟨hint μ, hint ν, ?_⟩
  rw [mmd_def, hk.norm_kernelMeanEmbedding_sub_sq (hint μ) (hint ν), hprod, hprod, hprod, hmap,
    TauCeti.integral_norm_charFun_sub_sq_eq]
  ring

end TranslationInvariant

section Criterion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {k : E → E → ℝ}

/-- **Full spectral support gives a characteristic kernel.** If the finite spectral measure `Λ` of
a translation-invariant kernel on a complete second-countable real inner product space charges
every nonempty open set, then the kernel is characteristic. -/
theorem isCharacteristic_of_isOpenPosMeasure [CompleteSpace E] [SecondCountableTopology E]
    (hk : Matrix.PosSemidef k)
    (Λ : Measure E) [IsFiniteMeasure Λ] [Λ.IsOpenPosMeasure]
    (hΛ : ∀ x y, (k x y : ℂ) = ∫ q, TauCeti.fourierAtom (x - y) q ∂Λ) : hk.IsCharacteristic := by
  intro μ ν _ _ _ _ h
  obtain ⟨-, -, hmmd⟩ := hk.mmd_sq_eq_integral_charFun Λ hΛ μ ν
  rw [mmd_def, h, sub_self, norm_zero, zero_pow two_ne_zero] at hmmd
  have hint : Integrable (fun q ↦ ‖charFun μ ((2 * π) • q) - charFun ν ((2 * π) • q)‖ ^ 2) Λ :=
    (TauCeti.integrable_norm_charFun_sub_sq μ ν (Λ.map ((2 * π) • ·))).comp_measurable
      (measurable_const_smul _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).1 hmmd.symm
  have heq : (fun q : E ↦ charFun μ ((2 * π) • q)) = fun q ↦ charFun ν ((2 * π) • q) :=
    Measure.eq_of_ae_eq (hae.mono fun q hq ↦ sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff
      two_ne_zero |>.1 hq))) (by fun_prop) (by fun_prop)
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have ht := congrFun heq ((2 * π)⁻¹ • t)
  rwa [smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul] at ht

/-- **Characteristic translation-invariant kernels.** On a nontrivial finite-dimensional real inner
product space, a translation-invariant kernel with finite spectral measure `Λ` in the `2π` Fourier
convention is characteristic exactly when `Λ` charges every nonempty open set. -/
theorem isCharacteristic_iff_isOpenPosMeasure [FiniteDimensional ℝ E] [Nontrivial E]
    (hk : Matrix.PosSemidef k) (Λ : Measure E) [IsFiniteMeasure Λ]
    (hΛ : ∀ x y, (k x y : ℂ) = ∫ q, TauCeti.fourierAtom (x - y) q ∂Λ) :
    hk.IsCharacteristic ↔ Λ.IsOpenPosMeasure := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine ⟨fun hc ↦ ⟨fun U hU hne hU0 ↦ ?_⟩, fun _ ↦ hk.isCharacteristic_of_isOpenPosMeasure Λ hΛ⟩
  obtain ⟨ψ, hψ, hψc, heven, h0, hne0, hψU⟩ :=
    TauCeti.exists_contDiff_hasCompactSupport_even_of_isOpen hU hne
  obtain ⟨P, Q, Z, hP, hQ, hZ, hPQ⟩ :=
    TauCeti.exists_isProbabilityMeasure_charFun_sub_eq hψ hψc heven h0
  have : Λ.IsNegInvariant := by
    refine isNegInvariant_iff_forall_charFun_im_eq_zero.2 fun t ↦ ?_
    have ht := hΛ ((-2 * π)⁻¹ • t) 0
    rw [sub_zero, TauCeti.integral_fourierAtom_eq_charFun_neg_two_pi_smul, smul_smul,
      mul_inv_cancel₀ TauCeti.neg_two_pi_ne_zero, one_smul] at ht
    rw [← ht, ofReal_im]
  have hnegU : Λ (Neg.neg ⁻¹' U) = 0 := (Measure.measure_preimage_neg Λ U).trans hU0
  have hψ0 : ∀ᵐ q ∂Λ, ψ q = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hU0,
      measure_eq_zero_iff_ae_notMem.1 hnegU] with q hq hnq using hψU q hq hnq
  obtain ⟨hPi, hQi, hmmd⟩ := hk.mmd_sq_eq_integral_charFun Λ hΛ P Q
  have hzero : hk.mmd P Q = 0 := by
    refine pow_eq_zero_iff two_ne_zero |>.1 (hmmd.trans (integral_eq_zero_of_ae ?_))
    filter_upwards [hψ0] with q hq
    simp [hPQ q, hq]
  have hPQ' := hc P Q hP hQ hPi hQi (hk.mmd_eq_zero_iff.1 hzero)
  refine hne0 (funext fun q ↦ ?_)
  have := hPQ q
  rw [hPQ', sub_self, eq_comm, div_eq_zero_iff, ofReal_eq_zero] at this
  exact this.resolve_right (by exact_mod_cast hZ.ne')

end Criterion

end Matrix.PosSemidef
