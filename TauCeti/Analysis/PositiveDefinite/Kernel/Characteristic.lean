/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.Analysis.PositiveDefinite.FourierAtom
public import TauCeti.Analysis.PositiveDefinite.Kernel.MaximumMeanDiscrepancy
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Calculus.BumpFunction.Basic

/-!
# Characteristic kernels

A real positive-definite kernel `k` on a measurable space is *characteristic* when its kernel mean
embedding `m μ = ∫ Φ dμ` is injective on the probability measures whose canonical feature map `Φ`
is integrable (`Matrix.PosSemidef.IsCharacteristic`); equivalently, the maximum mean discrepancy
separates those probability measures. By `Matrix.PosSemidef.kernelMeanEmbedding_inj`, jointly
continuous universal kernels on compact metrizable spaces are characteristic.

On a real inner product space `E`, consider a translation-invariant kernel with a finite spectral
measure `Λ` in the `2π` Fourier convention,
`k x y = ∫ q, exp (-2πi ⟪x - y, q⟫) dΛ(q)`.
For finite measures `μ` and `ν` its feature map is integrable, and the squared maximum mean
discrepancy is the `Λ`-average of the squared distance of the characteristic functions,
`MMD(μ, ν)² = ∫ ‖φ_μ(2πq) - φ_ν(2πq)‖² dΛ(q)`. Hence a spectral measure charging every nonempty
open set gives a characteristic kernel, by continuity and uniqueness of characteristic functions.
Conversely, on a nontrivial finite-dimensional space, a spectral measure missing a nonempty open
set `U` also misses `-U`, because a real kernel has a symmetric spectral measure; an even smooth
bump supported in `U ∪ -U` and vanishing at `0` is then, up to a positive factor, the difference
of the characteristic functions at `2πq` of two distinct probability measures with zero MMD. So
such a kernel is characteristic exactly when its spectral measure has full support.

## Main definitions

* `Matrix.PosSemidef.IsCharacteristic`: the mean embedding is injective on probability measures
  with integrable feature map.

## Main results

* `Matrix.PosSemidef.isCharacteristic_iff_mmd_eq_zero`: the characteristic property in terms of
  the maximum mean discrepancy.
* `Matrix.PosSemidef.mmd_sq_eq_integral_charFun`: the squared MMD of a translation-invariant kernel
  as the spectral integral of the squared distance of characteristic functions.
* `Matrix.PosSemidef.isCharacteristic_of_isOpenPosMeasure`: full support of the spectral measure
  makes the kernel characteristic.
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

/-- A kernel is characteristic exactly when the maximum mean discrepancy vanishes only on equal
probability measures with integrable feature map. -/
theorem isCharacteristic_iff_mmd_eq_zero (hk : Matrix.PosSemidef k) :
    hk.IsCharacteristic ↔ ∀ μ ν : Measure X, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      Integrable hk.kolmogorovFeature μ → Integrable hk.kolmogorovFeature ν →
      hk.mmd μ ν = 0 → μ = ν := by
  simp only [isCharacteristic_def, mmd_eq_zero_iff]

end Basic

section TranslationInvariant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {k : E → E → ℝ}

/-- A real kernel with Fourier-convention spectral measure `Λ` is the real part of the
characteristic function of the image of `Λ` under scaling by `2π`. -/
private theorem apply_eq_re_charFun_map {Λ : Measure E}
    (hΛ : ∀ x y, (k x y : ℂ) = ∫ q, TauCeti.fourierAtom (x - y) q ∂Λ) (x y : E) :
    k x y = (charFun (Λ.map ((2 * π) • ·)) (x - y)).re := by
  have h := congrArg re (hΛ x y)
  rwa [ofReal_re, TauCeti.integral_fourierAtom_eq_charFun_neg_two_pi_smul, neg_mul, neg_smul,
    charFun_neg, conj_re, ← charFun_map_smul] at h

/-- **The squared MMD of a translation-invariant kernel.** Let `k x y = ∫ exp (-2πi ⟪x - y, q⟫) dΛ`
for a finite measure `Λ`. Then the feature map of `k` is integrable for all finite measures `μ`
and `ν`, and `MMD(μ, ν)² = ∫ ‖φ_μ(2πq) - φ_ν(2πq)‖² dΛ(q)`, where `φ_μ` and `φ_ν` are the
characteristic functions. -/
theorem mmd_sq_eq_integral_charFun [SecondCountableTopology E] (hk : Matrix.PosSemidef k)
    (Λ : Measure E) [IsFiniteMeasure Λ]
    (hΛ : ∀ x y, (k x y : ℂ) = ∫ q, TauCeti.fourierAtom (x - y) q ∂Λ) (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable hk.kolmogorovFeature μ ∧ Integrable hk.kolmogorovFeature ν ∧
      hk.mmd μ ν ^ 2 =
        ∫ q, ‖charFun μ ((2 * π) • q) - charFun ν ((2 * π) • q)‖ ^ 2 ∂Λ := by
  have hk' := apply_eq_re_charFun_map hΛ
  set Λ' := Λ.map ((2 * π) • ·)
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

/-- The spectral measure of a real translation-invariant positive-definite kernel is symmetric. -/
private theorem map_neg_eq_of_integral_fourierAtom [CompleteSpace E] [SecondCountableTopology E]
    (hk : Matrix.PosSemidef k) {Λ : Measure E} [IsFiniteMeasure Λ]
    (hΛ : ∀ x y, (k x y : ℂ) = ∫ q, TauCeti.fourierAtom (x - y) q ∂Λ) : Λ.map Neg.neg = Λ := by
  refine TauCeti.Measure.ext_of_forall_integral_fourierAtom_eq fun v ↦ ?_
  rw [integral_map measurable_neg.aemeasurable
    (TauCeti.continuous_fourierAtom v).aestronglyMeasurable]
  have hv (q : E) : TauCeti.fourierAtom v (-q) = TauCeti.fourierAtom (0 - v) q := by
    simp only [TauCeti.fourierAtom_eq_fourierChar, zero_sub, inner_neg_left, inner_neg_right]
  simp_rw [hv]
  rw [← hΛ]
  conv_rhs => rw [← sub_zero v, ← hΛ]
  rw [← hk.isHermitian.apply 0 v, star_trivial]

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
  have hnegU : Λ (Neg.neg ⁻¹' U) = 0 := by
    rw [← Measure.map_apply measurable_neg hU.measurableSet,
      map_neg_eq_of_integral_fourierAtom hk hΛ, hU0]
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

end TranslationInvariant

end Matrix.PosSemidef
