/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Probability.RandomField.GaussianField.Dudley
public import TauCeti.Probability.RandomField.Stationary
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Moments
import TauCeti.Probability.RandomField.GaussianField.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder continuity of Gaussian fields

Let `f` be a real Gaussian field, not necessarily centred, indexed by a finite-dimensional real
normed space `E`, whose canonical distance `d(s, t) = (E (f s − f t)²)^{1/2}` satisfies
`d(s, t) ≤ C ‖s − t‖^α` with `α > 0`. Then `f` has a modification every path of which is `γ`-Hölder
on every bounded set, for every `γ < α`. If `f` is second-order stationary with a spectral measure
`F` that has an absolute moment of order `ε ∈ (0, 2]`, this holds with `α = ε / 2`, since then
`d(s, t)² ≤ 4 ‖s − t‖^ε ∫ ‖ω‖^ε dF(ω)`. The bound `γ < α` is strict, as for Brownian motion, where
`α = 1/2` and the paths are not `1/2`-Hölder.

The proof uses Dudley's bound on the modulus of continuity rather than the Kolmogorov–Chentsov
theorem. The covering numbers of a bounded set for `d` grow at most like a power of `1/ε`, so the
metric entropy `H(ε)` is `O(ε^{−2κ})` for every `κ > 0`, and `∫_0^δ H(ε)^{1/2} dε = O(δ^β)` for
every `β ∈ (0, 1)`. By Dudley's bound the expected supremum of `|f t − f s|` over the pairs in a
countable bounded set at distance at most `D 2^{−n}` is `O(2^{−nαβ})`. For `γ < αβ` these suprema
multiplied by `2^{nγ}` have a finite sum almost surely, so the paths are `γ`-Hölder on the
countable set, and they are extended by continuity.

## Main results

* `TauCeti.exists_canonicalCoveringNumber_le_of_canonicalDist_le`: covering numbers of a bounded
  set for `d` are at most `(1 + A ε^{−1/α})^n`, with `n` the dimension of `E`.
* `TauCeti.exists_sqrtEntropy_le_of_canonicalDist_le`,
  `TauCeti.exists_entropyIntegral_le_of_canonicalDist_le`: the bounds `H(ε)^{1/2} ≤ K ε^{−κ}` and
  `∫_0^δ H(ε)^{1/2} dε ≤ K δ^β`, where `κ > 0` and `0 ≤ β < 1`.
* `ProbabilityTheory.IsGaussianProcess.exists_lintegral_iSup_enorm_sub_le_of_canonicalDist_le`: the
  expected supremum of the increments over countably many pairs at canonical distance at most `δ`
  is at most `K δ^β`.
* `ProbabilityTheory.IsGaussianProcess.ae_exists_holderOnWith_of_canonicalDist_le`: almost every
  path is `γ`-Hölder on a countable bounded set.
* `ProbabilityTheory.IsGaussianProcess.exists_holder_modification`: the modification with Hölder
  paths.
* `TauCeti.IsSecondOrderStationary.canonicalDist_le_of_spectralMoment`: the canonical distance under
  a moment of the spectral measure.
* `ProbabilityTheory.IsGaussianProcess.exists_holder_modification_of_spectralMoment`: the
  modification with Hölder paths under a moment of the spectral measure.

## References

* R. J. Adler, J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in Mathematics,
  Springer, 2007, §1.3, for Dudley's bounds.
* M. N. M. van Lieshout, *Theory of Spatial Statistics: A Concise Introduction*, Chapman and
  Hall/CRC, 2019, p. 19, for the spectral criterion with `ε ∈ (0, 1)`.
-/

public section

open Filter MeasureTheory Metric Module ProbabilityTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {C α : ℝ}
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → Ω → ℝ} {T : Set E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A Hölder bound on the canonical distance bounds it on a bounded set. -/
private theorem exists_forall_canonicalDist_le (hT : Bornology.IsBounded T) (hα : 0 ≤ α)
    (hd : ∀ s ∈ T, ∀ t ∈ T, canonicalDist f P s t ≤ C * dist s t ^ α) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ s ∈ T, ∀ t ∈ T, canonicalDist f P s t ≤ b := by
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hT
  refine ⟨max C 0 * max D 0 ^ α, by positivity, fun s hs t ht ↦ (hd s hs t ht).trans ?_⟩
  gcongr
  exacts [le_max_left C 0, le_max_of_le_left (hD hs ht)]

/-- **Covering numbers under a Hölder bound.** If the canonical distance of a field `f` satisfies
`d(s, t) ≤ C ‖s − t‖^α` for `s, t` in a bounded set `T`, where `α > 0`, then the covering number of
`T` for `d` satisfies `N(ε) ≤ (1 + A ε^{−1/α})^n` for all `ε > 0`, for some constant `A`, where `n`
is the dimension of the space. -/
theorem exists_canonicalCoveringNumber_le_of_canonicalDist_le (hT : Bornology.IsBounded T)
    (hα : 0 < α) (hd : ∀ s ∈ T, ∀ t ∈ T, canonicalDist f P s t ≤ C * dist s t ^ α) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε > 0, canonicalCoveringNumber (fun t : T ↦ f t) P ε ≠ ⊤ ∧
      ((canonicalCoveringNumber (fun t : T ↦ f t) P ε).toNat : ℝ) ≤
        (1 + A / ε ^ α⁻¹) ^ finrank ℝ E := by
  set C' := max C 1
  have hC' : 0 < C' := lt_max_of_lt_right one_pos
  obtain ⟨R, hR⟩ := hT.subset_closedBall 0
  have hTR : T ⊆ closedBall 0 R.toNNReal :=
    hR.trans (closedBall_subset_closedBall (Real.le_coe_toNNReal R))
  refine ⟨2 * R.toNNReal * C' ^ α⁻¹, by positivity, fun ε hε ↦ ?_⟩
  -- Canonical `ε`-balls contain the balls of radius `r` of the norm.
  set r : ℝ := (ε / C') ^ α⁻¹ with hrC
  have hr : 0 < r := by positivity
  have hrα : C' * r ^ α = ε := by
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one,
      mul_div_cancel₀ _ hC'.ne']
  obtain ⟨N, hNT, hNcov, hNcard⟩ :=
    exists_finset_isCover_of_subset_closedBall (ε := r.toNNReal) (by simpa using hr) hTR
  have hcov : canonicalCoveringNumber (fun t : T ↦ f t) P ε ≤ N.card :=
    canonicalCoveringNumber_le_card_of_isCover hNT hNcov fun s hs t ht hst ↦ by
      rw [Real.coe_toNNReal _ hr.le] at hst
      calc canonicalDist f P s t ≤ C * dist s t ^ α := hd s hs t ht
        _ ≤ C' * r ^ α := by gcongr; exact le_max_left C 1
        _ = ε := hrα
  refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcov,
    (Nat.cast_le.mpr (ENat.toNat_le_of_le_natCast hcov)).trans (hNcard.trans_eq ?_)⟩
  rw [Real.coe_toNNReal _ hr.le, hrC, Real.div_rpow hε.le hC'.le, div_div_eq_mul_div]

/-- **The entropy estimate under a Hölder bound.** If the canonical distance of a field `f`
satisfies `d(s, t) ≤ C ‖s − t‖^α` for `s, t` in a bounded set `T`, where `α > 0`, then for every
`κ > 0` the square root of the metric entropy of `T` for `d` satisfies `H(ε)^{1/2} ≤ K ε^{−κ}` for
all `ε > 0`, for some constant `K`. -/
theorem exists_sqrtEntropy_le_of_canonicalDist_le (hT : Bornology.IsBounded T) (hα : 0 < α)
    (hd : ∀ s ∈ T, ∀ t ∈ T, canonicalDist f P s t ≤ C * dist s t ^ α) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε > 0,
      sqrtEntropy (fun t : T ↦ f t) P ε ≤ ENNReal.ofReal (K * ε ^ (-κ)) := by
  obtain ⟨b, hb, hdb⟩ := exists_forall_canonicalDist_le hT hα.le hd
  obtain ⟨A, hA, hN⟩ := exists_canonicalCoveringNumber_le_of_canonicalDist_le hT hα hd
  set n := finrank ℝ E
  set B : ℝ := b ^ α⁻¹ + A
  -- For `ε ≤ b` the covering number is at most `(B ε^(-1/α))^n`; use `log x ≤ x^p / p` with
  -- `p = 2κα`.
  set p : ℝ := 2 * κ * α with hp
  have hp0 : 0 < p := by positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨√(n * (B ^ p / p)), by positivity, fun ε hε ↦ ?_⟩
  -- The entropy vanishes at radii `ε ≥ b`.
  rcases le_total b ε with hεb | hεb
  · rw [sqrtEntropy_eq_zero_of_canonicalDiam_le hε.le (canonicalDiam_le_iff.mpr fun s t ↦ by
      rw [canonicalDist_comp]
      exact ENNReal.ofReal_le_ofReal ((hdb s s.property t t.property).trans hεb))]
    exact zero_le
  obtain ⟨htop, hm⟩ := hN ε hε
  rw [sqrtEntropy_of_ne_top htop]
  refine ENNReal.ofReal_le_ofReal ?_
  set m := (canonicalCoveringNumber (fun t : T ↦ f t) P ε).toNat
  have hr : 0 < ε ^ α⁻¹ := by positivity
  replace hm : (m : ℝ) ≤ (B / ε ^ α⁻¹) ^ n := by
    refine hm.trans ?_
    gcongr
    rw [add_div]
    gcongr
    exact (one_le_div hr).mpr (Real.rpow_le_rpow hε.le hεb (by positivity))
  have hlog : Real.log m ≤ n * (B ^ p / p) * (ε ^ (-κ)) ^ 2 := by
    rcases m.eq_zero_or_pos with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    have hexp : α⁻¹ * p = κ * (2 : ℕ) := by rw [hp]; push_cast; field_simp
    calc Real.log m ≤ n * Real.log (B / ε ^ α⁻¹) :=
          (Real.log_le_log (by exact_mod_cast h0) hm).trans_eq (Real.log_pow _ _)
      _ ≤ n * ((B / ε ^ α⁻¹) ^ p / p) := by
          gcongr
          exact Real.log_le_rpow_div (by positivity) hp0
      _ = n * (B ^ p / p) * (ε ^ (-κ)) ^ 2 := by
          rw [Real.div_rpow hB hr.le, ← Real.rpow_mul hε.le, hexp, Real.rpow_mul_natCast hε.le,
            Real.rpow_neg hε.le, inv_pow]
          ring
  refine (Real.sqrt_le_sqrt hlog).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- **The entropy integral under a Hölder bound.** If the canonical distance of a field `f`
satisfies `d(s, t) ≤ C ‖s − t‖^α` for `s, t` in a bounded set `T`, where `α > 0`, then for every
`β ∈ [0, 1)` the entropy integral of `T` for `d` satisfies `∫_0^δ H(ε)^{1/2} dε ≤ K δ^β` for all
`δ`, for some constant `K`. For `δ ≤ 0` the entropy integral is `0`. -/
theorem exists_entropyIntegral_le_of_canonicalDist_le (hT : Bornology.IsBounded T) (hα : 0 < α)
    (hd : ∀ s ∈ T, ∀ t ∈ T, canonicalDist f P s t ≤ C * dist s t ^ α) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : β < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ,
      entropyIntegral (fun t : T ↦ f t) P (ENNReal.ofReal δ) ≤ ENNReal.ofReal (K * δ ^ β) := by
  wlog hβpos : 0 < β generalizing β
  · -- For `β = 0` the integral is bounded by its value at a bound `b` for the canonical distance.
    obtain rfl : β = 0 := le_antisymm (not_lt.mp hβpos) hβ0
    obtain ⟨b, hb, hdb⟩ := exists_forall_canonicalDist_le hT hα.le hd
    obtain ⟨K, hK, hJ⟩ := this (β := 2⁻¹) (by norm_num) (by norm_num) (by norm_num)
    have hdiam : canonicalDiam (fun t : T ↦ f t) P ≤ ENNReal.ofReal b :=
      canonicalDiam_le_iff.mpr fun s t ↦ by
        rw [canonicalDist_comp]
        exact ENNReal.ofReal_le_ofReal (hdb s s.property t t.property)
    refine ⟨K * b ^ (2⁻¹ : ℝ), by positivity, fun δ ↦ ?_⟩
    rw [Real.rpow_zero, mul_one]
    refine le_trans ?_ (hJ b)
    rcases le_total δ b with h | h
    · exact entropyIntegral_mono (ENNReal.ofReal_le_ofReal h)
    · rw [entropyIntegral_eq_of_canonicalDiam_le hdiam,
        entropyIntegral_eq_of_canonicalDiam_le (hdiam.trans (ENNReal.ofReal_le_ofReal h))]
  obtain ⟨K, hK, hH⟩ := exists_sqrtEntropy_le_of_canonicalDist_le hT hα hd (sub_pos.mpr hβ)
  refine ⟨K / β, by positivity, fun δ ↦ ?_⟩
  rcases le_total δ 0 with hδ | hδ
  · rw [ENNReal.ofReal_of_nonpos hδ, entropyIntegral_zero]
    exact zero_le
  have hexp : -1 < -(1 - β) := by linarith
  have hint : IntegrableOn (fun ε : ℝ ↦ K * ε ^ (-(1 - β))) (Ioc 0 δ) :=
    ((intervalIntegral.intervalIntegrable_rpow' hexp).1).const_mul K
  calc entropyIntegral (fun t : T ↦ f t) P (ENNReal.ofReal δ)
      = ∫⁻ ε in {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε ≤ ENNReal.ofReal δ},
          sqrtEntropy (fun t : T ↦ f t) P ε := entropyIntegral_def _ _ _
    _ ≤ ∫⁻ ε in Ioc 0 δ, sqrtEntropy (fun t : T ↦ f t) P ε :=
        lintegral_mono_set fun ε hε ↦ ⟨hε.1, (ENNReal.ofReal_le_ofReal_iff hδ).mp hε.2⟩
    _ ≤ ∫⁻ ε in Ioc 0 δ, ENNReal.ofReal (K * ε ^ (-(1 - β))) :=
        setLIntegral_mono' measurableSet_Ioc fun ε hε ↦ hH ε hε.1
    _ = ENNReal.ofReal (∫ ε in Ioc 0 δ, K * ε ^ (-(1 - β))) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioc
          fun ε hε ↦ mul_nonneg hK (Real.rpow_nonneg hε.1.le _))).symm
    _ = ENNReal.ofReal (K / β * δ ^ β) := by
        rw [← intervalIntegral.integral_of_le hδ, intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl hexp), neg_sub, sub_add_cancel, Real.zero_rpow hβpos.ne', sub_zero]
        ring_nf

/-- **The canonical distance under a spectral moment.** Let `f` be a second-order stationary field
on a real inner product space whose stationary covariance is the characteristic function of a
measure `F`. If `F` has an absolute moment of order `ε ∈ [0, 2]`, then
`d(s, t) ≤ 2 (∫ ‖ω‖^ε dF(ω))^{1/2} ‖s − t‖^{ε/2}`. -/
theorem IsSecondOrderStationary.canonicalDist_le_of_spectralMoment {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [OpensMeasurableSpace H]
    [IsFiniteMeasure P] {f : H → Ω → ℝ} (hf : IsSecondOrderStationary f P) {F : Measure H}
    (hF : ∀ h, charFun F h = stationaryCov f P h) {ε : ℝ} (hε : 0 ≤ ε) (hε2 : ε ≤ 2)
    (hmom : Integrable (fun x ↦ ‖x‖ ^ ε) F) (s t : H) :
    canonicalDist f P s t ≤ 2 * √(∫ x, ‖x‖ ^ ε ∂F) * dist s t ^ (ε / 2) := by
  have h0 : stationaryCov f P 0 = F.real univ := by
    exact_mod_cast (hF 0).symm.trans (charFun_zero F)
  have hM : 0 ≤ ∫ x, ‖x‖ ^ ε ∂F := integral_nonneg fun x ↦ by positivity
  have hle := measureReal_univ_sub_re_charFun_le_rpow hε hε2 hmom (s - t)
  rw [hF, Complex.ofReal_re, ← h0, ← dist_eq_norm] at hle
  rw [canonicalDist_def, hf.integral_sq_sub]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt hM, ← Real.rpow_mul_natCast dist_nonneg, Nat.cast_ofNat,
    div_mul_cancel₀ ε two_ne_zero]
  linarith

end TauCeti

namespace ProbabilityTheory.IsGaussianProcess

open TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {C α : ℝ}

/-- **The mean modulus under a Hölder bound.** Let `f` be a real field on a finite-dimensional real
normed space, Gaussian on a bounded set `T`, with canonical distance `d(s, t) ≤ C ‖s − t‖^α` for
`s, t ∈ T`, where `α > 0`. Then for every `β ∈ [0, 1)` there is a constant `K` such that
`E sup_{(s, t) ∈ R} |f t − f s| ≤ K δ^β` for every `δ` and every countable set `R ⊆ T × T` of
pairs at canonical distance at most `δ`. The field need not be centred. -/
theorem exists_lintegral_iSup_enorm_sub_le_of_canonicalDist_le {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → Ω → ℝ} {T : Set E}
    (hf : IsGaussianProcess (fun t : T ↦ f t) P) (hT : Bornology.IsBounded T) (hα : 0 < α)
    (hd : ∀ s ∈ T, ∀ t ∈ T, canonicalDist f P s t ≤ C * dist s t ^ α) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : β < 1) :
    ∃ K : ℝ, ∀ δ, ∀ R : Set (T × T), R.Countable →
      (∀ p ∈ R, canonicalDist f P p.1 p.2 ≤ δ) →
      ∫⁻ ω, ⨆ p ∈ R, ‖f p.2 ω - f p.1 ω‖ₑ ∂P ≤ ENNReal.ofReal (K * δ ^ β) := by
  have := hf.isProbabilityMeasure
  obtain ⟨b, hb, hdb⟩ := exists_forall_canonicalDist_le hT hα.le hd
  obtain ⟨K, hK, hJ⟩ := exists_entropyIntegral_le_of_canonicalDist_le hT hα hd hβ0 hβ
  refine ⟨30 * K + b ^ (1 - β), fun δ R hR hRδ ↦ ?_⟩
  -- For `δ < 0` there are no such pairs.
  rcases R.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  have hδ : 0 ≤ δ := (canonicalDist_nonneg f P _ _).trans (hRδ p₀ hp₀)
  have hRδ' : ∀ p ∈ R, canonicalDist (fun t : T ↦ f t) P p.1 p.2 ≤ δ := fun p hp ↦ by
    rw [canonicalDist_comp]
    exact hRδ p hp
  -- The increments of the mean are at most `d(s, t) = d(s, t)^(1-β) d(s, t)^β ≤ b^(1-β) δ^β`.
  have hmean : ∀ p ∈ R, |P[f p.2] - P[f p.1]| ≤ b ^ (1 - β) * δ ^ β := fun p hp ↦ by
    have h0 := canonicalDist_nonneg f P p.1 p.2
    rw [abs_sub_comm]
    calc |P[f p.1] - P[f p.2]| ≤ canonicalDist f P p.1 p.2 := by
          simpa only [canonicalDist_comp] using
            hf.isSecondOrderField.abs_integral_sub_integral_le_canonicalDist p.1 p.2
      _ = canonicalDist f P p.1 p.2 ^ (1 - β) * canonicalDist f P p.1 p.2 ^ β := by
          rw [← Real.rpow_add_of_nonneg h0 (by linarith) hβ0, sub_add_cancel, Real.rpow_one]
      _ ≤ b ^ (1 - β) * δ ^ β := by
          have h1 := Real.rpow_le_rpow h0 (hdb _ p.1.property _ p.2.property) (sub_nonneg.mpr hβ.le)
          gcongr
          exact hRδ p hp
  have hle (ω : Ω) : ⨆ p ∈ R, ‖f p.2 ω - f p.1 ω‖ₑ ≤
      (⨆ p ∈ R, ‖(f p.2 ω - P[f p.2]) - (f p.1 ω - P[f p.1])‖ₑ) +
        ENNReal.ofReal (b ^ (1 - β) * δ ^ β) := by
    refine iSup₂_le fun p hp ↦ ?_
    have hp' : ‖P[f p.2] - P[f p.1]‖ₑ ≤ ENNReal.ofReal (b ^ (1 - β) * δ ^ β) :=
      (Real.eNorm_eq_ofReal_abs _).trans_le (ENNReal.ofReal_le_ofReal (hmean p hp))
    calc ‖f p.2 ω - f p.1 ω‖ₑ
        = ‖((f p.2 ω - P[f p.2]) - (f p.1 ω - P[f p.1])) + (P[f p.2] - P[f p.1])‖ₑ := by ring_nf
      _ ≤ _ := (eNorm_add_le _ _).trans (add_le_add (le_biSup
          (fun p : T × T ↦ ‖(f p.2 ω - P[f p.2]) - (f p.1 ω - P[f p.1])‖ₑ) hp) hp')
  calc ∫⁻ ω, ⨆ p ∈ R, ‖f p.2 ω - f p.1 ω‖ₑ ∂P
      ≤ ∫⁻ ω, ((⨆ p ∈ R, ‖(f p.2 ω - P[f p.2]) - (f p.1 ω - P[f p.1])‖ₑ)
          + ENNReal.ofReal (b ^ (1 - β) * δ ^ β)) ∂P := lintegral_mono hle
    _ = (∫⁻ ω, ⨆ p ∈ R, ‖(f p.2 ω - P[f p.2]) - (f p.1 ω - P[f p.1])‖ₑ ∂P)
          + ENNReal.ofReal (b ^ (1 - β) * δ ^ β) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ 30 * ENNReal.ofReal (K * δ ^ β) + ENNReal.ofReal (b ^ (1 - β) * δ ^ β) := by
        gcongr
        exact (hf.lintegral_iSup_enorm_sub_le_entropyIntegral hR hRδ').trans
          (by gcongr; exact hJ δ)
    _ = ENNReal.ofReal ((30 * K + b ^ (1 - β)) * δ ^ β) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-- Almost surely, the increments of the field over pairs of a countable bounded set `S` at distance
at most `D 2⁻ⁿ` are `O(2^(-nγ))`, for every `γ < α`. -/
private theorem ae_exists_forall_abs_sub_le_mul_pow {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → Ω → ℝ} {S : Set E}
    (hf : IsGaussianProcess (fun t : S ↦ f t) P) (hS : S.Countable) (hSb : Bornology.IsBounded S)
    (hα : 0 < α) (hd : ∀ s ∈ S, ∀ t ∈ S, canonicalDist f P s t ≤ C * dist s t ^ α) {γ : ℝ}
    (hγ : γ < α) (D : ℝ) :
    ∀ᵐ ω ∂P, ∃ L : ℝ, 0 ≤ L ∧ ∀ n : ℕ, ∀ s ∈ S, ∀ t ∈ S, dist s t ≤ D * 2⁻¹ ^ n →
      |f t ω - f s ω| ≤ L * ((2⁻¹ : ℝ) ^ γ) ^ n := by
  have := hS.to_subtype
  obtain ⟨β, hβ, hβ1⟩ := exists_between (max_lt one_pos ((div_lt_one hα).mpr hγ))
  obtain ⟨hβ0, hβ⟩ := max_lt_iff.mp hβ
  rw [div_lt_iff₀ hα] at hβ
  -- Enlarging `D` we may take it positive.
  set D' := max D 1
  have hD : 0 < D' := lt_max_of_lt_right one_pos
  set b := max C 1 * D' ^ α
  obtain ⟨K, hKR⟩ :=
    hf.exists_lintegral_iSup_enorm_sub_le_of_canonicalDist_le hSb hα hd hβ0.le hβ1
  -- The pairs at distance at most `D' 2⁻ⁿ` are at canonical distance at most `b 2^(-nα)`.
  set R : ℕ → Set (S × S) := fun n ↦ {p | dist (p.1 : E) p.2 ≤ D' * 2⁻¹ ^ n}
  have hRd (n : ℕ) : ∀ p ∈ R n, canonicalDist f P p.1 p.2 ≤ b * ((2⁻¹ : ℝ) ^ α) ^ n := fun p hp ↦ by
    calc canonicalDist f P p.1 p.2 ≤ C * dist (p.1 : E) p.2 ^ α := hd _ p.1.property _ p.2.property
      _ ≤ max C 1 * (D' * 2⁻¹ ^ n) ^ α := by gcongr; exacts [le_max_left C 1, hp]
      _ = b * ((2⁻¹ : ℝ) ^ α) ^ n := by
        rw [Real.mul_rpow hD.le (by positivity), Real.rpow_pow_comm (by norm_num), mul_assoc]
  set M : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ⨆ p ∈ R n, ‖f p.2 ω - f p.1 ω‖ₑ
  have hM (n : ℕ) : AEMeasurable (M n) P := AEMeasurable.biSup _ (R n).to_countable fun p _ ↦
    ((hf.aemeasurable p.2).sub (hf.aemeasurable p.1)).eNorm
  -- The weighted sum `∑ 2^(nγ) Mₙ` is integrable, since `∫ Mₙ = O(2^(-nαβ))` and `γ < αβ`.
  set w : ℝ := (2⁻¹ ^ γ)⁻¹
  have hρ : w * ((2⁻¹ : ℝ) ^ α) ^ β < 1 := by
    rw [inv_mul_lt_iff₀ (by positivity), mul_one, ← Real.rpow_mul (by norm_num), mul_comm α]
    exact Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hβ
  have hint (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (w ^ n) * M n ω ∂P ≤
      ENNReal.ofReal (K * b ^ β * (w * ((2⁻¹ : ℝ) ^ α) ^ β) ^ n) := by
    rw [lintegral_const_mul'' _ (hM n)]
    refine (mul_le_mul_right (hKR _ _
      (R n).to_countable (hRd n)) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_pow_comm (by positivity), mul_pow]
    ring_nf
  have hsum : ∫⁻ ω, ∑' n, ENNReal.ofReal (w ^ n) * M n ω ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun n ↦ (hM n).const_mul _]
    exact ne_top_of_le_ne_top ((summable_geometric_of_lt_one (by positivity) hρ).mul_left
      _).tsum_ofReal_ne_top (tsum_le_tsum hint)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun n ↦ (hM n).const_mul _) hsum] with ω hω
  refine ⟨(∑' n, ENNReal.ofReal (w ^ n) * M n ω).toReal, ENNReal.toReal_nonneg,
    fun n s hs t ht hst ↦ ?_⟩
  have hmem : ((⟨s, hs⟩, ⟨t, ht⟩) : S × S) ∈ R n :=
    mem_ofPred_eq.mpr (hst.trans (by gcongr; exact le_max_left D 1))
  have hle : ENNReal.ofReal (w ^ n) * ‖f t ω - f s ω‖ₑ ≤
      ∑' n, ENNReal.ofReal (w ^ n) * M n ω :=
    (mul_le_mul_right (le_biSup (fun p : S × S ↦ ‖f p.2 ω - f p.1 ω‖ₑ) hmem) _).trans
        (le_tsum (fun n ↦ ENNReal.ofReal (w ^ n) * M n ω) n)
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_iff_le_toReal hω.ne, inv_pow, inv_mul_le_iff₀ (by positivity)] at hle
  rwa [mul_comm]

/-- **Almost sure Hölder paths over a countable set.** Let `f` be a real field on a
finite-dimensional real normed space, Gaussian on a countable bounded set `S`, with canonical
distance `d(s, t) ≤ C ‖s − t‖^α` for `s, t ∈ S`. Then for every `γ` with `0 ≤ γ < α` almost every
path of `f` is `γ`-Hölder on `S`. -/
theorem ae_exists_holderOnWith_of_canonicalDist_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → Ω → ℝ} {S : Set E}
    (hf : IsGaussianProcess (fun t : S ↦ f t) P) (hS : S.Countable) (hSb : Bornology.IsBounded S)
    (hd : ∀ s ∈ S, ∀ t ∈ S, canonicalDist f P s t ≤ C * dist s t ^ α) {γ : ℝ≥0} (hγ : γ < α) :
    ∀ᵐ ω ∂P, ∃ K : ℝ≥0, HolderOnWith K γ (fun t ↦ f t ω) S := by
  have hα : 0 < α := γ.coe_nonneg.trans_lt hγ
  obtain ⟨D, hD, hSD⟩ : ∃ D : ℝ, 0 < D ∧ ∀ s ∈ S, ∀ t ∈ S, dist s t ≤ D := by
    obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hSb
    exact ⟨max D 1, lt_max_of_lt_right one_pos, fun s hs t ht ↦ le_max_of_le_left (hD hs ht)⟩
  -- It suffices to treat a positive exponent.
  obtain ⟨γ', hγγ', hγ'⟩ := exists_between (Real.lt_toNNReal_iff_coe_lt.mpr hγ)
  rw [Real.lt_toNNReal_iff_coe_lt] at hγ'
  have hγ'0 : 0 < (γ' : ℝ) := NNReal.coe_pos.mpr (zero_le.trans_lt hγγ')
  filter_upwards [hf.ae_exists_forall_abs_sub_le_mul_pow hS hSb hα hd hγ' D] with ω ⟨L, hL, hLn⟩
  refine HolderOnWith.exists_holderOnWith_of_le (r := γ') ⟨(L * (2 / D) ^ (γ' : ℝ)).toNNReal,
    HolderOnWith.of_dist_le fun s hs t ht ↦ ?_⟩ hγγ'.le hSb
  rw [Real.coe_toNNReal _ (by positivity)]
  rcases (dist_nonneg (x := s) (y := t)).eq_or_lt with hst | hst
  · have hlim : Tendsto (fun n : ℕ ↦ L * ((2⁻¹ : ℝ) ^ (γ' : ℝ)) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1) hγ'0)).const_mul L
    rw [Real.dist_eq, abs_sub_comm]
    exact (ge_of_tendsto' hlim fun n ↦ hLn n s hs t ht (hst ▸ by positivity)).trans
      (by positivity)
  -- Choose `n` with `D 2^(-n-1) < ‖s − t‖ ≤ D 2^(-n)`.
  obtain ⟨n, hn1, hn⟩ := exists_nat_pow_near_of_lt_one (div_pos (hst) hD)
    ((div_le_one hD).mpr (hSD s hs t ht)) (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)
  have hn2 : (2⁻¹ : ℝ) ^ n ≤ 2 / D * dist s t := by
    rw [pow_succ, ← div_eq_mul_inv, div_lt_iff₀ two_pos] at hn1
    exact hn1.le.trans_eq (by ring)
  calc dist (f s ω) (f t ω) = |f t ω - f s ω| := by rw [Real.dist_eq, abs_sub_comm]
    _ ≤ L * ((2⁻¹ : ℝ) ^ (γ' : ℝ)) ^ n :=
        hLn n s hs t ht (by rwa [div_le_iff₀ hD, mul_comm] at hn)
    _ = L * ((2⁻¹ : ℝ) ^ n) ^ (γ' : ℝ) := by rw [Real.rpow_pow_comm (by norm_num)]
    _ ≤ L * (2 / D * dist s t) ^ (γ' : ℝ) := by gcongr
    _ = L * (2 / D) ^ (γ' : ℝ) * dist s t ^ (γ' : ℝ) := by
        rw [Real.mul_rpow (by positivity) dist_nonneg, mul_assoc]

/-- A Gaussian field with canonical distance `O(‖s − t‖^α)` agrees almost surely, on a countable
dense set `S`, with a measurable field whose paths, on a measurable full event, are `γ`-Hölder on
the bounded parts of `S` for every `γ < α`. -/
private theorem exists_measurable_holderOnWith_dense {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → Ω → ℝ} (hf : IsGaussianProcess f P)
    (hd : ∀ s t, canonicalDist f P s t ≤ C * dist s t ^ α) :
    ∃ (S : Set E) (g : E → Ω → ℝ) (G : Set Ω), Dense S ∧ (∀ t, Measurable (g t)) ∧
      MeasurableSet G ∧ (∀ᵐ ω ∂P, ω ∈ G ∧ ∀ s ∈ S, f s ω = g s ω) ∧
      ∀ ω ∈ G, ∀ γ : ℝ≥0, γ < α → ∀ n : ℕ,
        ∃ K : ℝ≥0, HolderOnWith K γ (fun t ↦ g t ω) (S ∩ ball 0 n) := by
  have : SeparableSpace E :=
    (finBasis ℝ E).equivFun.symm.surjective.denseRange.separableSpace
      (LinearMap.continuous_of_finiteDimensional _)
  obtain ⟨S, hS, hSd⟩ := exists_countable_dense E
  -- It suffices to consider a sequence `u k` of exponents that tends to `α`.
  obtain ⟨u, -, hu, hulim⟩ := exists_seq_strictMono_tendsto α
  have hagree : ∀ᵐ ω ∂P, ∀ s ∈ S, f s ω = (hf.aemeasurable s).mk (f s) ω :=
    (ae_ball_iff hS).mpr fun s _ ↦ (hf.aemeasurable s).ae_eq_mk
  have hgood : ∀ᵐ ω ∂P, ∀ k n : ℕ, (u k).toNNReal < α → ∃ K : ℝ≥0,
      HolderOnWith K (u k).toNNReal (fun t ↦ (hf.aemeasurable t).mk (f t) ω) (S ∩ ball 0 n) := by
    refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun n ↦ eventually_imp_distrib_left.mpr fun hk ↦ ?_
    filter_upwards [hagree, (hf.comp_right ((↑) : ↥(S ∩ ball 0 n) → E)
      ).ae_exists_holderOnWith_of_canonicalDist_le (γ := (u k).toNNReal) (hS.mono inter_subset_left)
      (isBounded_ball.subset inter_subset_right) (fun s _ t _ ↦ hd s t) hk] with ω h₁ ⟨K, hK⟩
    exact ⟨K, hK.congr fun s hs ↦ h₁ s hs.1⟩
  obtain ⟨G, hGae, hGm, hG⟩ := hgood.exists_measurable_mem
  refine ⟨S, fun t ↦ (hf.aemeasurable t).mk (f t), G, hSd,
    fun t ↦ (hf.aemeasurable t).measurable_mk, hGm, by filter_upwards [hGae, hagree] with ω h₁ h₂
      using ⟨h₁, h₂⟩, fun ω hω γ hγ n ↦ ?_⟩
  obtain ⟨k, hk⟩ := (hulim.eventually (lt_mem_nhds hγ)).exists
  have hk' : (u k).toNNReal < α := by
    rw [Real.coe_toNNReal _ (γ.coe_nonneg.trans hk.le)]
    exact hu k
  exact HolderOnWith.exists_holderOnWith_of_le (hG ω hω k n hk')
    (NNReal.le_toNNReal_of_coe_le hk.le) (isBounded_ball.subset inter_subset_right)

/-- **Hölder continuity of Gaussian fields.** A real Gaussian field `f` on a finite-dimensional real
normed space whose canonical distance satisfies `d(s, t) ≤ C ‖s − t‖^α` has a modification with
measurable coordinates, every path of which is `γ`-Hölder on every bounded set for every `γ` with
`0 ≤ γ < α`. The field need not be centred. -/
theorem exists_holder_modification {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → Ω → ℝ} (hf : IsGaussianProcess f P)
    (hd : ∀ s t, canonicalDist f P s t ≤ C * dist s t ^ α) :
    ∃ f' : E → Ω → ℝ, (∀ t, Measurable (f' t)) ∧ (∀ t, f' t =ᵐ[P] f t) ∧
      ∀ ω, ∀ γ : ℝ≥0, γ < α → ∀ B : Set E, Bornology.IsBounded B →
        ∃ K : ℝ≥0, HolderOnWith K γ (fun t ↦ f' t ω) B := by
  rcases le_or_gt α 0 with hα | hα
  · exact ⟨fun t ↦ (hf.aemeasurable t).mk (f t), fun t ↦ (hf.aemeasurable t).measurable_mk,
      fun t ↦ (hf.aemeasurable t).ae_eq_mk.symm,
      fun ω γ hγ ↦ absurd (hγ.trans_le hα) γ.coe_nonneg.not_gt⟩
  obtain ⟨S, g, G, hS, hgm, hGm, hae, hG⟩ := hf.exists_measurable_holderOnWith_dense hd
  -- The modification: on `G` the extension from `S` by continuity, else `0`.
  set f' : E → Ω → ℝ := fun t ↦ G.indicator fun ω ↦ extendFrom S (fun s ↦ g s ω) t
  have hnhds {n : ℕ} {t : E} (ht : t ∈ ball (0 : E) n) : 𝓝[S ∩ ball 0 n] t = 𝓝[S] t :=
    nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht))
  have hsub (n : ℕ) : ball (0 : E) n ⊆ closure (S ∩ ball 0 n) := by
    rw [inter_comm]
    exact hS.open_subset_closure_inter isOpen_ball
  obtain ⟨γ₀, hγ₀, hγ₀α⟩ := exists_between (Real.toNNReal_pos.mpr hα)
  have hlim {ω : Ω} (hω : ω ∈ G) (t : E) :
      Tendsto (fun s ↦ g s ω) (𝓝[S] t) (𝓝 (f' t ω)) := by
    obtain ⟨n, hn⟩ := exists_nat_gt ‖t‖
    have ht : t ∈ ball (0 : E) n := mem_ball_zero_iff.mpr hn
    obtain ⟨K, hK⟩ := hG ω hω γ₀ (Real.lt_toNNReal_iff_coe_lt.mp hγ₀α) n
    simp only [f', indicator_of_mem hω]
    exact tendsto_extendFrom ⟨_, hnhds ht ▸ hK.tendsto_extendFrom hγ₀ (hsub n ht)⟩
  choose a haS ha using fun t ↦ mem_closure_iff_seq_limit.mp (hS t)
  have hlima {ω : Ω} (hω : ω ∈ G) (t : E) : Tendsto (fun m ↦ g (a t m) ω) atTop (𝓝 (f' t ω)) :=
    (hlim hω t).comp (tendsto_nhdsWithin_iff.mpr ⟨ha t, .of_forall (haS t)⟩)
  refine ⟨f', fun t ↦ ?_, fun t ↦ ?_, fun ω γ hγ B hB ↦ ?_⟩
  · refine measurable_of_tendsto_metrizable (f := fun m ↦ G.indicator (g (a t m)))
      (fun m ↦ (hgm _).indicator hGm) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    by_cases hω : ω ∈ G
    · simpa only [indicator_of_mem hω] using hlima hω t
    · simp [f', indicator_of_notMem hω]
  · have h0 : Tendsto (fun m ↦ C * dist (a t m) t ^ α) atTop (𝓝 0) := by
      simpa [Real.zero_rpow hα.ne'] using
        ((tendsto_iff_dist_tendsto_zero.mp (ha t)).rpow_const (.inr hα.le)).const_mul C
    refine hf.isSecondOrderField.ae_eq_of_tendsto_canonicalDist
      (squeeze_zero (fun m ↦ canonicalDist_nonneg ..) (fun m ↦ hd _ _) h0) ?_
    filter_upwards [hae] with ω ⟨hω, h⟩
    simpa only [h _ (haS t _)] using hlima hω t
  by_cases hω : ω ∈ G
  · obtain ⟨r, -, hr⟩ := hB.subset_ball_lt 0 0
    obtain ⟨n, hn⟩ := exists_nat_ge r
    obtain ⟨K, hK⟩ := hG ω hω γ hγ n
    have hev {t : E} (ht : t ∈ B) : ∀ᶠ m in atTop, a t m ∈ S ∩ ball 0 n :=
      ((ha t).eventually (isOpen_ball.mem_nhds (ball_subset_ball hn (hr ht)))).mono
        fun m hm ↦ ⟨haS t m, hm⟩
    have hK' : Continuous fun x : ℝ≥0∞ ↦ (K : ℝ≥0∞) * x ^ (γ : ℝ) :=
      (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp ENNReal.continuous_rpow_const
    refine ⟨K, fun s hs t ht ↦ le_of_tendsto_of_tendsto ((hlima hω s).edist (hlima hω t))
      ((hK'.tendsto _).comp ((ha s).edist (ha t))) ?_⟩
    filter_upwards [hev hs, hev ht] with m h₁ h₂ using hK _ h₁ _ h₂
  · exact ⟨0, fun s _ t _ ↦ by simp [f', indicator_of_notMem hω]⟩

/-- **The spectral criterion for Hölder continuity.** Let `f` be a real Gaussian field on a
finite-dimensional real inner product space, second-order stationary, whose stationary covariance is
the characteristic function of a measure `F`. If `F` has an absolute moment of order `ε ≤ 2`,
then `f` has a modification with measurable coordinates, every path of which is `γ`-Hölder on every
bounded set for every `γ` with `0 ≤ γ < ε / 2`. The field need not be centred. -/
theorem exists_holder_modification_of_spectralMoment {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {f : E → Ω → ℝ} (hf : IsGaussianProcess f P) (hstat : IsSecondOrderStationary f P)
    {F : Measure E} (hF : ∀ h, charFun F h = stationaryCov f P h) {ε : ℝ}
    (hε2 : ε ≤ 2) (hmom : Integrable (fun x ↦ ‖x‖ ^ ε) F) :
    ∃ f' : E → Ω → ℝ, (∀ t, Measurable (f' t)) ∧ (∀ t, f' t =ᵐ[P] f t) ∧
      ∀ ω, ∀ γ : ℝ≥0, γ < ε / 2 → ∀ B : Set E, Bornology.IsBounded B →
        ∃ K : ℝ≥0, HolderOnWith K γ (fun t ↦ f' t ω) B := by
  have := hf.isProbabilityMeasure
  rcases le_or_gt 0 ε with hε | hε
  · exact hf.exists_holder_modification (hstat.canonicalDist_le_of_spectralMoment hF hε hε2 hmom)
  · exact ⟨fun t ↦ (hf.aemeasurable t).mk (f t), fun t ↦ (hf.aemeasurable t).measurable_mk,
      fun t ↦ (hf.aemeasurable t).ae_eq_mk.symm,
      fun ω γ hγ ↦ absurd (hγ.trans (by linarith)) γ.coe_nonneg.not_gt⟩

end ProbabilityTheory.IsGaussianProcess
