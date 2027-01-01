/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.MomentBound.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane
import TauCeti.Analysis.Normed.Module.SteinhausSum.CentralLimit
import TauCeti.Analysis.Normed.Module.RademacherSum.Hypercontractive
import TauCeti.Probability.Distributions.Steinhaus.Affine
import TauCeti.Probability.Distributions.Steinhaus.Comparison
import TauCeti.Probability.Distributions.Steinhaus.Moment
import TauCeti.Probability.RandomSums.Norm.Tensorization

/-!
# Positive moment multipliers for complex random sums

Uniform phases and standard circular Gaussians admit a finite multiplier between any two
positive finite moments, uniformly over the number of summands and the complex seminormed
space. The phase estimate follows from the real-sign Kahane comparisons; the same multiplier
passes to circular Gaussians through normalized phase blocks. Every uniform comparison of
Steinhaus moments transfers in this way. For `1 < p ≤ q` the real-sign hypercontractive
inequality gives the multiplier `4 √((q - 1) / (p - 1))`, whose square-root growth in `q`
controls exponential square moments. When the ratio of the exponents is a natural number `k`, the
affine phase estimate tensorizes to the multiplier `√k`
(`TauCeti.momentBound_sqrt_natCast_of_isUnitLaw_or_isStandardGaussianLaw`).

If the constant does not matter, there is a finite multiplier from the moments of any nonzero order
to those of any finite order (`TauCeti.exists_momentBound_of_isUnitLaw_or_isStandardGaussianLaw`).

The results are stated using `TauCeti.MomentBound`, so they apply to finite subsums of an
infinite series and transfer convergence between moment exponents.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§6.1–6.2, pp. 10–26.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- A uniform comparison `U_q ≤ K U_p` of the Steinhaus moments of all finite families in `E`
is a moment multiplier for the complex unit law and for the standard circular Gaussian law. -/
theorem momentBound_of_isUnitLaw_or_isStandardGaussianLaw_of_steinhausMoment_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ν : Measure ℂ} [IsProbabilityMeasure ν]
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) {p q : ℝ} (hp : 0 < p) {K : ℝ≥0}
    (h : ∀ (n : ℕ) (x : Fin n → E), steinhausMoment q x ≤ K * steinhausMoment p x) :
    MomentBound ν E (.ofReal q) (.ofReal p) K := by
  rcases hν with hν | hν
  · rw [Measure.isUnitLaw_iff_eq_phaseLaw.1 hν]
    apply momentBound_iff.2
    intro n x
    rw [← Measure.lawNorm_def, ← Measure.lawNorm_def, Measure.lawNorm_phaseLaw,
      Measure.lawNorm_phaseLaw, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (h n x)
  · rw [Measure.isStandardGaussianLaw_iff_eq_properComplexGaussianScalar.1 hν]
    apply momentBound_iff.2
    intro n x
    simpa only [ENNReal.ofReal_coe_nnreal] using
      eLpNorm_complexGaussianSum_le_mul_of_steinhausMoment_le hp h x

/-- A complex unit law or standard circular Gaussian law admits a uniform finite multiplier
from any positive finite moment to any other, through any intermediate exponent `1 ≤ s`. This
multiplier need not be optimal, and the complex seminormed target need not be complete. -/
theorem momentBound_of_isUnitLaw_or_isStandardGaussianLaw
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {ν : Measure ℂ} [IsProbabilityMeasure ν]
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) {p q s : ℝ} (hp : 0 < p) (hs : 1 ≤ s) :
    MomentBound ν E (.ofReal q) (.ofReal p)
      (4 * kahaneConst s q * kahaneConst p s) := by
  refine MomentBound.of_separationQuotient
    (momentBound_of_isUnitLaw_or_isStandardGaussianLaw_of_steinhausMoment_le hν hp
      fun n x ↦ steinhausMoment_le_mul_of_eLpNorm_le (by positivity) x ?_)
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using
    (independentPhases_addCircle (ι := Fin n)).eLpNorm_sum_smul_le_mul_eLpNorm_sum_smul
      x (p := q) hp hs

/-- For a complex unit or standard circular Gaussian probability law, there is a finite multiplier
from the moment norms of any order `p ≠ 0`, possibly infinite, to those of any order `q ≠ ∞`,
possibly zero, of random sums in a complex seminormed space. -/
theorem exists_momentBound_of_isUnitLaw_or_isStandardGaussianLaw
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {ν : Measure ℂ} [IsProbabilityMeasure ν]
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) {p q : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ ∞) :
    ∃ K : ℝ≥0, MomentBound ν E q p K :=
  exists_momentBound_of_forall_ofReal
    (fun hp _ ↦ ⟨_, momentBound_of_isUnitLaw_or_isStandardGaussianLaw hν hp le_rfl⟩) hp hq

/-- **Hypercontractive moment multipliers for complex random sums.** For `1 < p ≤ q`, the
complex unit law and the standard circular Gaussian law admit the multiplier
`4 √((q - 1) / (p - 1))` from the `p`-th to the `q`-th moment, uniformly over the number of
summands and the complex seminormed space. It grows like the square root of `q`, which gives
exponential square integrability of phase sums. -/
theorem momentBound_four_mul_sqrt_of_isUnitLaw_or_isStandardGaussianLaw
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {ν : Measure ℂ} [IsProbabilityMeasure ν]
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    MomentBound ν E (.ofReal q) (.ofReal p) (4 * (√((q - 1) / (p - 1))).toNNReal) := by
  refine MomentBound.of_separationQuotient
    (momentBound_of_isUnitLaw_or_isStandardGaussianLaw_of_steinhausMoment_le hν
      (by linarith) fun n x ↦ steinhausMoment_le_mul_of_eLpNorm_le (by positivity) x ?_)
  rw [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact IndependentPhases.eLpNorm_sum_smul_le_mul_eLpNorm_sum_smul_of_rademacherMoment_le
    independentPhases_addCircle (by linarith) (by linarith) (rademacherMoment_le_sqrt_mul hp hpq x)

/-- **Moment multipliers at integer ratios of the exponents.** For `0 < p` and a natural number
`k ≥ 1`, the complex unit law and the standard circular Gaussian law admit the multiplier `√k` from
the `p`-th to the `k p`-th moment, uniformly over the number of summands and the complex seminormed
space. -/
theorem momentBound_sqrt_natCast_of_isUnitLaw_or_isStandardGaussianLaw
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {ν : Measure ℂ} [IsProbabilityMeasure ν]
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : k ≠ 0) :
    MomentBound ν E (.ofReal (k * p)) (.ofReal p) (NNReal.sqrt k) := by
  refine MomentBound.of_separationQuotient
    (momentBound_of_isUnitLaw_or_isStandardGaussianLaw_of_steinhausMoment_le hν hp fun n x ↦
      steinhausMoment_le_mul_of_eLpNorm_le (NNReal.coe_nonneg _) x ?_)
  have hr := independentPhases_addCircle (ι := Fin n)
  have hk1 : (1 : ℝ≥0∞) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  have hk0 : (NNReal.sqrt k : ℝ≥0∞) ≠ 0 := by simpa using hk
  -- Tensorize the affine estimate with dilation `(√k)⁻¹`.
  let c : ℂ := ((NNReal.sqrt k)⁻¹ : ℝ≥0)
  have hc : ‖c‖ₑ = (NNReal.sqrt k : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.coe_inv (by simpa using hk), eNorm_eq_nnNorm, Complex.nnNorm_real,
      NNReal.nnNorm_eq]
  have hc1 : k * ‖c‖ ^ 2 ≤ 1 := by
    simp [c, hk]
  have h := Probability.phaseLaw.eNorm_mul_lawNorm_le_of_forall
    (ENNReal.ofReal_pos.2 hp).ne' (le_mul_of_one_le_left' hk1)
    (Probability.eLpNorm_add_mul_smul_phaseLaw_natCast_mul_le hk hc1 (.ofReal p)) x
  rw [hr.eLpNorm_sum_smul_eq_lawNorm, hr.eLpNorm_sum_smul_eq_lawNorm,
    ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
  rwa [hc, ENNReal.inv_mul_le_iff hk0 ENNReal.coe_ne_top] at h

end TauCeti
