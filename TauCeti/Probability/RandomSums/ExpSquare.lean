/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.Basic
public import TauCeti.Probability.Distributions.Rademacher.Realization
public import TauCeti.Probability.Distributions.Steinhaus.PhaseLaw
public import TauCeti.Analysis.Normed.Module.GaussianSum.ExpSquare
public import TauCeti.Probability.Moments.ExpSquare
import TauCeti.Analysis.Normed.Module.GaussianSum.CentralLimit
import TauCeti.Analysis.Normed.Module.RademacherSum.Hypercontractive
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.HasLaw
import TauCeti.Probability.RandomSums.MomentBound.Complex

/-!
# Exponential square integrability of Rademacher, phase and Gaussian sums

Let `S = ∑ i, aᵢ xᵢ` be a finite sum whose coefficients `aᵢ` are, on any probability space,
independent real Rademacher signs or independent real standard Gaussians in a real normed space,
or independent standard circular Gaussians, with second absolute moment one, in a complex normed
space. Its moments are hypercontractive: `‖S‖_q ≤ √((q - 1) / (p - 1)) ‖S‖_p` for `1 < p ≤ q`.
For signs this is the hypercontractive Rademacher comparison, and for Gaussians it follows from it
by the central limit transfer of Rademacher moment comparisons. A circular Gaussian sum is a real
Gaussian sum of twice as many vectors in the underlying real space, so it has the same
hypercontractive constant.

At `p = 2` and `q = 2k` the even moments of `S` grow factorially, so the exponential square
moment of `S` is bounded by a geometric series in its second moment `v = 𝔼 ‖S‖²`: if `0 ≤ δ` and
`2e δ v < 1`, then `exp (δ ‖S‖²)` is integrable and `𝔼 exp (δ ‖S‖²) ≤ (1 - 2e δ v)⁻¹`.

For independent uniform phases or standard circular Gaussians in a complex space the even moments
satisfy the better bound `‖S‖_{2k} ≤ √k ‖S‖₂`
(`TauCeti.momentBound_sqrt_natCast_of_isUnitLaw_or_isStandardGaussianLaw`), so `2e` improves to `e`:
if `0 ≤ δ` and `e δ v < 1`, then `𝔼 exp (δ ‖S‖²) ≤ (1 - e δ v)⁻¹`. The second moment depends only on
the coefficient law, and we express it through `MeasureTheory.Measure.lawNorm`.

## Main results

* `ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_rademacherMeasure_le_sqrt_mul`,
  `ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_gaussianReal_le_sqrt_mul`,
  `ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_properComplexGaussianScalar_le_sqrt_mul`:
  hypercontractive moments of sums with independent sign, real standard Gaussian or standard
  circular Gaussian coefficients.
* `ProbabilityTheory.iIndepFun.integrable_exp_mul_norm_sq_sum_smul`,
  `ProbabilityTheory.iIndepFun.integral_exp_mul_norm_sq_sum_smul_le`: the exponential square
  bound for signs and real standard Gaussians.
* `ProbabilityTheory.iIndepFun.integrable_exp_mul_norm_sq_sum_smul_complex`,
  `ProbabilityTheory.iIndepFun.integral_exp_mul_norm_sq_sum_smul_complex_le`: the exponential
  square bound for uniform phases and standard circular Gaussians.
* `ProbabilityTheory.iIndepFun.integrable_exp_mul_norm_sq_sum_smul_gaussianReal_iff`,
  `ProbabilityTheory.iIndepFun.integrable_exp_mul_norm_sq_sum_smul_properComplexGaussianScalar_iff`:
  for Gaussian coefficients, the exact integrability thresholds `2 δ σ² < 1` in the real case and
  `δ σ² < 1` in the circular case, where `σ` is the weak `L²` norm of the family over the scalar
  field, on any realization.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.2.7, p. 24.
-/

public section

open MeasureTheory Real
open TauCeti.Probability (phaseLaw rademacherMeasure properComplexGaussianScalar
  memLp_id_properComplexGaussianScalar)
open scoped ENNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}

/-- **Hypercontractive moments of Rademacher sums on any realization.** For independent real
Rademacher coefficients `rᵢ` and `1 < p ≤ q`,
`‖∑ i, rᵢ xᵢ‖_q ≤ √((q - 1) / (p - 1)) ‖∑ i, rᵢ xᵢ‖_p` in any real seminormed space. -/
theorem eLpNorm_sum_smul_rademacherMeasure_le_sqrt_mul [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ι → Ω → ℝ} (hi : iIndepFun r μ)
    (hr : ∀ i, HasLaw (r i) rademacherMeasure μ) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (x : ι → E) :
    eLpNorm (fun ω ↦ ∑ i, r i ω • x i) (.ofReal q) μ ≤
      ENNReal.ofReal √((q - 1) / (p - 1)) * eLpNorm (fun ω ↦ ∑ i, r i ω • x i) (.ofReal p) μ := by
  classical
  rw [hi.eLpNorm_sum_smul_eq_ofReal_rademacherMoment hr (by linarith) x,
    hi.eLpNorm_sum_smul_eq_ofReal_rademacherMoment hr (by linarith) x,
    ← ENNReal.ofReal_mul (sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (TauCeti.rademacherMoment_le_sqrt_mul hp hpq x)

/-- **Hypercontractive moments of real Gaussian sums on any realization.** For independent real
standard Gaussian coefficients `gᵢ` and `1 < p ≤ q`,
`‖∑ i, gᵢ xᵢ‖_q ≤ √((q - 1) / (p - 1)) ‖∑ i, gᵢ xᵢ‖_p` in any real normed space. -/
theorem eLpNorm_sum_smul_gaussianReal_le_sqrt_mul [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ι → Ω → ℝ} (hi : iIndepFun g μ) (hg : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) (x : ι → E) :
    eLpNorm (fun ω ↦ ∑ i, g i ω • x i) (.ofReal q) μ ≤
      ENNReal.ofReal √((q - 1) / (p - 1)) * eLpNorm (fun ω ↦ ∑ i, g i ω • x i) (.ofReal p) μ :=
  hi.eLpNorm_sum_smul_gaussianReal_le_mul_of_rademacherMoment_le hg (by linarith)
    (fun _ y ↦ by classical exact TauCeti.rademacherMoment_le_sqrt_mul hp hpq y) x

/-- **Hypercontractive moments of circular Gaussian sums on any realization.** For independent
standard circular Gaussian coefficients `γᵢ`, with second absolute moment one, and `1 < p ≤ q`,
`‖∑ i, γᵢ xᵢ‖_q ≤ √((q - 1) / (p - 1)) ‖∑ i, γᵢ xᵢ‖_p` in any complex seminormed space. -/
theorem eLpNorm_sum_smul_properComplexGaussianScalar_le_sqrt_mul [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] {γ : ι → Ω → ℂ} (hi : iIndepFun γ μ)
    (hγ : ∀ i, HasLaw (γ i) properComplexGaussianScalar μ) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (x : ι → E) :
    eLpNorm (fun ω ↦ ∑ i, γ i ω • x i) (.ofReal q) μ ≤
      ENNReal.ofReal √((q - 1) / (p - 1)) * eLpNorm (fun ω ↦ ∑ i, γ i ω • x i) (.ofReal p) μ := by
  -- Prove the comparison on the separation quotient, a complex normed space, and transfer it.
  refine hi.eLpNorm_finsetSum_smul_le_of_momentBound hγ (TauCeti.MomentBound.of_separationQuotient
    (TauCeti.momentBound_iff.2 fun n y ↦ ?_)) x Finset.univ
  exact TauCeti.eLpNorm_complexGaussianSum_le_mul_of_rademacherMoment_le (by linarith)
    (fun _ y ↦ by classical exact TauCeti.rademacherMoment_le_sqrt_mul hp hpq y) y

/-- The hypotheses of the exponential square bound for a sum `S = ∑ i, aᵢ xᵢ` with independent
real coefficients of law `ν`, given hypercontractive moments from `L²`: `S` is a.e. strongly
measurable, its `L²` norm is `ν.lawNorm 2 x`, and `‖S‖_{2k} ≤ √(2k - 1) ‖S‖₂` for `k ≥ 1`. -/
private theorem hypercontractive_sum_smul_of_le [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure ℝ} {a : ι → Ω → ℝ} (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) ν μ) (x : ι → E)
    (hS : ∀ q : ℝ, 2 ≤ q → eLpNorm (fun ω ↦ ∑ i, a i ω • x i) (.ofReal q) μ ≤
      ENNReal.ofReal √((q - 1) / (2 - 1)) * eLpNorm (fun ω ↦ ∑ i, a i ω • x i) (.ofReal 2) μ) :
    AEStronglyMeasurable (fun ω ↦ ∑ i, a i ω • x i) μ ∧
      eLpNorm (fun ω ↦ ∑ i, a i ω • x i) 2 μ = ν.lawNorm 2 x ∧
      ∀ k : ℕ, 1 ≤ k → eLpNorm (fun ω ↦ ∑ i, a i ω • x i) (2 * k) μ ≤
        ENNReal.ofReal √(2 * k - 1) * eLpNorm (fun ω ↦ ∑ i, a i ω • x i) 2 μ := by
  refine ⟨Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (ha i).aemeasurable.aestronglyMeasurable.smul_const (x i),
    hi.eLpNorm_sum_smul_eq_lawNorm ha 2 x, fun k hk ↦ ?_⟩
  have hk' : (2 : ℝ) ≤ 2 * k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hexp : ENNReal.ofReal (2 * k) = 2 * k := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  have h := hS _ hk'
  rwa [hexp, ENNReal.ofReal_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, div_one] at h

section Real

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure ℝ} {a : ι → Ω → ℝ}

/-- The hypotheses of the exponential square bound for a sum with independent sign or standard
Gaussian coefficients: the random sum is a.e. strongly measurable, has finite `L²` norm
`ν.lawNorm 2 x < ∞`, and its moments satisfy `‖S‖_{2k} ≤ √(2k - 1) ‖S‖₂` for `k ≥ 1`. -/
private theorem hypercontractive_sum_smul
    (hν : ν = rademacherMeasure ∨ ν = gaussianReal 0 1) (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (x : ι → E) :
    AEStronglyMeasurable (fun ω ↦ ∑ i, a i ω • x i) μ ∧
      eLpNorm (fun ω ↦ ∑ i, a i ω • x i) 2 μ = ν.lawNorm 2 x ∧ ν.lawNorm 2 x ≠ ∞ ∧
      ∀ k : ℕ, 1 ≤ k → eLpNorm (fun ω ↦ ∑ i, a i ω • x i) (2 * k) μ ≤
        ENNReal.ofReal √(2 * k - 1) * eLpNorm (fun ω ↦ ∑ i, a i ω • x i) 2 μ := by
  classical
  rcases hν with rfl | rfl
  · obtain ⟨hS, h2, hmom⟩ := hypercontractive_sum_smul_of_le hi ha x fun q hq ↦
      hi.eLpNorm_sum_smul_rademacherMeasure_le_sqrt_mul ha one_lt_two hq x
    exact ⟨hS, h2, by simp [Measure.lawNorm_rademacherMeasure_two], hmom⟩
  · obtain ⟨hS, h2, hmom⟩ := hypercontractive_sum_smul_of_le hi ha x fun q hq ↦
      hi.eLpNorm_sum_smul_gaussianReal_le_sqrt_mul ha one_lt_two hq x
    exact ⟨hS, h2, by simp [Measure.lawNorm_gaussianReal_two], hmom⟩

/-- **Exponential square integrability of Rademacher and Gaussian sums.** If the coefficients
`aᵢ` are independent with common law `ν`, either the real Rademacher law or the real standard
Gaussian law, then `exp (δ ‖∑ i, aᵢ xᵢ‖²)` is integrable whenever `2e δ v < 1`, where
`v = (ν.lawNorm 2 x) ^ 2` is the second moment of the sum. -/
theorem integrable_exp_mul_norm_sq_sum_smul
    (hν : ν = rademacherMeasure ∨ ν = gaussianReal 0 1) (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (x : ι → E) {δ : ℝ}
    (hsmall : 2 * exp 1 * δ * (ν.lawNorm 2 x).toReal ^ 2 < 1) :
    Integrable (fun ω ↦ exp (δ * ‖∑ i, a i ω • x i‖ ^ 2)) μ := by
  have : IsProbabilityMeasure μ := hi.isProbabilityMeasure
  obtain ⟨hS, h2, hfin, hmom⟩ := hypercontractive_sum_smul hν hi ha x
  exact hS.integrable_exp_mul_norm_sq_of_eLpNorm_le_sqrt_mul prob_le_one (h2 ▸ hfin) 1
    (by simpa only [ENNReal.coe_one, one_mul] using hmom)
    (by rw [NNReal.coe_one, one_pow, mul_one]; exact h2 ▸ hsmall)

/-- **Exponential square bound for Rademacher and Gaussian sums.** If the coefficients `aᵢ` are
independent with common law `ν`, either the real Rademacher law or the real standard Gaussian
law, then `𝔼 exp (δ ‖∑ i, aᵢ xᵢ‖²) ≤ (1 - 2e δ v)⁻¹` for every `0 ≤ δ` with `2e δ v < 1`,
where `v = (ν.lawNorm 2 x) ^ 2` is the second moment of the sum. -/
theorem integral_exp_mul_norm_sq_sum_smul_le
    (hν : ν = rademacherMeasure ∨ ν = gaussianReal 0 1) (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (x : ι → E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : 2 * exp 1 * δ * (ν.lawNorm 2 x).toReal ^ 2 < 1) :
    ∫ ω, exp (δ * ‖∑ i, a i ω • x i‖ ^ 2) ∂μ ≤
      (1 - 2 * exp 1 * δ * (ν.lawNorm 2 x).toReal ^ 2)⁻¹ := by
  have : IsProbabilityMeasure μ := hi.isProbabilityMeasure
  obtain ⟨hS, h2, hfin, hmom⟩ := hypercontractive_sum_smul hν hi ha x
  have h := hS.integral_exp_mul_norm_sq_le_of_eLpNorm_le_sqrt_mul prob_le_one (h2 ▸ hfin) 1
    (by simpa only [ENNReal.coe_one, one_mul] using hmom) hδ
    (by rw [NNReal.coe_one, one_pow, mul_one]; exact h2 ▸ hsmall)
  rwa [NNReal.coe_one, one_pow, mul_one, h2] at h

/-- **Exact exponential square integrability of real Gaussian sums on any realization.** For a
finite family `x` and independent real standard Gaussian coefficients `aᵢ`,
`exp (δ ‖∑ i, aᵢ xᵢ‖²)` is integrable exactly when `2 δ σ² < 1`, where `σ` is the weak `L²` norm
of `x`, the largest standard deviation of a scalar projection `f (∑ i, aᵢ xᵢ)` with `‖f‖ ≤ 1`. -/
theorem integrable_exp_mul_norm_sq_sum_smul_gaussianReal_iff (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) (gaussianReal 0 1) μ) (x : ι → E) (δ : ℝ) :
    Integrable (fun ω ↦ exp (δ * ‖∑ i, a i ω • x i‖ ^ 2)) μ ↔
      2 * δ * TauCeti.weakLpNorm (𝕜 := ℝ) 2 x ^ 2 < 1 := by
  have hlaw : HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ a i ω))
      (stdGaussian (EuclideanSpace ℝ ι)) μ :=
    (HasLaw.mk (by fun_prop) map_pi_eq_stdGaussian).fun_comp (hi.hasLaw_pi ha)
  have hc : Continuous fun v ↦ exp (δ * ‖TauCeti.gaussianSumCLM x v‖ ^ 2) := by fun_prop
  rw [← TauCeti.integrable_exp_mul_norm_sq_gaussianSumCLM_iff,
    ← hlaw.integrable_comp_iff hc.aestronglyMeasurable]
  simp [Function.comp_def, TauCeti.gaussianSumCLM_apply]

end Real

section Complex

variable [NormedAddCommGroup E] [NormedSpace ℂ E] {ν : Measure ℂ} {a : ι → Ω → ℂ}

/-- The hypotheses of the exponential square bound for a sum with independent uniform phase or
standard circular Gaussian coefficients: the random sum is a.e. strongly measurable, has finite
`L²` norm `ν.lawNorm 2 x < ∞`, and its moments satisfy `‖S‖_{2k} ≤ √k ‖S‖₂` for `k ≥ 1`. -/
private theorem hypercontractive_sum_smul_complex
    (hν : ν = phaseLaw ∨ ν = properComplexGaussianScalar) (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (x : ι → E) :
    AEStronglyMeasurable (fun ω ↦ ∑ i, a i ω • x i) μ ∧
      eLpNorm (fun ω ↦ ∑ i, a i ω • x i) 2 μ = ν.lawNorm 2 x ∧ ν.lawNorm 2 x ≠ ∞ ∧
      ∀ k : ℕ, 1 ≤ k → eLpNorm (fun ω ↦ ∑ i, a i ω • x i) (2 * k) μ ≤
        ENNReal.ofReal √k * eLpNorm (fun ω ↦ ∑ i, a i ω • x i) 2 μ := by
  have : IsProbabilityMeasure ν := by rcases hν with rfl | rfl <;> infer_instance
  have hν' : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw :=
    hν.imp Measure.isUnitLaw_iff_eq_phaseLaw.2
      Measure.isStandardGaussianLaw_iff_eq_properComplexGaussianScalar.2
  have hL2 : MemLp id 2 ν := by
    rcases hν with rfl | rfl
    · exact Measure.isUnitLaw_phaseLaw.memLp_id 2
    · exact memLp_id_properComplexGaussianScalar 2 ENNReal.ofNat_ne_top
  refine ⟨Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (ha i).aemeasurable.aestronglyMeasurable.smul_const (x i),
    hi.eLpNorm_sum_smul_eq_lawNorm ha 2 x, hL2.lawNorm_ne_top x, fun k hk ↦ ?_⟩
  have h := hi.eLpNorm_finsetSum_smul_le_of_momentBound ha
    (TauCeti.momentBound_sqrt_natCast_of_isUnitLaw_or_isStandardGaussianLaw (E := E) hν'
      two_pos (Nat.one_le_iff_ne_zero.1 hk)) x Finset.univ
  rwa [ENNReal.ofReal_mul k.cast_nonneg, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat,
    mul_comm (k : ℝ≥0∞), ← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt, NNReal.coe_natCast] at h

/-- **Exponential square integrability of phase and circular Gaussian sums.** If the coefficients
`aᵢ` are independent with common law `ν`, either the uniform law on the unit circle or the standard
circular Gaussian law, then `exp (δ ‖∑ i, aᵢ xᵢ‖²)` is integrable whenever `e δ v < 1`, where
`v = (ν.lawNorm 2 x) ^ 2` is the second moment of the sum. -/
theorem integrable_exp_mul_norm_sq_sum_smul_complex
    (hν : ν = phaseLaw ∨ ν = properComplexGaussianScalar) (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (x : ι → E) {δ : ℝ}
    (hsmall : exp 1 * δ * (ν.lawNorm 2 x).toReal ^ 2 < 1) :
    Integrable (fun ω ↦ exp (δ * ‖∑ i, a i ω • x i‖ ^ 2)) μ := by
  have : IsProbabilityMeasure μ := hi.isProbabilityMeasure
  obtain ⟨hS, h2, hfin, hmom⟩ := hypercontractive_sum_smul_complex hν hi ha x
  exact hS.integrable_exp_mul_norm_sq_of_eLpNorm_le_sqrt_natCast_mul prob_le_one (h2 ▸ hfin) 1
    (by simpa only [ENNReal.coe_one, one_mul] using hmom)
    (by rw [NNReal.coe_one, one_pow, mul_one]; exact h2 ▸ hsmall)

/-- **Exponential square bound for phase and circular Gaussian sums.** If the coefficients `aᵢ` are
independent with common law `ν`, either the uniform law on the unit circle or the standard circular
Gaussian law, then `𝔼 exp (δ ‖∑ i, aᵢ xᵢ‖²) ≤ (1 - e δ v)⁻¹` for every `0 ≤ δ` with `e δ v < 1`,
where `v = (ν.lawNorm 2 x) ^ 2` is the second moment of the sum. -/
theorem integral_exp_mul_norm_sq_sum_smul_complex_le
    (hν : ν = phaseLaw ∨ ν = properComplexGaussianScalar) (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (x : ι → E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : exp 1 * δ * (ν.lawNorm 2 x).toReal ^ 2 < 1) :
    ∫ ω, exp (δ * ‖∑ i, a i ω • x i‖ ^ 2) ∂μ ≤
      (1 - exp 1 * δ * (ν.lawNorm 2 x).toReal ^ 2)⁻¹ := by
  have : IsProbabilityMeasure μ := hi.isProbabilityMeasure
  obtain ⟨hS, h2, hfin, hmom⟩ := hypercontractive_sum_smul_complex hν hi ha x
  have h := hS.integral_exp_mul_norm_sq_le_of_eLpNorm_le_sqrt_natCast_mul prob_le_one (h2 ▸ hfin) 1
    (by simpa only [ENNReal.coe_one, one_mul] using hmom) hδ
    (by rw [NNReal.coe_one, one_pow, mul_one]; exact h2 ▸ hsmall)
  rwa [NNReal.coe_one, one_pow, mul_one, h2] at h

end Complex

section Circular

variable [NormedAddCommGroup E] [NormedSpace ℂ E] {γ : ι → Ω → ℂ}

/-- **Exact exponential square integrability of circular Gaussian sums on any realization.** For
a finite family `x` and independent standard circular Gaussian coefficients `γᵢ`,
`exp (δ ‖∑ i, γᵢ xᵢ‖²)` is integrable exactly when `δ σ² < 1`, where `σ` is the complex weak `L²`
norm of `x`, the largest root mean square modulus of a scalar projection `f (∑ i, γᵢ xᵢ)` with
`‖f‖ ≤ 1`. -/
theorem integrable_exp_mul_norm_sq_sum_smul_properComplexGaussianScalar_iff (hi : iIndepFun γ μ)
    (hγ : ∀ i, HasLaw (γ i) properComplexGaussianScalar μ) (x : ι → E) (δ : ℝ) :
    Integrable (fun ω ↦ exp (δ * ‖∑ i, γ i ω • x i‖ ^ 2)) μ ↔
      δ * TauCeti.weakLpNorm (𝕜 := ℂ) 2 x ^ 2 < 1 := by
  have hc : Continuous fun z : ι → ℂ ↦ exp (δ * ‖∑ i, z i • x i‖ ^ 2) := by fun_prop
  rw [← TauCeti.integrable_exp_mul_norm_sq_complexGaussianSum_iff,
    ← (hi.hasLaw_pi hγ).integrable_comp_iff hc.aestronglyMeasurable]
  simp [Function.comp_def]

end Circular

end ProbabilityTheory.iIndepFun
