/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Product
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms
import TauCeti.Probability.Distributions.Gaussian.Limit
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Limits of scalar circular Gaussian series

If a series with independent standard circular Gaussian coefficients converges in distribution,
its limit is a centred circular Gaussian. Its second absolute moment is the sum of the squared
moduli of the deterministic coefficients. No moment assumption on the limit is needed, and zero
variance is allowed.

These scalar laws identify the variances of complex functional evaluations of vector-valued
Gaussian series, as needed to determine their exponential square integrability thresholds.
The argument uses the finite-sum law
`ProbabilityTheory.iIndepFun.hasLaw_sum_mul_properComplexGaussianScalar` and the closure of real
Gaussian laws under weak convergence. It extends the real-series argument in
`ProbabilityTheory.iIndepFun.hasLaw_of_tendstoInMeasure_sum_mul_gaussianReal` from
`TauCeti.Probability.Distributions.Gaussian.Series`
([source revision](https://github.com/TauCetiProject/TauCeti/blob/944994b6b2b3da48637c892a50f408845094118a/TauCeti/Probability/Distributions/Gaussian/Series.lean#L100-L137)).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.4, pp. 34–37.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real
open TauCeti.Probability
open scoped Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {g : ℕ → Ω → ℂ}

section Distribution

variable [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
  {ν : Measure Ω'} [IsProbabilityMeasure ν] {Y : Ω' → ℂ}

/-- The real projection determines the limiting scale, and hence the whole circular law. -/
private theorem exists_tendsto_sum_norm_sq_and_hasLaw (hi : iIndepFun g μ)
    (hg : ∀ i, HasLaw (g i) properComplexGaussianScalar μ) (b : ℕ → ℂ)
    (hY : TendstoInDistribution (fun n ω ↦ ∑ i ∈ Finset.range n, b i * g i ω)
      atTop Y (fun _ ↦ μ) ν) :
    ∃ c : ℝ, 0 ≤ c ∧ Tendsto (fun n ↦ ∑ i ∈ Finset.range n, ‖b i‖ ^ 2) atTop (𝓝 c) ∧
      HasLaw Y (properComplexGaussianScalar.map fun z ↦ (√c : ℂ) * z) ν := by
  let s : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, ‖b i‖ ^ 2
  have hs (n : ℕ) : 0 ≤ s n := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hlaw (n : ℕ) : HasLaw (fun ω ↦ ∑ i ∈ Finset.range n, b i * g i ω)
      (properComplexGaussianScalar.map fun z ↦ (√(s n) : ℂ) * z) μ :=
    (hi.restrict (Finset.range n)).hasLaw_sum_mul_properComplexGaussianScalar
      (fun i _ ↦ hg i) b
  have hproj (n : ℕ) : HasLaw (fun ω ↦ (∑ i ∈ Finset.range n, b i * g i ω).re)
      (gaussianReal 0 (s n / 2).toNNReal) μ := by
    have h := (hasLaw_map (by fun_prop :
      AEMeasurable Complex.re (properComplexGaussianScalar.map fun z ↦ (√(s n) : ℂ) * z)))
        |>.fun_comp (hlaw n)
    rw [Measure.map_map (by fun_prop) (by fun_prop)] at h
    simp only [Function.comp_def] at h
    rw [map_re_mul_properComplexGaussianScalar] at h
    simpa [Complex.norm_real, abs_of_nonneg (sqrt_nonneg _), sq_sqrt (hs n)] using h
  have hr := hY.continuous_comp Complex.continuous_re
  obtain ⟨_, v, _, hv, _⟩ :=
    exists_tendsto_and_eq_gaussianReal_of_tendsto_charFun
      (l := atTop) (μ := ν.map fun ω ↦ (Y ω).re) (m := fun _ ↦ 0)
      (v := fun n ↦ (s n / 2).toNNReal) fun u ↦ by
        simpa only [Function.comp_def, (hproj _).map_eq] using hr.tendsto_charFun u
  have hc : Tendsto s atTop (𝓝 (2 * (v : ℝ))) := by
    convert (NNReal.tendsto_coe.2 hv).const_mul 2 using 1
    funext n
    rw [Real.coe_toNNReal _ (div_nonneg (hs n) zero_le_two)]
    ring
  have hscaled : TendstoInDistribution (fun n (z : ℂ) ↦ (√(s n) : ℂ) * z) atTop
      (fun z : ℂ ↦ (√(2 * (v : ℝ)) : ℂ) * z)
      (fun _ ↦ properComplexGaussianScalar) properComplexGaussianScalar := by
    apply tendstoInDistribution_of_ae_tendsto (fun _ ↦ by fun_prop) (by fun_prop)
    exact .of_forall fun z ↦ ((Complex.continuous_ofReal.tendsto _).comp hc.sqrt).mul_const z
  have heq := tendstoInDistribution_unique _ hY
    (hscaled.congr_map hY.forall_aemeasurable hscaled.aemeasurable_limit
      (.of_forall fun n ↦ (hlaw n).map_eq.symm) rfl)
  exact ⟨2 * v, by positivity, hc, ⟨hY.aemeasurable_limit, heq⟩⟩

/-- Express the limiting scale by the second absolute moment of the limit. -/
private theorem hasSum_norm_sq_and_hasLaw (hi : iIndepFun g μ)
    (hg : ∀ i, HasLaw (g i) properComplexGaussianScalar μ) (b : ℕ → ℂ)
    (hY : TendstoInDistribution (fun n ω ↦ ∑ i ∈ Finset.range n, b i * g i ω)
      atTop Y (fun _ ↦ μ) ν) :
    HasSum (fun i ↦ ‖b i‖ ^ 2) (∫ ω, ‖Y ω‖ ^ 2 ∂ν) ∧
      HasLaw Y (properComplexGaussianScalar.map
        fun z ↦ (√(∫ ω, ‖Y ω‖ ^ 2 ∂ν) : ℂ) * z) ν := by
  obtain ⟨c, hc, ht, hlaw⟩ := exists_tendsto_sum_norm_sq_and_hasLaw hi hg b hY
  have hm : ∫ ω, ‖Y ω‖ ^ 2 ∂ν = c := by
    have h := hlaw.integral_comp (f := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop)
    rw [integral_map (by fun_prop) (by fun_prop)] at h
    simp only [Function.comp_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sqrt_nonneg _), mul_pow, sq_sqrt hc] at h
    rw [integral_const_mul, integral_norm_sq_properComplexGaussianScalar, mul_one] at h
    exact h
  rw [hm]
  exact ⟨(hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _) _).2 ht, hlaw⟩

/-- **Circular Gaussian series limits are circular Gaussian.** If the partial sums of
`∑ i, bᵢ gᵢ` with independent standard circular Gaussian `gᵢ` converge in distribution to `Y`,
where `Y` may live on a different probability space,
then `Y` has the law of a standard circular Gaussian multiplied by `√(𝔼 ‖Y‖²)`.
The assertion includes the zero-variance case and assumes no moments of `Y`. -/
theorem hasLaw_of_tendstoInDistribution_sum_mul_properComplexGaussianScalar (hi : iIndepFun g μ)
    (hg : ∀ i, HasLaw (g i) properComplexGaussianScalar μ) (b : ℕ → ℂ)
    (hY : TendstoInDistribution (fun n ω ↦ ∑ i ∈ Finset.range n, b i * g i ω)
      atTop Y (fun _ ↦ μ) ν) :
    HasLaw Y (properComplexGaussianScalar.map
      fun z ↦ (√(∫ ω, ‖Y ω‖ ^ 2 ∂ν) : ℂ) * z) ν :=
  (hasSum_norm_sq_and_hasLaw hi hg b hY).2

/-- **Second moments of circular Gaussian series.** If the partial sums of `∑ i, bᵢ gᵢ`
with independent standard circular Gaussian `gᵢ` converge in distribution to `Y`, possibly on a
different probability space, then `∑ i, ‖bᵢ‖²` converges to `𝔼 ‖Y‖²`. -/
theorem hasSum_norm_sq_of_tendstoInDistribution_sum_mul_properComplexGaussianScalar
    (hi : iIndepFun g μ) (hg : ∀ i, HasLaw (g i) properComplexGaussianScalar μ) (b : ℕ → ℂ)
    (hY : TendstoInDistribution (fun n ω ↦ ∑ i ∈ Finset.range n, b i * g i ω)
      atTop Y (fun _ ↦ μ) ν) :
    HasSum (fun i ↦ ‖b i‖ ^ 2) (∫ ω, ‖Y ω‖ ^ 2 ∂ν) :=
  (hasSum_norm_sq_and_hasLaw hi hg b hY).1

end Distribution

variable {Y : Ω → ℂ}

/-- **Circular Gaussian series limits are circular Gaussian.** If the partial sums of
`∑ i, bᵢ gᵢ` with independent standard circular Gaussian `gᵢ` converge in probability to `Y`,
then `Y` has the law of a standard circular Gaussian multiplied by `√(𝔼 ‖Y‖²)`.
The assertion includes the zero-variance case and assumes no moments of `Y`. -/
theorem hasLaw_of_tendstoInMeasure_sum_mul_properComplexGaussianScalar (hi : iIndepFun g μ)
    (hg : ∀ i, HasLaw (g i) properComplexGaussianScalar μ) (b : ℕ → ℂ)
    (hY : TendstoInMeasure μ (fun n ω ↦ ∑ i ∈ Finset.range n, b i * g i ω) atTop Y) :
    HasLaw Y (properComplexGaussianScalar.map
      fun z ↦ (√(∫ ω, ‖Y ω‖ ^ 2 ∂μ) : ℂ) * z) μ := by
  have := hi.isProbabilityMeasure
  exact hi.hasLaw_of_tendstoInDistribution_sum_mul_properComplexGaussianScalar hg b
    (hY.tendstoInDistribution fun n ↦
      ((hi.restrict (Finset.range n)).hasLaw_sum_mul_properComplexGaussianScalar
        (fun i _ ↦ hg i) b).aemeasurable)

/-- **Second moments of circular Gaussian series.** If the partial sums of `∑ i, bᵢ gᵢ`
with independent standard circular Gaussian `gᵢ` converge in probability to `Y`, then
`∑ i, ‖bᵢ‖²` converges to `𝔼 ‖Y‖²`. -/
theorem hasSum_norm_sq_of_tendstoInMeasure_sum_mul_properComplexGaussianScalar
    (hi : iIndepFun g μ) (hg : ∀ i, HasLaw (g i) properComplexGaussianScalar μ) (b : ℕ → ℂ)
    (hY : TendstoInMeasure μ (fun n ω ↦ ∑ i ∈ Finset.range n, b i * g i ω) atTop Y) :
    HasSum (fun i ↦ ‖b i‖ ^ 2) (∫ ω, ‖Y ω‖ ^ 2 ∂μ) := by
  have := hi.isProbabilityMeasure
  exact hi.hasSum_norm_sq_of_tendstoInDistribution_sum_mul_properComplexGaussianScalar hg b
    (hY.tendstoInDistribution fun n ↦
      ((hi.restrict (Finset.range n)).hasLaw_sum_mul_properComplexGaussianScalar
        (fun i _ ↦ hg i) b).aemeasurable)

end ProbabilityTheory.iIndepFun
