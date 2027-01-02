/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.MarkovChain.Examples.SuccessRun.Basic
public import TauCeti.Probability.MarkovChain.RegenerativeVariance
import TauCeti.Probability.CentralLimitTheorem.Regenerative
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.MarkovChain.GeometricEntrance
import TauCeti.Probability.MarkovChain.RatioLimit

/-!
# Limit theorems for the success-run chain

The success-run chain `successRunChain p` on `ℕ` moves from `j` to `j + 1` with probability `p` and
to `0` with probability `1 - p`. For `0 < p < 1` it is an irreducible chain on an infinite state
space with invariant probability `π {j} = (1 - p) p ^ j`, and the quantities in the limit theorems
for countable Markov chains are explicit for it.

* **Strong law.** From every initial law the averages of `X_k` tend to `p / (1 - p)`
  (`ae_tendsto_inv_mul_sum_range_successRunChain`), and those of `r ^ X_k` tend to
  `(1 - p) / (1 - r p)`, which is `∞` when `r p ≥ 1`
  (`ae_tendsto_inv_mul_sum_range_pow_successRunChain`). For `p = 1 / 2` the observable `2 ^ j` has
  infinite mean and its averages tend to `∞`
  (`ae_tendsto_inv_mul_sum_range_two_pow_successRunChain`).
* **Poisson equation.** For `f` the indicator of `0`, the first-entrance solution at the reference
  state `0` is `0` at `0` and `-1` at every other state
  (`poissonSolution_indicator_singleton_zero_successRunChain`).
* **Regenerative variance.** For the same `f` the regenerative variance at `0` is `p (1 - p)`
  (`regenerativeVariance_indicator_singleton_zero_successRunChain`).
* **Central limit theorem.** From every initial law, `(√n)⁻¹ (N_n - n (1 - p))`, where `N_n` is the
  number of visits to `0` before time `n`, converges in distribution to `N(0, p (1 - p))`
  (`tendstoInDistribution_sum_indicator_singleton_zero_successRunChain`). This is the limit for
  independent trials of success probability `1 - p`: whatever the past, the next state is `0` with
  that probability.

The last three rest on the cycle sum of the centred indicator, which is `f (X_0) - (1 - p) T` for
the return time `T` to `0`, and on the geometric law of `T - 1`.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press, 2019,
  Exercises 5.6.5 and 5.6.6.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal unitInterval Topology

namespace TauCeti.Probability

variable {p : I}

/-! ### The strong law -/

/-- For the success-run chain with `0 < p < 1`, from every initial measure, the averages of the
states visited tend almost surely to the mean `p / (1 - p)` of the invariant law. -/
theorem ae_tendsto_inv_mul_sum_range_successRunChain (h0 : p ≠ 0) (h1 : p ≠ 1) (ν : Measure ℕ) :
    ∀ᵐ w ∂markovChainLaw ν (successRunChain p),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ range n, (w k : ℝ)) atTop
        (𝓝 ((p : ℝ) / (1 - p))) := by
  have := successRunChain_isIrreducible_iff.2 ⟨h0, h1⟩
  simpa [integral_natCast_geometricMeasure] using
    (successRunChain_invariant_geometricMeasure h1).ae_tendsto_inv_smul_sum_range_markovChainLaw
      integrable_cast_geometricMeasure ν

/-- For the success-run chain with `0 < p < 1`, from every initial measure, the averages of
`r ^ X_k` tend almost surely to `(1 - p) / (1 - r p)` in `[0, ∞]`. The limit is `∞` when
`r p ≥ 1`. -/
theorem ae_tendsto_inv_mul_sum_range_pow_successRunChain (h0 : p ≠ 0) (h1 : p ≠ 1) (r : ℝ≥0∞)
    (ν : Measure ℕ) :
    ∀ᵐ w ∂markovChainLaw ν (successRunChain p),
      Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ∑ k ∈ range n, r ^ w k) atTop
        (𝓝 (ENNReal.ofReal (1 - (p : ℝ)) * (1 - r * ENNReal.ofReal p)⁻¹)) := by
  have := successRunChain_isIrreducible_iff.2 ⟨h0, h1⟩
  have hσ : σ p ≠ 0 := by simpa using h1
  simpa [lintegral_pow_geometricMeasure hσ] using
    (successRunChain_invariant_geometricMeasure h1).ae_tendsto_inv_mul_sum_range_markovChainLaw
      (fun j => r ^ j) ν

/-- An observable of infinite mean: for the success-run chain with `p = 1 / 2`, the averages of
`2 ^ X_k` tend almost surely to `∞`, from every initial measure. -/
theorem ae_tendsto_inv_mul_sum_range_two_pow_successRunChain (hp : (p : ℝ) = 1 / 2)
    (ν : Measure ℕ) :
    ∀ᵐ w ∂markovChainLaw ν (successRunChain p),
      Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ∑ k ∈ range n, 2 ^ w k) atTop (𝓝 ∞) := by
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal p = 1 := by
    rw [hp, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have h := ae_tendsto_inv_mul_sum_range_pow_successRunChain (p := p)
    (by rintro rfl; norm_num at hp) (by rintro rfl; norm_num at hp) 2 ν
  rwa [h2, tsub_self, ENNReal.inv_zero, ENNReal.mul_top (by rw [hp]; norm_num)] at h

/-! ### The cycle sum of the centred indicator of `0` -/

/-- The cycle sum at `0` of the indicator of `0` minus a constant `c`, for the chain started at
`y`: it is `1_{y = 0} - c T`, where `T` is the return time. -/
private theorem cycleSum_indicator_sub_const_ae_eq (h1 : p ≠ 1) (y : ℕ) (c : ℝ) :
    cycleSum 0 (fun z => ({0} : Set ℕ).indicator (1 : ℕ → ℝ) z - c)
      =ᵐ[markovChainLaw (Measure.dirac y) (successRunChain p)] fun w =>
        ({0} : Set ℕ).indicator 1 y - c * ((Function.hittingAfter w {0} 1).untopD 0 : ℕ) := by
  have hT := Measure.ae_hittingAfter_one_ne_top_of_forall_notMem_le_apply (κ := successRunChain p)
    (.dirac y) (measurableSet_singleton 0) (p := ENNReal.ofReal (σ p))
    (by simpa using unitInterval.lt_one_iff_ne_one.2 h1) (by simp)
  filter_upwards [hT, markovChainLaw_dirac_ae_apply_zero (successRunChain p) y] with w hw hw0
  have h := cycleSum_sub 0 (({0} : Set ℕ).indicator (1 : ℕ → ℝ)) (fun _ => c) w
  rw [cycleSum_indicator_singleton hw, cycleSum_const, hw0, nsmul_eq_mul, mul_comm] at h
  exact h

/-- Expectations of functions of the return time `T` to `0`, through the geometric law of
`T - 1`. -/
private theorem integral_comp_untopD_successRunChain (h1 : p ≠ 1) (y : ℕ) (F : ℕ → ℝ) :
    ∫ w, F ((Function.hittingAfter w {0} 1).untopD 0)
      ∂markovChainLaw (Measure.dirac y) (successRunChain p) =
      ∫ n, F (n + 1) ∂geometricMeasure (σ p) := by
  have h := (Measure.hasLaw_untopD_hittingAfter_one_geometricMeasure (κ := successRunChain p)
    (.dirac y) (measurableSet_singleton 0) (p := σ p) (by simpa using h1) (by simp)
    (by simp)).integral_comp (f := F) (by fun_prop)
  rwa [integral_map (by fun_prop) (by fun_prop)] at h

/-- For the success-run chain started at `0`, the cycle sum at `0` of a bounded function has moments
of all orders. -/
theorem memLp_cycleSum_successRunChain {E : Type*} [NormedAddCommGroup E] {f : ℕ → E} {C : ℝ}
    (hf : ∀ j, ‖f j‖ ≤ C) (q : NNReal) :
    MemLp (cycleSum 0 f) q (markovChainLaw (Measure.dirac 0) (successRunChain p)) := by
  obtain rfl | h1 := eq_or_ne p 1
  · -- For `p = 1` the law of the chain is a point mass.
    simp only [successRunChain_one, markovChainLaw_dirac_deterministic]
    exact memLp_dirac eNorm_lt_top
  exact Kernel.memLp_cycleSum_of_norm_le .of_discrete (.of_forall hf)
    (Measure.memLp_untopD_hittingAfter_one _ (measurableSet_singleton 0) (p := σ p)
      (by simpa using h1) (by simp) q)

/-! ### The Poisson equation and the regenerative variance -/

/-- **The Poisson solution of the success-run chain.** For `p ≠ 1` and `f` the indicator of `0`, the
first-entrance solution of the Poisson equation at the reference state `0` is `0` at `0` and `-1` at
every other state. -/
theorem poissonSolution_indicator_singleton_zero_successRunChain (h1 : p ≠ 1) (y : ℕ) :
    (successRunChain p).poissonSolution (geometricMeasure (σ p))
      (({0} : Set ℕ).indicator (1 : ℕ → ℝ)) 0 y = if y = 0 then 0 else -1 := by
  split_ifs with hy
  · rw [hy, Kernel.poissonSolution_self]
  have hσ : σ p ≠ 0 := by simpa using h1
  have hc : 1 - (p : ℝ) ≠ 0 := sub_ne_zero.2 fun h => h1 (Subtype.ext h.symm)
  rw [Kernel.poissonSolution_def, integral_congr_ae (Kernel.entranceSum_ae_eq_cycleSum _ hy _),
    integral_indicator_one (measurableSet_singleton 0), geometricMeasure_real_singleton hσ,
    pow_zero, one_mul, unitInterval.coe_symm_eq,
    integral_congr_ae (cycleSum_indicator_sub_const_ae_eq h1 y _),
    Set.indicator_of_notMem (by simpa using hy)]
  simp only [zero_sub]
  rw [integral_neg, integral_const_mul, integral_comp_untopD_successRunChain h1 y fun n => (n : ℝ)]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [integral_add integrable_cast_geometricMeasure (integrable_const _),
    integral_natCast_geometricMeasure]
  simp only [integral_const, probReal_univ, unitInterval.coe_symm_eq, smul_eq_mul]
  field_simp
  ring

/-- **The regenerative variance of the success-run chain.** For `f` the indicator of `0`, the
regenerative variance at `0` is `p (1 - p)`, the variance of a trial of success probability
`1 - p`. -/
theorem regenerativeVariance_indicator_singleton_zero_successRunChain (h1 : p ≠ 1) :
    (successRunChain p).regenerativeVariance (geometricMeasure (σ p))
      (({0} : Set ℕ).indicator (1 : ℕ → ℝ)) 0 = p * (1 - p) := by
  have hσ : σ p ≠ 0 := by simpa using h1
  have hc : 1 - (p : ℝ) ≠ 0 := sub_ne_zero.2 fun h => h1 (Subtype.ext h.symm)
  -- With `T = N + 1`, the cycle sum is `p - (1 - p) N`, a centred variable.
  have hmean : ∫ n : ℕ, ((p : ℝ) - (1 - p) * n) ∂geometricMeasure (σ p) = 0 := by
    rw [integral_sub (integrable_const _) (integrable_cast_geometricMeasure.const_mul _),
      integral_const_mul, integral_natCast_geometricMeasure]
    simp only [integral_const, probReal_univ, unitInterval.coe_symm_eq, smul_eq_mul]
    field_simp
    ring
  have hvar : ∫ n : ℕ, ((p : ℝ) - (1 - p) * n) ^ 2 ∂geometricMeasure (σ p) = (p : ℝ) := by
    rw [← variance_of_integral_eq_zero (by fun_prop) hmean, variance_const_sub (by fun_prop),
      variance_const_mul, variance_natCast_geometricMeasure, unitInterval.coe_symm_eq]
    field_simp
    ring
  rw [Kernel.regenerativeVariance_def, integral_indicator_one (measurableSet_singleton 0),
    geometricMeasure_real_singleton hσ, pow_zero, one_mul, unitInterval.coe_symm_eq,
    integral_congr_ae ((cycleSum_indicator_sub_const_ae_eq h1 0 _).mono
      fun w hw => congrArg (fun t : ℝ => t ^ 2) hw),
    integral_comp_untopD_successRunChain h1 0
      fun n => (({0} : Set ℕ).indicator (1 : ℕ → ℝ) 0 - (1 - p) * n) ^ 2]
  have hN (n : ℕ) : (({0} : Set ℕ).indicator (1 : ℕ → ℝ) 0 - (1 - p) * ((n + 1 : ℕ) : ℝ)) ^ 2 =
      ((p : ℝ) - (1 - p) * n) ^ 2 := by
    rw [Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply]
    push_cast
    ring
  simp only [hN, hvar]
  ring

/-! ### The central limit theorem -/

/-- **The central limit theorem for visits to `0` of the success-run chain.** For `0 < p < 1` and
from every initial probability, the centred and normalized number of visits to `0` before time `n`,
`(√n)⁻¹ * ∑_{k < n} (1_{X_k = 0} - (1 - p))`, converges in distribution to a centred Gaussian
variable of variance `p (1 - p)`. -/
theorem tendstoInDistribution_sum_indicator_singleton_zero_successRunChain (h0 : p ≠ 0)
    (h1 : p ≠ 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (p * (1 - p) : ℝ).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) w =>
        (√n)⁻¹ * ∑ k ∈ range n, (({0} : Set ℕ).indicator (1 : ℕ → ℝ) (w k) - (1 - p)))
      atTop Z (fun _ => markovChainLaw ν (successRunChain p)) P' := by
  have := successRunChain_isIrreducible_iff.2 ⟨h0, h1⟩
  have hmean : ∫ j, ({0} : Set ℕ).indicator (1 : ℕ → ℝ) j ∂geometricMeasure (σ p) = 1 - p := by
    rw [integral_indicator_one (measurableSet_singleton 0),
      geometricMeasure_real_singleton (by simpa using h1), pow_zero, one_mul,
      unitInterval.coe_symm_eq]
  have h := (successRunChain_invariant_geometricMeasure h1)
    |>.tendstoInDistribution_markovChainLaw_of_memLp_cycleSum
      (f := ({0} : Set ℕ).indicator (1 : ℕ → ℝ)) (x := 0) ?_ ν
      (hZ := by rwa [regenerativeVariance_indicator_singleton_zero_successRunChain h1])
  · simpa only [hmean] using h
  · refine memLp_cycleSum_successRunChain (C := 1) (fun j => ?_) 2
    have hp0 := p.property.1
    have hp1 := p.property.2
    rw [hmean, Real.norm_eq_abs, abs_abs, abs_le]
    by_cases hj : j ∈ ({0} : Set ℕ)
    · rw [Set.indicator_of_mem hj, Pi.one_apply]
      constructor <;> linarith
    · rw [Set.indicator_of_notMem hj]
      constructor <;> linarith

end TauCeti.Probability
