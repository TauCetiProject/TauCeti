/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.CentralLimitTheorem.Regenerative
public import TauCeti.Probability.Kernel.Matrix.Invariance
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Irreducible.CyclicClasses
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.MarkovChain.Autocovariance
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.Primitive
import TauCeti.Probability.MarkovChain.RegenerativeVariance.Autocovariance
import TauCeti.Topology.UnitInterval.Half

/-!
# Example: a path of period two

The simple random walk on the path `0 – 1 – 2` moves from either end to the middle state `1`, and
from `1` to each end with probability `1/2`. It is irreducible with invariant law
`(1/4, 1/2, 1/4)`, and it has period two, so its law at time `n` does not converge. The limit
theorems for countable Markov chains need no aperiodicity, and every quantity in them is explicit
for this chain.

* For every `f` the regenerative variance is `(f 0 - f 2) ^ 2 / 8`, from each of the three
  reference states (`regenerativeVariance_pathChain`). An excursion from `1` visits one of the two
  ends, chosen by a fair coin.
* From every initial law the number of visits to `0` before time `n`, centred by `n / 4` and divided
  by `√n`, converges in law to `N(0, 1/8)`
  (`tendstoInDistribution_visitCount_zero_pathChain`).
* This is consistent with the exact law of that number. For the chain started at `0` it is one plus
  a binomial count of `⌊(n - 1) / 2⌋` fair trials (`hasLaw_visitCount_zero_pathChain`), of variance
  `⌊(n - 1) / 2⌋ / 4` (`variance_visitCount_zero_pathChain`).
* For `f` the difference of the indicators of the ends, the autocovariances of the stationary chain
  are `1/2` at lag `0` and `0` at every other lag (`covariance_pathChain`), so their series
  converges although the chain is periodic, and its sum `1/2` is the regenerative variance.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press, 2019,
  Exercise 5.6.6.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped Matrix NNReal ENNReal

namespace TauCeti.Examples.PeriodicPath

/-! ### The chain -/

/-- The transition matrix of the simple random walk on the path `0 – 1 – 2`. -/
def pathMatrix : Matrix (Fin 3) (Fin 3) ℝ≥0 :=
  !![0, 1, 0; 1 / 2, 0, 1 / 2; 0, 1, 0]

/-- The matrix `pathMatrix` is row-stochastic. -/
theorem pathMatrix_mem_rowStochastic : pathMatrix ∈ Matrix.rowStochastic ℝ≥0 (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ => by simp, fun i => ?_⟩
  fin_cases i <;> simp [pathMatrix, Fin.sum_univ_three, ← two_mul]

/-- The simple random walk on the path `0 – 1 – 2`. -/
def pathChain : Kernel (Fin 3) (Fin 3) :=
  Matrix.rowStochastic.toKernel ⟨pathMatrix, pathMatrix_mem_rowStochastic⟩

instance : IsMarkovKernel pathChain := by
  unfold pathChain; infer_instance

/-- The real transition probabilities of `pathChain` are the entries of `pathMatrix`. -/
@[simp]
theorem pathChain_real_singleton (i j : Fin 3) : (pathChain i).real {j} = pathMatrix i j := by
  simp [pathChain, measureReal_def]

/-- The stationary weights `(1/4, 1/2, 1/4)`. -/
def pathWeights : Fin 3 → ℝ≥0 := ![1 / 4, 1 / 2, 1 / 4]

/-- The stationary weights sum to one. -/
theorem sum_pathWeights : ∑ i, (pathWeights i : ℝ≥0∞) = 1 := by
  norm_cast
  simp [pathWeights, Fin.sum_univ_three]
  norm_num

/-- The stationary law `(1/4, 1/2, 1/4)` of `pathChain`. -/
def pathStationary : Measure (Fin 3) :=
  (PMF.ofFintype (fun i => (pathWeights i : ℝ≥0∞)) sum_pathWeights).toMeasure

instance : IsProbabilityMeasure pathStationary := by
  unfold pathStationary; infer_instance

/-- The masses of `pathStationary` are the weights `pathWeights`. -/
@[simp]
theorem pathStationary_real_singleton (i : Fin 3) : pathStationary.real {i} = pathWeights i := by
  simp [pathStationary, measureReal_def, PMF.ofFintype_apply]

/-- The law `pathStationary` is invariant for `pathChain`. -/
theorem invariant_pathChain : pathChain.Invariant pathStationary := by
  rw [pathChain, pathStationary, Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  simp only [PMF.ofFintype_apply, ENNReal.toNNReal_coe]
  funext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, pathMatrix, pathWeights] <;>
    norm_num

/-- Integrals against a row of `pathChain`. -/
theorem integral_pathChain (f : Fin 3 → ℝ) (i : Fin 3) :
    ∫ j, f j ∂pathChain i = if i = 1 then (f 0 + f 2) / 2 else f 1 := by
  rw [integral_fintype .of_finite]
  fin_cases i <;> simp [Fin.sum_univ_three, pathMatrix]
  ring

/-- Integrals against the stationary law of `pathChain`. -/
theorem integral_pathStationary (f : Fin 3 → ℝ) :
    ∫ i, f i ∂pathStationary = (f 0 + 2 * f 1 + f 2) / 4 := by
  rw [integral_fintype .of_finite]
  simp [Fin.sum_univ_three, pathWeights]
  ring

/-- The walk on the path is irreducible. -/
instance : Kernel.IsIrreducible Measure.count pathChain := by
  -- An end and the middle are joined in one step, two states of the same kind in two.
  refine Kernel.isIrreducible_count_iff_forall_reaches.2 fun i j => (Kernel.reaches_def i j).2
    ⟨if i = 1 ↔ j = 1 then 2 else 1, ?_⟩
  rw [← Kernel.transitionMatrix_pow_apply_pos_iff]
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three, pathMatrix]

/-- The walk on the path has period two: every step changes the parity of the state. -/
theorem period_pathChain (i : Fin 3) : pathChain.period i = 2 := by
  rw [Kernel.period_eq_period i 0, ← Kernel.period_transitionMatrix]
  refine Nat.dvd_antisymm (Matrix.period_dvd_of_pow_apply_pos (k := 2) ?_)
    (Matrix.dvd_period_of_forall_eq_add_one (fun _ _ => by simp) (c := ![0, 1, 0])
      (fun j k => ?_) 0)
  · simp [pathMatrix, sq, Matrix.mul_apply, Fin.sum_univ_three]
  · fin_cases j <;> fin_cases k <;> first | exact fun _ => by decide | simp [pathMatrix]

/-! ### The Poisson equation and the regenerative variance -/

/-- **The first-entrance solution of the Poisson equation on the path.** At the reference state `x`
its value at `y` is `h y - h x`, where `h` is the centred function `f - ∫ f ∂π` at the two ends and
`0` in the middle. -/
theorem poissonSolution_pathChain (f : Fin 3 → ℝ) (x y : Fin 3) :
    pathChain.poissonSolution pathStationary f x y =
      (if y = 1 then 0 else f y - (f 0 + 2 * f 1 + f 2) / 4) -
        if x = 1 then 0 else f x - (f 0 + 2 * f 1 + f 2) / 4 := by
  -- The solution vanishes at `x`, and the Poisson equation gives its other two values.
  have hx := pathChain.poissonSolution_self pathStationary f x
  have h := invariant_pathChain.poissonSolution_sub_integral (f := f) .of_finite x
  generalize pathChain.poissonSolution pathStationary f x = s at hx h ⊢
  have h0 := h 0
  have h2 := h 2
  simp [integral_pathChain, integral_pathStationary] at h0 h2
  suffices s y - s x = _ by rwa [hx, sub_zero] at this
  fin_cases x <;> fin_cases y <;> simp <;> linarith only [h0, h2]

/-- **The regenerative variance on the path.** For every `f`, and from each of the three reference
states, it is `(f 0 - f 2) ^ 2 / 8`. -/
theorem regenerativeVariance_pathChain (f : Fin 3 → ℝ) (x : Fin 3) :
    pathChain.regenerativeVariance pathStationary f x = (f 0 - f 2) ^ 2 / 8 := by
  rw [invariant_pathChain.regenerativeVariance_eq_integral_sq_sub_sq
    ((pathChain.isRecurrent_of_finite x).memLp_two_cycleSum_of_finite_support (Set.toFinite _))]
  simp only [integral_pathStationary, integral_pathChain, poissonSolution_pathChain]
  fin_cases x <;> simp <;> ring

/-! ### The number of visits to an end -/

/-- **The central limit theorem for the visits to an end.** From every initial law, the number of
visits to `0` before time `n`, centred by `n / 4` and divided by `√n`, converges in law to a centred
Gaussian variable of variance `1/8`, although the chain is periodic. -/
theorem tendstoInDistribution_visitCount_zero_pathChain (ν : Measure (Fin 3))
    [IsProbabilityMeasure ν] :
    TendstoInDistribution
      (fun (n : ℕ) w => (√n)⁻¹ * ((visitCount w 0 n : ℝ) - n * (1 / 4)))
      atTop id (fun _ => markovChainLaw ν pathChain) (gaussianReal 0 (1 / 8)) := by
  have h := invariant_pathChain.tendstoInDistribution_markovChainLaw_of_memLp_cycleSum
    (f := ({0} : Set (Fin 3)).indicator 1) (x := 1)
    ((pathChain.isRecurrent_of_finite 1).memLp_two_cycleSum_of_finite_support (Set.toFinite _))
    ν .id
  have hvar : pathChain.regenerativeVariance pathStationary (({0} : Set (Fin 3)).indicator 1) 1 =
      1 / 8 := by
    simp [regenerativeVariance_pathChain]
  have hmean : ∫ i, ({0} : Set (Fin 3)).indicator (1 : Fin 3 → ℝ) i ∂pathStationary = 1 / 4 := by
    simp [integral_pathStationary]
  rw [hvar] at h
  simpa only [hmean, Finset.sum_sub_distrib, ← cast_visitCount_eq_sum_indicator, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Real.toNNReal_div zero_le_one, Real.toNNReal_one,
    Real.toNNReal_ofNat] using h

/-- Seen from time `2`, the walk started at an end is a walk started at an end chosen by a fair
coin. -/
private theorem markovChainLaw_dirac_map_shift_two {i : Fin 3} (hi : i ≠ 1) :
    (markovChainLaw (Measure.dirac i) pathChain).map (shift (Fin 3))^[2] =
      (2⁻¹ : ℝ≥0) • markovChainLaw (Measure.dirac 0) pathChain +
        (2⁻¹ : ℝ≥0) • markovChainLaw (Measure.dirac 2) pathChain := by
  have hκ : (pathChain ^ 2) i = (2⁻¹ : ℝ≥0) • Measure.dirac 0 + (2⁻¹ : ℝ≥0) • Measure.dirac 2 := by
    refine Measure.ext_of_measureReal_singleton fun j => ?_
    rw [← Kernel.transitionMatrix_apply, Kernel.transitionMatrix_pow]
    fin_cases i <;> fin_cases j <;>
      simp_all [pow_two, Matrix.mul_apply, Fin.sum_univ_three, pathMatrix, measureReal_add_apply]
  rw [markovChainLaw_dirac_map_shift_iterate, hκ, Measure.comp_add]
  simp only [ENNReal.smul_def, Measure.comp_smul, Measure.markovChainLaw_eq_comp]

/-- The visits to `0` of a walk started at an end, two steps later. -/
private theorem map_visitCount_add_two {i : Fin 3} (hi : i ≠ 1) (n : ℕ) :
    (markovChainLaw (Measure.dirac i) pathChain).map (fun w => visitCount w 0 (n + 2)) =
      ((2⁻¹ : ℝ≥0) • (markovChainLaw (Measure.dirac 0) pathChain).map (fun w => visitCount w 0 n) +
        (2⁻¹ : ℝ≥0) • (markovChainLaw (Measure.dirac 2) pathChain).map
          fun w => visitCount w 0 n).map (· + if i = 0 then 1 else 0) := by
  have hm : Measurable fun w : ℕ → Fin 3 => visitCount w 0 n :=
    measurable_visitCount 0 n (measurableSet_singleton _)
  -- The first step leads to the middle state, which leaves a walk seen from time `2`.
  have h1 : ∀ᵐ w ∂markovChainLaw (Measure.dirac i) pathChain, w 1 = 1 := by
    have hκ : (markovChainLaw (Measure.dirac i) pathChain).map (fun w => w 1) =
        Measure.dirac 1 := by
      rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind (Kernel.measurable _)]
      refine Measure.ext_of_measureReal_singleton fun j => ?_
      fin_cases i <;> fin_cases j <;> simp_all [pathMatrix]
    refine ae_of_ae_map (p := (· = 1)) (measurable_pi_apply 1).aemeasurable ?_
    simp [hκ, ae_dirac_eq]
  have hcount : (fun w : ℕ → Fin 3 => visitCount w 0 (n + 2)) =ᵐ[markovChainLaw
      (Measure.dirac i) pathChain] (· + if i = 0 then 1 else 0) ∘ (fun w => visitCount w 0 n) ∘
        (shift (Fin 3))^[2] := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero pathChain i, h1] with w hw0 hw1
    have hshift : (shift (Fin 3))^[2] w = fun k => w (2 + k) :=
      funext fun k => by rw [shift_iterate_apply, add_comm]
    rw [add_comm n, visitCount_add, Function.comp_apply, Function.comp_apply, hshift,
      add_comm (visitCount w 0 2)]
    simp [visitCount_succ, hw0, hw1]
  rw [Measure.map_congr hcount, ← Measure.map_map .of_discrete (hm.comp
      (measurable_shift_iterate 2)), ← Measure.map_map hm (measurable_shift_iterate 2),
    markovChainLaw_dirac_map_shift_two hi, Measure.map_add _ _ hm,
    Measure.map_smul (hf := hm.aemeasurable), Measure.map_smul (hf := hm.aemeasurable)]

/-- For the walk started at the end `0`, the number of visits to `0` before time `n + 1` is one plus
a binomial count of `⌊n / 2⌋` fair trials; for the walk started at the other end, it is that
binomial count. -/
private theorem map_visitCount_pathChain (n : ℕ) :
    (markovChainLaw (Measure.dirac 0) pathChain).map (fun w => visitCount w 0 (n + 1)) =
        Bin(n / 2, unitInterval.half).map (· + 1) ∧
      (markovChainLaw (Measure.dirac 2) pathChain).map (fun w => visitCount w 0 (n + 1)) =
        Bin(n / 2, unitInterval.half) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    -- Before time `1` only the starting state counts.
    have h (i : Fin 3) : (markovChainLaw (Measure.dirac i) pathChain).map
        (fun w => visitCount w 0 (0 + 1)) = Measure.dirac (if i = 0 then 1 else 0) := by
      rw [Measure.map_congr (g := fun _ => if i = 0 then 1 else 0)
        ((markovChainLaw_dirac_ae_apply_zero pathChain i).mono fun w hw => by
          simp [visitCount_succ, hw])]
      simp
    simp [h, binomial_zero]
  | one =>
    have h (i : Fin 3) (hi : i ≠ 1) := map_visitCount_add_two hi 0
    have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by rw [← two_mul, mul_inv_cancel₀ two_ne_zero]
    simp [h, ← add_smul, hhalf, binomial_zero]
  | more n ih _ =>
    have hstep : n + 2 + 1 = n + 1 + 2 := rfl
    have hdiv : (n + 2) / 2 = n / 2 + 1 := by lia
    rw [hstep, map_visitCount_add_two (by decide), map_visitCount_add_two (by decide), ih.1, ih.2,
      hdiv, binomial_add_one]
    simp

/-- **The exact law of the visits to an end.** For the walk started at `0`, the number of visits to
`0` before time `n + 1` is one plus a binomial count of `⌊n / 2⌋` fair trials: the walk is at an end
at every even time, and after time `0` at an end chosen by a fair coin. -/
theorem hasLaw_visitCount_zero_pathChain (n : ℕ) :
    HasLaw (fun w => visitCount w 0 (n + 1)) (Bin(n / 2, unitInterval.half).map (· + 1))
      (markovChainLaw (Measure.dirac 0) pathChain) :=
  ⟨(measurable_visitCount 0 _ (measurableSet_singleton _)).aemeasurable,
    (map_visitCount_pathChain n).1⟩

/-- For the walk started at `0`, the number of visits to `0` before time `n` has variance
`⌊(n - 1) / 2⌋ / 4`, that of `⌊(n - 1) / 2⌋` fair trials. -/
theorem variance_visitCount_zero_pathChain (n : ℕ) :
    Var[fun w => (visitCount w 0 n : ℝ); markovChainLaw (Measure.dirac 0) pathChain] =
      ((n - 1) / 2 : ℕ) / 4 := by
  cases n with
  | zero => simp [← Pi.zero_def]
  | succ n =>
    have hlaw := hasLaw_visitCount_zero_pathChain n
    have hvar := variance_map (X := fun k : ℕ => (k : ℝ)) .of_discrete hlaw.aemeasurable
    rw [Function.comp_def] at hvar
    rw [← hvar, hlaw.map_eq, variance_map .of_discrete .of_discrete]
    have h := variance_id_map_cast_binomial (n / 2) unitInterval.half
    rw [variance_map aemeasurable_id .of_discrete] at h
    simp only [Function.comp_def, Nat.cast_add, Nat.cast_one, id] at h ⊢
    rw [variance_add_const .of_discrete, h, Nat.add_sub_cancel, unitInterval.coe_half]
    ring

/-! ### Autocovariances -/

/-- **Uncorrelated values of a periodic chain.** For the stationary walk on the path and `f` the
difference of the indicators of the two ends, the covariance of `f (X 0)` and `f (X k)` is `1/2` at
`k = 0` and `0` at every other lag: the average of `f` over each row of the transition matrix
vanishes. -/
theorem covariance_pathChain (k : ℕ) :
    cov[fun w : ℕ → Fin 3 => (![1, 0, -1] : Fin 3 → ℝ) (w 0), fun w => ![1, 0, -1] (w k);
      markovChainLaw pathStationary pathChain] = if k = 0 then 1 / 2 else 0 := by
  have h := invariant_pathChain.covariance_markovChainLaw ![1, 0, -1] ![1, 0, -1] 0 k
  have hmean : ∫ i, (![1, 0, -1] : Fin 3 → ℝ) i ∂pathStationary = 0 := by
    simp [integral_pathStationary]
  simp only [zero_add, hmean, sub_zero] at h
  rw [h]
  rcases k with _ | k
  · simp [Fin.sum_univ_three, pathWeights]
    norm_num
  · have hP : pathChain.transitionMatrix *ᵥ ![1, 0, -1] = 0 := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, pathMatrix]
    simp [pow_succ, ← Matrix.mulVec_mulVec, hP]

-- So for this periodic chain the series of autocovariances over the positive lags converges, to
-- `0`, and the regenerative variance is the variance of `f` under the stationary law plus `2 * 0`.
example (x : Fin 3) :
    pathChain.regenerativeVariance pathStationary ![1, 0, -1] x =
      Var[(![1, 0, -1] : Fin 3 → ℝ); pathStationary] + 2 * 0 :=
  invariant_pathChain.regenerativeVariance_eq_add_two_mul
    ((pathChain.isRecurrent_of_finite x).memLp_two_cycleSum_of_finite_support (Set.toFinite _))
    .of_discrete (by simp only [covariance_pathChain]; simp)

-- Both sides are `1/2`, which is also the closed form `(f 0 - f 2) ^ 2 / 8`.
example (x : Fin 3) :
    pathChain.regenerativeVariance pathStationary ![1, 0, -1] x = 1 / 2 := by
  simp [regenerativeVariance_pathChain]
  norm_num

end TauCeti.Examples.PeriodicPath
