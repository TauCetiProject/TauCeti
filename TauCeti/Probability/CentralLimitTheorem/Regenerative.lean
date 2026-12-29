/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.MarkovChain.RegenerativeVariance
import TauCeti.Probability.CentralLimitTheorem.RandomIndex
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Probability.MarkovChain.Excursion
import TauCeti.Probability.MarkovChain.Occupation.Ergodic
import TauCeti.Probability.MarkovChain.RatioLimit

/-!
# The central limit theorem for countable Markov chains

Let `κ` be an irreducible Markov kernel with an invariant probability `π`, on a state space which is
then countable, and let `x` be a state with first return time `T_x⁺`. Let `f` be a real function
such that `∑_{k < T_x⁺} |f (X_k) - ∫ f ∂π|` is square integrable for the chain started at `x`. The
**central limit theorem** says that, from every initial law,

```text
(√n)⁻¹ * ∑_{k < n} (f (X_k) - ∫ f ∂π)  →  N(0, σ²_x(f))   in distribution,
```

where `σ²_x(f) = π {x} · E_x (∑_{k < T_x⁺} (f (X_k) - ∫ f ∂π))²` is the regenerative variance
(`ProbabilityTheory.Kernel.regenerativeVariance`), which may be `0`. The chain need not be
aperiodic, `f` need not be bounded, and the state space need not be finite. Since the limit law
determines its variance, `σ²_x(f) = σ²_y(f)` for any two states `x`, `y` from which the cycle sum of
`|f - ∫ f ∂π|` is square integrable.

The proof cuts the path at its visits to `x`. The sums `V_j` of `f - ∫ f ∂π` over the successive
return cycles are independent and identically distributed, centred by the cycle formula, with second
moment `σ²_x(f) / π {x}` (`ProbabilityTheory.Kernel.IsRecurrent.iIndepFun_sum_excursion`). The
number `N_n` of visits to `x` before `n` satisfies `N_n / n → π {x}` almost surely, so the central
limit theorem with a random number of summands
(`ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub_of_tendstoInMeasure`) applies to
`∑_{j < N_n} V_j`. What is left of the sum over `k < n` is the sum before the first visit, which
does not grow, and a part of the last cycle, bounded by a cycle sum `W_{N_n - 1}` of
`|f - ∫ f ∂π|`; as `W_0` is square integrable, `W_j / √j → 0` almost surely.

For a finite state space, the central limit theorem with the variance expressed through the
fundamental matrix is `ProbabilityTheory.Kernel.Invariant.tendstoInDistribution_markovChainLaw`.

## Main statements

* `ProbabilityTheory.Kernel.Invariant.tendstoInDistribution_markovChainLaw_of_memLp_cycleSum`: the
  **central limit theorem for countable Markov chains**, from every initial law.
* `ProbabilityTheory.Kernel.Invariant.regenerativeVariance_eq_regenerativeVariance`:
  `σ²_x(f) = σ²_y(f)` for any two states `x`, `y` from which the cycle sum of `|f - ∫ f ∂π|` is
  square integrable.

## References

* W. Doeblin, *Sur deux problèmes de M. Kolmogoroff concernant les chaînes dénombrables*, Bull. Soc.
  Math. France 66 (1938), 210–220.
* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press, 2019,
  Exercise 5.6.6.
-/

public section

open MeasureTheory Filter Finset TauCeti TauCeti.Probability

open scoped Topology

namespace TauCeti

variable {α : Type*} {x : ℕ → α} {a : α}

/-- **The boundary terms are negligible at the scale `√n`.** Let `x` visit `a` infinitely often, and
let the sums `W j` of `|f|` over the successive return cycles satisfy `W j / √(j + 1) → 0`. Then
the sum of `f (x k)` over `k < n` differs by `o(√n)` from the sum over the return cycles that begin
before `n`. -/
private theorem tendsto_inv_sqrt_mul_sum_range_sub_sum_excursion (h : {n | x n = a}.Infinite)
    {f : α → ℝ}
    (hW : Tendsto (fun j : ℕ => (|f a| + ((excursion x a j).map fun y => |f y|).sum) /
      √((j + 1 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (√n)⁻¹ * (∑ k ∈ range n, f (x k) -
      ∑ j ∈ range (visitCount x a n), (f a + ((excursion x a j).map f).sum))) atTop (𝓝 0) := by
  set W : ℕ → ℝ := fun j => |f a| + ((excursion x a j).map fun y => |f y|).sum
  set S₀ := ∑ k ∈ range (visitTime x a 0), f (x k)
  have hN := tendsto_visitCount_atTop h
  have hinv : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim := (hinv.mul_const |S₀|).add (hW.comp ((tendsto_sub_atTop_nat 1).comp hN))
  rw [zero_mul, add_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hN.eventually_ge_atTop 1] with n hn
  obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le' hn
  have hle := norm_sum_range_sub_add_sum_excursion_le hM (exists_visitCount_of_infinite h _) f
  simp only [Real.norm_eq_abs] at hle
  have hW0 : 0 ≤ W M := add_nonneg (abs_nonneg _) (List.sum_nonneg (by simp))
  have hvn : √(visitCount x a n : ℝ) ≤ √n :=
    Real.sqrt_le_sqrt (by exact_mod_cast visitCount_le x a n)
  have hv0 : 0 < √(visitCount x a n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Function.comp_apply, Function.comp_apply, Nat.sub_add_cancel hn]
  calc (√n)⁻¹ * |∑ k ∈ range n, f (x k) -
        ∑ j ∈ range (visitCount x a n), (f a + ((excursion x a j).map f).sum)|
      ≤ (√n)⁻¹ * (|S₀| + W M) := by
        gcongr
        rw [hM]
        calc _ = |(∑ k ∈ range n, f (x k) - (S₀ +
              ∑ j ∈ range (M + 1), (f a + ((excursion x a j).map f).sum))) + S₀| := by
              congr 1; ring
          _ ≤ W M + |S₀| := (abs_add_le _ _).trans (by gcongr)
          _ = _ := add_comm _ _
    _ ≤ (√n)⁻¹ * |S₀| + W (visitCount x a n - 1) / √(visitCount x a n : ℝ) := by
        rw [mul_add, div_eq_inv_mul, hM, Nat.add_sub_cancel]
        rw [hM] at hvn hv0
        gcongr

end TauCeti

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {κ : Kernel α α}
  [IsMarkovKernel κ] {x : α} [IsIrreducible Measure.count κ] {π : Measure α}
  [IsProbabilityMeasure π]

/-- **The central limit theorem for countable Markov chains.** Let `κ` be irreducible with
invariant probability `π`, let `x` be a state, and let `f` be such that
`∑_{k < T_x⁺} |f (X_k) - ∫ f ∂π|` is square integrable for the chain started at `x`. Then, from
every initial probability `ν`, `(√n)⁻¹ * ∑_{k < n} (f (X_k) - ∫ f ∂π)` converges in distribution to
a centred Gaussian variable whose variance is the regenerative variance `σ²_x(f)`. Aperiodicity is
not assumed, and the variance may be `0`. -/
theorem Invariant.tendstoInDistribution_markovChainLaw_of_memLp_cycleSum (hπ : κ.Invariant π)
    {f : α → ℝ}
    (hf : MemLp (cycleSum x fun z => |f z - ∫ u, f u ∂π|) 2 (markovChainLaw (Measure.dirac x) κ))
    (ν : Measure α) [IsProbabilityMeasure ν] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (κ.regenerativeVariance π f x).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) w => (√n)⁻¹ * ∑ k ∈ range n, (f (w k) - ∫ u, f u ∂π)) atTop Z
      (fun _ => markovChainLaw ν κ) P' := by
  have := countable_of_isIrreducible_count (κ := κ)
  have hx := (hπ.isPositiveRecurrent x).isRecurrent
  have hν := hx.ae_hittingAfter_ne_top_of_isIrreducible ν x
  set f₀ : α → ℝ := fun z => f z - ∫ u, f u ∂π
  set V : ℕ → (ℕ → α) → ℝ := fun j w => f₀ x + ((excursion w x j).map f₀).sum
  -- The cycle sums `V j` are i.i.d., centred, with second moment `σ²_x(f) / π {x}`.
  have hVind : ProbabilityTheory.iIndepFun V (markovChainLaw ν κ) :=
    hx.iIndepFun_sum_excursion hν f₀
  have hVid (j : ℕ) := hx.identDistrib_sum_excursion_cycleSum hν f₀ j
  have hL : MemLp (cycleSum x f₀) 2 (markovChainLaw (Measure.dirac x) κ) :=
    hf.mono (stronglyMeasurable_cycleSum x .of_discrete).aestronglyMeasurable
      (ae_of_all _ fun w => by
        simp only [cycleSum_def, Real.norm_eq_abs]
        exact (abs_sum_le_sum_abs _ _).trans (le_abs_self _))
  have hfπ : Integrable f π := hπ.integrable_of_integrable_cycleSum (c := ∫ u, f u ∂π)
    (by simpa only [Real.norm_eq_abs] using hf.integrable one_le_two)
  have hV0 : ∫ w, V 0 w ∂markovChainLaw ν κ = 0 :=
    (hVid 0).integral_eq.trans
      ((hπ.integral_cycleSum_eq_poissonSolution hfπ x x).trans (poissonSolution_self κ π f x))
  have hvar : π.real {x} * Var[V 0; markovChainLaw ν κ] = κ.regenerativeVariance π f x := by
    rw [(hVid 0).variance_eq, hπ.regenerativeVariance_eq_mul_variance hfπ]
  -- The central limit theorem for the first `N_n` cycle sums, `N_n` the number of visits to `x`.
  have hNm (n : ℕ) : Measurable fun w : ℕ → α => visitCount w x n :=
    measurable_visitCount x n (measurableSet_singleton x)
  have hN : TendstoInMeasure (markovChainLaw ν κ) (fun (n : ℕ) w => (visitCount w x n : ℝ) / n)
      atTop fun _ => π.real {x} :=
    tendstoInMeasure_of_tendsto_ae
      (fun n => ((measurable_from_top.comp (hNm n)).div_const _).aestronglyMeasurable)
      ((hπ.ae_tendsto_visitCount_div_markovChainLaw ν).mono fun w hw => hw x)
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub_of_tendstoInMeasure (by rwa [hvar])
    ((hVid 0).memLp_iff.2 hL) hVind (fun j => (hVid j).trans (hVid 0).symm)
    (fun n => (hNm n).aemeasurable) hN
  simp only [hV0, mul_zero, sub_zero] at hclt
  -- The sums before the first visit and over the last cycle are negligible.
  have hW := ae_tendsto_div_add_one_of_identDistrib (p := 2) (a := fun n => √n)
    (hx.identDistrib_sum_excursion_cycleSum hν fun z => |f₀ z|) hf (.of_forall fun n => by simp)
  have hf₀ : Measurable f₀ := .of_discrete
  have hm (n : ℕ) : Measurable fun w : ℕ → α => (√n)⁻¹ * ∑ k ∈ range n, f₀ (w k) := by fun_prop
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hclt
    (tendstoInMeasure_of_tendsto_ae (fun n => ((hm n).aemeasurable.sub
      (hclt.forall_aemeasurable n)).aestronglyMeasurable) ?_) fun n => (hm n).aemeasurable
  filter_upwards [hW, hx.ae_forall_infinite_setOf_eq ν] with w hw hinf
  simpa only [Pi.sub_apply, Pi.zero_apply, ← mul_sub] using!
    tendsto_inv_sqrt_mul_sum_range_sub_sum_excursion (hinf x) hw

/-- **The regenerative variance does not depend on the reference state.** If the cycle sums of
`|f - ∫ f ∂π|` from `x` and from `y` are square integrable, then `σ²_x(f) = σ²_y(f)`: both are the
variance of the limit in the central limit theorem. -/
theorem Invariant.regenerativeVariance_eq_regenerativeVariance (hπ : κ.Invariant π) {f : α → ℝ}
    {y : α}
    (hfx : MemLp (cycleSum x fun z => |f z - ∫ u, f u ∂π|) 2 (markovChainLaw (Measure.dirac x) κ))
    (hfy : MemLp (cycleSum y fun z => |f z - ∫ u, f u ∂π|) 2 (markovChainLaw (Measure.dirac y) κ)) :
    κ.regenerativeVariance π f x = κ.regenerativeVariance π f y := by
  have h := tendstoInDistribution_unique _
    (hπ.tendstoInDistribution_markovChainLaw_of_memLp_cycleSum hfx (Measure.dirac x) .id)
    (hπ.tendstoInDistribution_markovChainLaw_of_memLp_cycleSum hfy (Measure.dirac x) .id)
  rw [Measure.map_id, Measure.map_id, gaussianReal_ext_iff] at h
  exact (Real.toNNReal_eq_toNNReal_iff (regenerativeVariance_nonneg κ π f x)
    (regenerativeVariance_nonneg κ π f y)).1 h.2

end ProbabilityTheory.Kernel
