/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.RegenerativeVariance
public import TauCeti.Probability.Renewal.Countdown.CycleSum
public import TauCeti.Probability.Renewal.Countdown.Invariant
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.MeasureTheory.Function.LpSeminorm.Affine
import TauCeti.MeasureTheory.Function.LpSeminorm.SMul

/-!
# The regenerative variance of the countdown chain

The countdown chain with reset law `μ` on `ℕ` moves from `j + 1` to `j`, and from `0` to a state
with law `μ`. Its paths are deterministic between resets, and the sums along its return cycles from
`0` are computed in `TauCeti.Probability.Renewal.Countdown.CycleSum`. This evaluates the functions
`ProbabilityTheory.Kernel.poissonSolution` and `ProbabilityTheory.Kernel.regenerativeVariance` at
the reference state `0`, for every function `f` and every measure `π`. Both are total definitions,
with junk values where an integral diverges. Their values are a solution of the Poisson equation
and the asymptotic variance of the sums of `f` only under further hypotheses, such as the invariance
of the probability `π` and the integrability of `f`, which the evaluations do not assume.

For the indicator `f` of `0`, whose sums count the resets, and an invariant probability `π`, with
`p = π {0} = (1 + ∫ j ∂μ)⁻¹`:

* the first-entrance solution `ĝ` of the Poisson equation is `ĝ j = - p j`;
* the regenerative variance is `p³ Var μ`, the variance in the central limit theorem for renewals;
* the cycle sums of `f - p` and of `|f - p|` are in `Lᵠ` exactly when `μ` has a finite moment of
  order `q`;
* `ĝ` is in `Lⁿ(π)` exactly when `μ` has a finite moment of order `n + 1`, one more than the cycle
  sums need;
* `f - p` is not a coboundary along the transitions as soon as `μ` has two atoms.

The two moment criteria hold for every nonzero σ-finite invariant measure `π`, with
`p = π.real {0}`, and the first one for every function of the indicator that does not vanish at `0`.

So the moment conditions in the theory of the regenerative variance are visible in the tail of `μ`.
If `μ` has finite mean and infinite second moment, then the regenerative variance is the junk value
`0`, although `f - p` is not a coboundary: the square integrability assumed in
`ProbabilityTheory.Kernel.Invariant.regenerativeVariance_eq_zero_iff` cannot be dropped. If `μ` has
finite second and infinite third moment, then the moment hypothesis of the central limit theorem
holds, but `ĝ` is not square integrable for `π`.

## Main statements

* `MeasureTheory.Measure.poissonSolution_countdownKernel` and
  `MeasureTheory.Measure.regenerativeVariance_countdownKernel`: the values of `poissonSolution` and
  `regenerativeVariance` for a general function and a general measure.
* `MeasureTheory.Measure.regenerativeVariance_indicator_singleton_zero_countdownKernel`: the
  variance `p³ Var μ` of the number of resets.
* `memLp_cycleSum_apply_indicator_singleton_zero_countdownKernel_iff`,
  `memLp_cycleSum_abs_indicator_singleton_zero_sub_integral_countdownKernel_iff` and
  `memLp_poissonSolution_indicator_singleton_zero_countdownKernel_iff`, in the namespace
  `MeasureTheory.Measure`: the moments of the cycle sum and of the first-entrance solution.

## References

* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II,
  second edition (1971), Chapter XI, for the residual-life chain and the number of renewals.
* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press, 2019,
  Exercise 5.6.6, for the central limit theorem by return cycles.
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace MeasureTheory.Measure

variable (μ : Measure ℕ) [IsProbabilityMeasure μ]

/-! ### The Poisson equation and the regenerative variance at zero -/

/-- **The value of `poissonSolution` for the countdown chain.** At the reference state `0` it is the
sum of `f - ∫ f ∂π` over the states `1, …, j`. This holds for every `f` and `π`, with `∫ f ∂π = 0`
for nonintegrable `f`; it is the first-entrance solution of the Poisson equation when `π` is an
invariant probability and `f` is integrable. -/
@[simp]
theorem poissonSolution_countdownKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (π : Measure ℕ) (f : ℕ → E) (j : ℕ) :
    μ.countdownKernel.poissonSolution π f 0 j = ∑ k ∈ range j, (f (k + 1) - ∫ u, f u ∂π) := by
  rw [Kernel.poissonSolution_def, integral_congr_ae (g := fun _ => _), integral_const,
    probReal_univ, one_smul]
  filter_upwards [μ.ae_entranceSum_zero_countdownKernel (dirac j) fun z => f z - ∫ u, f u ∂π,
    markovChainLaw_dirac_ae_apply_zero μ.countdownKernel j] with ω hω h0
  rw [hω, h0]

/-- **The value of `regenerativeVariance` for the countdown chain** at the reference state `0`:
`π.real {0}` times the integral, under the reset law, of the square of the sum of `f - ∫ f ∂π` over
the states `0, …, j`. This holds for every `f` and `π`, with the value `0` for divergent integrals
and `π.real {0} = 0` when the mass `π {0}` is infinite. When `π` is an invariant probability and `f`
is integrable, `f - ∫ f ∂π` is the centred function, and if moreover the sums are square integrable,
then the value is the mean square of a centred cycle sum divided by the mean cycle length. -/
theorem regenerativeVariance_countdownKernel (π : Measure ℕ) (f : ℕ → ℝ) :
    μ.countdownKernel.regenerativeVariance π f 0 =
      π.real {0} * ∫ j, (∑ k ∈ range (j + 1), (f k - ∫ u, f u ∂π)) ^ 2 ∂μ := by
  have h := (μ.hasLaw_cycleSum_zero_countdownKernel fun z => f z - ∫ u, f u ∂π).integral_comp
    (f := fun x : ℝ => x ^ 2) (by fun_prop)
  rw [integral_map (measurable_of_countable _).aemeasurable (by fun_prop)] at h
  rw [Kernel.regenerativeVariance_def, ← h]
  rfl

/-! ### The number of resets -/

section Indicator

variable {π : Measure ℕ}

/-- A sum over the states `0, …, j` of a function of the indicator of `0`, as an affine function of
`j`. -/
private theorem sum_range_succ_apply_indicator_singleton_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) (j : ℕ) :
    ∑ k ∈ range (j + 1), g (({0} : Set ℕ).indicator (1 : ℕ → ℝ) k) = (j : ℝ) • g 0 + g 1 := by
  rw [sum_apply_indicator_singleton (by simp), card_range, Nat.add_sub_cancel, Pi.one_apply,
    add_comm, Nat.cast_smul_eq_nsmul]

/-- For the indicator of `0` and any measure `π`, the value of `poissonSolution` at the reference
state `0` is `-π.real {0} * j` at the state `j`, where `π.real {0} = 0` if the mass `π {0}` is
infinite. It is the first-entrance solution of the Poisson equation when `π` is an invariant
probability. -/
theorem poissonSolution_indicator_singleton_zero_countdownKernel (π : Measure ℕ) (j : ℕ) :
    μ.countdownKernel.poissonSolution π (({0} : Set ℕ).indicator 1) 0 j = -π.real {0} * j := by
  rw [poissonSolution_countdownKernel, integral_indicator_one (measurableSet_singleton 0)]
  simp [mul_comm]

/-- If the reset law has two atoms, then the indicator of `0` minus its Bochner integral, under any
measure `π`, is not a coboundary along the transitions of the countdown chain. The integral is
`π.real {0}`, which is `0` if the mass `π {0}` is infinite; it is the mean of the indicator when `π`
is a probability. -/
theorem not_exists_indicator_singleton_zero_sub_eq_sub_countdownKernel (μ π : Measure ℕ) {i j : ℕ}
    (hij : i ≠ j) (hi : 0 < μ {i}) (hj : 0 < μ {j}) :
    ¬ ∃ u : ℕ → ℝ, ∀ y z, 0 < μ.countdownKernel y {z} →
      ({0} : Set ℕ).indicator (1 : ℕ → ℝ) y - ∫ v, ({0} : Set ℕ).indicator (1 : ℕ → ℝ) v ∂π =
        u y - u z := by
  rintro ⟨u, hu⟩
  set c := ∫ v, ({0} : Set ℕ).indicator (1 : ℕ → ℝ) v ∂π
  have hdown (k : ℕ) : u k = u 0 - c * k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have : -c = u (k + 1) - u k := by simpa using hu (k + 1) k (by simp)
      push_cast
      linarith
  have hreset {k : ℕ} (hk : 0 < μ {k}) : c * (k + 1) = 1 := by
    have : 1 - c = u 0 - u k := by simpa using hu 0 k (by simpa using hk)
    linarith [hdown k]
  have hc : c ≠ 0 := fun h => by simpa [h] using hreset hi
  exact hij (by exact_mod_cast add_right_cancel (mul_left_cancel₀ hc ((hreset hi).trans
    (hreset hj).symm)))

/-- For the countdown chain and a function `g` with `g 0 ≠ 0`, the sum of `g (1_{0})` over the
return cycle from `0` is in `Lᵠ` exactly when the reset law has a finite moment of order `q`. -/
theorem memLp_cycleSum_apply_indicator_singleton_zero_countdownKernel_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} (hg : g 0 ≠ 0) {q : ℝ≥0∞} :
    MemLp (cycleSum 0 fun z => g (({0} : Set ℕ).indicator (1 : ℕ → ℝ) z)) q
        (markovChainLaw (dirac 0) μ.countdownKernel) ↔
      MemLp (fun j : ℕ => (j : ℝ)) q μ := by
  rw [memLp_cycleSum_zero_countdownKernel_iff,
    funext (sum_range_succ_apply_indicator_singleton_zero g)]
  exact memLp_smul_const_add_iff hg _

/-- For the countdown chain with a nonzero σ-finite invariant measure `π`, the sum of the indicator
of `0` minus its integral `π.real {0}` over the return cycle from `0` is in `Lᵠ` exactly when the
reset law has a finite moment of order `q`. -/
theorem memLp_cycleSum_indicator_singleton_zero_sub_integral_countdownKernel_iff
    [SigmaFinite π] [NeZero π] (hπ : μ.countdownKernel.Invariant π) {q : ℝ≥0∞} :
    MemLp (cycleSum 0 fun z => ({0} : Set ℕ).indicator (1 : ℕ → ℝ) z -
        ∫ u, ({0} : Set ℕ).indicator (1 : ℕ → ℝ) u ∂π) q
        (markovChainLaw (dirac 0) μ.countdownKernel) ↔
      MemLp (fun j : ℕ => (j : ℝ)) q μ := by
  rw [integral_indicator_one (measurableSet_singleton 0)]
  exact μ.memLp_cycleSum_apply_indicator_singleton_zero_countdownKernel_iff
    (g := fun x => x - π.real {0})
    (by simpa using (μ.measureReal_singleton_zero_pos_of_invariant_countdownKernel hπ).ne')

/-- For the countdown chain with a nonzero σ-finite invariant measure `π`, the sum of the distance
from the indicator of `0` to its integral `π.real {0}` over the return cycle from `0` is in `Lᵠ`
exactly when the reset law has a finite moment of order `q`. For `q = 2` and a probability `π` this
is the moment hypothesis of the central limit theorem
`ProbabilityTheory.Kernel.Invariant.tendstoInDistribution_markovChainLaw_of_memLp_cycleSum`
for the number of resets. -/
theorem memLp_cycleSum_abs_indicator_singleton_zero_sub_integral_countdownKernel_iff
    [SigmaFinite π] [NeZero π] (hπ : μ.countdownKernel.Invariant π) {q : ℝ≥0∞} :
    MemLp (cycleSum 0 fun z => |({0} : Set ℕ).indicator (1 : ℕ → ℝ) z -
        ∫ u, ({0} : Set ℕ).indicator (1 : ℕ → ℝ) u ∂π|) q
        (markovChainLaw (dirac 0) μ.countdownKernel) ↔
      MemLp (fun j : ℕ => (j : ℝ)) q μ := by
  rw [integral_indicator_one (measurableSet_singleton 0)]
  exact μ.memLp_cycleSum_apply_indicator_singleton_zero_countdownKernel_iff
    (g := fun x => |x - π.real {0}|)
    (by simpa using (μ.measureReal_singleton_zero_pos_of_invariant_countdownKernel hπ).ne')

/-- For the countdown chain with a nonzero σ-finite invariant measure `π`, the value of
`poissonSolution` for the indicator of `0` is in `Lⁿ(π)` exactly when the reset law has a finite
moment of order `n + 1`. It is the first-entrance solution of the Poisson equation when `π` is a
probability. -/
theorem memLp_poissonSolution_indicator_singleton_zero_countdownKernel_iff
    [SigmaFinite π] [NeZero π] (hπ : μ.countdownKernel.Invariant π) (n : ℕ) :
    MemLp (μ.countdownKernel.poissonSolution π (({0} : Set ℕ).indicator (1 : ℕ → ℝ)) 0) n π ↔
      MemLp (fun j : ℕ => (j : ℝ)) (n + 1 : ℕ) μ := by
  have hp := (μ.measureReal_singleton_zero_pos_of_invariant_countdownKernel hπ).ne'
  have hmem (ρ : Measure ℕ) [SigmaFinite ρ] (m : ℕ) : MemLp (fun j : ℕ => (j : ℝ)) m ρ ↔
      Integrable (fun j : ℕ => (j : ℝ) ^ m) ρ := by
    rcases eq_or_ne m 0 with rfl | hm
    · -- Both sides say that `ρ` is finite, since the cast vanishes only at `0`.
      have hsupp : Function.support (fun j : ℕ => ‖(j : ℝ)‖ₑ) = {0}ᶜ := by ext; simp
      rw [Nat.cast_zero, memLp_zero_iff, hsupp]
      simp only [pow_zero, integrable_const_iff, one_ne_zero, false_or, isFiniteMeasure_iff,
        AEStronglyMeasurable.of_discrete, true_and]
      rw [← measure_add_measure_compl (measurableSet_singleton 0), ENNReal.add_lt_top]
      exact (and_iff_right measure_singleton_lt_top).symm
    · rw [← integrable_norm_rpow_iff .of_discrete (by simpa using hm) (by simp)]
      simp only [Real.norm_natCast, ENNReal.toReal_natCast, Real.rpow_natCast]
  have hlin : MemLp (fun j : ℕ => -π.real {0} * j) n π ↔ MemLp (fun j : ℕ => (j : ℝ)) n π := by
    simpa only [smul_eq_mul, mul_comm] using
      memLp_smul_const_iff (f := fun j : ℕ => (j : ℝ)) (neg_ne_zero.2 hp)
  rw [funext (μ.poissonSolution_indicator_singleton_zero_countdownKernel π), hlin, hmem π, hmem μ,
    ← integrable_pow_countdownInvariantMeasure_iff]
  conv_lhs => rw [μ.eq_smul_countdownInvariantMeasure hπ]
  exact integrable_smul_measure (fun h => hp (by simp [measureReal_def, h]))
    measure_singleton_lt_top.ne

/-- **The regenerative variance of the number of resets.** For the countdown chain with invariant
probability `π`, the regenerative variance of the indicator of `0` at the reference state `0` is
`π {0} ^ 3` times the variance of the reset law, where `π {0}` is the inverse of the mean time
between resets. If the reset law has infinite second moment, then both sides are the junk value
`0`. -/
theorem regenerativeVariance_indicator_singleton_zero_countdownKernel
    [IsProbabilityMeasure π] (hπ : μ.countdownKernel.Invariant π) :
    μ.countdownKernel.regenerativeVariance π (({0} : Set ℕ).indicator 1) 0 =
      π.real {0} ^ 3 * Var[fun j : ℕ => (j : ℝ); μ] := by
  have hint := μ.integrable_natCast_of_invariant_countdownKernel hπ
  have hp := μ.measureReal_singleton_zero_of_invariant_countdownKernel hπ
  rw [regenerativeVariance_countdownKernel, integral_indicator_one (measurableSet_singleton 0)]
  simp_rw [sum_range_succ_apply_indicator_singleton_zero fun x => x - π.real {0}, smul_eq_mul]
  rw [← variance_of_integral_eq_zero (measurable_of_countable _).aemeasurable,
    variance_add_const .of_discrete, variance_mul_const]
  · ring
  · rw [integral_add (hint.mul_const _) (integrable_const _), integral_mul_const, hp,
      integral_const, probReal_univ, one_smul]
    field_simp
    ring

end Indicator

end MeasureTheory.Measure
