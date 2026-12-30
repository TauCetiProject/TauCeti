/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.RegenerativeVariance
public import TauCeti.Probability.Renewal.Countdown.Invariant
public import TauCeti.Probability.Renewal.Countdown.Returns
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The regenerative variance of the countdown chain

The countdown chain with reset law `μ` on `ℕ` moves from `j + 1` to `j`, and from `0` to a state
with law `μ`. Its paths are deterministic between resets, so the quantities attached to the return
cycles from `0` are explicit. Along almost every path, the sum of `h` before the first entrance to
`0` is `h 1 + ⋯ + h (X_0)`, and for the chain started at `0` the sum of `h` over the first return
cycle is `h 0 + ⋯ + h (X_1)`, where `X_1` has law `μ`. This gives the first-entrance solution of the
Poisson equation and the regenerative variance of every function at the reference state `0`.

For the indicator `f` of `0`, whose sums count the resets, and an invariant probability `π`, with
`p = π {0} = (1 + ∫ j ∂μ)⁻¹`:

* the first-entrance solution of the Poisson equation is `ĝ j = - p j`;
* the regenerative variance is `p³ Var μ`, the variance in the central limit theorem for renewals;
* the cycle sums of `f - p` and of `|f - p|` are in `Lᵠ` exactly when `μ` has a finite moment of
  order `q`;
* `ĝ` is in `Lⁿ(π)` exactly when `μ` has a finite moment of order `n + 1`, one more than the cycle
  sums need;
* `f - p` is not a coboundary along the transitions as soon as `μ` has two atoms.

So the moment conditions in the theory of the regenerative variance are visible in the tail of `μ`.
If `μ` has finite mean and infinite second moment, then the regenerative variance is the junk value
`0`, although `f - p` is not a coboundary: the square integrability assumed in
`ProbabilityTheory.Kernel.Invariant.regenerativeVariance_eq_zero_iff` cannot be dropped. If `μ` has
finite second and infinite third moment, then the moment hypothesis of the central limit theorem
holds, but `ĝ` is not square integrable for `π`.

## Main statements

* `MeasureTheory.Measure.poissonSolution_countdownKernel` and
  `MeasureTheory.Measure.regenerativeVariance_countdownKernel`: the first-entrance solution and the
  regenerative variance of a general function.
* `MeasureTheory.Measure.regenerativeVariance_indicator_singleton_zero_countdownKernel`: the
  variance `p³ Var μ` of the number of resets.
* `MeasureTheory.Measure.memLp_cycleSum_abs_indicator_singleton_zero_countdownKernel_iff` and
  `MeasureTheory.Measure.memLp_poissonSolution_indicator_singleton_zero_countdownKernel_iff`: the
  moments of the cycle sum and of the first-entrance solution.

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

/-! ### Sums along the countdown -/

section Sums

variable {M : Type*} [AddCommMonoid M]

/-- Along almost every path of the countdown chain, from any s-finite initial law, the sum of `h`
before the first entrance to zero is `h 1 + ⋯ + h (X 0)`. -/
theorem ae_entranceSum_zero_countdownKernel (ν : Measure ℕ) [SFinite ν] (h : ℕ → M) :
    ∀ᵐ ω ∂markovChainLaw ν μ.countdownKernel,
      entranceSum 0 h ω = ∑ k ∈ range (ω 0), h (k + 1) := by
  filter_upwards [μ.ae_hittingAfter_countdownKernel ν 0,
    μ.ae_forall_apply_add_countdownKernel ν] with ω hT hω
  rw [zero_add] at hT
  rw [entranceSum_of_hittingAfter_eq hT, ← sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := mem_range.1 hk
  have hstep := hω 0 (ω 0 - 1 - k) (by omega)
  rw [zero_add] at hstep
  rw [hstep]
  congr 1
  omega

/-- Along almost every path of the countdown chain, from any s-finite initial law, the sum of `h`
before the first positive time at zero is `h (X 0) + (h 1 + ⋯ + h (X 1))`. -/
theorem ae_cycleSum_zero_countdownKernel (ν : Measure ℕ) [SFinite ν] (h : ℕ → M) :
    ∀ᵐ ω ∂markovChainLaw ν μ.countdownKernel,
      cycleSum 0 h ω = h (ω 0) + ∑ k ∈ range (ω 1), h (k + 1) := by
  filter_upwards [μ.ae_hittingAfter_countdownKernel ν 1,
    μ.ae_forall_apply_add_countdownKernel ν] with ω hT hω
  rw [add_comm] at hT
  rw [cycleSum_of_hittingAfter_eq hT, sum_range_succ', add_comm (h (ω 0)), ← sum_range_reflect]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := mem_range.1 hk
  rw [add_comm _ 1, hω 1 _ (by omega)]
  congr 1
  omega

/-- For the countdown chain started at zero, the cycle sum of `h` has the law of
`h 0 + ⋯ + h J`, where `J` has the reset law. -/
theorem hasLaw_cycleSum_zero_countdownKernel [MeasurableSpace M] (h : ℕ → M) :
    HasLaw (cycleSum 0 h) (μ.map fun j => ∑ k ∈ range (j + 1), h k)
      (markovChainLaw (dirac 0) μ.countdownKernel) := by
  have heval : HasLaw (fun ω : ℕ → ℕ => ω 1) μ (markovChainLaw (dirac 0) μ.countdownKernel) :=
    ⟨(measurable_pi_apply 1).aemeasurable,
      (markovChainLaw_dirac_map_eval_one _ 0).trans μ.countdownKernel_zero⟩
  refine ((hasLaw_map (measurable_of_countable fun j : ℕ =>
    ∑ k ∈ range (j + 1), h k).aemeasurable).fun_comp heval).congr ?_
  filter_upwards [μ.ae_cycleSum_zero_countdownKernel (dirac 0) h,
    markovChainLaw_dirac_ae_apply_zero μ.countdownKernel 0] with ω hω h0
  rw [hω, h0, sum_range_succ', add_comm]

end Sums

/-! ### The Poisson equation and the regenerative variance at zero -/

/-- **The first-entrance solution of the Poisson equation for the countdown chain.** At the
reference state `0` it is the sum of the centred function over the states `1, …, j`. -/
@[simp]
theorem poissonSolution_countdownKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (π : Measure ℕ) (f : ℕ → E) (j : ℕ) :
    μ.countdownKernel.poissonSolution π f 0 j = ∑ k ∈ range j, (f (k + 1) - ∫ u, f u ∂π) := by
  rw [Kernel.poissonSolution_def, integral_congr_ae (g := fun _ => _), integral_const,
    probReal_univ, one_smul]
  filter_upwards [μ.ae_entranceSum_zero_countdownKernel (dirac j) fun z => f z - ∫ u, f u ∂π,
    markovChainLaw_dirac_ae_apply_zero μ.countdownKernel j] with ω hω h0
  rw [hω, h0]

/-- **The regenerative variance of the countdown chain** at the reference state `0`: the mass of
`0` times the mean square, under the reset law, of the sum of the centred function over the states
`0, …, j`. -/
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

/-- The sum over the states `0, …, j` of the indicator of `0` minus a constant. -/
private theorem sum_range_succ_indicator_sub (c : ℝ) (j : ℕ) :
    ∑ k ∈ range (j + 1), (({0} : Set ℕ).indicator (1 : ℕ → ℝ) k - c) = -c * j + (1 - c) := by
  simp only [sum_range_succ', Set.indicator_apply, Set.mem_singleton_iff, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, ite_false, ite_true, zero_sub, sum_const, card_range, nsmul_eq_mul,
    Pi.one_apply]
  ring

/-- The sum over the states `0, …, j` of the distance from the indicator of `0` to a constant
`c ∈ [0, 1]`. -/
private theorem sum_range_succ_abs_indicator_sub {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (j : ℕ) :
    ∑ k ∈ range (j + 1), |({0} : Set ℕ).indicator (1 : ℕ → ℝ) k - c| = c * j + (1 - c) := by
  simp only [sum_range_succ', Set.indicator_apply, Set.mem_singleton_iff, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, ite_false, ite_true, zero_sub, abs_neg, sum_const, card_range,
    nsmul_eq_mul, Pi.one_apply, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h1)]
  ring

/-- The first-entrance solution of the Poisson equation for the indicator of `0`, at the reference
state `0`, is `- π {0} * j` at the state `j`. -/
theorem poissonSolution_indicator_singleton_zero_countdownKernel (π : Measure ℕ) (j : ℕ) :
    μ.countdownKernel.poissonSolution π (({0} : Set ℕ).indicator 1) 0 j = -π.real {0} * j := by
  rw [poissonSolution_countdownKernel, integral_indicator_one (measurableSet_singleton 0)]
  simp [mul_comm]

/-- If the reset law has two atoms, then the indicator of `0` minus its mean, under any measure `π`,
is not a coboundary along the transitions of the countdown chain. -/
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

variable [IsProbabilityMeasure π]

/-- For an invariant probability `π` of the countdown chain, the mass of zero is positive. -/
private theorem measureReal_singleton_zero_pos (hπ : μ.countdownKernel.Invariant π) :
    0 < π.real {0} := by
  rw [μ.measureReal_singleton_zero_of_invariant_countdownKernel hπ]
  positivity

/-- An affine function of slope `a ≠ 0` on `ℕ` is in `Lᵠ` exactly when the identity is. -/
private theorem memLp_mul_natCast_add_iff {a : ℝ} (ha : a ≠ 0) (b : ℝ) {q : ℝ≥0∞} :
    MemLp (fun j : ℕ => a * j + b) q μ ↔ MemLp (fun j : ℕ => (j : ℝ)) q μ := by
  rw [memLp_add_iff_memLp_left' (memLp_const b)]
  exact ⟨fun h => by simpa [ha] using h.const_mul a⁻¹, fun h => h.const_mul a⟩

/-- The cycle sum of `h : ℕ → ℝ` from `0` is in `Lᵠ` exactly when `h 0 + ⋯ + h j` is, as a function
of `j`, for the reset law. -/
theorem memLp_cycleSum_zero_countdownKernel_iff (h : ℕ → ℝ) {q : ℝ≥0∞} :
    MemLp (cycleSum 0 h) q (markovChainLaw (dirac 0) μ.countdownKernel) ↔
      MemLp (fun j => ∑ k ∈ range (j + 1), h k) q μ := by
  have hlaw := μ.hasLaw_cycleSum_zero_countdownKernel h
  rw [← Function.id_comp (cycleSum 0 h),
    ← memLp_map_measure_iff aestronglyMeasurable_id hlaw.aemeasurable, hlaw.map_eq,
    memLp_map_measure_iff aestronglyMeasurable_id (measurable_of_countable _).aemeasurable]
  rfl

/-- For the countdown chain with invariant probability `π`, the sum of the indicator of `0` minus
its mean over the return cycle from `0` is in `Lᵠ` exactly when the reset law has a finite moment of
order `q`. -/
theorem memLp_cycleSum_indicator_singleton_zero_countdownKernel_iff
    (hπ : μ.countdownKernel.Invariant π) {q : ℝ≥0∞} :
    MemLp (cycleSum 0 fun z => ({0} : Set ℕ).indicator (1 : ℕ → ℝ) z -
        ∫ u, ({0} : Set ℕ).indicator (1 : ℕ → ℝ) u ∂π) q
        (markovChainLaw (dirac 0) μ.countdownKernel) ↔
      MemLp (fun j : ℕ => (j : ℝ)) q μ := by
  rw [memLp_cycleSum_zero_countdownKernel_iff, integral_indicator_one (measurableSet_singleton 0)]
  simp_rw [sum_range_succ_indicator_sub]
  exact μ.memLp_mul_natCast_add_iff (neg_ne_zero.2 (μ.measureReal_singleton_zero_pos hπ).ne') _

/-- For the countdown chain with invariant probability `π`, the sum of the distance from the
indicator of `0` to its mean over the return cycle from `0` is in `Lᵠ` exactly when the reset law
has a finite moment of order `q`. For `q = 2` this is the moment hypothesis of the central limit
theorem `ProbabilityTheory.Kernel.Invariant.tendstoInDistribution_markovChainLaw_of_memLp_cycleSum`
for the number of resets. -/
theorem memLp_cycleSum_abs_indicator_singleton_zero_countdownKernel_iff
    (hπ : μ.countdownKernel.Invariant π) {q : ℝ≥0∞} :
    MemLp (cycleSum 0 fun z => |({0} : Set ℕ).indicator (1 : ℕ → ℝ) z -
        ∫ u, ({0} : Set ℕ).indicator (1 : ℕ → ℝ) u ∂π|) q
        (markovChainLaw (dirac 0) μ.countdownKernel) ↔
      MemLp (fun j : ℕ => (j : ℝ)) q μ := by
  rw [memLp_cycleSum_zero_countdownKernel_iff, integral_indicator_one (measurableSet_singleton 0)]
  simp_rw [sum_range_succ_abs_indicator_sub measureReal_nonneg measureReal_le_one]
  exact μ.memLp_mul_natCast_add_iff (μ.measureReal_singleton_zero_pos hπ).ne' _

/-- For the countdown chain with invariant probability `π`, the first-entrance solution of the
Poisson equation for the indicator of `0` is in `Lⁿ(π)` exactly when the reset law has a finite
moment of order `n + 1`. -/
theorem memLp_poissonSolution_indicator_singleton_zero_countdownKernel_iff
    (hπ : μ.countdownKernel.Invariant π) (n : ℕ) :
    MemLp (μ.countdownKernel.poissonSolution π (({0} : Set ℕ).indicator (1 : ℕ → ℝ)) 0) n π ↔
      MemLp (fun j : ℕ => (j : ℝ)) (n + 1 : ℕ) μ := by
  have hp := (μ.measureReal_singleton_zero_pos hπ).ne'
  have hmem (ρ : Measure ℕ) (m : ℕ) : MemLp (fun j : ℕ => (j : ℝ)) (m + 1 : ℕ) ρ ↔
      Integrable (fun j : ℕ => (j : ℝ) ^ (m + 1)) ρ := by
    rw [← integrable_norm_rpow_iff .of_discrete (by simp) (by simp)]
    simp only [Real.norm_natCast, ENNReal.toReal_natCast, Real.rpow_natCast]
  rcases n with _ | n
  · rw [Nat.cast_zero, memLp_zero_iff]
    refine iff_of_true ⟨.of_discrete, measure_lt_top _ _⟩ ?_
    simpa [memLp_one_iff_integrable] using μ.integrable_natCast_of_invariant_countdownKernel hπ
  rw [funext (μ.poissonSolution_indicator_singleton_zero_countdownKernel π), hmem μ,
    ← integrable_pow_countdownInvariantMeasure_iff]
  have hlin : MemLp (fun j : ℕ => -π.real {0} * j) (n + 1 : ℕ) π ↔
      MemLp (fun j : ℕ => (j : ℝ)) (n + 1 : ℕ) π := by
    simpa using π.memLp_mul_natCast_add_iff (neg_ne_zero.2 hp) 0
  rw [hlin, hmem π]
  conv_lhs => rw [μ.eq_smul_countdownInvariantMeasure hπ]
  exact integrable_smul_measure (fun h => hp (by simp [measureReal_def, h])) (measure_ne_top π _)

/-- **The regenerative variance of the number of resets.** For the countdown chain with invariant
probability `π`, the regenerative variance of the indicator of `0` at the reference state `0` is
`π {0} ^ 3` times the variance of the reset law, where `π {0}` is the inverse of the mean time
between resets. If the reset law has infinite second moment, then both sides are the junk value
`0`. -/
theorem regenerativeVariance_indicator_singleton_zero_countdownKernel
    (hπ : μ.countdownKernel.Invariant π) :
    μ.countdownKernel.regenerativeVariance π (({0} : Set ℕ).indicator 1) 0 =
      π.real {0} ^ 3 * Var[fun j : ℕ => (j : ℝ); μ] := by
  have hint := μ.integrable_natCast_of_invariant_countdownKernel hπ
  have hp := μ.measureReal_singleton_zero_of_invariant_countdownKernel hπ
  rw [regenerativeVariance_countdownKernel, integral_indicator_one (measurableSet_singleton 0)]
  simp_rw [sum_range_succ_indicator_sub]
  rw [← variance_of_integral_eq_zero (measurable_of_countable _).aemeasurable,
    variance_add_const .of_discrete, variance_const_mul]
  · ring
  · rw [integral_add (hint.const_mul _) (integrable_const _), integral_const_mul, hp,
      integral_const, probReal_univ, one_smul]
    field_simp
    ring

end Indicator

end MeasureTheory.Measure
