/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.PoissonEquation.FirstEntrance
import TauCeti.Probability.MarkovChain.Reachability

/-!
# The regenerative variance of a countable Markov chain

Write `ℙ_y = markovChainLaw (dirac y) κ` for the path law of a Markov chain started at `y`,
`T_x⁺` for the first return time to a reference state `x`, and `λ_x = κ.cycleOccupation x` for the
expected occupation measure of one return cycle. For an irreducible chain with invariant
probability `π` and a real function `f`, write `f₀ = f - ∫ f ∂π` and `ĝ = κ.poissonSolution π f x`
for the first-entrance solution of the Poisson equation `ĝ - P ĝ = f₀`. The *regenerative variance*
of `f` at `x` is

```text
σ²_x(f) = π {x} · E_x (∑_{k < T_x⁺} f₀ (X_k))²,
```

the variance in the central limit theorem for the sums `∑_{k < n} f (X_k)`, obtained by cutting the
path at its returns to `x`. This reading needs two hypotheses. If `f` is not `π`-integrable, then
`∫ f ∂π` is the junk value `0` and `f₀ = f` is not centred. If the square of the cycle sum of `f₀`
is not integrable under `ℙ_x`, then its Bochner integral, and with it `σ²_x(f)`, is the junk value
`0`.

This file proves that, when `∑_{k < T_x⁺} |f₀ (X_k)|` is square integrable under `ℙ_x`,

```text
σ²_x(f) = 2 ∫ f₀ ĝ ∂π - ∫ f₀² ∂π = ∫ (ĝ² - (P ĝ)²) ∂π.
```

The proof expands the square of the cycle sum `C = ∑_{k < T} a_k`, `a_k = f₀ (X_k)`, as
`C² = ∑_{k < T} a_k (2 C_k - a_k)`, where `C_k = ∑_{k ≤ j < T} a_j` is the cycle sum of the path
seen from time `k` (`TauCeti.Probability.cycleSum_sq_eq_sum`). On the event `{k < T}`, which is
determined by the path up to time `k`, the Markov property
(`ProbabilityTheory.Kernel.restrict_map_shift_iterate_eq_markovChainLaw_cycleStep`) replaces `C_k`
by its conditional mean `ĝ (X_k)`
(`ProbabilityTheory.Kernel.Invariant.integral_cycleSum_eq_poissonSolution`); summing over `k` turns
the expectation of `∑_{k < T} (2 f₀ ĝ - f₀²) (X_k)` into an integral against `λ_x`, and
`π = π {x} • λ_x`. Every term is dominated by `(∑_{k < T} |a_k|)²`, which is where the moment
hypothesis enters.

The file also characterizes when the regenerative variance vanishes. When the cycle sum of `f₀` is
square integrable under `ℙ_x`, `σ²_x(f) = 0` exactly when `f₀` is a coboundary along the
transitions: `f₀ y = u y - u z` whenever `κ y {z} > 0`, for some `u`, which can be taken to be `ĝ`.
Then the centred sums `∑_{k < n} f (X_k) - n ∫ f ∂π = ĝ (X_0) - ĝ (X_n)` are increments of a
function of the state along almost every path. Both directions go through the almost sure
vanishing of the cycle sum of `f₀`, which is equivalent to `σ²_x(f) = 0`
(`ProbabilityTheory.Kernel.Invariant.regenerativeVariance_eq_zero_iff_cycleSum_ae_eq_zero`), and
through `ProbabilityTheory.Kernel.cycleSum_ae_eq_zero_of_eq_sub` and
`ProbabilityTheory.Kernel.IsRecurrent.eq_integral_entranceSum_sub_of_cycleSum_ae_eq_zero`.

## Main definitions

* `ProbabilityTheory.Kernel.regenerativeVariance`: the regenerative variance `σ²_x(f)`.

## Main statements

* `ProbabilityTheory.Kernel.regenerativeVariance_nonneg`: `0 ≤ σ²_x(f)`.
* `ProbabilityTheory.Kernel.Invariant.regenerativeVariance_eq_mul_variance`: for `π`-integrable `f`,
  `σ²_x(f)` is `π {x}` times the variance of the cycle sum of `f₀`.
* `ProbabilityTheory.Kernel.IsRecurrent.memLp_two_cycleSum_of_finite_support`: finite support
  suffices for square integrability of the cycle sum at a recurrent state.
* `ProbabilityTheory.Kernel.IsRecurrent.integral_cycleSum_sq`: at a recurrent state of a chain on a
  countable state space, for `h` whose absolute cycle sum is square integrable,
  `E_x (cycleSum x h)² = ∫ h (2 c - h) ∂λ_x`, where `c y = E_y cycleSum x h`.
* `ProbabilityTheory.Kernel.Invariant.regenerativeVariance_eq`: `σ²_x(f) = 2 ∫ f₀ ĝ ∂π - ∫ f₀² ∂π`.
* `ProbabilityTheory.Kernel.Invariant.regenerativeVariance_eq_integral_sq_sub_sq`:
  `σ²_x(f) = ∫ (ĝ² - (P ĝ)²) ∂π`.
* `ProbabilityTheory.Kernel.Invariant.regenerativeVariance_eq_zero_iff_cycleSum_ae_eq_zero`:
  `σ²_x(f) = 0` exactly when the cycle sum of `f₀` from `x` vanishes almost surely.
* `ProbabilityTheory.Kernel.Invariant.regenerativeVariance_eq_zero_iff`: `σ²_x(f) = 0` exactly when
  `f₀` is a coboundary along the transitions.
* `Invariant.sub_integral_eq_poissonSolution_sub_of_regenerativeVariance_eq_zero`, in the namespace
  `ProbabilityTheory.Kernel`: if `σ²_x(f) = 0`, then `f₀ y = ĝ y - ĝ z` whenever `κ y {z} > 0`.
* `ProbabilityTheory.Kernel.Invariant.ae_sum_range_sub_eq_of_regenerativeVariance_eq_zero`: if
  `σ²_x(f) = 0`, then almost surely `∑_{k < n} f (X_k) - n ∫ f ∂π = ĝ (X_0) - ĝ (X_n)` for all `n`.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press, 2019,
  Exercise 5.6.6, for the central limit theorem by excursions with the variance `σ²_x(f)`.
* G. L. Jones, *On the Markov chain central limit theorem*, Probability Surveys 1 (2004), 299–320,
  for the expression of the variance through the Poisson equation.
-/

public section

open MeasureTheory ProbabilityTheory Finset TauCeti TauCeti.Probability

open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {κ : Kernel α α}
  [IsMarkovKernel κ] {x : α}

/-- The **regenerative variance** of `f` at the reference state `x`:
`π {x} · E_x (∑_{k < T_x⁺} (f (X_k) - ∫ f ∂π))²`, the expected square of the sum of the centred
function over one return cycle from `x`, weighted by the mass of `x`.

This is meaningful when `f` is `π`-integrable and the cycle sum of `f - ∫ f ∂π` is square integrable
under `ℙ_x`. If the square of that cycle sum is not integrable, its Bochner integral, and so the
regenerative variance, takes the junk value `0`; if `f` is not `π`-integrable, then `∫ f ∂π` is the
junk value `0` and the function summed is `f` itself, not centred. -/
noncomputable def regenerativeVariance (κ : Kernel α α) [IsMarkovKernel κ] (π : Measure α)
    (f : α → ℝ) (x : α) : ℝ :=
  π.real {x} * ∫ w, cycleSum x (fun z => f z - ∫ u, f u ∂π) w ^ 2
    ∂markovChainLaw (Measure.dirac x) κ

omit [MeasurableSingletonClass α] in
theorem regenerativeVariance_def (κ : Kernel α α) [IsMarkovKernel κ] (π : Measure α) (f : α → ℝ)
    (x : α) :
    κ.regenerativeVariance π f x = π.real {x} * ∫ w, cycleSum x (fun z => f z - ∫ u, f u ∂π) w ^ 2
      ∂markovChainLaw (Measure.dirac x) κ :=
  (rfl)

omit [MeasurableSingletonClass α] in
/-- The regenerative variance is nonnegative. -/
theorem regenerativeVariance_nonneg (κ : Kernel α α) [IsMarkovKernel κ] (π : Measure α)
    (f : α → ℝ) (x : α) : 0 ≤ κ.regenerativeVariance π f x :=
  mul_nonneg measureReal_nonneg (integral_nonneg fun _ => sq_nonneg _)

section Variance

variable [IsIrreducible Measure.count κ] {π : Measure α} [IsProbabilityMeasure π] {f : α → ℝ}

/-- On an irreducible chain with invariant probability `π`, for a `π`-integrable `f`, the
regenerative variance is `π {x}` times the variance of the sum of `f - ∫ f ∂π` over one return cycle
from `x`. -/
theorem Invariant.regenerativeVariance_eq_mul_variance (hπ : κ.Invariant π) (hf : Integrable f π)
    (x : α) :
    κ.regenerativeVariance π f x = π.real {x} *
      Var[cycleSum x fun z => f z - ∫ u, f u ∂π; markovChainLaw (Measure.dirac x) κ] := by
  have := countable_of_isIrreducible_count (κ := κ)
  rw [regenerativeVariance_def, variance_of_integral_eq_zero
    (stronglyMeasurable_cycleSum x .of_discrete).aemeasurable
    ((hπ.integral_cycleSum_eq_poissonSolution hf x x).trans (poissonSolution_self κ π f x))]

end Variance

/-! ### Domination of the terms of the expansion -/

section CycleBound

variable (κ x)

/-- For `b ≥ 0`, the functional `b (v 0) (2 ∑_{j < T_x⁺} b (v j) + b (v 0))` of a path `v`, which
dominates every term of the expansion of the square of a cycle sum. -/
private noncomputable abbrev cycleBound (b : α → ℝ≥0∞) (v : ℕ → α) : ℝ≥0∞ :=
  b (v 0) * (2 * cycleSum x b v + b (v 0))

private theorem measurable_cycleBound {b : α → ℝ≥0∞} (hb : Measurable b) :
    Measurable (cycleBound x b) := by
  have hb0 : Measurable fun v : ℕ → α => b (v 0) := hb.comp (measurable_pi_apply 0)
  exact hb0.mul (((stronglyMeasurable_cycleSum x hb.stronglyMeasurable).measurable.const_mul
    2).add hb0)

/-- The terms `cycleBound` before the first return, summed over the times, integrate to an integral
against the cycle occupation measure. -/
private theorem tsum_setLIntegral_cycleBound_eq {b : α → ℝ≥0∞} (hb : Measurable b) :
    ∑' k : ℕ, ∫⁻ w in {w | (k : WithTop ℕ) < Function.hittingAfter w {x} 1},
        cycleBound x b ((shift α)^[k] w) ∂markovChainLaw (Measure.dirac x) κ =
      ∫⁻ y, b y * (2 * ∫⁻ v, cycleSum x b v ∂markovChainLaw (Measure.dirac y) κ + b y)
        ∂κ.cycleOccupation x := by
  have hB : Measurable (cycleSum x b) :=
    (stronglyMeasurable_cycleSum x hb.stronglyMeasurable).measurable
  rw [cycleOccupation_eq_sum_cycleStep, lintegral_sum_measure]
  refine tsum_congr fun k => ?_
  rw [setLIntegral_lt_hittingAfter_comp_shift_iterate κ x k
    (measurable_cycleBound x hb).aemeasurable]
  refine lintegral_congr fun y => ?_
  calc ∫⁻ v, cycleBound x b v ∂markovChainLaw (Measure.dirac y) κ
      = ∫⁻ v, b y * (2 * cycleSum x b v + b y) ∂markovChainLaw (Measure.dirac y) κ :=
        lintegral_congr_ae ((markovChainLaw_dirac_ae_apply_zero κ y).mono fun v hv => by
          simp only [cycleBound, hv])
    _ = _ := by
        rw [lintegral_const_mul (b y) ((hB.const_mul 2).add_const (b y)),
          lintegral_add_right _ measurable_const, lintegral_const_mul 2 hB,
          MeasureTheory.lintegral_const, measure_univ, mul_one]

variable {κ x} in
/-- Integrate the sum of the bounds along one cycle by summing the restricted integrals. -/
private theorem tsum_setLIntegral_cycleBound_eq_lintegral (hx : κ.IsRecurrent x) {b : α → ℝ≥0∞}
    (hb : Measurable b) :
    ∑' k : ℕ, ∫⁻ w in {w | (k : WithTop ℕ) < Function.hittingAfter w {x} 1},
        cycleBound x b ((shift α)^[k] w) ∂markovChainLaw (Measure.dirac x) κ =
      ∫⁻ w, ∑ k ∈ range ((Function.hittingAfter w {x} 1).untopD 0),
        cycleBound x b ((shift α)^[k] w) ∂markovChainLaw (Measure.dirac x) κ := by
  have hS : ∀ k : ℕ, MeasurableSet {w : ℕ → α | (k : WithTop ℕ) < Function.hittingAfter w {x} 1} :=
    fun k => measurableSet_lt measurable_const
      (measurable_hittingAfter_coord (measurableSet_singleton x) 1)
  have hmeas : ∀ k : ℕ, AEMeasurable (fun w => {w : ℕ → α | (k : WithTop ℕ) <
      Function.hittingAfter w {x} 1}.indicator (fun w => cycleBound x b ((shift α)^[k] w)) w)
      (markovChainLaw (Measure.dirac x) κ) :=
    fun k => (Measurable.indicator ((measurable_cycleBound x hb).comp
      (measurable_shift_iterate k)) (hS k)).aemeasurable
  simp_rw [← lintegral_indicator (hS _)]
  rw [← lintegral_tsum hmeas]
  refine lintegral_congr_ae ?_
  filter_upwards [hx.ae_hittingAfter_one_ne_top] with w hw
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hw
  rw [(hasSum_indicator_lt_hittingAfter hn.symm _).tsum_eq, ← hn, WithTop.untopD_coe]

variable {κ x} in
/-- At a recurrent state, the terms `cycleBound` before the first return, summed over the times, are
dominated by three times the second moment of the cycle sum of `b`. -/
private theorem tsum_setLIntegral_cycleBound_le (hx : κ.IsRecurrent x) {b : α → ℝ≥0∞}
    (hb : Measurable b) :
    ∑' k : ℕ, ∫⁻ w in {w | (k : WithTop ℕ) < Function.hittingAfter w {x} 1},
        cycleBound x b ((shift α)^[k] w) ∂markovChainLaw (Measure.dirac x) κ ≤
      3 * ∫⁻ w, cycleSum x b w ^ 2 ∂markovChainLaw (Measure.dirac x) κ := by
  have hB : Measurable (cycleSum x b) :=
    (stronglyMeasurable_cycleSum x hb.stronglyMeasurable).measurable
  rw [tsum_setLIntegral_cycleBound_eq_lintegral hx hb, ← lintegral_const_mul _ (hB.pow_const 2)]
  refine lintegral_mono_ae ?_
  filter_upwards [hx.ae_hittingAfter_one_ne_top] with w hw
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hw
  rw [← hn, WithTop.untopD_coe]
  simpa only [cycleBound, shift_iterate_apply, zero_add] using
    sum_mul_two_mul_cycleSum_shift_iterate_add_le hn.symm b

end CycleBound

/-! ### The expected square of a cycle sum -/

section CycleSumSq

variable [Countable α] {h : α → ℝ}

private theorem le_one_add_sq (a : ℝ≥0∞) : a ≤ 1 + a ^ 2 := by
  rcases le_total a 1 with ha | ha
  · exact ha.trans le_self_add
  · calc a = a * 1 := (mul_one a).symm
      _ ≤ a * a := by gcongr
      _ = a ^ 2 := (sq a).symm
      _ ≤ 1 + a ^ 2 := le_add_self

/-- A function whose absolute cycle sum from a recurrent state `x` has a finite second moment is
integrable for the cycle occupation measure of `x`. -/
private theorem integrable_cycleOccupation_of_lintegral_ne_top (hx : κ.IsRecurrent x)
    (hW : ∫⁻ w, cycleSum x (fun z => ‖h z‖ₑ) w ^ 2 ∂markovChainLaw (Measure.dirac x) κ ≠ ∞) :
    Integrable h (κ.cycleOccupation x) := by
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, ← hx.lintegral_cycleSum Measurable.of_discrete.aemeasurable]
  calc ∫⁻ w, cycleSum x (fun z => ‖h z‖ₑ) w ∂markovChainLaw (Measure.dirac x) κ
      ≤ ∫⁻ w, 1 + cycleSum x (fun z => ‖h z‖ₑ) w ^ 2 ∂markovChainLaw (Measure.dirac x) κ :=
        lintegral_mono fun w => le_one_add_sq _
    _ = 1 + ∫⁻ w, cycleSum x (fun z => ‖h z‖ₑ) w ^ 2 ∂markovChainLaw (Measure.dirac x) κ := by
        rw [lintegral_add_left measurable_const, MeasureTheory.lintegral_const, measure_univ,
          mul_one]
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hW.lt_top⟩

/-- Under the moment hypothesis, every function dominated by
`|h| (2 E_y ∑_{k < T_x⁺} |h (X_k)| + |h|)` is integrable for the cycle occupation measure. -/
private theorem integrable_cycleOccupation_of_eNorm_le (hx : κ.IsRecurrent x)
    (hW : ∫⁻ w, cycleSum x (fun z => ‖h z‖ₑ) w ^ 2 ∂markovChainLaw (Measure.dirac x) κ ≠ ∞)
    {φ : α → ℝ} (hφ : ∀ y, ‖φ y‖ₑ ≤ ‖h y‖ₑ *
      (2 * ∫⁻ v, cycleSum x (fun z => ‖h z‖ₑ) v ∂markovChainLaw (Measure.dirac y) κ + ‖h y‖ₑ)) :
    Integrable φ (κ.cycleOccupation x) := by
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, (lintegral_mono hφ).trans_lt ?_⟩
  rw [← tsum_setLIntegral_cycleBound_eq κ x Measurable.of_discrete]
  exact (tsum_setLIntegral_cycleBound_le hx Measurable.of_discrete).trans_lt
    (ENNReal.mul_lt_top (by norm_num) hW.lt_top)

private theorem eNorm_mul_two_mul_sub_le (a c : ℝ) :
    ‖a * (2 * c - a)‖ₑ ≤ ‖a‖ₑ * (2 * ‖c‖ₑ + ‖a‖ₑ) := by
  rw [eNorm_mul]
  gcongr
  refine eNorm_sub_le.trans_eq ?_
  rw [eNorm_mul, Real.eNorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

omit [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α] in
private theorem eNorm_mul_two_mul_cycleSum_sub_le (v : ℕ → α) :
    ‖h (v 0) * (2 * cycleSum x h v - h (v 0))‖ₑ ≤ cycleBound x (fun z => ‖h z‖ₑ) v := by
  refine (eNorm_mul_two_mul_sub_le _ _).trans ?_
  unfold cycleBound
  gcongr
  exact eNorm_cycleSum_le x h v

omit [Countable α] in
/-- For a finitely supported weight, only finitely many starting states contribute to the
integrated bound. At each reachable one the expected remaining weight is finite. -/
private theorem lintegral_cycleBound_lt_top (hx : κ.IsRecurrent x) {b : α → ℝ≥0∞}
    (hm : Measurable b) (hb : ∀ y, b y < ∞) (hs : (Function.support b).Finite) :
    ∫⁻ w, ∑ k ∈ range ((Function.hittingAfter w {x} 1).untopD 0),
      cycleBound x b ((shift α)^[k] w) ∂markovChainLaw (Measure.dirac x) κ < ∞ := by
  have hfin (g : α → ℝ≥0∞) (hg : Function.support g ⊆ Function.support b)
      (hreach : ∀ y, κ.Reaches x y → g y < ∞) : ∫⁻ y, g y ∂κ.cycleOccupation x < ∞ := by
    have hsub : Function.support g ⊆ (hs.toFinset : Set α) := by simpa using hg
    rw [← setLIntegral_eq_of_support_subset hsub, lintegral_finset]
    refine ENNReal.sum_lt_top.mpr fun y _ => ?_
    by_cases hy : κ.Reaches x y
    · exact ENNReal.mul_lt_top (hreach y hy)
        (hx.cycleOccupation_singleton_lt_top_of_reaches (hx.reaches_of_reaches hy))
    · simp [cycleOccupation_singleton_eq_zero_of_not_reaches hy]
  have hfirst := hfin b Set.Subset.rfl (fun y _ => hb y)
  rw [← tsum_setLIntegral_cycleBound_eq_lintegral hx hm, tsum_setLIntegral_cycleBound_eq κ x hm]
  refine hfin _ (Function.support_mul_subset_left _ _) fun y hy => ?_
  have hC := lintegral_cycleSum_lt_top_of_reaches hm.aemeasurable hfirst.ne hy
  exact ENNReal.mul_lt_top (hb y) (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by norm_num) hC, hb y⟩)

omit [Countable α] in
/-- At a recurrent state, the sum of a finitely supported observable over one return cycle is
square integrable. In particular this holds for every observable on a finite state space. -/
theorem IsRecurrent.memLp_two_cycleSum_of_finite_support {E : Type*} [NormedAddCommGroup E]
    (hx : κ.IsRecurrent x) {f : α → E} (hf : (Function.support f).Finite) :
    MemLp (cycleSum x f) 2 (markovChainLaw (Measure.dirac x) κ) := by
  have hfmeas : StronglyMeasurable f := by
    have := hf.countable.to_subtype
    refine stronglyMeasurable_of_restrict_of_restrict_compl hf.measurableSet .of_discrete ?_
    have hzero : (Function.support f)ᶜ.domRestrict f = fun _ => 0 :=
      funext fun y => Function.notMem_support.mp y.property
    rw [hzero]
    exact stronglyMeasurable_const
  have hm := stronglyMeasurable_cycleSum x hfmeas
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  refine ⟨(hm.norm.measurable.pow_const 2).aestronglyMeasurable, ?_⟩
  have hs : (Function.support fun y => ‖f y‖ₑ).Finite := by
    rwa [Function.support_eNorm]
  refine (lintegral_mono_ae ?_).trans_lt
    (lintegral_cycleBound_lt_top hx hfmeas.eNorm (fun y => by simp) hs)
  filter_upwards [hx.ae_hittingAfter_one_ne_top] with w hw
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hw
  rw [← hn, WithTop.untopD_coe, eNorm_pow, eNorm_norm]
  calc
    ‖cycleSum x f w‖ₑ ^ 2 ≤ ‖cycleSum x (fun y => ‖f y‖) w ^ 2‖ₑ := by
      rw [eNorm_pow, eNorm_cycleSum_norm]
      gcongr
      exact eNorm_cycleSum_le x f w
    _ ≤ _ := by
      rw [cycleSum_sq_eq_sum hn.symm]
      refine (eNorm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
      simpa only [shift_iterate_apply, zero_add, eNorm_norm] using
        eNorm_mul_two_mul_cycleSum_sub_le (x := x) (h := fun y => ‖f y‖) ((shift α)^[k] w)

private theorem measurable_mul_two_mul_cycleSum_sub :
    Measurable fun v : ℕ → α => h (v 0) * (2 * cycleSum x h v - h (v 0)) := by
  have h0 : Measurable fun v : ℕ → α => h (v 0) :=
    (Measurable.of_discrete (f := h)).comp (measurable_pi_apply 0)
  exact h0.mul (((stronglyMeasurable_cycleSum x
    Measurable.of_discrete.stronglyMeasurable).measurable.const_mul 2).sub h0)

omit [MeasurableSingletonClass α] [Countable α] in
private theorem eNorm_integral_cycleSum_le (y : α) :
    ‖∫ w, cycleSum x h w ∂markovChainLaw (Measure.dirac y) κ‖ₑ ≤
      ∫⁻ w, cycleSum x (fun z => ‖h z‖ₑ) w ∂markovChainLaw (Measure.dirac y) κ :=
  (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun w => eNorm_cycleSum_le x h w)

omit [Countable α] in
/-- At a state `y` reachable from `x`, the mean of `h (v 0) (2 C(v) - h (v 0))` for the chain
started at `y`, `C` the cycle sum of `h`, is `h y (2 E_y C - h y)`. -/
private theorem integral_mul_two_mul_cycleSum_sub (ha : Integrable h (κ.cycleOccupation x))
    {y : α} (hy : κ.Reaches x y) :
    ∫ v, h (v 0) * (2 * cycleSum x h v - h (v 0)) ∂markovChainLaw (Measure.dirac y) κ =
      h y * (2 * ∫ w, cycleSum x h w ∂markovChainLaw (Measure.dirac y) κ - h y) := by
  rw [integral_congr_ae (g := fun v => h y * (2 * cycleSum x h v - h y))
      ((markovChainLaw_dirac_ae_apply_zero κ y).mono fun v hv => by simp only [hv]),
    integral_const_mul, integral_sub ((integrable_cycleSum_of_reaches ha hy).const_mul 2)
      (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]

/-- The functional `h (v 0) (2 C(v) - h (v 0))`, `C` the cycle sum of `h`, is integrable for the
chain started from the law of `X_k` on `{k < T_x⁺}`. -/
private theorem integrable_mul_two_mul_cycleSum_sub (hx : κ.IsRecurrent x)
    (hW : ∫⁻ w, cycleSum x (fun z => ‖h z‖ₑ) w ^ 2 ∂markovChainLaw (Measure.dirac x) κ ≠ ∞)
    (k : ℕ) :
    Integrable (fun v => h (v 0) * (2 * cycleSum x h v - h (v 0)))
      (markovChainLaw (κ.cycleStep x k) κ) := by
  have hG := measurable_mul_two_mul_cycleSum_sub (x := x) (h := h)
  rw [← restrict_map_shift_iterate_eq_markovChainLaw_cycleStep]
  refine (integrable_map_measure hG.aestronglyMeasurable
    (measurable_shift_iterate k).aemeasurable).mpr ⟨hG.comp (measurable_shift_iterate k)
      |>.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  calc ∫⁻ w in {w | (k : WithTop ℕ) < Function.hittingAfter w {x} 1}, ‖h ((shift α)^[k] w 0) *
        (2 * cycleSum x h ((shift α)^[k] w) - h ((shift α)^[k] w 0))‖ₑ
        ∂markovChainLaw (Measure.dirac x) κ
      ≤ ∫⁻ w in {w | (k : WithTop ℕ) < Function.hittingAfter w {x} 1},
          cycleBound x (fun z => ‖h z‖ₑ) ((shift α)^[k] w) ∂markovChainLaw (Measure.dirac x) κ :=
        lintegral_mono fun w => eNorm_mul_two_mul_cycleSum_sub_le _
    _ ≤ _ := le_tsum (fun j : ℕ => ∫⁻ w in {w | (j : WithTop ℕ) < Function.hittingAfter w {x} 1},
          cycleBound x (fun z => ‖h z‖ₑ) ((shift α)^[j] w) ∂markovChainLaw (Measure.dirac x) κ) k
    _ ≤ _ := tsum_setLIntegral_cycleBound_le hx Measurable.of_discrete
    _ < ∞ := ENNReal.mul_lt_top (by norm_num) hW.lt_top

/-- **The expected square of a cycle sum.** Let `x` be a recurrent state of a chain on a countable
state space and `h` a real function whose absolute cycle sum `∑_{k < T_x⁺} |h (X_k)|` has a finite
second moment under `ℙ_x`. Then, writing `c y = E_y ∑_{k < T_x⁺} h (X_k)`,
`E_x (∑_{k < T_x⁺} h (X_k))² = ∫ h (2 c - h) ∂λ_x`. -/
theorem IsRecurrent.integral_cycleSum_sq (hx : κ.IsRecurrent x)
    (hW : ∫⁻ w, cycleSum x (fun z => ‖h z‖ₑ) w ^ 2 ∂markovChainLaw (Measure.dirac x) κ ≠ ∞) :
    ∫ w, cycleSum x h w ^ 2 ∂markovChainLaw (Measure.dirac x) κ =
      ∫ y, h y * (2 * ∫ w, cycleSum x h w ∂markovChainLaw (Measure.dirac y) κ - h y)
        ∂κ.cycleOccupation x := by
  set P := markovChainLaw (Measure.dirac x) κ
  set G : (ℕ → α) → ℝ := fun v => h (v 0) * (2 * cycleSum x h v - h (v 0))
  set g : ℕ → (ℕ → α) → ℝ := fun k =>
    {w : ℕ → α | (k : WithTop ℕ) < Function.hittingAfter w {x} 1}.indicator
      fun w => G ((shift α)^[k] w)
  have hS : ∀ k : ℕ, MeasurableSet {w : ℕ → α | (k : WithTop ℕ) < Function.hittingAfter w {x} 1} :=
    fun k => measurableSet_lt measurable_const
      (measurable_hittingAfter_coord (measurableSet_singleton x) 1)
  have hg : ∀ k, AEStronglyMeasurable (g k) P := fun k =>
    ((measurable_mul_two_mul_cycleSum_sub.comp (measurable_shift_iterate k)).indicator
      (hS k)).aestronglyMeasurable
  have ha := integrable_cycleOccupation_of_lintegral_ne_top hx hW
  have hφ := integrable_cycleOccupation_of_eNorm_le hx hW
    (φ := fun y => h y * (2 * ∫ w, cycleSum x h w ∂markovChainLaw (Measure.dirac y) κ - h y))
    fun y => (eNorm_mul_two_mul_sub_le _ _).trans (by gcongr; exact eNorm_integral_cycleSum_le y)
  have hsum : ∑' k, ∫⁻ w, ‖g k w‖ₑ ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hW) ((tsum_le_tsum
      fun k => ?_).trans (tsum_setLIntegral_cycleBound_le hx Measurable.of_discrete))
    simp_rw [g, eNorm_indicator_eq_indicator_eNorm]
    rw [lintegral_indicator (hS k)]
    exact lintegral_mono fun w => eNorm_mul_two_mul_cycleSum_sub_le _
  calc ∫ w, cycleSum x h w ^ 2 ∂P = ∫ w, ∑' k, g k w ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hx.ae_hittingAfter_one_ne_top] with w hw
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hw
        rw [(hasSum_indicator_lt_hittingAfter hn.symm _).tsum_eq, cycleSum_sq_eq_sum hn.symm]
        simp only [G, shift_iterate_apply, zero_add]
    _ = ∑' k, ∫ w, g k w ∂P := integral_tsum hg hsum
    _ = ∑' k, ∫ y, h y * (2 * ∫ w, cycleSum x h w ∂markovChainLaw (Measure.dirac y) κ - h y)
          ∂κ.cycleStep x k := tsum_congr fun k => by
        rw [integral_indicator (hS k),
          setIntegral_lt_hittingAfter_comp_shift_iterate κ x k
            (integrable_mul_two_mul_cycleSum_sub hx hW k)]
        exact integral_congr_ae ((ae_reaches_cycleStep κ x k).mono fun y hy =>
          integral_mul_two_mul_cycleSum_sub ha hy)
    _ = _ := by
        rw [cycleOccupation_eq_sum_cycleStep, integral_sum_measure]
        rwa [← cycleOccupation_eq_sum_cycleStep]

end CycleSumSq

/-! ### The regenerative variance through the Poisson equation -/

section Poisson

variable [IsIrreducible Measure.count κ] {π : Measure α} {f : α → ℝ}

omit [MeasurableSingletonClass α] [IsIrreducible Measure.count κ] in
/-- The moment hypothesis `MemLp (cycleSum x |f - c|) 2 ℙ_x`, in `[0, ∞]`. -/
private theorem lintegral_cycleSum_sq_ne_top {c : ℝ}
    (hf : MemLp (cycleSum x fun z => |f z - c|) 2 (markovChainLaw (Measure.dirac x) κ)) :
    ∫⁻ w, cycleSum x (fun z => ‖f z - c‖ₑ) w ^ 2 ∂markovChainLaw (Measure.dirac x) κ ≠ ∞ := by
  have := hf.integrable_sq.2
  simp only [hasFiniteIntegral_def, eNorm_pow, ← Real.norm_eq_abs, eNorm_cycleSum_norm] at this
  exact this.ne

/-- Under the moment hypothesis, every function dominated by
`|f₀| (2 E_y ∑_{k < T_x⁺} |f₀ (X_k)| + |f₀|)` is `π`-integrable. -/
private theorem Invariant.integrable_of_eNorm_le [IsFiniteMeasure π] (hπ : κ.Invariant π)
    (hf : MemLp (cycleSum x fun z => |f z - ∫ u, f u ∂π|) 2 (markovChainLaw (Measure.dirac x) κ))
    {φ : α → ℝ} (hφ : ∀ y, ‖φ y‖ₑ ≤ ‖f y - ∫ u, f u ∂π‖ₑ * (2 * ∫⁻ v,
      cycleSum x (fun z => ‖f z - ∫ u, f u ∂π‖ₑ) v ∂markovChainLaw (Measure.dirac y) κ +
        ‖f y - ∫ u, f u ∂π‖ₑ)) :
    Integrable φ π := by
  have := countable_of_isIrreducible_count (κ := κ)
  rcases eq_zero_or_neZero π with rfl | _
  · exact integrable_zero_measure
  have hx := (hπ.isPositiveRecurrent x).isRecurrent
  rw [hπ.eq_smul_cycleOccupation hx]
  exact (integrable_cycleOccupation_of_eNorm_le hx (lintegral_cycleSum_sq_ne_top hf)
    hφ).smul_measure (measure_ne_top π {x})

omit [MeasurableSingletonClass α] [IsIrreducible Measure.count κ] in
/-- The first-entrance solution is dominated by the expected absolute cycle sum. -/
private theorem eNorm_poissonSolution_le (y : α) :
    ‖κ.poissonSolution π f x y‖ₑ ≤
      ∫⁻ v, cycleSum x (fun z => ‖f z - ∫ u, f u ∂π‖ₑ) v ∂markovChainLaw (Measure.dirac y) κ := by
  rw [poissonSolution_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun w => ?_)
  refine (eNorm_entranceSum_le x _ w).trans ?_
  rw [entranceSum_eq_indicator_cycleSum]
  exact Set.indicator_le_self _ _ w

/-- On an irreducible chain with a finite invariant measure `π`, under the moment hypothesis
`MemLp (cycleSum x |f - ∫ f ∂π|) 2 ℙ_x`, the product of the centred function `f₀ = f - ∫ f ∂π` with
the first-entrance solution `ĝ` of the Poisson equation is `π`-integrable. -/
theorem Invariant.integrable_mul_poissonSolution [IsFiniteMeasure π] (hπ : κ.Invariant π)
    (hf : MemLp (cycleSum x fun z => |f z - ∫ u, f u ∂π|) 2 (markovChainLaw (Measure.dirac x) κ)) :
    Integrable (fun y => (f y - ∫ u, f u ∂π) * κ.poissonSolution π f x y) π :=
  hπ.integrable_of_eNorm_le hf fun y => by
    rw [eNorm_mul]
    gcongr
    refine (eNorm_poissonSolution_le y).trans ?_
    calc _ ≤ 2 * ∫⁻ v, cycleSum x (fun z => ‖f z - ∫ u, f u ∂π‖ₑ) v
          ∂markovChainLaw (Measure.dirac y) κ := by
            nth_rw 1 [← one_mul (∫⁻ _, _ ∂_)]
            gcongr
            norm_num
      _ ≤ _ := le_self_add

/-- On an irreducible chain with a finite invariant measure `π`, under the moment hypothesis
`MemLp (cycleSum x |f - ∫ f ∂π|) 2 ℙ_x`, the centred function `f - ∫ f ∂π` is square integrable for
`π`. -/
theorem Invariant.integrable_sub_integral_sq [IsFiniteMeasure π] (hπ : κ.Invariant π)
    (hf : MemLp (cycleSum x fun z => |f z - ∫ u, f u ∂π|) 2 (markovChainLaw (Measure.dirac x) κ)) :
    Integrable (fun y => (f y - ∫ u, f u ∂π) ^ 2) π :=
  hπ.integrable_of_eNorm_le hf fun y => by
    rw [sq, eNorm_mul]
    gcongr
    exact le_add_self

variable [IsProbabilityMeasure π]

/-- **The regenerative variance through the Poisson equation.** Let `κ` be irreducible with
invariant probability `π`, and let `f` be such that `∑_{k < T_x⁺} |f (X_k) - ∫ f ∂π|` is square
integrable under `ℙ_x`. Then, with `f₀ = f - ∫ f ∂π` and `ĝ` the first-entrance solution of the
Poisson equation, `σ²_x(f) = 2 ∫ f₀ ĝ ∂π - ∫ f₀² ∂π`. -/
theorem Invariant.regenerativeVariance_eq (hπ : κ.Invariant π)
    (hf : MemLp (cycleSum x fun z => |f z - ∫ u, f u ∂π|) 2 (markovChainLaw (Measure.dirac x) κ)) :
    κ.regenerativeVariance π f x =
      2 * ∫ y, (f y - ∫ u, f u ∂π) * κ.poissonSolution π f x y ∂π -
        ∫ y, (f y - ∫ u, f u ∂π) ^ 2 ∂π := by
  have := countable_of_isIrreducible_count (κ := κ)
  have hx := (hπ.isPositiveRecurrent x).isRecurrent
  have hfπ : Integrable f π := hπ.integrable_of_integrable_cycleSum (c := ∫ u, f u ∂π)
    (by simpa only [Real.norm_eq_abs] using hf.integrable one_le_two)
  have hπeq := hπ.eq_smul_cycleOccupation hx
  have hint : ∀ φ : α → ℝ, ∫ y, φ y ∂π = π.real {x} * ∫ y, φ y ∂κ.cycleOccupation x := by
    intro φ
    conv_lhs => rw [hπeq]
    rw [integral_smul_measure, measureReal_def, smul_eq_mul]
  have h1 := hπ.integrable_mul_poissonSolution hf
  have h2 := hπ.integrable_sub_integral_sq hf
  rw [regenerativeVariance_def, hx.integral_cycleSum_sq (lintegral_cycleSum_sq_ne_top hf)]
  simp only [hπ.integral_cycleSum_eq_poissonSolution hfπ x]
  rw [← hint, ← integral_const_mul, ← integral_sub (h1.const_mul 2) h2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)

/-- **The regenerative variance through the Poisson equation**, second form. Under the hypotheses
of `Invariant.regenerativeVariance_eq`, `σ²_x(f) = ∫ (ĝ² - (P ĝ)²) ∂π`, where
`(P ĝ) y = ∫ ĝ ∂(κ y)`. -/
theorem Invariant.regenerativeVariance_eq_integral_sq_sub_sq (hπ : κ.Invariant π)
    (hf : MemLp (cycleSum x fun z => |f z - ∫ u, f u ∂π|) 2 (markovChainLaw (Measure.dirac x) κ)) :
    κ.regenerativeVariance π f x =
      ∫ y, (κ.poissonSolution π f x y ^ 2 - (∫ z, κ.poissonSolution π f x z ∂κ y) ^ 2) ∂π := by
  have hfπ : Integrable f π := hπ.integrable_of_integrable_cycleSum (c := ∫ u, f u ∂π)
    (by simpa only [Real.norm_eq_abs] using hf.integrable one_le_two)
  rw [hπ.regenerativeVariance_eq hf, ← integral_const_mul,
    ← integral_sub ((hπ.integrable_mul_poissonSolution hf).const_mul 2)
      (hπ.integrable_sub_integral_sq hf)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hP := hπ.poissonSolution_sub_integral hfπ x y
  dsimp only
  rw [show ∫ z, κ.poissonSolution π f x z ∂κ y = κ.poissonSolution π f x y - (f y - ∫ u, f u ∂π)
    by rw [← hP]; ring]
  ring

end Poisson

/-! ### When the regenerative variance vanishes -/

section Vanishing

variable {π : Measure α} {f : α → ℝ}

variable (x) in
/-- On a countable state space, the regenerative variance vanishes if the centred function is a
coboundary along the transitions: `f y - ∫ f ∂π = u y - u z` whenever `κ y {z} > 0`. The cycle sums
of `f - ∫ f ∂π` then vanish almost surely. -/
theorem regenerativeVariance_eq_zero_of_eq_sub [Countable α] {u : α → ℝ}
    (hu : ∀ y z, 0 < κ y {z} → f y - ∫ v, f v ∂π = u y - u z) :
    κ.regenerativeVariance π f x = 0 := by
  rw [regenerativeVariance_def, integral_eq_zero_of_ae
    ((cycleSum_ae_eq_zero_of_eq_sub x hu).mono fun w hw => by simp [hw]), mul_zero]

variable [IsIrreducible Measure.count κ] [IsFiniteMeasure π] [NeZero π]

omit [MeasurableSingletonClass α] in
/-- **The regenerative variance vanishes exactly when the cycle sums do.** On an irreducible chain
with a nonzero finite invariant measure `π`, if the cycle sum of `f - ∫ f ∂π` from `x` is square
integrable under `ℙ_x`, then the regenerative variance at `x` vanishes exactly when that cycle sum
vanishes almost surely. -/
theorem Invariant.regenerativeVariance_eq_zero_iff_cycleSum_ae_eq_zero (hπ : κ.Invariant π)
    (hf : MemLp (cycleSum x fun z => f z - ∫ u, f u ∂π) 2 (markovChainLaw (Measure.dirac x) κ)) :
    κ.regenerativeVariance π f x = 0 ↔
      cycleSum x (fun z => f z - ∫ u, f u ∂π) =ᵐ[markovChainLaw (Measure.dirac x) κ] 0 := by
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [regenerativeVariance_def, mul_eq_zero,
      or_iff_right (hπ.measureReal_singleton_pos x).ne'] at h0
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hf.integrable_sq).mp h0]
      with w hw
    exact pow_eq_zero_iff two_ne_zero |>.mp hw
  · rw [regenerativeVariance_def, integral_eq_zero_of_ae (h0.mono fun w hw => by simp [hw]),
      mul_zero]

/-- **When the regenerative variance vanishes, the centred function is a coboundary of the
first-entrance solution.** Let `κ` be irreducible with a nonzero finite invariant measure `π`,
and `f` such that the cycle sum of `f₀ = f - ∫ f ∂π` from `x` is square integrable under `ℙ_x`. If
`σ²_x(f) = 0`, then `f₀ y = ĝ y - ĝ z` along every transition `y → z` of positive mass, where
`ĝ = κ.poissonSolution π f x` is the first-entrance solution of the Poisson equation. -/
theorem Invariant.sub_integral_eq_poissonSolution_sub_of_regenerativeVariance_eq_zero
    (hπ : κ.Invariant π)
    (hf : MemLp (cycleSum x fun z => f z - ∫ u, f u ∂π) 2 (markovChainLaw (Measure.dirac x) κ))
    (h0 : κ.regenerativeVariance π f x = 0) {y z : α} (hyz : 0 < κ y {z}) :
    f y - ∫ u, f u ∂π = κ.poissonSolution π f x y - κ.poissonSolution π f x z := by
  have := countable_of_isIrreducible_count (κ := κ)
  simpa only [← poissonSolution_def] using
    (hπ.isPositiveRecurrent x).isRecurrent.eq_integral_entranceSum_sub_of_cycleSum_ae_eq_zero
      ((hπ.regenerativeVariance_eq_zero_iff_cycleSum_ae_eq_zero hf).mp h0)
      (isIrreducible_count_iff_forall_reaches.mp inferInstance x y) hyz

/-- **When the regenerative variance vanishes.** Let `κ` be irreducible with a nonzero finite
invariant measure `π`, and `f` such that the cycle sum of `f - ∫ f ∂π` from `x` is square integrable
under `ℙ_x`. Then `σ²_x(f) = 0` exactly when `f - ∫ f ∂π` is a coboundary along the transitions:
there is `u` with `f y - ∫ f ∂π = u y - u z` whenever `κ y {z} > 0`. The first-entrance solution of
the Poisson equation is such a `u`, by
`Invariant.sub_integral_eq_poissonSolution_sub_of_regenerativeVariance_eq_zero`. -/
theorem Invariant.regenerativeVariance_eq_zero_iff (hπ : κ.Invariant π)
    (hf : MemLp (cycleSum x fun z => f z - ∫ u, f u ∂π) 2 (markovChainLaw (Measure.dirac x) κ)) :
    κ.regenerativeVariance π f x = 0 ↔
      ∃ u : α → ℝ, ∀ y z, 0 < κ y {z} → f y - ∫ v, f v ∂π = u y - u z := by
  have := countable_of_isIrreducible_count (κ := κ)
  exact ⟨fun h0 => ⟨_, fun _ _ hyz =>
      hπ.sub_integral_eq_poissonSolution_sub_of_regenerativeVariance_eq_zero hf h0 hyz⟩,
    fun ⟨_, hu⟩ => regenerativeVariance_eq_zero_of_eq_sub x hu⟩

/-- **When the regenerative variance vanishes, the centred sums are increments of a function of the
state.** Under the hypotheses of
`ProbabilityTheory.Kernel.Invariant.regenerativeVariance_eq_zero_iff`, if `σ²_x(f) = 0`, then for
every initial measure, almost surely `∑_{k < n} f (X_k) - n ∫ f ∂π = ĝ (X_0) - ĝ (X_n)` for every
`n`, where `ĝ = κ.poissonSolution π f x`. -/
theorem Invariant.ae_sum_range_sub_eq_of_regenerativeVariance_eq_zero (hπ : κ.Invariant π)
    (hf : MemLp (cycleSum x fun z => f z - ∫ u, f u ∂π) 2 (markovChainLaw (Measure.dirac x) κ))
    (h0 : κ.regenerativeVariance π f x = 0) (ν : Measure α) :
    ∀ᵐ w ∂markovChainLaw ν κ, ∀ n : ℕ, ∑ k ∈ range n, f (w k) - n * ∫ u, f u ∂π =
      κ.poissonSolution π f x (w 0) - κ.poissonSolution π f x (w n) := by
  have := countable_of_isIrreducible_count (κ := κ)
  filter_upwards [κ.ae_forall_sum_range_eq_sub (fun _ _ hyz =>
    hπ.sub_integral_eq_poissonSolution_sub_of_regenerativeVariance_eq_zero hf h0 hyz) ν] with w hw n
  rw [← hw n, sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul]

end Vanishing

end ProbabilityTheory.Kernel
