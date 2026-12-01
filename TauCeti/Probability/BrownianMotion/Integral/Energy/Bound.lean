/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Elementary
public import TauCeti.Probability.Finance.SimpleStrategy.Basic
public import TauCeti.Probability.Process.TimeMeasure
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Finance.SimpleStrategy.Energy
import TauCeti.Probability.Finance.SimpleStrategy.Refinement
import TauCeti.Probability.Martingale.MaximalInequality.Basic
import TauCeti.Probability.Moments.Chebyshev

/-!
# Probability bounds from elementary Brownian energy

The probability that a predictable Brownian increment sum exceeds `ε` is at most
`δ / ε²` plus the probability that its pathwise square energy exceeds `δ`.
Unlike the usual isometry bound, this estimate needs no small expected energy.
It is the estimate used to identify limits of elementary stochastic integrals when
integrands converge in probability in square energy.

The proof discards an interval as soon as including it would exceed the energy budget.
That decision is known at its left endpoint. The retained energy is bounded by `δ`,
and the sum is unchanged whenever the original total energy is at most `δ`.
At an observation time `t`, the same estimate controls the elementary integral of a simple
holding by its lower square energy on `(0,t]`, which may be infinite; consequently convergence
to zero in probability of these energies forces the integrals at `t` to converge to zero in
probability. The terminal estimate only needs filtered pre-Brownian laws. With almost surely
continuous paths, the same bound controls the supremum over all observation times, and convergence
to zero in probability of the energies implies uniform convergence to zero in outer probability
of the elementary integral processes. The process-level estimate reuses `Finance.simpleGains`
and the continuous-time Doob inequality applied to squared cutoff gains. No integral
completion or usual-filtration assumption is needed.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2.D.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open Finset hiding Iic mem_Iic
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*}

/-- The pathwise square energy of predictable heights on a finite deterministic grid.
Repeated grid dates contribute zero. -/
def elementaryEnergy (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range n, a i ω ^ 2 * ((τ (i + 1) : ℝ) - τ i)

theorem elementaryEnergy_def (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    elementaryEnergy τ a n ω =
      ∑ i ∈ range n, a i ω ^ 2 * ((τ (i + 1) : ℝ) - τ i) := (rfl)

@[simp]
theorem elementaryEnergy_zero (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ) (ω : Ω) :
    elementaryEnergy τ a 0 ω = 0 := by
  simp [elementaryEnergy_def]

/-- Appending an interval adds its squared height times its length. -/
theorem elementaryEnergy_succ (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    elementaryEnergy τ a (n + 1) ω =
      elementaryEnergy τ a n ω + a n ω ^ 2 * ((τ (n + 1) : ℝ) - τ n) := by
  simp only [elementaryEnergy_def, sum_range_succ]

variable {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ} {n : ℕ}

/-- Energy is nondecreasing through the last date of a nondecreasing grid. -/
theorem monotoneOn_elementaryEnergy (hτ : MonotoneOn τ (Iic n)) (ω : Ω) :
    MonotoneOn (fun j ↦ elementaryEnergy τ a j ω) (Iic n) := by
  intro i hi j hj hij
  simp only [mem_Iic] at hi hj
  apply sum_le_sum_of_subset_of_nonneg (range_mono hij)
  intro k hk _
  have hk' := mem_range.mp hk
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
    (hτ (by simp only [mem_Iic]; omega) (by simpa using hk'.trans_le hj)
      (Nat.le_succ k))))

/-- On a nondecreasing grid energy is nonnegative. -/
theorem elementaryEnergy_nonneg (hτ : MonotoneOn τ (Iic n)) (ω : Ω) :
    0 ≤ elementaryEnergy τ a n ω := by
  simpa using monotoneOn_elementaryEnergy (a := a) hτ ω (by simp) (by simp) (Nat.zero_le n)

/-- A common bound on the heights bounds the energy by its square times elapsed time.
The bound need hold only on the intervals actually used. -/
theorem elementaryEnergy_le_of_bound (hτ : MonotoneOn τ (Iic n)) {C : ℝ} (ω : Ω)
    (ha : ∀ i < n, |a i ω| ≤ C) :
    elementaryEnergy τ a n ω ≤ C ^ 2 * ((τ n : ℝ) - τ 0) := by
  rw [elementaryEnergy_def]
  calc
    _ ≤ ∑ i ∈ range n, C ^ 2 * ((τ (i + 1) : ℝ) - τ i) := by
      apply sum_le_sum
      intro i hi
      have hin : i < n := mem_range.mp hi
      have hs : a i ω ^ 2 ≤ C ^ 2 :=
        sq_le_sq.mpr ((ha i hin).trans (le_abs_self C))
      apply mul_le_mul_of_nonneg_right hs
      exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr
        (hτ (mem_Iic.mpr hin.le) (mem_Iic.mpr hin) (Nat.le_succ i)))
    _ = _ := by rw [← mul_sum, sum_range_sub (fun i ↦ (τ i : ℝ))]

variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
variable {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Square-integrable heights give integrable finite-grid energy. -/
theorem integrable_elementaryEnergy (ha₂ : ∀ i < n, MemLp (a i) 2 P) :
    Integrable (elementaryEnergy τ a n) P := by
  exact integrable_finsetSum _ fun i hi ↦ ((ha₂ i (mem_range.mp hi)).integrable_sq).mul_const _

/-- Heights in `L^{2p}` give finite-grid energy in `L^p`, without any ordering
assumption on the dates. -/
theorem memLp_elementaryEnergy {p : ℝ≥0∞} (ha : ∀ i < n, MemLp (a i) (2 * p) P) :
    MemLp (elementaryEnergy τ a n) p P := by
  let : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
    rw [ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top),
      mul_comm (2⁻¹ : ℝ≥0∞), ← div_eq_mul_inv, ENNReal.add_halves]⟩
  have hs (i : ℕ) (hi : i ∈ range n) :
      MemLp (fun ω ↦ a i ω ^ 2 * ((τ (i + 1) : ℝ) - τ i)) p P := by
    simpa only [pow_two, Pi.mul_apply] using
      ((ha i (mem_range.mp hi)).mul (ha i (mem_range.mp hi))).mul_const
        ((τ (i + 1) : ℝ) - τ i)
  convert memLp_finsetSum (range n) hs using 1
  ext ω
  exact elementaryEnergy_def τ a n ω

/-- The elementary Brownian isometry expressed as expected pathwise energy. -/
theorem IsFilteredPreBrownianReal.integral_sq_sum_mul_sub_eq_integral_elementaryEnergy
    (hW : IsFilteredPreBrownianReal ℱ W P) (hτ : MonotoneOn τ (Iic n))
    (ha : ∀ i < n, StronglyMeasurable[ℱ (τ i)] (a i))
    (ha₂ : ∀ i < n, MemLp (a i) 2 P) :
    ∫ ω, (∑ i ∈ range n, a i ω * (W (τ (i + 1)) ω - W (τ i) ω)) ^ 2 ∂P =
      ∫ ω, elementaryEnergy τ a n ω ∂P := by
  rw [hW.integral_sq_sum_mul_sub hτ ha ha₂]
  simp only [elementaryEnergy_def, integral_finsetSum _
    (fun i hi ↦ ((ha₂ i (mem_range.mp hi)).integrable_sq).mul_const _), integral_mul_const]

/-- The energy including interval `j` is already known at its left endpoint `τ j`.
This permits energy truncation without anticipation. -/
theorem stronglyMeasurable_elementaryEnergy (hτ : MonotoneOn τ (Iic n))
    (ha : ∀ i < n, StronglyMeasurable[ℱ (τ i)] (a i)) {j : ℕ} (hj : j < n) :
    StronglyMeasurable[ℱ (τ j)] (elementaryEnergy τ a (j + 1)) := by
  apply Finset.stronglyMeasurable_fun_sum
  intro i hi
  have hij : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
  exact (((ha i (hij.trans_lt hj)).mono
    (ℱ.mono (hτ (mem_Iic.mpr (hij.trans hj.le)) (mem_Iic.mpr hj.le) hij))).pow 2).mul
      stronglyMeasurable_const

/-- Retain precisely the intervals whose inclusion stays within the original cumulative
energy budget, setting heights on zero-length intervals to zero as well.
This auxiliary holding is used only in the probability estimate. -/
private def energyCutoff (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ) (δ : ℝ) (i : ℕ) : Ω → ℝ :=
  if τ i < τ (i + 1) then {ω | elementaryEnergy τ a (i + 1) ω ≤ δ}.indicator (a i)
  else 0

private theorem energyCutoff_eq_of_elementaryEnergy_le (hτ : MonotoneOn τ (Iic n))
    {δ : ℝ} {ω : Ω} (hE : elementaryEnergy τ a n ω ≤ δ) {i : ℕ} (hi : i < n) :
    energyCutoff τ a δ i ω = if τ i < τ (i + 1) then a i ω else 0 := by
  have hiδ := (monotoneOn_elementaryEnergy (a := a) hτ ω
    (mem_Iic.mpr (Nat.succ_le_of_lt hi)) (by simp) (Nat.succ_le_of_lt hi)).trans hE
  by_cases hstep : τ i < τ (i + 1) <;> simp [energyCutoff, hstep, hiδ]

private theorem energyCutoff_mul_sub_eq_of_elementaryEnergy_le
    (hτ : MonotoneOn τ (Iic n)) {δ : ℝ} {ω : Ω}
    (hE : elementaryEnergy τ a n ω ≤ δ) {i : ℕ} (hi : i < n)
    (g : ℝ → ℝ) (f : ℝ≥0 → ℝ) :
    g (energyCutoff τ a δ i ω) * (f (τ (i + 1)) - f (τ i)) =
      g (a i ω) * (f (τ (i + 1)) - f (τ i)) := by
  rw [energyCutoff_eq_of_elementaryEnergy_le hτ hE hi]
  split_ifs with hstep
  · rfl
  · have heq : τ (i + 1) = τ i := le_antisymm (le_of_not_gt hstep)
      (hτ (mem_Iic.mpr hi.le) (mem_Iic.mpr (Nat.succ_le_of_lt hi)) (Nat.le_succ i))
    simp [heq]

private theorem stronglyMeasurable_energyCutoff (hτ : MonotoneOn τ (Iic n))
    (ha : ∀ i < n, StronglyMeasurable[ℱ (τ i)] (a i)) (δ : ℝ) {i : ℕ} (hi : i < n) :
    StronglyMeasurable[ℱ (τ i)] (energyCutoff τ a δ i) := by
  by_cases hstep : τ i < τ (i + 1)
  · simp only [energyCutoff, hstep, ite_true]
    exact (ha i hi).indicator (measurableSet_le
      (stronglyMeasurable_elementaryEnergy hτ ha hi).measurable measurable_const)
  · simpa only [energyCutoff, hstep, ite_false] using
      (stronglyMeasurable_zero : StronglyMeasurable[ℱ (τ i)] (fun _ : Ω ↦ (0 : ℝ)))

private theorem abs_energyCutoff_le (hτ : MonotoneOn τ (Iic n))
    (δ : ℝ) {i : ℕ} (hi : i < n) (ω : Ω) :
    |energyCutoff τ a δ i ω| ≤ Real.sqrt (δ / ((τ (i + 1) : ℝ) - τ i)) := by
  by_cases hstep : τ i < τ (i + 1)
  · have hdt : 0 < (τ (i + 1) : ℝ) - τ i := sub_pos.mpr (NNReal.coe_lt_coe.mpr hstep)
    simp only [energyCutoff, hstep, ite_true, Set.indicator_apply, mem_ofPred_eq]
    split_ifs with hE
    · have hterm : a i ω ^ 2 * ((τ (i + 1) : ℝ) - τ i) ≤ δ := by
        rw [elementaryEnergy_succ] at hE
        have hnonneg := elementaryEnergy_nonneg (a := a)
          (hτ.mono (Iic_subset_Iic.mpr hi.le)) ω
        linarith
      exact Real.abs_le_sqrt ((le_div_iff₀ hdt).2 hterm)
    · simp [Real.sqrt_nonneg]
  · simp [energyCutoff, hstep, Real.sqrt_nonneg]

private theorem memLp_energyCutoff [IsFiniteMeasure P] (hτ : MonotoneOn τ (Iic n))
    (ha : ∀ i < n, StronglyMeasurable[ℱ (τ i)] (a i)) (δ : ℝ)
    {i : ℕ} (hi : i < n) {p : ℝ≥0∞} : MemLp (energyCutoff τ a δ i) p P := by
  exact MemLp.of_bound ((stronglyMeasurable_energyCutoff hτ ha δ hi).mono
    (ℱ.le _)).aestronglyMeasurable _ (.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs] using abs_energyCutoff_le hτ δ hi ω)

private theorem elementaryEnergy_energyCutoff_le (hτ : MonotoneOn τ (Iic n))
    {δ : ℝ} (hδ : 0 ≤ δ) (ω : Ω) :
    elementaryEnergy τ (energyCutoff τ a δ) n ω ≤ δ := by
  induction n with
  | zero => simpa using hδ
  | succ n ih =>
    by_cases hn : elementaryEnergy τ a (n + 1) ω ≤ δ
    · have heq : elementaryEnergy τ (energyCutoff τ a δ) (n + 1) ω =
          elementaryEnergy τ a (n + 1) ω := by
        apply sum_congr rfl
        intro i hi
        exact energyCutoff_mul_sub_eq_of_elementaryEnergy_le hτ hn (mem_range.mp hi)
          (fun x ↦ x ^ 2) (fun t ↦ (t : ℝ))
      rw [heq]
      exact hn
    · rw [elementaryEnergy_succ]
      have hzero : energyCutoff τ a δ n ω = 0 := by
        by_cases hstep : τ n < τ (n + 1) <;> simp [energyCutoff, hstep, hn]
      simp only [hzero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
      exact ih (hτ.mono (Iic_subset_Iic.mpr (Nat.le_succ n)))

private theorem integral_sq_sum_mul_sub_energyCutoff_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hτ : MonotoneOn τ (Iic n))
    (ha : ∀ i < n, StronglyMeasurable[ℱ (τ i)] (a i)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ ω, (∑ i ∈ range n,
      energyCutoff τ a δ i ω * (W (τ (i + 1)) ω - W (τ i) ω)) ^ 2 ∂P ≤ δ := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hb₂ (i : ℕ) (hi : i < n) : MemLp (energyCutoff τ a δ i) 2 P :=
    memLp_energyCutoff hτ ha δ hi
  rw [hW.integral_sq_sum_mul_sub_eq_integral_elementaryEnergy hτ
    (fun i hi ↦ stronglyMeasurable_energyCutoff hτ ha δ hi) hb₂]
  exact (integral_mono_ae (integrable_elementaryEnergy hb₂) (integrable_const δ)
    (.of_forall (elementaryEnergy_energyCutoff_le hτ hδ))).trans_eq (by simp)

private theorem measure_abs_sum_mul_sub_energyCutoff_ge_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hτ : MonotoneOn τ (Iic n))
    (ha : ∀ i < n, StronglyMeasurable[ℱ (τ i)] (a i))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    P {ω | ε ≤ |∑ i ∈ range n,
      energyCutoff τ a δ i ω * (W (τ (i + 1)) ω - W (τ i) ω)|} ≤
        ENNReal.ofReal (δ / ε ^ 2) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let b := energyCutoff τ a δ
  have hb (i : ℕ) (hi : i < n) : StronglyMeasurable[ℱ (τ i)] (b i) :=
    stronglyMeasurable_energyCutoff hτ ha δ hi
  have hb₂ (i : ℕ) (hi : i < n) : MemLp (b i) 2 P :=
    memLp_energyCutoff hτ ha δ hi
  have hsecond := integral_sq_sum_mul_sub_energyCutoff_le hW hτ ha hδ
  have hcheb := TauCeti.meas_ge_le_integral_sq_div_sq
    (Y := fun ω ↦ |∑ i ∈ range n, b i ω * (W (τ (i + 1)) ω - W (τ i) ω)|)
    (by simpa only [sq_abs] using (hW.memLp_sum_mul_sub hτ hb hb₂).integrable_sq) hε
  simp only [sq_abs] at hcheb
  exact hcheb.trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hsecond (sq_nonneg ε)))

/-- **The elementary energy-to-probability estimate.** For heights known at the left
endpoints, large Brownian gains require either large energy or a fluctuation with probability
at most `δ / ε²`. No moment hypothesis on the original heights is imposed. -/
theorem IsFilteredPreBrownianReal.measure_abs_sum_mul_sub_ge_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hτ : MonotoneOn τ (Iic n))
    (ha : ∀ i < n, StronglyMeasurable[ℱ (τ i)] (a i))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    P {ω | ε ≤ |∑ i ∈ range n, a i ω * (W (τ (i + 1)) ω - W (τ i) ω)|} ≤
      ENNReal.ofReal (δ / ε ^ 2) + P {ω | δ < elementaryEnergy τ a n ω} := by
  let b := energyCutoff τ a δ
  have hevent : {ω | ε ≤ |∑ i ∈ range n, a i ω * (W (τ (i + 1)) ω - W (τ i) ω)|} ⊆
      {ω | ε ≤ |∑ i ∈ range n, b i ω * (W (τ (i + 1)) ω - W (τ i) ω)|} ∪
        {ω | δ < elementaryEnergy τ a n ω} := by
    intro ω hω
    by_cases hE : δ < elementaryEnergy τ a n ω
    · exact Or.inr hE
    · left
      have hsum : (∑ i ∈ range n, b i ω * (W (τ (i + 1)) ω - W (τ i) ω)) =
          ∑ i ∈ range n, a i ω * (W (τ (i + 1)) ω - W (τ i) ω) := by
        apply sum_congr rfl
        intro i hi
        exact energyCutoff_mul_sub_eq_of_elementaryEnergy_le hτ (le_of_not_gt hE)
          (mem_range.mp hi) id (fun t ↦ W t ω)
      simpa only [mem_ofPred_eq, hsum] using hω
  calc
    _ ≤ P ({ω | ε ≤ |∑ i ∈ range n, b i ω * (W (τ (i + 1)) ω - W (τ i) ω)|} ∪
        {ω | δ < elementaryEnergy τ a n ω}) := measure_mono hevent
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add
      (measure_abs_sum_mul_sub_energyCutoff_ge_le hW hτ ha hε hδ) le_rfl

/-- Convergence to zero in pathwise square energy in probability implies convergence to
zero in probability of elementary Brownian integrals. Grids and their sizes may vary;
no uniform expected-energy bound is needed. -/
theorem IsFilteredPreBrownianReal.tendstoInMeasure_sum_mul_sub_of_energy
    (hW : IsFilteredPreBrownianReal ℱ W P) {ι : Type*} {l : Filter ι}
    {N : ι → ℕ} {grid : ι → ℕ → ℝ≥0} {height : ι → ℕ → Ω → ℝ}
    (hgrid : ∀ k, MonotoneOn (grid k) (Iic (N k)))
    (hheight : ∀ k i, i < N k → StronglyMeasurable[ℱ (grid k i)] (height k i))
    (henergy : TendstoInMeasure P (fun k ↦ elementaryEnergy (grid k) (height k) (N k))
      l (fun _ ↦ 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ i ∈ range (N k),
      height k i ω * (W (grid k (i + 1)) ω - W (grid k i) ω)) l (fun _ ↦ 0) := by
  refine tendstoInMeasure_iff_norm.2 fun ε hε ↦ ?_
  simp only [sub_zero, Real.norm_eq_abs]
  exact tendsto_measure_of_le_ofReal_div_sq_add
    (fun δ hδ ↦ tendsto_measure_lt_of_tendstoInMeasure henergy hδ) fun δ hδ k ↦
      hW.measure_abs_sum_mul_sub_ge_le (hgrid k) (hheight k) hε hδ.le

/-- Clipping a grid at `t` and discarding the intervals starting after `t` turns the
elementary energy into the lower square energy of the holding on `(0,t]`. -/
private theorem ofReal_elementaryEnergy_min_ite (hτ : MonotoneOn τ (Iic n)) (t : ℝ≥0)
    (ω : Ω) :
    ENNReal.ofReal (elementaryEnergy (fun i ↦ min (τ i) t)
        (fun i ↦ if τ i ≤ t then a i else 0) n ω) =
      ∫⁻ s, ‖Finance.simpleHolding τ n a s ω‖ₑ ^ 2 ∂timeMeasure t := by
  have hfin : ∫⁻ s, ‖Finance.simpleHolding τ n a s ω‖ₑ ^ 2 ∂timeMeasure t ≠ ⊤ := by
    rw [Measure.lintegral_enorm_sq_simpleHolding _ hτ (fun _ _ ↦ measurableSet_Ioc)]
    exact ENNReal.sum_ne_top.mpr fun _ _ ↦
      ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) (measure_ne_top _ _)
  rw [← ENNReal.ofReal_toReal hfin,
    ← MeasureTheory.integral_sq_eq_toReal_lintegral_enorm
      (Finance.measurable_simpleHolding (fun _ _ ↦ measurableSet_Ioc) ω).aestronglyMeasurable,
    Finance.integral_sq_simpleHolding_timeMeasure hτ, elementaryEnergy_def]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  by_cases hit : τ i ≤ t
  · simp [hit]
  · have hti : t ≤ τ i := (not_le.mp hit).le
    have hle : τ i ≤ τ (i + 1) :=
      hτ (mem_Iic.mpr (mem_range.mp hi).le) (mem_Iic.mpr (mem_range.mp hi)) (Nat.le_succ i)
    simp [hit, min_eq_right hti, min_eq_right (hti.trans hle)]

/-- **The energy estimate at an observation time.** The elementary Brownian integral of a
simple holding at time `t` reaches `ε` only when the lower square energy of the holding on
`(0,t]` exceeds `δ`, or on an event of probability at most `δ / ε²`. Heights need only be
known at the left endpoints of their intervals, and the grid may extend beyond `t`. -/
theorem IsFilteredPreBrownianReal.measure_abs_simpleGains_ge_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hτ : MonotoneOn τ (Iic n))
    (ha : ∀ i < n, StronglyMeasurable[ℱ (τ i)] (a i)) (t : ℝ≥0)
    {ε δ : ℝ} (hε : 0 < ε) :
    P {ω | ε ≤ |Finance.simpleGains τ n a W t ω|} ≤
      ENNReal.ofReal (δ / ε ^ 2) + P {ω | ENNReal.ofReal δ <
        ∫⁻ s, ‖Finance.simpleHolding τ n a s ω‖ₑ ^ 2 ∂timeMeasure t} := by
  classical
  -- A negative budget gives the same energy event as the zero budget.
  wlog hδ : 0 ≤ δ generalizing δ
  · have h0 := this (δ := 0) le_rfl
    rw [zero_div, ENNReal.ofReal_zero, zero_add] at h0
    rw [ENNReal.ofReal_of_nonpos (not_le.mp hδ).le]
    exact h0.trans le_add_self
  -- Apply the terminal estimate to the grid clipped at `t`.
  have hτ' : MonotoneOn (fun i ↦ min (τ i) t) (Iic n) :=
    fun i hi j hj hij ↦ min_le_min_right t (hτ hi hj hij)
  calc
    P {ω | ε ≤ |Finance.simpleGains τ n a W t ω|}
        = P {ω | ε ≤ |∑ i ∈ range n, (if τ i ≤ t then a i else 0) ω *
            (W (min (τ (i + 1)) t) ω - W (min (τ i) t) ω)|} := by
      simp only [Finance.simpleGains_eq_sum_ite_le hτ]
    _ ≤ ENNReal.ofReal (δ / ε ^ 2) + P {ω | δ < elementaryEnergy (fun i ↦ min (τ i) t)
          (fun i ↦ if τ i ≤ t then a i else 0) n ω} :=
      hW.measure_abs_sum_mul_sub_ge_le hτ'
        (fun i hi ↦ Finance.stronglyMeasurable_ite_le_min ha t hi) hε hδ
    _ ≤ _ := add_le_add le_rfl (measure_mono fun ω hω ↦ by
      simp only [mem_ofPred_eq] at hω ⊢
      rw [← ofReal_elementaryEnergy_min_ite hτ t ω]
      exact (ENNReal.ofReal_lt_ofReal_iff (hδ.trans_lt hω)).2 hω)

/-- Simple holdings whose lower square energies on `(0,t]` converge to zero in probability
have elementary Brownian integrals at time `t` converging to zero in probability. Infinite
energies are allowed, grids and their sizes may vary, and grids may extend beyond `t`. -/
theorem IsFilteredPreBrownianReal.tendstoInMeasure_simpleGains_of_energy
    (hW : IsFilteredPreBrownianReal ℱ W P) {ι : Type*} {l : Filter ι}
    {N : ι → ℕ} {grid : ι → ℕ → ℝ≥0} {height : ι → ℕ → Ω → ℝ}
    (hgrid : ∀ k, MonotoneOn (grid k) (Iic (N k)))
    (hheight : ∀ k i, i < N k → StronglyMeasurable[ℱ (grid k i)] (height k i)) (t : ℝ≥0)
    (henergy : ∀ δ : ℝ≥0∞, 0 < δ → Filter.Tendsto (fun k ↦ P {ω | δ ≤
      ∫⁻ s, ‖Finance.simpleHolding (grid k) (N k) (height k) s ω‖ₑ ^ 2 ∂timeMeasure t})
        l (nhds 0)) :
    TendstoInMeasure P (fun k ↦ Finance.simpleGains (grid k) (N k) (height k) W t) l
      (fun _ ↦ 0) := by
  refine tendstoInMeasure_iff_norm.2 fun ε hε ↦ ?_
  simp only [sub_zero, Real.norm_eq_abs]
  refine tendsto_measure_of_le_ofReal_div_sq_add (fun δ hδ ↦ ?_) fun δ _ k ↦
    hW.measure_abs_simpleGains_ge_le (hgrid k) (hheight k) t hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (henergy _ (ENNReal.ofReal_pos.2 hδ)) (fun _ ↦ bot_le)
    fun k ↦ measure_mono fun _ hω ↦ by
      simp only [mem_ofPred_eq] at hω ⊢
      exact hω.le

private theorem submartingale_sq_simpleGains_energyCutoff
    (hW : IsFilteredPreBrownianReal ℱ W P) (hτ : MonotoneOn τ (Iic n))
    (ha : ∀ i < n, StronglyMeasurable[ℱ (τ i)] (a i)) (δ : ℝ) :
    Submartingale (fun t ω ↦ Finance.simpleGains τ n (energyCutoff τ a δ) W t ω ^ 2) ℱ P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let b := energyCutoff τ a δ
  let X := Finance.simpleGains τ n b W
  have hb (i : ℕ) (hi : i < n) : StronglyMeasurable[ℱ (τ i)] (b i) :=
    stronglyMeasurable_energyCutoff hτ ha δ hi
  have hX : Martingale X ℱ P := hW.martingale.simpleGains_of_bdd hτ hb
    (fun i hi ↦ ⟨_, .of_forall (abs_energyCutoff_le hτ δ hi)⟩)
  have hX₂ (t : ℝ≥0) : MemLp (X t) 2 P := by
    have hXt : X t = fun ω ↦ ∑ i ∈ range n,
        b i ω * (W (min (τ (i + 1)) t) ω - W (min (τ i) t) ω) :=
      funext (Finance.simpleGains_def τ n b W t)
    rw [hXt]
    apply memLp_finsetSum
    intro i hi
    exact (memLp_energyCutoff hτ ha δ (mem_range.mp hi) (p := ∞)).mul
      ((hW.memLp_eval _ (p := 2) (by simp)).sub (hW.memLp_eval _ (p := 2) (by simp)))
  refine ⟨fun t ↦ (hX.stronglyAdapted t).pow 2, fun s t hst ↦ ?_,
    fun t ↦ (hX₂ t).integrable_sq⟩
  have hj := Integrable.norm_condExp_rpow_le (μ := P) (m := ℱ s) (f := X t)
    (p := 2) (by norm_num) (by
      simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using (hX₂ t).integrable_sq)
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at hj
  filter_upwards [hj, hX.condExp_ae_eq hst] with ω hj hω
  simpa only [hω] using hj

private theorem measure_exists_abs_simpleGains_energyCutoff_gt_le
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hτ : MonotoneOn τ (Iic n))
    (ha : ∀ i < n, StronglyMeasurable[ℱ (τ i)] (a i))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    P {ω | ∃ t, ε < |Finance.simpleGains τ n (energyCutoff τ a δ) W t ω|} ≤
      ENNReal.ofReal (δ / ε ^ 2) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let b := energyCutoff τ a δ
  let X := Finance.simpleGains τ n b W
  have hQ := submartingale_sq_simpleGains_energyCutoff hW hτ ha δ
  have hXcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
    filter_upwards [hcont] with ω hω
    exact Finance.continuous_simpleGains hω
  have hsecond : ∫ ω, X (τ n) ω ^ 2 ∂P ≤ δ := by
    simpa only [X, Finance.simpleGains_apply_eq_sum hτ (le_refl n)] using
      integral_sq_sum_mul_sub_energyCutoff_le hW hτ ha hδ
  -- Apply the maximal inequality to squared gains; gains are constant after the last date.
  have hmax := hQ.mul_measure_exists_le_lt_le (T := τ n) (fun _ _ ↦ sq_nonneg _)
    (hXcont.mono fun ω hω _ _ ↦ (hω.pow 2).continuousWithinAt) (ε ^ 2).toNNReal
  rw [ENNReal.ofNNReal_toNNReal, Real.coe_toNNReal _ (sq_nonneg ε)] at hmax
  have hset : {ω | ∃ t, ε < |X t ω|} ⊆ {ω | ∃ t ≤ τ n, ε ^ 2 < X t ω ^ 2} := by
    rintro ω ⟨t, ht⟩
    refine ⟨min t (τ n), min_le_right _ _, ?_⟩
    have heq : X (min t (τ n)) ω = X t ω := by
      by_cases h : t ≤ τ n
      · rw [min_eq_left h]
      · rw [min_eq_right (le_of_not_ge h)]
        exact (Finance.simpleGains_of_ge (a := b) hτ (le_of_not_ge h) W ω).symm
    rw [heq]
    simpa only [sq_abs] using (sq_lt_sq₀ hε.le (abs_nonneg _)).2 ht
  have hmul : ENNReal.ofReal (ε ^ 2) * P {ω | ∃ t, ε < |X t ω|} ≤
      ENNReal.ofReal δ := by
    apply (mul_le_mul' le_rfl (measure_mono hset)).trans
    exact hmax.trans (ENNReal.ofReal_le_ofReal hsecond)
  rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hε)]
  exact (ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness))).2
    (by simpa only [mul_comm] using hmul)

/-- **Uniform elementary energy estimate.** Large gains at any observation time require
large total energy, or a fluctuation of outer probability at most `δ / ε²`. Neither moments
of the original heights nor completeness or right continuity of the filtration are required. -/
theorem IsFilteredPreBrownianReal.measure_exists_abs_simpleGains_gt_le
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hτ : MonotoneOn τ (Iic n))
    (ha : ∀ i < n, StronglyMeasurable[ℱ (τ i)] (a i))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    P {ω | ∃ t, ε < |Finance.simpleGains τ n a W t ω|} ≤
      ENNReal.ofReal (δ / ε ^ 2) + P {ω | δ < elementaryEnergy τ a n ω} := by
  let b := energyCutoff τ a δ
  let X := Finance.simpleGains τ n b W
  have hcut := measure_exists_abs_simpleGains_energyCutoff_gt_le hW hcont hτ ha hε hδ
  have hset : {ω | ∃ t, ε < |Finance.simpleGains τ n a W t ω|} ⊆
      {ω | ∃ t, ε < |X t ω|} ∪ {ω | δ < elementaryEnergy τ a n ω} := by
    rintro ω ⟨t, ht⟩
    by_cases hE : δ < elementaryEnergy τ a n ω
    · exact Or.inr hE
    · left
      refine ⟨t, ?_⟩
      have heq : X t ω = Finance.simpleGains τ n a W t ω := by
        simp only [X, Finance.simpleGains_def]
        apply sum_congr rfl
        intro i hi
        exact energyCutoff_mul_sub_eq_of_elementaryEnergy_le hτ (le_of_not_gt hE)
          (mem_range.mp hi) id (fun u ↦ W (min u t) ω)
      rwa [heq]
  exact (measure_mono hset).trans ((measure_union_le _ _).trans (add_le_add hcut le_rfl))

/-- Vanishing square energy in probability gives uniform convergence to zero in outer
probability of the entire elementary integral processes. Both the grids and their horizons
may vary. -/
theorem IsFilteredPreBrownianReal.tendsto_measure_exists_abs_simpleGains_gt_of_energy
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ι : Type*} {l : Filter ι} {N : ι → ℕ} {grid : ι → ℕ → ℝ≥0}
    {height : ι → ℕ → Ω → ℝ}
    (hgrid : ∀ k, MonotoneOn (grid k) (Iic (N k)))
    (hheight : ∀ k i, i < N k → StronglyMeasurable[ℱ (grid k i)] (height k i))
    (henergy : TendstoInMeasure P (fun k ↦ elementaryEnergy (grid k) (height k) (N k))
      l (fun _ ↦ 0)) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun k ↦ P {ω | ∃ t,
      ε < |Finance.simpleGains (grid k) (N k) (height k) W t ω|}) l (nhds 0) := by
  exact tendsto_measure_of_le_ofReal_div_sq_add
    (fun δ hδ ↦ tendsto_measure_lt_of_tendstoInMeasure henergy hδ) fun δ hδ k ↦
      hW.measure_exists_abs_simpleGains_gt_le hcont (hgrid k) (hheight k) hε hδ.le

/-- **Finite-horizon uniform elementary energy estimate.** Large gains at any observation time
up to `T` require lower square energy on `(0, T]` exceeding `ENNReal.ofReal δ`, or a fluctuation
of outer probability at most `ENNReal.ofReal (δ / ε ^ 2)`. Heights need only be known at the left
endpoints of their intervals, and the grid may extend beyond `T`. -/
theorem IsFilteredPreBrownianReal.measure_exists_le_abs_simpleGains_gt_le
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hτ : MonotoneOn τ (Iic n))
    (ha : ∀ i < n, StronglyMeasurable[ℱ (τ i)] (a i)) (T : ℝ≥0)
    {ε δ : ℝ} (hε : 0 < ε) :
    P {ω | ∃ t ≤ T, ε < |Finance.simpleGains τ n a W t ω|} ≤
      ENNReal.ofReal (δ / ε ^ 2) + P {ω | ENNReal.ofReal δ <
        ∫⁻ s, ‖Finance.simpleHolding τ n a s ω‖ₑ ^ 2 ∂timeMeasure T} := by
  classical
  wlog hδ : 0 ≤ δ generalizing δ
  · have h0 := this (δ := 0) le_rfl
    rw [zero_div, ENNReal.ofReal_zero, zero_add] at h0
    rw [ENNReal.ofReal_of_nonpos (not_le.mp hδ).le]
    exact h0.trans le_add_self
  let τ' (i : ℕ) := min (τ i) T
  let a' (i : ℕ) := if τ i ≤ T then a i else 0
  have hτ' : MonotoneOn τ' (Iic n) := fun i hi j hj hij ↦ min_le_min_right T (hτ hi hj hij)
  have ha' : ∀ i < n, StronglyMeasurable[ℱ (τ' i)] (a' i) :=
    fun i hi ↦ Finance.stronglyMeasurable_ite_le_min ha T hi
  have hgain (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) :
      Finance.simpleGains τ' n a' W t ω = Finance.simpleGains τ n a W t ω := by
    simp only [Finance.simpleGains_eq_sum_ite_le hτ', Finance.simpleGains_eq_sum_ite_le hτ]
    refine sum_congr rfl fun i hi ↦ ?_
    have hmin (u : ℝ≥0) : min (min u T) t = min u t := by rw [min_assoc, min_eq_right ht]
    dsimp only [τ', a']
    rw [hmin, hmin]
    by_cases hit : τ i ≤ t
    · simp [hit, hit.trans ht]
    · have hti : t ≤ τ i := (not_le.1 hit).le
      have hin : i < n := mem_range.1 hi
      have hti1 : t ≤ τ (i + 1) := hti.trans (hτ hin.le hin (Nat.le_succ i))
      simp [hit, min_eq_right hti, min_eq_right hti1]
  calc
    P {ω | ∃ t ≤ T, ε < |Finance.simpleGains τ n a W t ω|}
        ≤ P {ω | ∃ t, ε < |Finance.simpleGains τ' n a' W t ω|} :=
      measure_mono fun ω ⟨t, ht, hlt⟩ ↦ ⟨t, by simpa only [hgain t ht ω] using hlt⟩
    _ ≤ ENNReal.ofReal (δ / ε ^ 2) + P {ω | δ < elementaryEnergy τ' a' n ω} :=
      hW.measure_exists_abs_simpleGains_gt_le hcont hτ' ha' hε hδ
    _ ≤ _ := add_le_add le_rfl (measure_mono fun ω hω ↦ by
      simp only [mem_ofPred_eq] at hω ⊢
      rw [← ofReal_elementaryEnergy_min_ite hτ T ω]
      exact (ENNReal.ofReal_lt_ofReal_iff (hδ.trans_lt hω)).2 hω)

/-- **Finite-horizon two-grid uniform elementary energy estimate.** Large differences between the
elementary gains of two simple holdings at any observation time up to `T` require lower square
energy of their difference on `(0, T]` exceeding `ENNReal.ofReal δ`, or a fluctuation of outer
probability at most `ENNReal.ofReal (δ / ε ^ 2)`. Heights need only be known at the left endpoints
of their intervals, and the grids may extend beyond `T`. -/
theorem IsFilteredPreBrownianReal.measure_exists_le_abs_simpleGains_sub_gt_le
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {τ₁ τ₂ : ℕ → ℝ≥0} {n₁ n₂ : ℕ} {a₁ a₂ : ℕ → Ω → ℝ}
    (hτ₁ : MonotoneOn τ₁ (Iic n₁)) (hτ₂ : MonotoneOn τ₂ (Iic n₂))
    (ha₁ : ∀ j < n₁, StronglyMeasurable[ℱ (τ₁ j)] (a₁ j))
    (ha₂ : ∀ j < n₂, StronglyMeasurable[ℱ (τ₂ j)] (a₂ j))
    (T : ℝ≥0) {ε δ : ℝ} (hε : 0 < ε) :
    P {ω | ∃ t ≤ T, ε < |Finance.simpleGains τ₁ n₁ a₁ W t ω -
        Finance.simpleGains τ₂ n₂ a₂ W t ω|} ≤
      ENNReal.ofReal (δ / ε ^ 2) + P {ω | ENNReal.ofReal δ <
        ∫⁻ s, ‖Finance.simpleHolding τ₁ n₁ a₁ s ω -
          Finance.simpleHolding τ₂ n₂ a₂ s ω‖ₑ ^ 2 ∂timeMeasure T} := by
  obtain ⟨N, ρ, c, -, hρ, hc, hhold, hgains⟩ :=
    Finance.exists_simpleHolding_simpleGains_eq_sub ℱ hτ₁ hτ₂ ha₁ ha₂
  calc
    P {ω | ∃ t ≤ T, ε < |Finance.simpleGains τ₁ n₁ a₁ W t ω -
          Finance.simpleGains τ₂ n₂ a₂ W t ω|}
        = P {ω | ∃ t ≤ T, ε < |Finance.simpleGains ρ N c W t ω|} := by
      simp only [hgains]
    _ ≤ ENNReal.ofReal (δ / ε ^ 2) + P {ω | ENNReal.ofReal δ <
          ∫⁻ s, ‖Finance.simpleHolding ρ N c s ω‖ₑ ^ 2 ∂timeMeasure T} :=
      hW.measure_exists_le_abs_simpleGains_gt_le hcont hρ.monotoneOn hc T hε
    _ = ENNReal.ofReal (δ / ε ^ 2) + P {ω | ENNReal.ofReal δ <
          ∫⁻ s, ‖Finance.simpleHolding τ₁ n₁ a₁ s ω -
            Finance.simpleHolding τ₂ n₂ a₂ s ω‖ₑ ^ 2 ∂timeMeasure T} := by
      simp_rw [hhold]

/-- Two families of left-measurable simple holdings whose pathwise square-energy errors against a
predictable integrand `H` on `(0, T]` converge to zero in probability along `l₁` and `l₂` have
differences whose pathwise square energy on `(0, T]` converges to zero in probability along
`l₁ ×ˢ l₂`. -/
theorem tendsto_measure_lintegral_simpleHolding_sub_prod
    {ι₁ ι₂ : Type*} {l₁ : Filter ι₁} {l₂ : Filter ι₂} {T : ℝ≥0}
    {H : ℝ≥0 → Ω → ℝ}
    {n₁ : ι₁ → ℕ} {τ₁ : ι₁ → ℕ → ℝ≥0} {a₁ : ι₁ → ℕ → Ω → ℝ}
    {n₂ : ι₂ → ℕ} {τ₂ : ι₂ → ℕ → ℝ≥0} {a₂ : ι₂ → ℕ → Ω → ℝ}
    (hH : IsStronglyPredictable ℱ H)
    (ha₁ : ∀ i j, j < n₁ i → StronglyMeasurable[ℱ (τ₁ i j)] (a₁ i j))
    (hE₁ : ∀ δ : ℝ≥0∞, 0 < δ → Filter.Tendsto (fun i ↦ P {ω | δ ≤
      ∫⁻ s, ‖Finance.simpleHolding (τ₁ i) (n₁ i) (a₁ i) s ω - H s ω‖ₑ ^ 2
        ∂timeMeasure T}) l₁ (nhds 0))
    (hE₂ : ∀ δ : ℝ≥0∞, 0 < δ → Filter.Tendsto (fun i ↦ P {ω | δ ≤
      ∫⁻ s, ‖Finance.simpleHolding (τ₂ i) (n₂ i) (a₂ i) s ω - H s ω‖ₑ ^ 2
        ∂timeMeasure T}) l₂ (nhds 0))
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    Filter.Tendsto (fun p : ι₁ × ι₂ ↦ P {ω | δ ≤
      ∫⁻ s, ‖Finance.simpleHolding (τ₁ p.1) (n₁ p.1) (a₁ p.1) s ω -
        Finance.simpleHolding (τ₂ p.2) (n₂ p.2) (a₂ p.2) s ω‖ₑ ^ 2 ∂timeMeasure T})
      (l₁ ×ˢ l₂) (nhds 0) := by
  simpa only [sub_add_sub_cancel] using
    MeasureTheory.tendsto_measure_lintegral_enorm_add_sq (l := l₁ ×ˢ l₂)
      (f := fun p s ω ↦ Finance.simpleHolding (τ₁ p.1) (n₁ p.1) (a₁ p.1) s ω - H s ω)
      (g := fun p s ω ↦ H s ω - Finance.simpleHolding (τ₂ p.2) (n₂ p.2) (a₂ p.2) s ω)
      (.of_forall fun p ω ↦
        (Finance.isStronglyPredictable_simpleHolding (ha₁ p.1)).aemeasurable_enorm_sub_pow
          hH ω 2)
      (fun _ hγ ↦ (hE₁ _ hγ).comp Filter.tendsto_fst)
      (fun _ hγ ↦ by
        simpa only [eNorm_sub_rev (H _ _), Function.comp_def] using
          (hE₂ _ hγ).comp Filter.tendsto_snd)
      hδ

/-- Two families of left-measurable simple holdings whose pathwise square-energy errors against a
predictable integrand `H` on `(0, T]` converge to zero in probability along `l₁` and `l₂` have
elementary gains uniformly close on `[0, T]` in outer probability along `l₁ ×ˢ l₂`. -/
theorem IsFilteredPreBrownianReal.tendsto_measure_exists_le_norm_simpleGains_sub_prod
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {ι₁ ι₂ : Type*} {l₁ : Filter ι₁} {l₂ : Filter ι₂} {T : ℝ≥0}
    {H : ℝ≥0 → Ω → ℝ}
    {n₁ : ι₁ → ℕ} {τ₁ : ι₁ → ℕ → ℝ≥0} {a₁ : ι₁ → ℕ → Ω → ℝ}
    {n₂ : ι₂ → ℕ} {τ₂ : ι₂ → ℕ → ℝ≥0} {a₂ : ι₂ → ℕ → Ω → ℝ}
    (hH : IsStronglyPredictable ℱ H)
    (hτ₁ : ∀ i, MonotoneOn (τ₁ i) (Iic (n₁ i)))
    (ha₁ : ∀ i j, j < n₁ i → StronglyMeasurable[ℱ (τ₁ i j)] (a₁ i j))
    (hτ₂ : ∀ i, MonotoneOn (τ₂ i) (Iic (n₂ i)))
    (ha₂ : ∀ i j, j < n₂ i → StronglyMeasurable[ℱ (τ₂ i j)] (a₂ i j))
    (hE₁ : ∀ δ : ℝ≥0∞, 0 < δ → Filter.Tendsto (fun i ↦ P {ω | δ ≤
      ∫⁻ s, ‖Finance.simpleHolding (τ₁ i) (n₁ i) (a₁ i) s ω - H s ω‖ₑ ^ 2
        ∂timeMeasure T}) l₁ (nhds 0))
    (hE₂ : ∀ δ : ℝ≥0∞, 0 < δ → Filter.Tendsto (fun i ↦ P {ω | δ ≤
      ∫⁻ s, ‖Finance.simpleHolding (τ₂ i) (n₂ i) (a₂ i) s ω - H s ω‖ₑ ^ 2
        ∂timeMeasure T}) l₂ (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun p : ι₁ × ι₂ ↦ P {ω | ∃ t ≤ T, ε <
      ‖Finance.simpleGains (τ₁ p.1) (n₁ p.1) (a₁ p.1) W t ω -
        Finance.simpleGains (τ₂ p.2) (n₂ p.2) (a₂ p.2) W t ω‖})
      (l₁ ×ˢ l₂) (nhds 0) := by
  refine tendsto_measure_of_le_ofReal_div_sq_add (ε := ε) (fun γ hγ ↦ ?_) fun γ _ p ↦ by
    simpa only [Real.norm_eq_abs] using
      hW.measure_exists_le_abs_simpleGains_sub_gt_le hWc (hτ₁ p.1) (hτ₂ p.2)
        (ha₁ p.1) (ha₂ p.2) T hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_lintegral_simpleHolding_sub_prod hH ha₁ hE₁ hE₂ (ENNReal.ofReal_pos.2 hγ))
    (fun _ ↦ zero_le) fun _ ↦ measure_mono fun _ (hω : ENNReal.ofReal γ < _) ↦ hω.le

end TauCeti.Probability
