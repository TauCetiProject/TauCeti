/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Dobrushin
public import TauCeti.Probability.MarkovRandomField.GibbsSampler
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Uniform convergence of the finite Gibbs sampler

Let `π` be a probability measure on a finite space of configurations `∀ i, E i` with measurable
singletons. A single-site update `π.gibbsUpdate i` moves `x` to any configuration `y` that agrees
with `x` off `i` with mass at least `π {y}`, since `y` is drawn from `π` conditioned on an event of
mass at most one. Following the configurations that change the sites of a list `l` one at a time
to their values in `y`, a sweep along `l` reaches every `y` that agrees with `x` off `l` with mass
at least `c ^ l.length`, where `c` bounds the singleton masses of `π` from below. A random scan
run for `l.length` steps updates the sites of `l` in this order with probability the product of
their weights.

For a positive `π`, a sweep that visits every site therefore has every row dominating `ε π` for
some `ε > 0`, and so does the `|S|`-step random scan with positive site weights. Doeblin's bound
`ProbabilityTheory.Kernel.tendsto_tvToStationary_of_minorization` turns these minorizations into
convergence to `π` in total variation, uniformly in the initial state.

## Main results

All in the namespace `MeasureTheory.Measure`:

* `le_gibbsUpdate_apply_singleton`: the update at `i` moves `x` to each `y` that agrees with `x`
  off `i` with mass at least `π {y}`.
* `pow_length_le_gibbsSweep_apply_singleton`: the sweep along `l` moves `x` to each `y` that
  agrees with `x` off `l` with mass at least `c ^ l.length`.
* `list_prod_mul_gibbsSweep_apply_le_gibbsRandomScan_pow`: `l.length` steps of a random scan
  dominate the sweep along `l`, weighted by the product of the weights of its sites.
* `exists_minorization_gibbsSweep`, `tendsto_tvToStationary_gibbsSweep`: for a positive `π`, a
  sweep that visits every site satisfies a minorization and converges uniformly.
* `exists_minorization_gibbsRandomScan`, `tendsto_tvToStationary_gibbsRandomScan`: for a positive
  `π` and positive weights summing to `1`, the `|S|`-step random scan satisfies a minorization
  and the random scan converges uniformly.

## References

* G. Winkler, *Image Analysis, Random Fields and Markov Chain Monte Carlo Methods*, 2nd ed.,
  Springer, 2003, Theorem 5.1.2, p. 115, and Theorem 5.1.3, pp. 115–116.
-/

public section

noncomputable section

open Filter ProbabilityTheory Set Topology
open scoped ENNReal

namespace MeasureTheory.Measure

variable {S : Type*} {E : S → Type*} [MeasurableSpace (∀ i, E i)]
  [MeasurableSingletonClass (∀ i, E i)]

section Countable

variable [Countable (∀ i, E i)]

/-- For a probability measure `π` (or the zero measure), the Gibbs update at `i` moves `x` to each
configuration `y` that agrees with `x` off `i` with mass at least `π {y}`: the conditioning event
contains `y` and has mass at most one. -/
theorem le_gibbsUpdate_apply_singleton (π : Measure (∀ i, E i)) [IsZeroOrProbabilityMeasure π]
    {i : S} {x y : ∀ i, E i} (hxy : ∀ j, j ≠ i → y j = x j) :
    π {y} ≤ gibbsUpdate π i x {y} := by
  set B := {z : ∀ i, E i | ∀ j, j ≠ i → z j = x j}
  have hyB : {y} ⊆ B := singleton_subset_iff.2 hxy
  rw [gibbsUpdate_apply]
  split_ifs with h
  · exact ((measure_mono hyB).trans h.le).trans zero_le
  · rw [cond_apply (B.to_countable.measurableSet), inter_eq_right.2 hyB]
    exact le_mul_of_one_le_left zero_le (ENNReal.one_le_inv.2 prob_le_one)

/-- **A sweep reaches every configuration that agrees off its sites.** If every singleton has
`π`-mass at least `c`, for a probability measure `π` (or the zero measure), then the sweep along
`l` moves `x` to each configuration `y` that agrees with `x` off the sites of `l` with mass at
least `c ^ l.length`: the sweep can set the sites of `l` to their values in `y`, one at a time. -/
theorem pow_length_le_gibbsSweep_apply_singleton (π : Measure (∀ i, E i))
    [IsZeroOrProbabilityMeasure π] {c : ℝ≥0∞} (hc : ∀ z, c ≤ π {z}) (l : List S)
    {x y : ∀ i, E i} (hxy : ∀ j, j ∉ l → y j = x j) :
    c ^ l.length ≤ gibbsSweep π l x {y} := by
  classical
  induction l generalizing x with
  | nil =>
    obtain rfl : y = x := funext fun j ↦ hxy j List.not_mem_nil
    simp [Kernel.id_apply]
  | cons i l ih =>
    -- The first update sets the site `i` to its value in `y`.
    set z := Function.update x i (y i)
    have hxz : ∀ j, j ≠ i → z j = x j := fun j hj ↦ Function.update_of_ne hj _ _
    have hz : ∀ j, j ∉ l → y j = z j := fun j hj ↦ by
      by_cases hji : j = i
      · subst hji; simp [z]
      · rw [hxz j hji]
        exact hxy j (by simp [hji, hj])
    rw [gibbsSweep_cons, Kernel.comp_apply' _ _ _ (measurableSet_singleton y),
      lintegral_countable', List.length_cons, pow_succ]
    calc c ^ l.length * c ≤ gibbsSweep π l z {y} * gibbsUpdate π i x {z} :=
          mul_le_mul' (ih hz) ((hc z).trans (le_gibbsUpdate_apply_singleton π hxz))
      _ ≤ ∑' w, gibbsSweep π l w {y} * gibbsUpdate π i x {w} :=
          le_tsum (fun w ↦ gibbsSweep π l w {y} * gibbsUpdate π i x {w}) z

/-- **A random scan dominates every weighted sweep.** Running the random scan with weights `q`
for `l.length` steps updates the sites of `l` in this order with probability the product of
their weights, so its rows dominate those of the sweep along `l` times that product. -/
theorem list_prod_mul_gibbsSweep_apply_le_gibbsRandomScan_pow [Fintype S]
    (π : Measure (∀ i, E i)) (q : S → ℝ≥0∞) (l : List S) (x : ∀ i, E i) (s : Set (∀ i, E i)) :
    (l.map q).prod * gibbsSweep π l x s ≤ (gibbsRandomScan π q ^ l.length) x s := by
  have hs : MeasurableSet s := s.to_countable.measurableSet
  induction l generalizing x with
  | nil => simp [Kernel.one_def]
  | cons i l ih =>
    -- One step of the random scan, followed by `l.length` more.
    have hstep : (gibbsRandomScan π q ^ (l.length + 1)) x s =
        ∑ j, ∫⁻ w, (gibbsRandomScan π q ^ l.length) w s ∂(q j • gibbsUpdate π j x) := by
      rw [pow_succ, Kernel.mul_def, Kernel.comp_apply' _ _ _ hs, gibbsRandomScan_apply,
        lintegral_finsetSum_measure]
    rw [List.map_cons, List.prod_cons, gibbsSweep_cons, List.length_cons, hstep,
      Kernel.comp_apply' _ _ _ hs, mul_assoc, ← lintegral_const_mul _ (measurable_of_countable _)]
    calc q i * ∫⁻ w, (l.map q).prod * gibbsSweep π l w s ∂gibbsUpdate π i x
        ≤ q i * ∫⁻ w, (gibbsRandomScan π q ^ l.length) w s ∂gibbsUpdate π i x := by
          gcongr with w
          exact ih w
      _ = ∫⁻ w, (gibbsRandomScan π q ^ l.length) w s ∂(q i • gibbsUpdate π i x) := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ ≤ ∑ j, ∫⁻ w, (gibbsRandomScan π q ^ l.length) w s ∂(q j • gibbsUpdate π j x) :=
          Finset.single_le_sum (f := fun j ↦ ∫⁻ w, (gibbsRandomScan π q ^ l.length) w s
            ∂(q j • gibbsUpdate π j x)) (fun _ _ ↦ zero_le) (Finset.mem_univ i)

end Countable

section Finite

variable [Finite (∀ i, E i)]

/-- **Minorization of a sweep.** For a positive probability measure `π`, if the list `l` contains
every site, then every row of the sweep along `l` dominates `ε π` for some `ε > 0`. -/
theorem exists_minorization_gibbsSweep (π : Measure (∀ i, E i)) [IsProbabilityMeasure π]
    (hπ : ∀ x, π {x} ≠ 0) {l : List S} (hl : ∀ i, i ∈ l) :
    ∃ ε > 0, ∀ x y, ε * π.real {y} ≤ (gibbsSweep π l x).real {y} := by
  have : Nonempty (∀ i, E i) := nonempty_of_isProbabilityMeasure π
  obtain ⟨z₀, hc⟩ := Finite.exists_min fun z : ∀ i, E i ↦ π {z}
  refine ⟨(π {z₀} ^ l.length).toReal,
    ENNReal.toReal_pos (pow_ne_zero _ (hπ z₀)) (ENNReal.pow_ne_top (measure_ne_top _ _)),
    fun x y ↦ ?_⟩
  calc (π {z₀} ^ l.length).toReal * π.real {y} ≤ (π {z₀} ^ l.length).toReal :=
        mul_le_of_le_one_right ENNReal.toReal_nonneg measureReal_le_one
    _ ≤ (gibbsSweep π l x).real {y} := ENNReal.toReal_mono (measure_ne_top _ _)
        (pow_length_le_gibbsSweep_apply_singleton π hc l fun j hj ↦ absurd (hl j) hj)

/-- **Uniform convergence of sweeps** (Winkler, Theorem 5.1.2). For a positive probability
measure `π`, if the list `l` contains every site, then the distance to stationarity of the sweep
along `l` tends to zero: the laws of the sweep chain converge to `π` in total variation,
uniformly in the initial state. -/
theorem tendsto_tvToStationary_gibbsSweep (π : Measure (∀ i, E i)) [IsProbabilityMeasure π]
    (hπ : ∀ x, π {x} ≠ 0) {l : List S} (hl : ∀ i, i ∈ l) :
    Tendsto ((gibbsSweep π l).tvToStationary π) atTop (𝓝 0) := by
  obtain ⟨ε, hε, h⟩ := exists_minorization_gibbsSweep π hπ hl
  exact Kernel.tendsto_tvToStationary_of_minorization (invariant_gibbsSweep π l) hε
    (N := 1) (by simpa only [pow_one] using h)

variable [Fintype S]

/-- **Minorization of a random scan.** For a positive probability measure `π` and positive site
weights summing to `1`, every row of the `|S|`-step random scan dominates `ε π` for some
`ε > 0`. -/
theorem exists_minorization_gibbsRandomScan (π : Measure (∀ i, E i)) [IsProbabilityMeasure π]
    (hπ : ∀ x, π {x} ≠ 0) {q : S → ℝ≥0∞} (hq : ∀ i, q i ≠ 0) (hq₁ : ∑ i, q i = 1) :
    ∃ ε > 0, ∀ x y,
      ε * π.real {y} ≤ ((gibbsRandomScan π q ^ Fintype.card S) x).real {y} := by
  have := isMarkovKernel_gibbsRandomScan π hq₁
  set l := (Finset.univ : Finset S).toList
  obtain ⟨ε, hε, h⟩ := exists_minorization_gibbsSweep π hπ (l := l) (by simp [l])
  have hq_top (i : S) : q i ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (hq₁ ▸ Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i))
  have hp₀ : ∏ i, q i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ hq i
  have hp : ∏ i, q i ≠ ∞ := ENNReal.prod_ne_top fun i _ ↦ hq_top i
  have hscan (x y : ∀ i, E i) :
      (∏ i, q i) * gibbsSweep π l x {y} ≤ (gibbsRandomScan π q ^ Fintype.card S) x {y} := by
    have := list_prod_mul_gibbsSweep_apply_le_gibbsRandomScan_pow π q l x {y}
    rwa [Finset.prod_map_toList, Finset.length_toList, Finset.card_univ] at this
  refine ⟨(∏ i, q i).toReal * ε, mul_pos (ENNReal.toReal_pos hp₀ hp) hε, fun x y ↦ ?_⟩
  calc (∏ i, q i).toReal * ε * π.real {y} ≤ (∏ i, q i).toReal * (gibbsSweep π l x).real {y} := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (h x y) ENNReal.toReal_nonneg
    _ = ((∏ i, q i) * gibbsSweep π l x {y}).toReal := by rw [ENNReal.toReal_mul, measureReal_def]
    _ ≤ ((gibbsRandomScan π q ^ Fintype.card S) x).real {y} :=
        ENNReal.toReal_mono (measure_ne_top _ _) (hscan x y)

/-- **Uniform convergence of random scans** (Winkler, Theorem 5.1.3, with the uniformity of
Theorem 4.3.1). For a positive probability measure `π` and positive site weights summing to `1`,
the distance to stationarity of the random scan tends to zero: the laws of the random-scan chain
converge to `π` in total variation, uniformly in the initial state. -/
theorem tendsto_tvToStationary_gibbsRandomScan (π : Measure (∀ i, E i)) [IsProbabilityMeasure π]
    (hπ : ∀ x, π {x} ≠ 0) {q : S → ℝ≥0∞} (hq : ∀ i, q i ≠ 0) (hq₁ : ∑ i, q i = 1) :
    Tendsto ((gibbsRandomScan π q).tvToStationary π) atTop (𝓝 0) := by
  have := isMarkovKernel_gibbsRandomScan π hq₁
  obtain ⟨ε, hε, h⟩ := exists_minorization_gibbsRandomScan π hπ hq hq₁
  exact Kernel.tendsto_tvToStationary_of_minorization (isReversible_gibbsRandomScan π q).invariant
    hε h

end Finite

end MeasureTheory.Measure
