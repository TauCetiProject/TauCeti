/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.ReversedOutput
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Probability.Distributions.Poisson.Basic
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Data.Nat.Choose.Multinomial
import TauCeti.Probability.Distributions.Multinomial.Poisson

/-!
# Class counts and the output theorem along a Poisson clock

Let `mark : S → S → C` sort the steps of a path into finitely many classes: step `k` of `ω` has
class `mark (ω k) (ω (k + 1))`. The number of steps of class `c` among the steps `a, …, b - 1` is
`classCount mark ω a b c`.

Under the reversed output condition `IsReversedOutput π K mark p`, the discrete output theorem
gives the mass of the paths of the chain started from a finite measure `π` with prescribed classes
of the first steps and a prescribed state after them. Grouping consecutive steps into blocks of
fixed lengths `D i`, the paths with class counts `d i` in the blocks and state `x` at the end of
the last block have mass `(∏ i, Nat.multinomial univ (d i) * ∏ c, p c ^ d i c) * π {x}`
(`markovChainLaw_classCount_eq`). For a probability measure `π`, the class counts in the blocks
are thus independent multinomial vectors, independent of the state at the end.

The continuous-time chain along a grid of `m` consecutive intervals of lengths `s i` is the chain
run at the ticks of an independent Poisson clock of rate `r`: the numbers of ticks in the
intervals are independent Poisson counts with means `r * s i`, and the steps in interval `i` are
those with index in `[M 0 + ⋯ + M (i - 1), M 0 + ⋯ + M i)`. Allocating a Poisson number of steps
among the classes with multinomial weights gives independent Poisson counts, so the paths with
prescribed class counts `d i c` in the intervals and state `x` at the end of the grid, after the
last step of the last interval, have mass `(∏ i, ∏ c, Po(p c * (r * s i)) {d i c}) * π {x}`
(`prod_pi_poisson_classCount_eq`). For a probability measure `π`, the class counts in the
intervals are thus independent Poisson variables with means `p c * (r * s i)`, independent of the
final state. Whenever the departures of a queue satisfy the reversed output condition, the
departure counts on a finite grid are thus independent Poisson counts, independent of the final
state: Burke's theorem at the level of finite-dimensional laws.

The ticks of the clock include the self-loop steps of the uniformized chain, and every tick has a
class, so the class counts in an interval add up to its total number of ticks (`sum_classCount`).

## Main definitions

* `TauCeti.Probability.classCount mark ω a b c`: the number of `k ∈ [a, b)` with
  `mark (ω k) (ω (k + 1)) = c`.

## Main statements

* `TauCeti.Probability.markovChainLaw_classCount_eq`: under the reversed output condition, the
  paths with class counts `d i` in consecutive blocks of lengths `D i = ∑ c, d i c` and state `x`
  at the end have mass `(∏ i, Nat.multinomial univ (d i) * ∏ c, p c ^ d i c) * π {x}`.
* `TauCeti.Probability.prod_pi_poisson_classCount_eq`: **the output theorem along a Poisson
  clock**. The paths and clocks with class counts `d i c` in the intervals of the grid and state
  `x` at the end have mass `(∏ i, ∏ c, Po(p c * (r * s i)) {d i c}) * π {x}`.
* `TauCeti.Probability.map_prod_pi_poisson_classCount`: the same as an identity of measures: the
  class counts and the final state have the image measure
  `(Measure.pi fun i ↦ Measure.pi fun c ↦ Po(…)).prod π`.
* `TauCeti.Probability.prod_pi_poisson_classCount_eq_of_class`: the paths and clocks with counts
  `n i` of a single class `c` in the intervals and state `x` at the end have mass
  `(∏ i, Po(p c * (r * s i)) {n i}) * π {x}`; for a probability measure `π` these counts are
  independent Poisson counts, independent of the final state.

## References

* F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley, 1979: Theorem 2.1, p. 34 (Burke's
  theorem), Corollary 2.6, p. 52, and Section 3.2, pp. 65–70, for the output theorems.
-/

public section

open Convexity MeasureTheory ProbabilityTheory Finset

open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {S C : Type*}

section ClassCount

variable [DecidableEq C]

/-- The number of steps of class `c` among the steps `a, a + 1, …, b - 1` of the path `ω`: the
`k ∈ [a, b)` with `mark (ω k) (ω (k + 1)) = c`. -/
def classCount (mark : S → S → C) (ω : ℕ → S) (a b : ℕ) (c : C) : ℕ :=
  #{k ∈ Ico a b | mark (ω k) (ω (k + 1)) = c}

/-- The defining formula of `classCount`. -/
theorem classCount_def (mark : S → S → C) (ω : ℕ → S) (a b : ℕ) (c : C) :
    classCount mark ω a b c = #{k ∈ Ico a b | mark (ω k) (ω (k + 1)) = c} :=
  (rfl)

/-- An empty interval `[a, b)`, with `b ≤ a`, holds no steps. -/
@[simp]
theorem classCount_of_le (mark : S → S → C) (ω : ℕ → S) {a b : ℕ} (h : b ≤ a) (c : C) :
    classCount mark ω a b c = 0 := by
  rw [classCount_def, Ico_eq_empty_of_le h, filter_empty, card_empty]

/-- The single step `a` is counted in its own class only. -/
@[simp]
theorem classCount_add_one (mark : S → S → C) (ω : ℕ → S) (a : ℕ) (c : C) :
    classCount mark ω a (a + 1) c = if mark (ω a) (ω (a + 1)) = c then 1 else 0 := by
  rw [classCount_def, Nat.Ico_succ_singleton, filter_singleton]
  split_ifs <;> rfl

/-- The counts over adjacent intervals `[a, b)` and `[b, e)` add up to the count over `[a, e)`. -/
theorem classCount_add_classCount (mark : S → S → C) (ω : ℕ → S) {a b e : ℕ} (hab : a ≤ b)
    (hbe : b ≤ e) (c : C) :
    classCount mark ω a b c + classCount mark ω b e c = classCount mark ω a e c := by
  simp only [classCount_def]
  rw [← card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive a b e)),
    ← filter_union, Ico_union_Ico_eq_Ico hab hbe]

/-- Every step has exactly one class, so the class counts over `[a, b)` add up to `b - a`. -/
@[simp]
theorem sum_classCount [Fintype C] (mark : S → S → C) (ω : ℕ → S) (a b : ℕ) :
    ∑ c, classCount mark ω a b c = b - a := by
  simp only [classCount_def]
  rw [← card_eq_sum_card_fiberwise fun k _ ↦ mem_univ (mark (ω k) (ω (k + 1))), Nat.card_Ico]

/-- The class counts over `[a, a + n)` are counts over the `n` steps `a + j`, `j : Fin n`. -/
theorem classCount_add_eq_card (mark : S → S → C) (ω : ℕ → S) (a n : ℕ) (c : C) :
    classCount mark ω a (a + n) c =
      #{j : Fin n | mark (ω (a + j)) (ω (a + j + 1)) = c} := by
  -- `[a, a + n)` is the image of `Fin n` under `j ↦ a + j`.
  have hIco : Ico a (a + n) = ((univ : Finset (Fin n)).map Fin.valEmbedding).map
      (addLeftEmbedding a) := by
    rw [Fin.map_valEmbedding_univ, Nat.Iio_eq_range, ← Nat.Ico_zero_eq_range, map_add_left_Ico,
      add_zero]
  rw [classCount_def, hIco, filter_map, card_map, filter_map, card_map]
  simp [Function.comp_def]

end ClassCount

variable [DecidableEq C] [Fintype C]

variable [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  {π : Measure S} {K : Kernel S S} [IsMarkovKernel K] {mark : S → S → C}

/-- **Class counts in consecutive blocks.** Under the reversed output condition, split the steps
of the chain into consecutive blocks of lengths `D 0, …, D (m - 1)`, block `i` holding the steps
with index in `[∑ l < i, D l, ∑ l ≤ i, D l)`. If `∑ c, d i c = D i` for every `i`, the paths with
`d i c` steps of class `c` in block `i` for all `i, c` and state `x` at the end of the last block
have mass `(∏ i, Nat.multinomial univ (d i) * ∏ c, p c ^ d i c) * π {x}`. For a probability
measure `π` and a probability vector `p`, the class counts in the blocks are independent
multinomial vectors, independent of the final state. -/
theorem markovChainLaw_classCount_eq {p : C → ℝ≥0∞} (h : IsReversedOutput π K mark p) {m : ℕ}
    (D : Fin m → ℕ) (d : Fin m → C → ℕ) (hd : ∀ i, ∑ c, d i c = D i) (x : S) :
    markovChainLaw π K
        {ω | (∀ i c, classCount mark ω (∑ l ∈ Iio i, D l) (∑ l ∈ Iic i, D l) c = d i c) ∧
          ω (∑ i, D i) = x} =
      (∏ i, (Nat.multinomial univ (d i) : ℝ≥0∞) * ∏ c, p c ^ d i c) * π {x} := by
  have hset : {ω : ℕ → S | (∀ i c, classCount mark ω (∑ l ∈ Iio i, D l)
        (∑ l ∈ Iic i, D l) c = d i c) ∧ ω (∑ i, D i) = x} =
      {ω | (fun k : Fin (∑ i, D i) ↦ mark (ω k) (ω ((k : ℕ) + 1))) ∈
          ({w | ∀ i c, #{j : Fin (D i) | w (finSigmaFinEquiv ⟨i, j⟩) = c} = d i c} :
            Finset (Fin (∑ i, D i) → C)) ∧ ω (∑ i, D i) = x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_filter, mem_univ, true_and, ← sum_Iio_add_eq_sum_Iic,
      classCount_add_eq_card, val_finSigmaFinEquiv_eq_sum_filter, filter_gt_eq_Iio]
  rw [hset, markovChainLaw_marks_mem_eq h, sum_filter_card_filter_finSigmaFinEquiv_prod_eq D d hd]

/-- **The output theorem along a Poisson clock.** Let `π` be a finite measure satisfying the
reversed output condition for the Markov kernel `K` with class weights `p`. Run the chain started
from `π` at the ticks of an independent Poisson clock of rate `r`, observed on `m` consecutive
intervals of lengths `s 0, …, s (m - 1)`: the numbers `M i` of ticks in the intervals are
independent Poisson counts with means `r * s i`, and interval `i` holds the steps with index in
`[∑ l < i, M l, ∑ l ≤ i, M l)`. Then the paths and clocks such that interval `i` holds exactly
`d i c` steps of class `c`, for all `i` and `c`, and such that the state `ω (∑ i, M i)` after the
last step of the grid is `x`, have mass `(∏ i, ∏ c, Po(p c * (r * s i)) {d i c}) * π {x}`. For a
probability measure `π`, the class counts in the intervals are independent Poisson variables with
means `p c * (r * s i)`, independent of the final state. -/
theorem prod_pi_poisson_classCount_eq [IsFiniteMeasure π] {p : C → ℝ≥0}
    (h : IsReversedOutput π K mark fun c ↦ p c) (r : ℝ≥0) {m : ℕ} (s : Fin m → ℝ≥0)
    (d : Fin m → C → ℕ) (x : S) :
    ((markovChainLaw π K).prod (Measure.pi fun i ↦ poissonMeasure (r * s i)))
        {ωM | (∀ i c, classCount mark ωM.1 (∑ l ∈ Iio i, ωM.2 l) (∑ l ∈ Iic i, ωM.2 l) c =
            d i c) ∧ ωM.1 (∑ i, ωM.2 i) = x} =
      (∏ i, ∏ c, poissonMeasure (p c * (r * s i)) {d i c}) * π {x} := by
  -- The class counts determine the numbers of ticks `D i = ∑ c, d i c`, so the event is a
  -- product of an event of the chain and the point `D` of the clock.
  set D : Fin m → ℕ := fun i ↦ ∑ c, d i c with hD
  have hDi (i : Fin m) : ∑ c, d i c = D i := by rw [hD]
  have hset : {ωM : (ℕ → S) × (Fin m → ℕ) | (∀ i c, classCount mark ωM.1
        (∑ l ∈ Iio i, ωM.2 l) (∑ l ∈ Iic i, ωM.2 l) c = d i c) ∧ ωM.1 (∑ i, ωM.2 i) = x} =
      {ω | (∀ i c, classCount mark ω (∑ l ∈ Iio i, D l) (∑ l ∈ Iic i, D l) c = d i c) ∧
        ω (∑ i, D i) = x} ×ˢ {D} := by
    ext ⟨ω, M⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hc, hx⟩
      obtain rfl : M = D := funext fun i ↦ by
        rw [hD]
        simp only [← hc i, sum_classCount, ← sum_Iio_add_eq_sum_Iic]
        omega
      exact ⟨⟨hc, hx⟩, rfl⟩
    · rintro ⟨⟨hc, hx⟩, rfl⟩
      exact ⟨hc, hx⟩
  rw [hset, Measure.prod_prod, markovChainLaw_classCount_eq h D d hDi x,
    Measure.pi_singleton]
  rcases eq_zero_or_neZero π with rfl | hπ
  · simp
  -- The class weights form a probability vector.
  have hp : ∑ c, p c = 1 := by
    have := h.tsum_eq_one
    rw [tsum_fintype] at this
    exact_mod_cast this
  obtain ⟨q, hq⟩ : ∃ q : StdSimplex ℝ≥0 C, ⇑q.weights = p := by
    have : p ∈ Set.range fun q : StdSimplex ℝ≥0 C ↦ ⇑q.weights := by
      simp [StdSimplex.range_toFun_comp_weights, hp]
    exact this
  -- Allocating the Poisson number `D i` of steps of interval `i` among the classes.
  have key (i : Fin m) :
      poissonMeasure (r * s i) {D i} *
          ((Nat.multinomial univ (d i) : ℝ≥0∞) * ∏ c, (p c : ℝ≥0∞) ^ d i c) =
        ∏ c, poissonMeasure (p c * (r * s i)) {d i c} := by
    have := poisson_mul_multinomialWeight (r * s i) q (d i)
    rw [multinomialWeight_def, hq, hDi] at this
    rw [this]
    exact prod_congr rfl fun c _ ↦ by rw [mul_comm (p c)]
  rw [mul_right_comm, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun i _ ↦ by rw [mul_comm, key i]

omit [Fintype C] in
/-- The class counts over `[a, b)` depend measurably on the path. -/
theorem measurable_classCount (mark : S → S → C) (a b : ℕ) (c : C) :
    Measurable fun ω : ℕ → S ↦ classCount mark ω a b c := by
  simp only [classCount_def, card_filter]
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  have hpair : Measurable fun ω : ℕ → S ↦ (ω k, ω (k + 1)) := by fun_prop
  exact (Measurable.of_discrete (f := fun q : S × S ↦ if mark q.1 q.2 = c then 1 else 0)).comp
    hpair

omit [Fintype C] in
/-- The class counts in the intervals of a grid and the state at its end depend measurably on the
path and on the numbers of steps in the intervals. -/
theorem measurable_classCounts_final {m : ℕ} (mark : S → S → C) :
    Measurable fun ωM : (ℕ → S) × (Fin m → ℕ) ↦
      ((fun i c ↦ classCount mark ωM.1 (∑ l ∈ Iio i, ωM.2 l) (∑ l ∈ Iic i, ωM.2 l) c),
        ωM.1 (∑ i, ωM.2 i)) := by
  refine measurable_from_prod_countable_left fun M ↦ ?_
  dsimp only
  exact (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun c ↦
    measurable_classCount mark _ _ c).prodMk (measurable_pi_apply _)

/-- **The output theorem along a Poisson clock, as an identity of laws.** Under the hypotheses of
`TauCeti.Probability.prod_pi_poisson_classCount_eq`, the image measure of the class counts in the
intervals of the grid and of the state at the end is the product of the Poisson laws with means
`p c * (r * s i)` and of `π`; for a probability measure `π`, it is the joint law of these
independent counts and of the final state. -/
theorem map_prod_pi_poisson_classCount [IsFiniteMeasure π] {p : C → ℝ≥0}
    (h : IsReversedOutput π K mark fun c ↦ p c) (r : ℝ≥0) {m : ℕ} (s : Fin m → ℝ≥0) :
    ((markovChainLaw π K).prod (Measure.pi fun i ↦ poissonMeasure (r * s i))).map
        (fun ωM ↦ ((fun i c ↦ classCount mark ωM.1 (∑ l ∈ Iio i, ωM.2 l)
          (∑ l ∈ Iic i, ωM.2 l) c), ωM.1 (∑ i, ωM.2 i))) =
      (Measure.pi fun i ↦ Measure.pi fun c ↦ poissonMeasure (p c * (r * s i))).prod π := by
  have hmeas := measurable_classCounts_final (S := S) mark (m := m)
  refine Measure.ext_of_singleton fun z ↦ ?_
  obtain ⟨d, x⟩ := z
  rw [Measure.map_apply hmeas (measurableSet_singleton _)]
  conv_rhs => rw [← Set.singleton_prod_singleton, Measure.prod_prod, Measure.pi_singleton]
  simp_rw [Measure.pi_singleton]
  rw [← prod_pi_poisson_classCount_eq h r s d x]
  congr 1
  ext ωM
  simp [funext_iff]

omit [Fintype C] in
/-- **Counts of a single class along a Poisson clock.** Under the hypotheses of
`TauCeti.Probability.prod_pi_poisson_classCount_eq`, the paths and clocks such that interval `i`
holds exactly `n i` steps of class `c` for every `i`, and such that the state at the end of the
grid is `x`, have mass `(∏ i, Po(p c * (r * s i)) {n i}) * π {x}`. For a probability measure `π`
and the class `c` of departures from a queue, these are independent Poisson departure counts,
independent of the final state. -/
theorem prod_pi_poisson_classCount_eq_of_class [Finite C] [IsFiniteMeasure π] {p : C → ℝ≥0}
    (h : IsReversedOutput π K mark fun c ↦ p c) (r : ℝ≥0) {m : ℕ} (s : Fin m → ℝ≥0) (c : C)
    (n : Fin m → ℕ) (x : S) :
    ((markovChainLaw π K).prod (Measure.pi fun i ↦ poissonMeasure (r * s i)))
        {ωM | (∀ i, classCount mark ωM.1 (∑ l ∈ Iio i, ωM.2 l) (∑ l ∈ Iic i, ωM.2 l) c = n i) ∧
          ωM.1 (∑ i, ωM.2 i) = x} =
      (∏ i, poissonMeasure (p c * (r * s i)) {n i}) * π {x} := by
  have := Fintype.ofFinite C
  have hset : {ωM : (ℕ → S) × (Fin m → ℕ) | (∀ i, classCount mark ωM.1 (∑ l ∈ Iio i, ωM.2 l)
        (∑ l ∈ Iic i, ωM.2 l) c = n i) ∧ ωM.1 (∑ i, ωM.2 i) = x} =
      (fun ωM : (ℕ → S) × (Fin m → ℕ) ↦ ((fun i c ↦ classCount mark ωM.1 (∑ l ∈ Iio i, ωM.2 l)
          (∑ l ∈ Iic i, ωM.2 l) c), ωM.1 (∑ i, ωM.2 i))) ⁻¹'
        (Set.univ.pi (fun i ↦ (fun e : C → ℕ ↦ e c) ⁻¹' {n i}) ×ˢ {x}) := by
    ext ωM
    simp
  have hA : MeasurableSet
      (Set.univ.pi (fun i ↦ (fun e : C → ℕ ↦ e c) ⁻¹' {n i}) ×ˢ ({x} : Set S)) :=
    (Set.to_countable _).measurableSet
  rw [hset, ← Measure.map_apply_of_aemeasurable ?_ hA, map_prod_pi_poisson_classCount h r s,
    Measure.prod_prod, Measure.pi_pi]
  · congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    exact (measurePreserving_eval _ c).measure_preimage
      (measurableSet_singleton _).nullMeasurableSet
  · exact (measurable_classCounts_final mark).aemeasurable

end TauCeti.Probability
