/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.ReversedOutput
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Probability.Distributions.Poisson.Basic
import TauCeti.Data.Nat.Choose.Multinomial
import TauCeti.Probability.Distributions.Multinomial.Poisson

/-!
# Class counts and the output theorem along a Poisson clock

Let `mark : S → S → C` sort the steps of a path into finitely many classes: step `k` of `ω` has
class `mark (ω k) (ω (k + 1))`. The number of steps of class `c` among the steps `a, …, b - 1` is
`classCount mark ω a b c`.

Under the reversed output condition `IsReversedOutput π K mark p`, the discrete output theorem
says that the classes of the steps of the chain started from `π` are independent with law `p` and
independent of the current state. Grouping consecutive steps into blocks of fixed lengths `D i`,
the class counts in the blocks are therefore independent multinomial vectors, independent of the
state at the end (`markovChainLaw_classCount_eq`).

The continuous-time chain along a grid of `m` consecutive intervals of lengths `s i` is the chain
run at the ticks of an independent Poisson clock of rate `r`: the numbers of ticks in the
intervals are independent Poisson counts with means `r * s i`, and the steps in interval `i` are
those with index in `[M 0 + ⋯ + M (i - 1), M 0 + ⋯ + M i)`. Allocating a Poisson number of steps
among the classes with multinomial weights gives independent Poisson counts, so the class counts
in the intervals are independent Poisson variables with means `p c * (r * s i)`, independent of the
state at the end of the grid (`prod_pi_poisson_classCount_eq`). Whenever the departures of a queue
satisfy the reversed output condition, the departure counts on a finite grid are thus independent
Poisson counts, independent of the final state: Burke's theorem at the level of
finite-dimensional laws.

The Poisson counts are of all steps of the clock, self-loops included; only the class counts are
observable in continuous time.

## Main definitions

* `TauCeti.Probability.classCount mark ω a b c`: the number of `k ∈ [a, b)` with
  `mark (ω k) (ω (k + 1)) = c`.

## Main statements

* `TauCeti.Probability.markovChainLaw_classCount_eq`: under the reversed output condition, the
  class counts `d i` in consecutive blocks of lengths `D i = ∑ c, d i c` and the state `x` at the
  end have mass `(∏ i, Nat.multinomial univ (d i) * ∏ c, p c ^ d i c) * π {x}`.
* `TauCeti.Probability.prod_pi_poisson_classCount_eq`: **the output theorem along a Poisson
  clock**. The class counts `d i c` in the intervals of the grid and the state `x` at the end have
  probability `(∏ i, ∏ c, Po(p c * (r * s i)) {d i c}) * π {x}`.
* `TauCeti.Probability.map_prod_pi_poisson_classCount`: the same as an identity of laws: the class
  counts and the final state have the law `(Measure.pi fun i ↦ Measure.pi fun c ↦ Po(…)).prod π`.
* `TauCeti.Probability.prod_pi_poisson_classCount_eq_of_class`: the counts of a single class `c` in
  the intervals are independent Poisson counts with means `p c * (r * s i)`, independent of the
  final state.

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

/-- Every step has exactly one class, so the class counts over `[a, b)` add up to `b - a`. -/
theorem sum_classCount [Fintype C] (mark : S → S → C) (ω : ℕ → S) (a b : ℕ) :
    ∑ c, classCount mark ω a b c = b - a := by
  simp only [classCount_def]
  rw [← card_eq_sum_card_fiberwise fun k _ ↦ mem_univ (mark (ω k) (ω (k + 1))), Nat.card_Ico]

/-- The class counts over `[a, a + n)` are counts over the `n` steps `a + j`, `j : Fin n`. -/
theorem classCount_add_eq_card (mark : S → S → C) (ω : ℕ → S) (a n : ℕ) (c : C) :
    classCount mark ω a (a + n) c =
      #{j : Fin n | mark (ω (a + j)) (ω (a + j + 1)) = c} := by
  rw [classCount_def]
  symm
  refine card_bij (fun j _ ↦ a + (j : ℕ)) ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    simp only [mem_filter, mem_Ico]
    exact ⟨⟨Nat.le_add_right a j, Nat.add_lt_add_left j.isLt a⟩, hj⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (Nat.add_left_cancel h)
  · intro k hk
    simp only [mem_filter, mem_Ico] at hk
    refine ⟨⟨k - a, by omega⟩, ?_, by simp only; omega⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [Nat.add_sub_cancel' hk.1.1]
    exact hk.2

end ClassCount

/-- The sum over `Iic i` adds the last term to the sum over `Iio i`. -/
private theorem sum_Iic_eq_sum_Iio_add {m : ℕ} (f : Fin m → ℕ) (i : Fin m) :
    ∑ l ∈ Iic i, f l = ∑ l ∈ Iio i, f l + f i := by
  rw [Iic_eq_cons_Iio, sum_cons, add_comm]

/-- The first index of block `i` in `finSigmaFinEquiv` is the total length of the earlier
blocks. -/
private theorem coe_finSigmaFinEquiv_mk {m : ℕ} (D : Fin m → ℕ) (i : Fin m) (j : Fin (D i)) :
    (finSigmaFinEquiv (⟨i, j⟩ : (i : Fin m) × Fin (D i)) : ℕ) = ∑ l ∈ Iio i, D l + j := by
  rw [finSigmaFinEquiv_apply]
  congr 1
  refine sum_bij (fun l _ ↦ Fin.castLE i.isLt.le l) ?_ ?_ ?_ ?_
  · intro l _
    simp [Fin.lt_def]
  · intro l₁ _ l₂ _ h
    exact Fin.castLE_injective _ h
  · intro l hl
    simp only [mem_Iio, Fin.lt_def] at hl
    exact ⟨⟨l, hl⟩, mem_univ _, Fin.ext rfl⟩
  · intro l _
    rfl

variable [DecidableEq C] [Fintype C]

/-- Splitting a word of length `∑ i, D i` into consecutive blocks of lengths `D i`, the words whose
`i`-th block contains each class `c` exactly `d i c` times have total weight
`∏ i, Nat.multinomial univ (d i) * ∏ c, p c ^ d i c`, provided that `∑ c, d i c = D i`. -/
private theorem sum_filter_blocks_prod_eq {m : ℕ} (D : Fin m → ℕ) (d : Fin m → C → ℕ)
    (hd : ∀ i, ∑ c, d i c = D i) (p : C → ℝ≥0∞) :
    ∑ w : Fin (∑ i, D i) → C with ∀ i c, #{j : Fin (D i) | w (finSigmaFinEquiv ⟨i, j⟩) = c} =
        d i c, ∏ k, p (w k) =
      ∏ i, (Nat.multinomial univ (d i) : ℝ≥0∞) * ∏ c, p c ^ d i c := by
  -- Reindex the words as families of blocks, then factor the sum over the blocks.
  let Φ : (Fin (∑ i, D i) → C) ≃ ((i : Fin m) → Fin (D i) → C) :=
    (finSigmaFinEquiv.symm.arrowCongr (Equiv.refl C)).trans (Equiv.piCurry fun _ _ ↦ C)
  have hΦ (w : Fin (∑ i, D i) → C) (i : Fin m) (j : Fin (D i)) :
      Φ w i j = w (finSigmaFinEquiv ⟨i, j⟩) := by
    simp [Φ, Sigma.curry]
  rw [sum_equiv Φ (t := Fintype.piFinset fun i ↦
      ({v : Fin (D i) → C | ∀ c, #{j | v j = c} = d i c} : Finset _))
      (g := fun u ↦ ∏ i, ∏ j, p (u i j)),
    ← prod_univ_sum (fun i ↦ ({v : Fin (D i) → C | ∀ c, #{j | v j = c} = d i c} : Finset _))
      fun _ v ↦ ∏ j, p (v j)]
  · refine prod_congr rfl fun i _ ↦ ?_
    simp only [sum_filter_card_filter_prod_eq, hd i, ↓reduceIte]
  · intro w
    simp [Fintype.mem_piFinset, hΦ]
  · intro w _
    rw [← finSigmaFinEquiv.prod_comp, Fintype.prod_sigma]
    simp [hΦ]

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
    simp only [Set.mem_ofPred_eq, mem_filter, mem_univ, true_and, sum_Iic_eq_sum_Iio_add,
      classCount_add_eq_card, coe_finSigmaFinEquiv_mk]
  rw [hset, markovChainLaw_marks_mem_eq h, sum_filter_blocks_prod_eq D d hd]

/-- **The output theorem along a Poisson clock.** Let `π` be a finite measure satisfying the
reversed output condition for the Markov kernel `K` with class weights `p`. Run the chain started
from `π` at the ticks of an independent Poisson clock of rate `r`, observed on `m` consecutive
intervals of lengths `s 0, …, s (m - 1)`: the numbers `M i` of ticks in the intervals are
independent Poisson counts with means `r * s i`, and interval `i` holds the steps with index in
`[∑ l < i, M l, ∑ l ≤ i, M l)`. Then the probability that interval `i` holds exactly `d i c`
steps of class `c`, for all `i` and `c`, and that the state at the end of the grid is `x`, is
`(∏ i, ∏ c, Po(p c * (r * s i)) {d i c}) * π {x}`. For a probability measure `π`, the class counts
in the intervals are independent Poisson variables with means `p c * (r * s i)`, independent of the
final state. -/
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
        simp only [← hc i, sum_classCount, sum_Iic_eq_sum_Iio_add]
        omega
      exact ⟨⟨hc, hx⟩, rfl⟩
    · rintro ⟨⟨hc, hx⟩, rfl⟩
      exact ⟨hc, hx⟩
  rw [hset, Measure.prod_prod, markovChainLaw_classCount_eq h D d (fun _ ↦ rfl) x,
    Measure.pi_singleton]
  rcases eq_zero_or_neZero π with rfl | hπ
  · simp
  -- The class weights form a probability vector.
  have hp : ∑ c, p c = 1 := by
    have := h.tsum_eq_one
    rw [tsum_fintype] at this
    exact_mod_cast this
  let q : StdSimplex ℝ≥0 C :=
    ⟨Finsupp.equivFunOnFinite.symm p, fun _ ↦ zero_le, by
      rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
      simpa using hp⟩
  have hq : q.weights = p := funext fun _ ↦ rfl
  -- Allocating the Poisson number `D i` of steps of interval `i` among the classes.
  have key (i : Fin m) :
      poissonMeasure (r * s i) {D i} *
          ((Nat.multinomial univ (d i) : ℝ≥0∞) * ∏ c, (p c : ℝ≥0∞) ^ d i c) =
        ∏ c, poissonMeasure (p c * (r * s i)) {d i c} := by
    have := congrArg (· {d i}) (restrict_pi_poissonMeasure_mul_weights (r * s i) q (D i))
    have hDi : ∑ c, d i c = D i := rfl
    simp only [Measure.restrict_apply (measurableSet_singleton _), smul_apply,
      smul_eq_mul, multinomialMeasure_singleton, multinomialWeight_def, hq, hDi,
      ↓reduceIte] at this
    rw [Set.singleton_inter_of_mem (by exact hDi), Measure.pi_singleton] at this
    rw [← this]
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
private theorem measurable_classCounts_final {m : ℕ} (mark : S → S → C) :
    Measurable fun ωM : (ℕ → S) × (Fin m → ℕ) ↦
      ((fun i c ↦ classCount mark ωM.1 (∑ l ∈ Iio i, ωM.2 l) (∑ l ∈ Iic i, ωM.2 l) c),
        ωM.1 (∑ i, ωM.2 i)) := by
  refine measurable_from_prod_countable_left fun M ↦ ?_
  dsimp only
  exact (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun c ↦
    measurable_classCount mark _ _ c).prodMk (measurable_pi_apply _)

/-- **The output theorem along a Poisson clock, as an identity of laws.** Under the hypotheses of
`TauCeti.Probability.prod_pi_poisson_classCount_eq`, the joint law of the class counts in the
intervals of the grid and of the state at the end is the product of independent Poisson laws with
means `p c * (r * s i)` and of `π`. -/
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
`TauCeti.Probability.prod_pi_poisson_classCount_eq`, the probability that interval `i` holds exactly
`n i` steps of class `c` for every `i`, and that the state at the end of the grid is `x`, is
`(∏ i, Po(p c * (r * s i)) {n i}) * π {x}`. When `c` is the class of departures from a queue, these
are independent Poisson departure counts, independent of the final state. -/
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
