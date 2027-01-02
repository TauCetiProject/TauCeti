/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Approximation.Poisson.Birthday
import TauCeti.Analysis.SpecialFunctions.Exp.DecimalBounds
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Approximation.Poisson.LeCam
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Pi

/-!
# Checks for the Poisson approximation in the birthday problem

The bound of `TauCeti.Probability.tvDist_birthday_le` on the distance between the law of the
number `W` of pairs of people sharing a birthday and the Poisson law with the same mean
`λ = n (n - 1) / (2 d)` is compared with the distance itself for two and for three people, and in
degenerate cases.

* For two people and any number `d ≥ 1` of days, `W` is the indicator that the two birthdays
  agree, a Bernoulli variable with mean `λ = 1 / d`. Its distance from `Po(1 / d)` is
  `2 (1 - e^(-1/d)) / d`, which is the bound, since `4 n - 7 = 1`. So the bound is attained for
  every `d`: for `d = 1` both sides are `2 (1 - e^(-1)) = 1.2642`, and for `d = 2` both are
  `1 - e^(-1/2) = 0.3935`.
* For three people and two days, either all three share a birthday, with probability `1/4`, and
  `W = 3`, or exactly two of them do, and `W = 1`. Here `λ = 3/2`, the distance is
  `2 - (33/8) e^(-3/2) = 1.0796` and the bound is `5 (1 - e^(-3/2)) = 3.8843`.
* For at most one person there is no pair, and both sides are `0`.
* The hypothesis `d ≥ 1` is needed. Without days there are no birthdays to assign to `n ≥ 1` people,
  the uniform law is the zero measure, and its image is at distance `1` from `Po(0)`, while the
  right side of the bound is `0`.

The neighbourhood of a pair of people contains the other pairs that it meets, although two such
pairs share birthdays independently. This is needed because, for `d ≥ 2`, the indicators of the
three pairs among three people are pairwise independent but not independent: when two of them are
`1`, so is the third.

## Main statements

* `TauCeti.Examples.PoissonBirthday.map_card_birthday_fin_two`: the law of `W` for two people.
* `TauCeti.Examples.PoissonBirthday.tvDist_birthday_fin_two`: its distance from `Po(1 / d)`.
* `TauCeti.Examples.PoissonBirthday.measureReal_map_card_birthday_fin_three_fin_two_singleton`:
  the law of `W` for three people and two days.
* `TauCeti.Examples.PoissonBirthday.tvDist_birthday_fin_three_fin_two`: its distance from
  `Po(3/2)`, in closed form, and
  `TauCeti.Examples.PoissonBirthday.abs_tvDist_birthday_fin_three_fin_two_sub_lt`: its decimal
  value.
* `TauCeti.Examples.PoissonBirthday.tvDist_birthday_of_subsingleton` and
  `TauCeti.Examples.PoissonBirthday.tvDist_birthday_of_isEmpty`: the distance for at most one
  person, and for a nonempty set of people without days.
* `TauCeti.Examples.PoissonBirthday.pairwise_indepSet_eq_apply_add_one` and
  `TauCeti.Examples.PoissonBirthday.not_iIndepSet_eq_apply_add_one`: for three people, the events
  that two of them share a birthday are pairwise independent, and not independent for `d ≥ 2`.

## References

* Richard Arratia, Larry Goldstein and Louis Gordon, *Two moments suffice for Poisson
  approximations: the Chen-Stein method*, Annals of Probability 17 (1989), 9-25, Example 2.
-/

public section

open MeasureTheory ProbabilityTheory Finset Function TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.PoissonBirthday

/-! ### Two people -/

section TwoPeople

/-- For two people, the number of pairs `i < j` sharing a birthday is the indicator that the two
birthdays agree. -/
private theorem card_birthday_fin_two_eq_indicator {β : Type*} [DecidableEq β] (f : Fin 2 → β) :
    #{q : Fin 2 × Fin 2 | q.1 < q.2 ∧ f q.1 = f q.2} =
      {f : Fin 2 → β | f 0 = f 1}.indicator 1 f := by
  by_cases h : f 0 = f 1
  · rw [Set.indicator_of_mem (by exact h), Pi.one_apply, card_eq_one]
    refine ⟨(0, 1), ?_⟩
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [h]
  · rw [Set.indicator_of_notMem (by exact h), card_eq_zero, filter_eq_empty_iff]
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j <;> simp [h, Ne.symm h]

variable {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β] [MeasurableSpace β]
  [MeasurableSingletonClass β]

/-- For two people and `d` days, the number of pairs sharing a birthday is a Bernoulli variable
with mean `1 / d`. -/
theorem map_card_birthday_fin_two {p : unitInterval} (hp : (p : ℝ) = (Fintype.card β : ℝ)⁻¹) :
    (uniformOn (Set.univ : Set (Fin 2 → β))).map
        (fun f ↦ #{q : Fin 2 × Fin 2 | q.1 < q.2 ∧ f q.1 = f q.2}) =
      bernoulliMeasure (1 : ℕ) 0 p := by
  simp_rw [card_birthday_fin_two_eq_indicator]
  exact (hasLaw_indicator_one_setOf_apply_eq_apply (by decide) hp).map_eq

/-- **The bound is attained for two people.** For two people and `d` days the number of pairs
sharing a birthday has mean `λ = 1 / d`, and its law is at distance `2 (1 - e^(-1/d)) / d` from
`Po(1 / d)`. This is the bound `2 (1 - e^(-λ)) (4 n - 7) / d` of
`TauCeti.Probability.tvDist_birthday_le` at `n = 2`. -/
theorem tvDist_birthday_fin_two :
    tvDist ((uniformOn (Set.univ : Set (Fin 2 → β))).map
        fun f ↦ #{q : Fin 2 × Fin 2 | q.1 < q.2 ∧ f q.1 = f q.2})
      (poissonMeasure (Fintype.card β : ℝ≥0)⁻¹) =
      2 * (1 - Real.exp (-(Fintype.card β : ℝ)⁻¹)) / Fintype.card β := by
  set p : unitInterval := ⟨(Fintype.card β : ℝ)⁻¹, by positivity, Nat.cast_inv_le_one _⟩
  have hr : (Fintype.card β : ℝ≥0)⁻¹ = unitInterval.toNNReal p := NNReal.eq (by simp [p])
  rw [map_card_birthday_fin_two (p := p) rfl, hr, tvDist_bernoulliMeasure_poissonMeasure]
  simp only [p]
  ring

/-- For two people, the bound of `TauCeti.Probability.tvDist_birthday_le` is an equality. -/
example :
    tvDist ((uniformOn (Set.univ : Set (Fin 2 → β))).map
        fun f ↦ #{q : Fin 2 × Fin 2 | q.1 < q.2 ∧ f q.1 = f q.2})
      (poissonMeasure ((Fintype.card (Fin 2)).choose 2 / Fintype.card β : ℝ≥0)) =
      2 * (1 - Real.exp (-(((Fintype.card (Fin 2)).choose 2 / Fintype.card β : ℝ≥0) : ℝ))) *
        (4 * Fintype.card (Fin 2) - 7) / Fintype.card β := by
  have h := tvDist_birthday_fin_two (β := β)
  simp only [Fintype.card_fin, Nat.choose_self, Nat.cast_one, one_div] at h ⊢
  rw [h]
  push_cast
  ring

end TwoPeople

/-! ### Three people and two days -/

/-- For three people and two days, the number of pairs sharing a birthday takes the value `1` with
probability `3/4` and the value `3` with probability `1/4`. -/
theorem measureReal_map_card_birthday_fin_three_fin_two_singleton (k : ℕ) :
    ((uniformOn (Set.univ : Set (Fin 3 → Fin 2))).map
        fun f ↦ #{q : Fin 3 × Fin 3 | q.1 < q.2 ∧ f q.1 = f q.2}).real {k} =
      (if k = 1 then 3 / 4 else 0) + (if k = 3 then 1 / 4 else 0) := by
  rw [← coe_univ, measureReal_map_uniformOn_finset_apply _ _ (measurableSet_singleton k)]
  simp only [Set.mem_singleton_iff, card_univ]
  have hval : ∀ f : Fin 3 → Fin 2,
      #{q : Fin 3 × Fin 3 | q.1 < q.2 ∧ f q.1 = f q.2} = 1 ∨
        #{q : Fin 3 × Fin 3 | q.1 < q.2 ∧ f q.1 = f q.2} = 3 := by
    decide
  by_cases h1 : k = 1
  · subst h1
    have hc : #{f : Fin 3 → Fin 2 | #{q : Fin 3 × Fin 3 | q.1 < q.2 ∧ f q.1 = f q.2} = 1} = 6 := by
      decide
    simp only [hc, Fintype.card_pi, Fintype.card_fin, prod_const, card_univ]
    norm_num
  by_cases h3 : k = 3
  · subst h3
    have hc : #{f : Fin 3 → Fin 2 | #{q : Fin 3 × Fin 3 | q.1 < q.2 ∧ f q.1 = f q.2} = 3} = 2 := by
      decide
    simp only [hc, Fintype.card_pi, Fintype.card_fin, prod_const, card_univ]
    norm_num
  have hc : #{f : Fin 3 → Fin 2 | #{q : Fin 3 × Fin 3 | q.1 < q.2 ∧ f q.1 = f q.2} = k} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro f - hf
    rcases hval f with h | h <;> omega
  simp [hc, h1, h3]

/-- For three people and two days the mean number of pairs sharing a birthday is `λ = 3/2`, and the
law of that number is at distance `2 - (33/8) e^(-3/2)` from `Po(3/2)`. -/
theorem tvDist_birthday_fin_three_fin_two :
    tvDist ((uniformOn (Set.univ : Set (Fin 3 → Fin 2))).map
        fun f ↦ #{q : Fin 3 × Fin 3 | q.1 < q.2 ∧ f q.1 = f q.2}) (poissonMeasure (3 / 2)) =
      2 - 33 / 8 * Real.exp (-(3 / 2)) := by
  have hP (k : ℕ) : (poissonMeasure (3 / 2)).real {k} =
      Real.exp (-(3 / 2)) * (3 / 2) ^ k / k.factorial := by
    rw [poissonMeasure_real_singleton]
    norm_num
  obtain ⟨hlo, hhi⟩ := abs_lt.1 Real.abs_exp_neg_three_div_two_sub_lt
  -- the count has the larger mass exactly at `1` and `3`
  rw [tvDist_eq_two_mul_sum_measureReal_sub_of_forall_singleton_le (by simp) (s := {1, 3}) ?_ ?_]
  · simp only [measureReal_map_card_birthday_fin_three_fin_two_singleton, hP]
    norm_num [Nat.factorial]
    ring
  · intro x hx
    fin_cases hx <;>
    rw [measureReal_map_card_birthday_fin_three_fin_two_singleton, hP] <;>
    norm_num [Nat.factorial] at hlo hhi ⊢ <;> linarith
  · intro x hx
    simp only [mem_insert, mem_singleton, not_or] at hx
    rw [measureReal_map_card_birthday_fin_three_fin_two_singleton]
    simp only [hx.1, hx.2, ite_false, add_zero]
    exact measureReal_nonneg

/-- The distance `2 - (33/8) e^(-3/2)` for three people and two days is `1.0796`, to within
`10⁻⁴`. -/
theorem abs_tvDist_birthday_fin_three_fin_two_sub_lt :
    |tvDist ((uniformOn (Set.univ : Set (Fin 3 → Fin 2))).map
        fun f ↦ #{q : Fin 3 × Fin 3 | q.1 < q.2 ∧ f q.1 = f q.2}) (poissonMeasure (3 / 2)) -
      1.0796| < 1e-4 := by
  rw [tvDist_birthday_fin_three_fin_two]
  obtain ⟨hlo, hhi⟩ := abs_lt.1 Real.abs_exp_neg_three_div_two_sub_lt
  rw [abs_lt]
  constructor <;> linarith

/-- For three people and two days, the bound of `TauCeti.Probability.tvDist_birthday_le`, with
`λ = 3/2`, is `5 (1 - e^(-3/2))`, which is `3.8843` to within `10⁻⁴`. -/
example :
    |2 * (1 - Real.exp (-(((Fintype.card (Fin 3)).choose 2 / Fintype.card (Fin 2) : ℝ≥0) : ℝ))) *
        (4 * Fintype.card (Fin 3) - 7) / Fintype.card (Fin 2) - 3.8843| < 1e-4 := by
  have hlam : (((Fintype.card (Fin 3)).choose 2 / Fintype.card (Fin 2) : ℝ≥0) : ℝ) = 3 / 2 := by
    simp
  obtain ⟨hlo, hhi⟩ := abs_lt.1 Real.abs_exp_neg_three_div_two_sub_lt
  rw [hlam, abs_lt]
  simp only [Fintype.card_fin]
  norm_num
  constructor <;> linarith

/-! ### Degenerate cases -/

section Degenerate

variable {α β : Type*} [Fintype α] [LinearOrder α] [Fintype β] [DecidableEq β] [MeasurableSpace β]

/-- For at most one person there is no pair: the number of pairs sharing a birthday is `0`, and its
law is `Po(0)`. -/
theorem tvDist_birthday_of_subsingleton [Subsingleton α] [Nonempty β] :
    tvDist ((uniformOn (Set.univ : Set (α → β))).map
        fun f ↦ #{q : α × α | q.1 < q.2 ∧ f q.1 = f q.2})
      (poissonMeasure ((Fintype.card α).choose 2 / Fintype.card β : ℝ≥0)) = 0 := by
  have hW (f : α → β) : #{q : α × α | q.1 < q.2 ∧ f q.1 = f q.2} = 0 := by simp
  have hc : (Fintype.card α).choose 2 = 0 :=
    Nat.choose_eq_zero_of_lt (Fintype.card_le_one_iff_subsingleton.2 ‹_› |>.trans_lt one_lt_two)
  have := isProbabilityMeasure_uniformOn' (Set.finite_univ (α := α → β)) Set.univ_nonempty .univ
  simp [hW, hc]

omit [LinearOrder α] [DecidableEq β] [MeasurableSpace β] in
/-- For at most one person, the bound of `TauCeti.Probability.tvDist_birthday_le` is `0`. -/
example [Subsingleton α] :
    2 * (1 - Real.exp (-(((Fintype.card α).choose 2 / Fintype.card β : ℝ≥0) : ℝ))) *
      (4 * Fintype.card α - 7) / Fintype.card β = 0 := by
  have hc : (Fintype.card α).choose 2 = 0 :=
    Nat.choose_eq_zero_of_lt (Fintype.card_le_one_iff_subsingleton.2 ‹_› |>.trans_lt one_lt_two)
  simp [hc]

/-- **At least one day is needed.** Without days, the uniform law on the birthdays of a nonempty set
of people is the zero measure, and its image is at distance `1` from `Po(0)`. -/
theorem tvDist_birthday_of_isEmpty [Nonempty α] [IsEmpty β] :
    tvDist ((uniformOn (Set.univ : Set (α → β))).map
        fun f ↦ #{q : α × α | q.1 < q.2 ∧ f q.1 = f q.2})
      (poissonMeasure ((Fintype.card α).choose 2 / Fintype.card β : ℝ≥0)) = 1 := by
  rw [Set.univ_eq_empty_iff.2 inferInstance, uniformOn_empty_meas, Measure.map_zero,
    tvDist_zero_left, probReal_univ]

omit [LinearOrder α] [DecidableEq β] [MeasurableSpace β] in
/-- Without days, the right side of `TauCeti.Probability.tvDist_birthday_le` is `0`. -/
example [IsEmpty β] :
    2 * (1 - Real.exp (-(((Fintype.card α).choose 2 / Fintype.card β : ℝ≥0) : ℝ))) *
      (4 * Fintype.card α - 7) / Fintype.card β = 0 := by
  simp

end Degenerate

/-! ### Pairwise independence -/

section PairwiseIndependence

variable {β : Type*}

/-- For three people, two distinct events among those that `i` and `i + 1` share a birthday occur
together exactly when all three people share a birthday. -/
private theorem setOf_eq_apply_add_one_inter {i j : Fin 3} (hij : i ≠ j) :
    {f : Fin 3 → β | f i = f (i + 1)} ∩ {f | f j = f (j + 1)} =
      {f | IsConstOn f (univ : Finset (Fin 3))} := by
  ext f
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isConstOn_iff, coe_univ, Set.mem_univ,
    forall_const, Fin.forall_fin_succ]
  fin_cases i <;> fin_cases j <;> simp_all <;> grind

variable [MeasurableSpace β] [MeasurableSingletonClass β]

/-- For three people and `d` days, two given people share a birthday with probability `d⁻¹`. -/
private theorem measureReal_eq_apply_add_one [Fintype β] [Nonempty β] (i : Fin 3) :
    (uniformOn (Set.univ : Set (Fin 3 → β))).real {f | f i = f (i + 1)} =
      (Fintype.card β : ℝ)⁻¹ := by
  have h := uniformOn_univ_real_setOf_isConstOn (Ω := β) ({i, i + 1} : Finset (Fin 3))
  simpa only [card_pair (show i ≠ i + 1 by fin_cases i <;> decide), Nat.add_one_sub_one, pow_one,
    coe_pair, isConstOn_pair] using h

/-- For three people, the events that the people `i` and `i + 1` share a birthday are pairwise
independent. -/
theorem pairwise_indepSet_eq_apply_add_one :
    Pairwise fun i j : Fin 3 ↦ IndepSet {f : Fin 3 → β | f i = f (i + 1)}
      {f | f j = f (j + 1)} (uniformOn Set.univ) := by
  intro i j hij
  -- the uniform law on an infinite or empty type is the zero measure
  by_cases h0 : uniformOn (Set.univ : Set (Fin 3 → β)) = 0
  · simp [h0, IndepSet]
  obtain ⟨hfin, hne⟩ := not_or.1 ((uniformOn_eq_zero' .univ).not.1 h0)
  have : Finite (Fin 3 → β) := Set.finite_univ_iff.1 (Set.not_infinite.1 hfin)
  have : Nonempty β := (Set.ne_empty_iff_nonempty.1 hne).nonempty.map (· 0)
  have : Finite β := .of_injective (Function.const (Fin 3)) const_injective
  have := Fintype.ofFinite β
  refine (indepSet_iff_measure_inter_eq_mul .of_discrete .of_discrete _).2 ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, ← measureReal_def, setOf_eq_apply_add_one_inter hij,
    uniformOn_univ_real_setOf_isConstOn, measureReal_eq_apply_add_one,
    measureReal_eq_apply_add_one, card_univ, Fintype.card_fin, pow_two]

/-- For three people and at least two days, the events that the people `i` and `i + 1` share a
birthday are not independent, since the third occurs whenever the other two do. -/
theorem not_iIndepSet_eq_apply_add_one [Nontrivial β] :
    ¬ iIndepSet (fun i : Fin 3 ↦ {f : Fin 3 → β | f i = f (i + 1)}) (uniformOn Set.univ) := by
  intro h
  -- independence of the empty subfamily says that the uniform law is a probability measure
  have h1 : uniformOn (Set.univ : Set (Fin 3 → β)) Set.univ = 1 := by simpa using h.meas_biInter ∅
  have : Finite (Fin 3 → β) := by
    refine Set.finite_univ_iff.1 (Set.not_infinite.1 fun hinf ↦ ?_)
    simp [(uniformOn_eq_zero' .univ).2 (.inl hinf)] at h1
  have : Finite β := .of_injective (Function.const (Fin 3)) const_injective
  have := Fintype.ofFinite β
  have hall := congrArg ENNReal.toReal (h.meas_biInter univ)
  have hinter : (⋂ i ∈ (univ : Finset (Fin 3)), {f : Fin 3 → β | f i = f (i + 1)}) =
      {f | IsConstOn f (univ : Finset (Fin 3))} := by
    rw [← setOf_eq_apply_add_one_inter (show (0 : Fin 3) ≠ 1 by decide)]
    ext f
    simp only [mem_univ, Set.iInter_true, Set.mem_iInter, Fin.forall_fin_succ]
    simp
    grind
  rw [hinter, ENNReal.toReal_prod, ← measureReal_def, uniformOn_univ_real_setOf_isConstOn] at hall
  simp only [← measureReal_def, measureReal_eq_apply_add_one, prod_const, card_univ,
    Fintype.card_fin] at hall
  have hd : (1 : ℝ) < Fintype.card β := Nat.one_lt_cast.2 Fintype.one_lt_card
  exact (pow_lt_pow_right_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hd)
    (by norm_num : 3 - 1 < 3)).ne' hall

end PairwiseIndependence

end TauCeti.Examples.PoissonBirthday
