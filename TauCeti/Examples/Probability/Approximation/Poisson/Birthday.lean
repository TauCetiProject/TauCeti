/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Approximation.Poisson.Birthday
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Approximation.Poisson.LeCam
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Pi

/-!
# Checks for the Poisson approximation in the birthday problem

The bound of `TauCeti.Probability.tvDist_birthday_le` on the distance between the law of the
number `W` of pairs of people sharing a birthday and the Poisson law with the same mean
`λ = n (n - 1) / (2 d)` is compared with the distance itself for two and for three people.

* For two people and any number `d ≥ 1` of days, `W` is the indicator that the two birthdays
  agree, a Bernoulli variable with mean `λ = 1 / d`. Its distance from `Po(1 / d)` is
  `2 (1 - e^(-1/d)) / d`, which is the bound, since `4 n - 7 = 1`. So the bound is attained for
  every `d`: for `d = 1` both sides are `2 (1 - e^(-1)) = 1.2642`, and for `d = 2` both are
  `1 - e^(-1/2) = 0.3935`.
* For three people and two days, either all three share a birthday, with probability `1/4`, and
  `W = 3`, or exactly two of them do, and `W = 1`. Here `λ = 3/2`, the distance is
  `2 - (33/8) e^(-3/2) = 1.0796` and the bound is `5 (1 - e^(-3/2)) = 3.8843`.

## Main statements

* `TauCeti.Examples.PoissonBirthday.map_card_fin_two`: the law of `W` for two people.
* `TauCeti.Examples.PoissonBirthday.tvDist_fin_two`: its distance from `Po(1 / d)`.
* `TauCeti.Examples.PoissonBirthday.measureReal_map_card_fin_three_fin_two_singleton`: the law of
  `W` for three people and two days.
* `TauCeti.Examples.PoissonBirthday.tvDist_fin_three_fin_two`: its distance from `Po(3/2)`, in
  closed form, and `TauCeti.Examples.PoissonBirthday.abs_tvDist_fin_three_fin_two_sub_lt`: its
  decimal value.

## References

* Richard Arratia, Larry Goldstein and Louis Gordon, *Two moments suffice for Poisson
  approximations: the Chen-Stein method*, Annals of Probability 17 (1989), 9-25, Example 2.
-/

public section

open MeasureTheory ProbabilityTheory Finset TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.PoissonBirthday

/-! ### Two people -/

section TwoPeople

/-- For two people, the number of pairs `i < j` sharing a birthday is the indicator that the two
birthdays agree. -/
theorem card_fin_two_eq_indicator {β : Type*} [DecidableEq β] (f : Fin 2 → β) :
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

omit [DecidableEq β] [MeasurableSpace β] [MeasurableSingletonClass β] in
/-- The probability `1 / d` that two people share a birthday, as a point of `[0, 1]`. -/
private theorem inv_card_mem_unitInterval : (Fintype.card β : ℝ)⁻¹ ∈ unitInterval :=
  ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)⟩

/-- For two people and `d` days, the number of pairs sharing a birthday is a Bernoulli variable
with mean `1 / d`. -/
theorem map_card_fin_two {p : unitInterval} (hp : (p : ℝ) = (Fintype.card β : ℝ)⁻¹) :
    (uniformOn (Set.univ : Set (Fin 2 → β))).map
        (fun f ↦ #{q : Fin 2 × Fin 2 | q.1 < q.2 ∧ f q.1 = f q.2}) =
      bernoulliMeasure (1 : ℕ) 0 p := by
  have hU : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin 2 → β))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hprob : (uniformOn (Set.univ : Set (Fin 2 → β))).real {f | f 0 = f 1} =
      (Fintype.card β : ℝ)⁻¹ := by
    have h := uniformOn_univ_real_setOf_isConstOn (Ω := β) ({0, 1} : Finset (Fin 2))
    simpa [Function.isConstOn_pair] using h
  simp_rw [card_fin_two_eq_indicator]
  rw [(hasLaw_indicator_one_bernoulliMeasure (M := ℕ)
    (MeasurableSet.of_discrete).nullMeasurableSet).map_eq]
  exact congrArg _ (Subtype.ext (hprob.trans hp.symm))

/-- **The bound is attained for two people.** For two people and `d` days the number of pairs
sharing a birthday has mean `λ = 1 / d`, and its law is at distance `2 (1 - e^(-1/d)) / d` from
`Po(1 / d)`. This is the bound `2 (1 - e^(-λ)) (4 n - 7) / d` of
`TauCeti.Probability.tvDist_birthday_le` at `n = 2`. -/
theorem tvDist_fin_two :
    tvDist ((uniformOn (Set.univ : Set (Fin 2 → β))).map
        fun f ↦ #{q : Fin 2 × Fin 2 | q.1 < q.2 ∧ f q.1 = f q.2})
      (poissonMeasure (Fintype.card β : ℝ≥0)⁻¹) =
      2 * (1 - Real.exp (-(Fintype.card β : ℝ)⁻¹)) / Fintype.card β := by
  set p : unitInterval := ⟨(Fintype.card β : ℝ)⁻¹, inv_card_mem_unitInterval⟩
  have hr : (Fintype.card β : ℝ≥0)⁻¹ = unitInterval.toNNReal p := NNReal.eq (by simp [p])
  rw [map_card_fin_two (p := p) rfl, hr, tvDist_bernoulliMeasure_poissonMeasure]
  simp only [p]
  ring

/-- For two people, the bound of `TauCeti.Probability.tvDist_birthday_le` is an equality. -/
example :
    tvDist ((uniformOn (Set.univ : Set (Fin 2 → β))).map
        fun f ↦ #{q : Fin 2 × Fin 2 | q.1 < q.2 ∧ f q.1 = f q.2})
      (poissonMeasure ((Fintype.card (Fin 2)).choose 2 / Fintype.card β : ℝ≥0)) =
      2 * (1 - Real.exp (-(((Fintype.card (Fin 2)).choose 2 / Fintype.card β : ℝ≥0) : ℝ))) *
        (4 * Fintype.card (Fin 2) - 7) / Fintype.card β := by
  have h := tvDist_fin_two (β := β)
  simp only [Fintype.card_fin, Nat.choose_self, Nat.cast_one, one_div] at h ⊢
  rw [h]
  push_cast
  ring

end TwoPeople

/-! ### Three people and two days -/

/-- `e^(-3/2)` to six decimal places. -/
theorem abs_exp_neg_three_div_two_sub_lt : |Real.exp (-(3 / 2)) - 0.223130| < 0.000001 := by
  have h := Real.exp_bound (x := -(3 / 4)) (by norm_num [abs_of_pos]) (n := 10) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
  rw [abs_le] at h
  have he : Real.exp (-(3 / 2)) = Real.exp (-(3 / 4)) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have h0 : 0 < Real.exp (-(3 / 4)) := Real.exp_pos _
  rw [he, abs_lt]
  constructor <;> nlinarith [h.1, h.2]

/-- For three people and two days, the number of pairs sharing a birthday takes the value `1` with
probability `3/4` and the value `3` with probability `1/4`. -/
theorem measureReal_map_card_fin_three_fin_two_singleton (k : ℕ) :
    ((uniformOn (Set.univ : Set (Fin 3 → Fin 2))).map
        fun f ↦ #{q : Fin 3 × Fin 3 | q.1 < q.2 ∧ f q.1 = f q.2}).real {k} =
      (if k = 1 then 3 / 4 else 0) + (if k = 3 then 1 / 4 else 0) := by
  have hpre : (fun f : Fin 3 → Fin 2 ↦ #{q : Fin 3 × Fin 3 | q.1 < q.2 ∧ f q.1 = f q.2}) ⁻¹' {k} =
      ↑({f : Fin 3 → Fin 2 | #{q : Fin 3 × Fin 3 | q.1 < q.2 ∧ f q.1 = f q.2} = k} :
        Finset (Fin 3 → Fin 2)) := by
    ext f
    simp
  rw [map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton k), hpre,
    uniformOn_univ_real_finset]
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
theorem tvDist_fin_three_fin_two :
    tvDist ((uniformOn (Set.univ : Set (Fin 3 → Fin 2))).map
        fun f ↦ #{q : Fin 3 × Fin 3 | q.1 < q.2 ∧ f q.1 = f q.2}) (poissonMeasure (3 / 2)) =
      2 - 33 / 8 * Real.exp (-(3 / 2)) := by
  have hP (k : ℕ) : (poissonMeasure (3 / 2)).real {k} =
      Real.exp (-(3 / 2)) * (3 / 2) ^ k / k.factorial := by
    rw [poissonMeasure_real_singleton]
    norm_num
  have hU : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin 3 → Fin 2))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  obtain ⟨hlo, hhi⟩ := abs_lt.1 abs_exp_neg_three_div_two_sub_lt
  -- the count has the larger mass exactly at `1` and `3`
  have hset : ({1, 3} : Set ℕ) = (({1, 3} : Finset ℕ) : Set ℕ) := by simp
  rw [tvDist_eq_two_mul_measureReal_sub_of_forall_singleton_le (by simp) (s := {1, 3}) ?_ ?_,
    hset, ← sum_measureReal_singleton, ← sum_measureReal_singleton]
  · simp only [measureReal_map_card_fin_three_fin_two_singleton, hP]
    norm_num [Nat.factorial]
    ring
  · rintro x (rfl | rfl) <;>
    rw [measureReal_map_card_fin_three_fin_two_singleton, hP] <;>
    norm_num [Nat.factorial] at hlo hhi ⊢ <;> linarith
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    rw [measureReal_map_card_fin_three_fin_two_singleton]
    simp only [hx.1, hx.2, ite_false, add_zero]
    exact measureReal_nonneg

/-- The distance `2 - (33/8) e^(-3/2)` for three people and two days is `1.0796`, to within
`10⁻⁴`. -/
theorem abs_tvDist_fin_three_fin_two_sub_lt :
    |tvDist ((uniformOn (Set.univ : Set (Fin 3 → Fin 2))).map
        fun f ↦ #{q : Fin 3 × Fin 3 | q.1 < q.2 ∧ f q.1 = f q.2}) (poissonMeasure (3 / 2)) -
      1.0796| < 1e-4 := by
  rw [tvDist_fin_three_fin_two]
  obtain ⟨hlo, hhi⟩ := abs_lt.1 abs_exp_neg_three_div_two_sub_lt
  rw [abs_lt]
  constructor <;> linarith

/-- For three people and two days, the bound of `TauCeti.Probability.tvDist_birthday_le`, with
`λ = 3/2`, is `5 (1 - e^(-3/2))`, which is `3.8843` to within `10⁻⁴`. -/
example :
    |2 * (1 - Real.exp (-(((Fintype.card (Fin 3)).choose 2 / Fintype.card (Fin 2) : ℝ≥0) : ℝ))) *
        (4 * Fintype.card (Fin 3) - 7) / Fintype.card (Fin 2) - 3.8843| < 1e-4 := by
  have hlam : (((Fintype.card (Fin 3)).choose 2 / Fintype.card (Fin 2) : ℝ≥0) : ℝ) = 3 / 2 := by
    simp
  obtain ⟨hlo, hhi⟩ := abs_lt.1 abs_exp_neg_three_div_two_sub_lt
  rw [hlam, abs_lt]
  simp only [Fintype.card_fin]
  norm_num
  constructor <;> linarith

end TauCeti.Examples.PoissonBirthday
