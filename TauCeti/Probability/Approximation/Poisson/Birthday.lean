/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.UniformOn
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.Probability.Approximation.Poisson.LocalDependence
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.Map
import TauCeti.Probability.UniformSampling

/-!
# Poisson approximation for the birthday problem

Each of `n` people independently chooses a uniform birthday among `d` days. The number of
matching pairs has mean `λ = (n choose 2) / d`. A pair reads two birthdays, so its indicator
is independent of the family indexed by disjoint pairs. Of the `2n - 3` pairs meeting it,
`2n - 4` are distinct from it. Each of these matches jointly with it with probability `1/d²`,
since the three people must have a common birthday.

## Main results

* `TauCeti.Probability.tvDist_birthdayMatches_le` bounds the total variation distance to
  the Poisson law of mean `λ` by `2 (1 - exp (-λ)) (4n - 7) / d` for finite types.
* `TauCeti.Probability.tvDist_birthday_le` specializes the bound to `Fin n → Fin d`.
* `TauCeti.Probability.abs_measureReal_injective_sub_exp_le` bounds the error in approximating
  the probability of no match by `exp (-λ)` by half the total variation bound.

## References

* Richard Arratia, Larry Goldstein and Louis Gordon, *Two moments suffice for Poisson
  approximations: the Chen-Stein method*, Annals of Probability 17 (1989), 9–25,
  Example 2 (pp. 14–15).
* Nathan Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Theorem 4.7.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

variable {α β : Type*} [LinearOrder α] [DecidableEq β]

/-- Each unordered pair of people is represented in increasing order. -/
private abbrev BirthdayPair (α : Type*) [LinearOrder α] := {q : α × α // q.1 < q.2}

/-- The indicators that the two birthdays agree. -/
private def birthdayIndicators (b : α → β) (p : BirthdayPair α) : Bool :=
  decide (b p.val.1 = b p.val.2)

variable [Fintype α]

/-- The number of pairs of people sharing a birthday. -/
def birthdayMatches (b : α → β) : ℕ :=
  #{q : α × α | q.1 < q.2 ∧ b q.1 = b q.2}

/-- The defining formula for the number of birthday matches. -/
theorem birthdayMatches_def (b : α → β) :
    birthdayMatches b = #{q : α × α | q.1 < q.2 ∧ b q.1 = b q.2} := (rfl)

/-- No pair matches exactly when the birthday assignment is injective. -/
@[simp]
theorem birthdayMatches_eq_zero_iff {b : α → β} :
    birthdayMatches b = 0 ↔ Function.Injective b := by
  simp only [birthdayMatches_def, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff]
  constructor
  · exact fun h ↦ Function.Injective.of_lt_imp_ne fun i j hij heq ↦ @h (i, j) ⟨hij, heq⟩
  · exact fun h {q} hq ↦ hq.1.ne (h hq.2)

private theorem occurrences_birthdayIndicators (b : α → β) :
    occurrences (birthdayIndicators b) = birthdayMatches b := by
  rw [occurrences_def, birthdayMatches_def]
  rw [← filter_filter, ← univ_map_subtype (fun q : α × α ↦ q.1 < q.2),
    filter_map, card_map]
  simp only [birthdayIndicators, decide_eq_true_eq]
  rfl

/-- The pairs meeting at least one endpoint of `p`. -/
private def birthdayNbhd (p : BirthdayPair α) : Finset (BirthdayPair α) :=
  univ.filter fun q ↦ p.val.1 = q.val.1 ∨ p.val.1 = q.val.2 ∨
    p.val.2 = q.val.1 ∨ p.val.2 = q.val.2

/-- The neighbourhood of a pair contains `2 * Fintype.card α - 3` pairs. -/
private theorem card_birthdayNbhd (p : BirthdayPair α) :
    (#(birthdayNbhd p) : ℝ) = 2 * Fintype.card α - 3 := by
  -- Count the complement by removing the two endpoints.
  let s : Finset α := {p.val.1, p.val.2}ᶜ
  have hc : #(birthdayNbhd p)ᶜ = (#s).choose 2 := by
    rw [birthdayNbhd, compl_filter, ← card_product_filter_lt]
    have he : (s ×ˢ s).filter (fun q ↦ q.1 < q.2) =
        (univ.filter (fun q : α × α ↦ q.1 < q.2)).filter fun q ↦
          ¬(p.val.1 = q.1 ∨ p.val.1 = q.2 ∨ p.val.2 = q.1 ∨ p.val.2 = q.2) := by
      rw [filter_filter]
      ext q
      simp [s]
      grind
    rw [he, ← univ_map_subtype (fun q : α × α ↦ q.1 < q.2), filter_map, card_map]
    rfl
  have hs : #s + 2 = Fintype.card α := by
    simpa [s, card_pair p.property.ne] using card_compl_add_card {p.val.1, p.val.2}
  have h := card_compl_add_card (birthdayNbhd p)
  rw [hc, Fintype.card_subtype, Fintype.card_product_filter_lt, ← hs,
    Nat.add_choose_two #s 2, Nat.choose_self] at h
  have he : #(birthdayNbhd p) + 3 = 2 * Fintype.card α := by omega
  exact eq_sub_of_add_eq (by exact_mod_cast he)

variable [MeasurableSpace β]

/-- The pair indicators are measurable, and each is independent of the family of
indicators outside its neighbourhood under a product law. -/
private theorem measurable_and_indepFun_birthdayIndicators [MeasurableEq β] (μ : α → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] :
    Measurable (birthdayIndicators : (α → β) → _) ∧ ∀ p : BirthdayPair α,
    IndepFun (fun x : BirthdayPair α → Bool ↦ x p)
      (fun (x : BirthdayPair α → Bool) (q : {q // q ∉ birthdayNbhd p}) ↦ x q)
      ((Measure.pi μ).map birthdayIndicators) := by
  have heq : Measurable (fun z : β × β ↦ decide (z.1 = z.2)) := by
    apply measurable_to_bool
    simpa [Set.preimage] using measurableSet_eq_fun
      (measurable_fst (α := β) (β := β)) measurable_snd
  have hm : Measurable (birthdayIndicators : (α → β) → _) := by
    apply Measurable.of_eval
    intro q
    exact heq.comp (f := fun b : α → β ↦ (b q.val.1, b q.val.2))
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  refine ⟨hm, fun p ↦ ?_⟩
  rw [indepFun_map_iff_comp hm.aemeasurable
    (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable]
  let S : Set α := {p.val.1, p.val.2}
  have hblock (T : Set α) (q : BirthdayPair α) (h₁ : q.val.1 ∈ T) (h₂ : q.val.2 ∈ T) :
      Measurable[blockSigma (fun i (b : α → β) ↦ b i) T] (fun b ↦ birthdayIndicators b q) :=
    heq.comp ((measurable_blockSigma_of_mem (Z := fun i (b : α → β) ↦ b i) h₁).prodMk
      (measurable_blockSigma_of_mem (Z := fun i (b : α → β) ↦ b i) h₂))
  refine indepFun_of_measurable_blockSigma (Z := fun i (b : α → β) ↦ b i)
    ((iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).precomp Subtype.val_injective)
    (fun i _ ↦ measurable_pi_apply i) (disjoint_compl_right (a := S))
    (hblock S p (by simp [S]) (by simp [S])) ?_
  let : MeasurableSpace (α → β) := blockSigma (fun i (b : α → β) ↦ b i) Sᶜ
  apply Measurable.of_eval
  intro q
  have hq := q.property
  simp only [birthdayNbhd, mem_filter, mem_univ, true_and] at hq
  apply hblock Sᶜ q.val <;> simp [S] <;> grind

variable [Fintype β] [MeasurableSingletonClass β]

omit [Fintype α] in
private theorem measureReal_birthdayIndicator [Finite α] [Nonempty β] (p : BirthdayPair α) :
    ((uniformOn (Set.univ : Set (α → β))).map birthdayIndicators).real {x | x p = true} =
      1 / (Fintype.card β : ℝ) := by
  rw [map_measureReal_apply (measurable_of_finite _) (.of_discrete)]
  simp only [Set.preimage_ofPred_eq, birthdayIndicators, decide_eq_true_eq, measureReal_def,
    uniformOn_apply_eq_apply p.val.1 p.val.2 p.property.ne, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_natCast]

/-- Two distinct neighbouring pairs match precisely when their three birthdays agree. -/
private theorem measureReal_birthdayIndicators_joint (p q : BirthdayPair α)
    (hq : q ∈ (birthdayNbhd p).erase p) :
    ((uniformOn (Set.univ : Set (α → β))).map birthdayIndicators).real
      {x | x p = true ∧ x q = true} = 1 / (Fintype.card β : ℝ) ^ 2 := by
  rw [map_measureReal_apply (measurable_of_finite _) (.of_discrete)]
  let s : Finset α := {p.val.1, p.val.2, q.val.1, q.val.2}
  obtain ⟨hne, hm⟩ := mem_erase.mp hq
  have hne' : q.val ≠ p.val := fun h ↦ hne (Subtype.ext h)
  have := p.property
  have := q.property
  simp only [birthdayNbhd, mem_filter, mem_univ, true_and] at hm
  have hc : #s = 3 := by
    simp only [s, card_insert_eq_ite, mem_insert, mem_singleton, card_singleton]
    grind [Prod.ext]
  have he : (birthdayIndicators : (α → β) → _) ⁻¹' {x | x p = true ∧ x q = true} =
      {b | ∃ c, ∀ i ∈ s, b i = c} := by
    ext b
    simp [s, birthdayIndicators]
    grind
  rw [he, uniformOn_univ_pi_real_constOn (by simp [s]), hc]
  rw [pow_succ, sq, ← mul_assoc, ← mul_assoc, one_div, ← inv_pow, sq]
  congr 1
  simpa only [inv_inv] using inv_mul_mul_self (Fintype.card β : ℝ)⁻¹

/-! ### The Poisson approximation -/

variable [Nonempty β]

variable (α β) in
/-- **Poisson approximation for birthday matches.** For a uniform assignment of birthdays
in `β` to people in `α`, the number of matching pairs is close to a Poisson variable of the
same mean. The order on `α` serves only to count each pair once. -/
theorem tvDist_birthdayMatches_le :
    tvDist ((uniformOn (Set.univ : Set (α → β))).map birthdayMatches)
        (poissonMeasure (((Fintype.card α).choose 2 : ℝ≥0) / Fintype.card β)) ≤
      2 * (1 - Real.exp (-((((Fintype.card α).choose 2 : ℝ≥0) / Fintype.card β : ℝ≥0) : ℝ))) *
        (4 * Fintype.card α - 7) / Fintype.card β := by
  set P := uniformOn (Set.univ : Set (α → β))
  set ξ := P.map birthdayIndicators
  obtain ⟨hm, hind⟩ := measurable_and_indepFun_birthdayIndicators
    (fun _ : α ↦ uniformOn (Set.univ : Set β))
  have hlaw : P.map birthdayMatches = ξ.map occurrences := by
    rw [Measure.map_map (measurable_of_finite _) hm]
    exact congrArg P.map (funext fun b ↦ (occurrences_birthdayIndicators b).symm)
  have hprob (p) : ξ.real {x | x p = true} = 1 / (Fintype.card β : ℝ) :=
    measureReal_birthdayIndicator p
  have hint : intensity ξ = ((Fintype.card α).choose 2 : ℝ≥0) / Fintype.card β := by
    apply NNReal.eq
    rw [coe_intensity]
    simp only [hprob, sum_const, card_univ, nsmul_eq_mul,
      Fintype.card_subtype, Fintype.card_product_filter_lt,
      NNReal.coe_div, NNReal.coe_natCast, mul_one_div]
  have hmem (p : BirthdayPair α) : p ∈ birthdayNbhd p := by simp [birthdayNbhd]
  have hjoint (p : BirthdayPair α) :
      ∑ q ∈ (birthdayNbhd p).erase p, ξ.real {x | x p = true ∧ x q = true} =
        (2 * Fintype.card α - 4) * (1 / (Fintype.card β : ℝ) ^ 2) := by
    rw [sum_congr rfl (measureReal_birthdayIndicators_joint (β := β) p),
      sum_const, nsmul_eq_mul, card_erase_of_mem (hmem p),
      Nat.cast_sub (card_pos.mpr ⟨p, hmem p⟩), card_birthdayNbhd]
    push_cast
    ring
  have key := tvDist_le_of_dependencyNeighbourhoods ξ birthdayNbhd hmem
    (by
      unfold ξ P
      rw [uniformOn_univ_pi]
      exact hind)
  rw [← hlaw, hint] at key
  refine key.trans (le_of_eq ?_)
  simp only [hjoint, hprob, sum_const, card_univ, nsmul_eq_mul, card_birthdayNbhd,
    Fintype.card_subtype, Fintype.card_product_filter_lt, NNReal.coe_div, NNReal.coe_natCast]
  -- When there are fewer than two people both sides vanish, including the Stein factor.
  by_cases h : (Fintype.card α).choose 2 = 0
  · simp [h]
  have hc : (((Fintype.card α).choose 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h
  have hd : (Fintype.card β : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- **The birthday problem.** For `n` people and `d ≥ 1` days, the number of matching pairs
is within `2 (1 - exp (-λ)) (4n - 7) / d` of the Poisson law with mean `λ = (n choose 2) / d`
in total variation. -/
theorem tvDist_birthday_le (n d : ℕ) (hd : 0 < d) :
    tvDist ((uniformOn (Set.univ : Set (Fin n → Fin d))).map
        (fun b ↦ #{q : Fin n × Fin n | q.1 < q.2 ∧ b q.1 = b q.2}))
      (poissonMeasure ((n.choose 2 : ℝ≥0) / d)) ≤
      2 * (1 - Real.exp (-(((n.choose 2 : ℝ≥0) / d : ℝ≥0) : ℝ))) * (4 * n - 7) / d := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [← funext (birthdayMatches_def (α := Fin n) (β := Fin d))]
  simpa only [Fintype.card_fin] using tvDist_birthdayMatches_le (Fin n) (Fin d)

omit [LinearOrder α] [DecidableEq β] in
variable (α β) in
/-- **The probability of no shared birthday.** The probability of an injective birthday
assignment differs from `exp (-λ)` by at most half the total variation bound. -/
theorem abs_measureReal_injective_sub_exp_le :
    |(uniformOn Set.univ).real {b : α → β | Function.Injective b} -
        Real.exp (-((((Fintype.card α).choose 2 : ℝ≥0) / Fintype.card β : ℝ≥0) : ℝ))| ≤
      (1 - Real.exp (-((((Fintype.card α).choose 2 : ℝ≥0) / Fintype.card β : ℝ≥0) : ℝ))) *
        (4 * Fintype.card α - 7) / Fintype.card β := by
  classical
  let := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  set P := uniformOn (Set.univ : Set (α → β))
  have h := abs_measureReal_sub_le_tvDist_div_two (μ := P.map birthdayMatches)
    (ν := poissonMeasure (((Fintype.card α).choose 2 : ℝ≥0) / Fintype.card β)) (by simp) {0}
  rw [map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton 0),
    poissonMeasure_real_singleton_zero] at h
  simp only [Set.preimage_singleton, birthdayMatches_eq_zero_iff] at h
  refine h.trans ?_
  have ht := tvDist_birthdayMatches_le α β
  refine (div_le_div_of_nonneg_right ht zero_le_two).trans_eq ?_
  ring

end TauCeti.Probability
