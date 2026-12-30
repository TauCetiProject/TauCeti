/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Approximation.Poisson.LocalDependence
import TauCeti.Logic.Function.Const
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Pi
import TauCeti.Probability.Independence.Map

/-!
# Poisson approximation in the birthday problem

Give each of the `n` people of a finite type `α` a birthday among the `d ≥ 1` days of a finite
type `β`, independently and uniformly: the birthdays `f : α → β` are uniform on `α → β`. This
file proves that the number `W` of pairs of people sharing a birthday is close to the Poisson law
whose mean `λ = n (n - 1) / (2 d)` is the mean of `W`.

## Main statements

* `TauCeti.Probability.tvDist_birthday_le`: for a linear order on the people, the law of the
  number of pairs `i < j` with the same birthday is within `2 (1 - e^(-λ)) (4n - 7) / d` of
  `Po(λ)` in `MeasureTheory.tvDist`.

## Implementation notes

The count `W` is the number of occurrences of a family of indicators indexed by `Finset α`: the
indicator of `s` is `true` when `s` has two elements on which the birthdays are constant. It reads
only the birthdays in `s`, so it is independent of the indicators of the sets disjoint from `s`,
and `TauCeti.Probability.tvDist_le_of_dependencyNeighbourhoods` applies with the neighbourhood of
`s` made of `s` and the sets meeting `s`. Each pair shares a birthday with probability `1 / d`
(`TauCeti.Probability.uniformOn_univ_real_setOf_isConstOn`), each pair meets `2n - 3` pairs
(itself included), and two distinct pairs meeting in one person both share a birthday exactly when
the three people do (`Function.isConstOn_union_iff`), with probability `1 / d²`. So
`b₁ = C(n, 2) (2n - 3) / d²` and `b₂ = C(n, 2) (2n - 4) / d²`, and the bound of the local
dependence theorem is `2 (1 - e^(-λ)) / λ · C(n, 2) (4n - 7) / d² = 2 (1 - e^(-λ)) (4n - 7) / d`.

## References

* Richard Arratia, Larry Goldstein and Louis Gordon, *Two moments suffice for Poisson
  approximations: the Chen-Stein method*, Annals of Probability 17 (1989), 9-25, Example 2,
  pp. 14-15, which computes `b₁` and `b₂` and concludes the weaker bound `16 λ (1 - e^(-λ)) / n`.
-/

public section

open MeasureTheory ProbabilityTheory Finset Function
open scoped NNReal

namespace TauCeti.Probability

section Indicators

variable {α β : Type*}

/-! ### The indicators of pairs sharing a birthday -/

open scoped Classical in
/-- The indicators of the pairs sharing a birthday, for the birthdays `f`: the indicator of
`s : Finset α` is `true` when `s` has two elements and `f` is constant on `s`. -/
private noncomputable def birthdayMatches (f : α → β) (s : Finset α) : Bool :=
  decide (#s = 2 ∧ IsConstOn f s)

private theorem birthdayMatches_eq_true {f : α → β} {s : Finset α} :
    birthdayMatches f s = true ↔ #s = 2 ∧ IsConstOn f s := by
  simp [birthdayMatches]

/-- For a linear order on the people, the number of occurrences of the pair indicators is the
number of pairs `i < j` of people with the same birthday. -/
private theorem occurrences_birthdayMatches [Fintype α] [LinearOrder α] [DecidableEq β]
    (f : α → β) :
    occurrences (birthdayMatches f) = #{q : α × α | q.1 < q.2 ∧ f q.1 = f q.2} := by
  rw [occurrences_def]
  symm
  refine card_bij (fun q _ ↦ {q.1, q.2}) (fun q hq ↦ ?_) (fun q hq r hr h ↦ ?_) fun s hs ↦ ?_
  · obtain ⟨hlt, hf⟩ := (mem_filter.1 hq).2
    simp [birthdayMatches_eq_true, card_pair hlt.ne, hf]
  · have hq' := (mem_filter.1 hq).2.1
    have hr' := (mem_filter.1 hr).2.1
    have h' : ({q.1, q.2} : Set α) = {r.1, r.2} := by
      simpa using congrArg ((↑) : Finset α → Set α) h
    rcases Set.pair_eq_pair_iff.1 h' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Prod.ext h₁ h₂
    · exact absurd (h₁ ▸ h₂ ▸ hq') hr'.asymm
  · obtain ⟨hs2, hf⟩ := birthdayMatches_eq_true.1 (mem_filter.1 hs).2
    obtain ⟨a, b, hne, rfl⟩ := card_eq_two.1 hs2
    have hab : f a = f b := by simpa using hf
    rcases hne.lt_or_gt with h | h
    · exact ⟨(a, b), by simp [h, hab], rfl⟩
    · exact ⟨(b, a), by simp [h, hab], pair_comm b a⟩

/-- The indicator of `s` reads only the birthdays in `s`. -/
private theorem dependsOn_birthdayMatches (s : Finset α) :
    DependsOn (fun f : α → β ↦ birthdayMatches f s) (s : Set α) := by
  intro f g h
  rw [Bool.eq_iff_iff, birthdayMatches_eq_true, birthdayMatches_eq_true]
  exact and_congr_right fun _ ↦ (Set.EqOn.isConstOn_iff fun a ha ↦ h a ha)

/-- Two distinct pairs meeting each other cover three people. -/
private theorem card_union_of_card_eq_two [DecidableEq α] {s t : Finset α} (hs : #s = 2)
    (ht : #t = 2) (hts : t ≠ s) (hst : ¬ Disjoint s t) : #(s ∪ t) = 3 := by
  have h1 : #(s ∩ t) ≠ 0 := by
    rwa [Ne, card_eq_zero, ← disjoint_iff_inter_eq_empty]
  have h2 : #(s ∩ t) ≠ 2 := fun h2 ↦ hts <| by
    have hs' : s ∩ t = s := eq_of_subset_of_card_le inter_subset_left (by omega)
    have ht' : s ∩ t = t := eq_of_subset_of_card_le inter_subset_right (by omega)
    rw [← ht', hs']
  have := (card_le_card (inter_subset_left (s₁ := s) (s₂ := t))).trans_eq hs
  have := card_union_add_card_inter s t
  omega

/-! ### The probabilities of shared birthdays -/

section Probabilities

variable [Finite α] [Fintype β] [Nonempty β] [MeasurableSpace β] [MeasurableSingletonClass β]

/-- The probability that the indicator of `s` is `true`: `1 / d` for a pair, `0` otherwise. -/
private theorem measureReal_birthdayMatches (s : Finset α) :
    ((uniformOn (Set.univ : Set (α → β))).map birthdayMatches).real {x | x s = true} =
      if #s = 2 then (Fintype.card β : ℝ)⁻¹ else 0 := by
  rw [map_measureReal_apply (measurable_of_finite _) .of_discrete]
  split_ifs with hs
  · have hset : birthdayMatches ⁻¹' {x | x s = true} = {f : α → β | IsConstOn f s} := by
      ext f
      simp [birthdayMatches_eq_true, hs]
    rw [hset, uniformOn_univ_real_setOf_isConstOn, hs, pow_one]
  · have hset : birthdayMatches ⁻¹' {x | x s = true} = (∅ : Set (α → β)) := by
      ext f
      simp [birthdayMatches_eq_true, hs]
    rw [hset, measureReal_empty]

/-- The probability that the indicators of two distinct sets `s` and `t` meeting each other are
both `true`: `1 / d²` when both are pairs, `0` otherwise. -/
private theorem measureReal_birthdayMatches_and {s t : Finset α} (hts : t ≠ s)
    (hst : ¬ Disjoint s t) :
    ((uniformOn (Set.univ : Set (α → β))).map birthdayMatches).real
        {x | x s = true ∧ x t = true} =
      if #s = 2 ∧ #t = 2 then (Fintype.card β : ℝ)⁻¹ ^ 2 else 0 := by
  classical
  rw [map_measureReal_apply (measurable_of_finite _) .of_discrete]
  split_ifs with h
  · obtain ⟨hs, ht⟩ := h
    have hinter : ((s : Set α) ∩ t).Nonempty := by
      rw [← coe_inter, coe_nonempty, ← not_disjoint_iff_nonempty_inter]
      exact hst
    have hset : birthdayMatches ⁻¹' {x | x s = true ∧ x t = true} =
        {f : α → β | IsConstOn f ↑(s ∪ t)} := by
      ext f
      simp [birthdayMatches_eq_true, hs, ht, isConstOn_union_iff hinter]
    rw [hset, uniformOn_univ_real_setOf_isConstOn, card_union_of_card_eq_two hs ht hts hst]
  · have hset : birthdayMatches ⁻¹' {x | x s = true ∧ x t = true} = (∅ : Set (α → β)) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, birthdayMatches_eq_true,
        Set.mem_empty_iff_false, iff_false]
      tauto
    rw [hset, measureReal_empty]

end Probabilities

variable [Fintype α] [DecidableEq α]

/-- The neighbourhood of `s`: `s` itself and the sets meeting `s`. -/
private def birthdayNbhd (s : Finset α) : Finset (Finset α) :=
  {t | t = s ∨ ¬ Disjoint s t}

private theorem mem_birthdayNbhd {s t : Finset α} :
    t ∈ birthdayNbhd s ↔ t = s ∨ ¬ Disjoint s t := by
  simp [birthdayNbhd]

/-- Under uniform birthdays, the indicator of `s` is independent of the indicators outside the
neighbourhood of `s`, which are those of the sets disjoint from `s`. -/
private theorem indepFun_birthdayMatches [Finite β] [Nonempty β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (s : Finset α) :
    IndepFun (fun x : Finset α → Bool ↦ x s)
      (fun (x : Finset α → Bool) (t : {t // t ∉ birthdayNbhd s}) ↦ x t)
      ((uniformOn (Set.univ : Set (α → β))).map birthdayMatches) := by
  rw [indepFun_map_iff_comp (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable,
    uniformOn_univ_pi]
  -- the indicators outside the neighbourhood read only the birthdays off `s`
  have hT : DependsOn (fun (f : α → β) (t : {t // t ∉ birthdayNbhd s}) ↦ birthdayMatches f t)
      ((sᶜ : Finset α) : Set α) := by
    intro f g h
    funext t
    have ht : Disjoint s t.val := by
      exact not_not.1 (not_or.1 (mem_birthdayNbhd.not.1 t.property)).2
    exact dependsOn_birthdayMatches t.val fun i hi ↦
      h i (mem_coe.2 (subset_compl_iff_disjoint_left.2 ht hi))
  obtain ⟨g₁, hg₁⟩ := dependsOn_iff_exists_comp.1 (dependsOn_birthdayMatches (β := β) s)
  obtain ⟨g₂, hg₂⟩ := dependsOn_iff_exists_comp.1 hT
  have h := (iIndepFun_pi (μ := fun _ : α ↦ uniformOn (Set.univ : Set β))
    (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).indepFun_finset s sᶜ disjoint_compl_right
    fun _ ↦ measurable_of_finite _
  rw [Function.comp_def, Function.comp_def, hg₁, hg₂]
  -- the restriction `Set.domRestrict` to the coercion of a finset `u` is the map
  -- `fun x (i : u) ↦ x i` of `ProbabilityTheory.iIndepFun.indepFun_finset`, up to the
  -- definitional identification of `↥(u : Set α)` with `↥u`
  exact h.comp (measurable_of_finite g₁) (measurable_of_finite g₂)

/-! ### Counting pairs -/

omit [DecidableEq α] in
/-- There are `C(n, 2)` two-element sets of people. -/
private theorem card_filter_card_eq_two :
    #{s : Finset α | #s = 2} = (Fintype.card α).choose 2 := by
  rw [univ_filter_card_eq, card_powersetCard, card_univ]

/-- A pair `s` meets `2n - 3` pairs, itself included. -/
private theorem card_filter_birthdayNbhd {s : Finset α} (hs : #s = 2) :
    (#{t ∈ birthdayNbhd s | #t = 2} : ℝ) = 2 * Fintype.card α - 3 := by
  have hn : 2 ≤ Fintype.card α := hs ▸ card_le_univ s
  -- the pairs disjoint from `s` are the pairs in its complement
  have hdisj : #{t : Finset α | #t = 2 ∧ Disjoint s t} = (Fintype.card α - 2).choose 2 := by
    rw [show Fintype.card α - 2 = #sᶜ by rw [card_compl, hs], ← card_powersetCard]
    congr 1
    ext t
    simp [mem_powersetCard, subset_compl_iff_disjoint_left, and_comm]
  have hnbhd : {t ∈ birthdayNbhd s | #t = 2} =
      ({t : Finset α | #t = 2 ∧ ¬ Disjoint s t} : Finset (Finset α)) := by
    ext t
    simp only [mem_filter, mem_birthdayNbhd, mem_univ, true_and]
    constructor
    · rintro ⟨rfl | h, ht⟩
      · exact ⟨ht, by simp [← card_pos, ht]⟩
      · exact ⟨ht, h⟩
    · exact fun ⟨ht, h⟩ ↦ ⟨Or.inr h, ht⟩
  have hsplit := card_filter_add_card_filter_not
    (s := ({t : Finset α | #t = 2} : Finset (Finset α))) (fun t ↦ Disjoint s t)
  rw [filter_filter, filter_filter, card_filter_card_eq_two, hdisj] at hsplit
  rw [hnbhd]
  have hcast := congrArg (Nat.cast : ℕ → ℝ) hsplit
  rw [Nat.cast_add, Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_sub hn] at hcast
  push_cast at hcast
  linarith

/-! ### The terms of the local dependence theorem -/

omit [DecidableEq α] in
/-- A sum over the pairs of a constant `c` is `C(n, 2) c`. -/
private theorem sum_ite_card_eq_two (c : ℝ) :
    ∑ s : Finset α, (if #s = 2 then c else 0) = (Fintype.card α).choose 2 * c := by
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, card_filter_card_eq_two]

variable [Fintype β] [Nonempty β] [MeasurableSpace β] [MeasurableSingletonClass β]

omit [DecidableEq α] in
/-- The intensity of the pair indicators, the mean number of pairs sharing a birthday:
`C(n, 2) / d`. -/
private theorem coe_intensity_birthdayMatches :
    (intensity ((uniformOn (Set.univ : Set (α → β))).map birthdayMatches) : ℝ) =
      (Fintype.card α).choose 2 * (Fintype.card β : ℝ)⁻¹ := by
  rw [coe_intensity, sum_congr rfl fun s _ ↦ measureReal_birthdayMatches s, sum_ite_card_eq_two]

/-- The term `b₁` of the local dependence theorem for the pair indicators:
`C(n, 2) (2n - 3) / d²`. -/
private theorem sum_sum_birthdayNbhd_mul :
    ∑ s, ∑ t ∈ birthdayNbhd s,
        ((uniformOn (Set.univ : Set (α → β))).map birthdayMatches).real {x | x s = true} *
          ((uniformOn (Set.univ : Set (α → β))).map birthdayMatches).real {x | x t = true} =
      (Fintype.card α).choose 2 * ((Fintype.card β : ℝ)⁻¹ ^ 2 * (2 * Fintype.card α - 3)) := by
  rw [← sum_ite_card_eq_two]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [measureReal_birthdayMatches]
  split_ifs with hs
  · rw [← mul_sum, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
      card_filter_birthdayNbhd hs]
    ring
  · simp

/-- The term `b₂` of the local dependence theorem for the pair indicators:
`C(n, 2) (2n - 4) / d²`. -/
private theorem sum_sum_erase_birthdayNbhd :
    ∑ s, ∑ t ∈ (birthdayNbhd s).erase s,
        ((uniformOn (Set.univ : Set (α → β))).map birthdayMatches).real
          {x | x s = true ∧ x t = true} =
      (Fintype.card α).choose 2 * ((Fintype.card β : ℝ)⁻¹ ^ 2 * (2 * Fintype.card α - 4)) := by
  rw [← sum_ite_card_eq_two]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_congr rfl fun t ht ↦ measureReal_birthdayMatches_and (ne_of_mem_erase ht)
    ((mem_birthdayNbhd.1 (mem_of_mem_erase ht)).resolve_left (ne_of_mem_erase ht))]
  split_ifs with hs
  · simp only [hs, true_and]
    -- `s` is one of the `2n - 3` pairs of its neighbourhood
    have hmem : s ∈ {t ∈ birthdayNbhd s | #t = 2} := by simp [mem_birthdayNbhd, hs]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, filter_erase,
      card_erase_of_mem hmem, Nat.cast_sub (card_pos.2 ⟨s, hmem⟩), card_filter_birthdayNbhd hs]
    ring
  · simp [hs]

end Indicators

/-! ### The Poisson approximation -/

/-- **Poisson approximation in the birthday problem.** Give each of the `n` people of a finite
linearly ordered type `α` a birthday among the `d ≥ 1` days of `β`, independently and uniformly,
and let `λ = C(n, 2) / d = n (n - 1) / (2 d)`, the mean number of pairs of people sharing a
birthday. Then the law of the number of pairs `i < j` of people with the same birthday is within
`2 (1 - e^(-λ)) (4n - 7) / d` of the Poisson law with mean `λ`, in `MeasureTheory.tvDist`, which on
laws on `ℕ` is `∑ₘ |μ{m} - ν{m}|`. Every finite type carries a linear order, which only serves to
count each unordered pair once. -/
theorem tvDist_birthday_le {α β : Type*} [Fintype α] [LinearOrder α] [Fintype β] [DecidableEq β]
    [Nonempty β] [MeasurableSpace β] [MeasurableSingletonClass β] :
    tvDist ((uniformOn (Set.univ : Set (α → β))).map
        fun f ↦ #{q : α × α | q.1 < q.2 ∧ f q.1 = f q.2})
      (poissonMeasure ((Fintype.card α).choose 2 / Fintype.card β : ℝ≥0)) ≤
      2 * (1 - Real.exp (-(((Fintype.card α).choose 2 / Fintype.card β : ℝ≥0) : ℝ))) *
        (4 * Fintype.card α - 7) / Fintype.card β := by
  set P := uniformOn (Set.univ : Set (α → β))
  have hlaw : P.map (fun f ↦ #{q : α × α | q.1 < q.2 ∧ f q.1 = f q.2}) =
      (P.map birthdayMatches).map occurrences := by
    rw [Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
    exact congrArg P.map (funext fun f ↦ (occurrences_birthdayMatches f).symm)
  have hd : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hint : intensity (P.map birthdayMatches) =
      ((Fintype.card α).choose 2 / Fintype.card β : ℝ≥0) := NNReal.eq <| by
    rw [coe_intensity_birthdayMatches, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast,
      div_eq_mul_inv]
  have key := tvDist_le_of_dependencyNeighbourhoods (P.map birthdayMatches) birthdayNbhd
    (fun s ↦ mem_birthdayNbhd.2 (.inl rfl)) indepFun_birthdayMatches
  rw [← hlaw, hint, sum_sum_birthdayNbhd_mul, sum_sum_erase_birthdayNbhd] at key
  refine key.trans_eq ?_
  -- both sides vanish at `λ = 0`; otherwise `λ = C(n, 2) / d` cancels
  rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  rcases eq_or_ne ((Fintype.card α).choose 2 : ℝ) 0 with h0 | h0
  · simp [h0]
  field_simp
  ring

end TauCeti.Probability
