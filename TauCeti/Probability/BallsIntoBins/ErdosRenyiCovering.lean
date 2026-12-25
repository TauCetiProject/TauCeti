/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.UniformOn
public import TauCeti.Combinatorics.Optimization.ListSchedule
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Analysis.SpecialFunctions.Choose
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Combinatorics.Enumerative.Bonferroni
import TauCeti.Probability.BallsIntoBins.Covering
import TauCeti.Probability.UniformSampling

/-!
# The Erdős–Rényi covering limit for balls into bins

Throw `N` balls independently and uniformly into `n` bins; an outcome is `ω : Fin N → Fin n`
under the uniform law, and `TauCeti.load 1 ω j` is the number of balls landing in bin `j`. For
`r ≥ 1`, `x : ℝ`, and `N : ℕ → ℕ` satisfying

```text
  (N n - n * log n - (r - 1) * n * log (log n) - x * n) / n → 0,
```

the probability that every one of the `n` bins receives at least `r` balls converges to
`exp (-exp (-x) / (r - 1)!)`. Specialising to `r = 1` recovers the Gumbel limit
`exp (-exp (-x))` for the coupon collector's covering time.

## Main definitions

* `TauCeti.Probability.loadEqBonferroniTerm`: the `k`-th inclusion–exclusion sum
  `C(n, k) * P(A_1 ∩ ⋯ ∩ A_k)` for bins holding exact load `m`.

## Main results

* `TauCeti.Probability.uniformOn_real_forall_mem_load_eq_of_le`,
  `TauCeti.Probability.uniformOn_real_forall_mem_load_eq_zero_of_lt`: exact probability that every
  bin in a fixed subset `S` receives exactly `m` balls.
* `TauCeti.Probability.uniformOn_real_forall_one_le_load`: exact `r = 1` inclusion–exclusion
  formula for covering every bin at least once.
* `TauCeti.Probability.uniformOn_real_forall_load_ne_le_sum_even`,
  `TauCeti.Probability.sum_odd_le_uniformOn_real_forall_load_ne`: Bonferroni upper and lower bounds
  for the probability that no bin holds exactly `m` balls.
* `TauCeti.Probability.tendsto_uniformOn_real_exists_load_lt`: vanishing of the probability that
  some bin receives fewer than `m` balls.
* `TauCeti.Probability.tendsto_loadEqBonferroniTerm`: convergence of the `k`-th Bonferroni sum to
  `(exp (-x) / m!) ^ k / k!`.
* `TauCeti.Probability.tendsto_forall_load_ne`: convergence of the probability that no bin holds
  exactly `m` balls to `exp (-exp (-x) / m!)`.
* `TauCeti.Probability.tendsto_forall_le_load`: the Erdős–Rényi covering limit for every `r ≥ 1`.
* `TauCeti.Probability.tendsto_forall_one_le_load`: the `r = 1` coupon collector Gumbel limit.

## References

* P. Erdős and A. Rényi, *On a classical problem of probability theory*, Magyar Tud. Akad. Mat.
  Kutató Int. Közl. 6 (1961), 215–220, formula (2) and Section 2, formulas (8)–(14).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped Nat Topology

namespace TauCeti.Probability

/-! ### Exact multinomial counting for prescribed bin loads -/

/-- The product of successive binomial coefficients `∏ t < k, C(N - t * m, m)` equals the
multinomial coefficient `N! / (m! ^ k * (N - m * k)!)` in multiplicative form when `m * k ≤ N`. -/
private theorem prod_choose_sub_mul_factorial (N m k : ℕ) (h : m * k ≤ N) :
    (∏ t ∈ range k, (N - t * m).choose m) * (m ! ^ k * (N - m * k)!) = N ! := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : m * k ≤ N := (Nat.mul_le_mul_left m (Nat.le_succ k)).trans h
    have hm : m ≤ N - m * k := Nat.le_sub_of_add_le' (by simpa [Nat.mul_succ, add_comm] using h)
    have hch : (N - k * m).choose m * m ! * (N - m * (k + 1))! = (N - m * k)! := by
      rw [mul_comm k m, show N - m * (k + 1) = (N - m * k) - m by rw [Nat.mul_succ, Nat.sub_sub]]
      exact Nat.choose_mul_factorial_mul_factorial hm
    calc
      (∏ t ∈ range (k + 1), (N - t * m).choose m) * (m ! ^ (k + 1) * (N - m * (k + 1))!)
          = (∏ t ∈ range k, (N - t * m).choose m) *
              (m ! ^ k * ((N - k * m).choose m * m ! * (N - m * (k + 1))!)) := by
            rw [prod_range_succ, pow_succ]
            ring
      _ = (∏ t ∈ range k, (N - t * m).choose m) * (m ! ^ k * (N - m * k)!) := by rw [hch]
      _ = N ! := ih hk

/-- Restricting an assignment `ω : α → β` with fiber `T` at `b` to balls outside `T` preserves the
load of every bin `j ≠ b`. -/
private theorem load_restrict_eq {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    {b : β} {T : Finset α} {ω : α → β} (hT : univ.filter (fun i ↦ ω i = b) = T)
    (ω' : {i : α // i ∉ T} → {j : β // j ≠ b}) (hω' : ∀ x, (ω' x).val = ω x.val)
    {j : β} (hj : j ≠ b) :
    load (1 : α → ℕ) ω j = load (1 : {i : α // i ∉ T} → ℕ) ω' ⟨j, hj⟩ := by
  simp only [load_one_apply]
  refine Finset.card_bij (fun i hi ↦ ⟨i, fun hiT ↦ hj ?_⟩) ?_ ?_ ?_
  · have hiT' : i ∈ univ.filter (fun i ↦ ω i = b) := hT.symm ▸ hiT
    have hb : ω i = b := (mem_filter.1 hiT').right
    exact (mem_filter.1 hi).right.symm.trans hb
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact Subtype.ext ((hω' _).trans hi)
  · exact fun _ _ _ _ h ↦ congrArg Subtype.val h
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    exact ⟨x.val, mem_filter.2 ⟨mem_univ _, by rw [← hω' x, hx]⟩, rfl⟩

/-- Assignments `ω : α → β` with fixed fiber `T` at bin `b` and prescribed loads `m` on `S`
(where `b ∉ S`) biject with assignments of the remaining balls outside `T` to bins other than `b`
with prescribed loads `m` on `S`. -/
private theorem card_filter_fiber_eq_and_forall_load_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (b : β) (S : Finset β) (hb : b ∉ S) (T : Finset α) (m : ℕ) :
    #{ω : α → β | univ.filter (fun i ↦ ω i = b) = T ∧ ∀ j ∈ S, load 1 ω j = m} =
      #{ω' : {i : α // i ∉ T} → {j : β // j ≠ b} |
        ∀ j ∈ S.subtype (· ≠ b), load 1 ω' j = m} := by
  refine Finset.card_bij (fun ω hω x ↦ ⟨ω x.val, fun hxb ↦ x.prop ?_⟩) ?_ ?_ ?_
  · have hT := (mem_filter.1 hω).right.left
    have hmem : x.val ∈ univ.filter (fun i ↦ ω i = b) := mem_filter.2 ⟨mem_univ _, hxb⟩
    rwa [hT] at hmem
  · intro ω hω
    have hT := (mem_filter.1 hω).right.left
    have hS := (mem_filter.1 hω).right.right
    refine mem_filter.2 ⟨mem_univ _, fun j hj ↦ ?_⟩
    rw [← load_restrict_eq hT _ (fun _ ↦ rfl) j.prop]
    exact hS j.val (mem_subtype.1 hj)
  · intro ω₁ hω₁ ω₂ hω₂ heq
    have hT₁ := (mem_filter.1 hω₁).right.left
    have hT₂ := (mem_filter.1 hω₂).right.left
    funext i
    by_cases hi : i ∈ T
    · exact ((mem_filter.1 (hT₁ ▸ hi)).right).trans ((mem_filter.1 (hT₂ ▸ hi)).right).symm
    · exact congrArg Subtype.val (congrFun heq ⟨i, hi⟩)
  · intro ω' hω'
    have hS' := (mem_filter.1 hω').right
    let ω : α → β := fun i ↦ if hi : i ∈ T then b else (ω' ⟨i, hi⟩).val
    have hT : univ.filter (fun i ↦ ω i = b) = T := by
      ext i
      simp only [mem_filter, mem_univ, true_and, ω]
      split_ifs with hi
      · simp [hi]
      · simp [hi, (ω' ⟨i, hi⟩).prop]
    have hω'eq : ∀ x : {i : α // i ∉ T}, (ω' x).val = ω x.val := fun x ↦ by simp [ω, x.prop]
    refine ⟨ω, mem_filter.2 ⟨mem_univ _, hT, fun j hj ↦ ?_⟩,
      funext fun x ↦ Subtype.ext (hω'eq x).symm⟩
    have hjb : j ≠ b := fun h ↦ hb (h ▸ hj)
    rw [load_restrict_eq hT ω' hω'eq hjb]
    exact hS' ⟨j, hjb⟩ (mem_subtype.2 hj)

/-- Partitioning `{ω : α → β | ∀ j ∈ S, load 1 ω j = m}` by the `m`-element fiber at `b ∈ S`. -/
private theorem card_filter_forall_mem_load_eq_sum_fiber {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (S : Finset β) {b : β} (hbS : b ∈ S) (m : ℕ) :
    #{ω : α → β | ∀ j ∈ S, load 1 ω j = m} =
      ∑ T ∈ (univ : Finset α).powersetCard m,
        #{ω : α → β | univ.filter (fun i ↦ ω i = b) = T ∧
          ∀ j ∈ S.erase b, load 1 ω j = m} := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun ω : α → β ↦ univ.filter (fun i ↦ ω i = b))
    (t := (univ : Finset α).powersetCard m)]
  · refine sum_congr rfl fun T hT ↦ ?_
    congr 1; ext ω
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨hload, hfib⟩ ↦ ⟨hfib, fun j hj ↦ hload j (mem_of_mem_erase hj)⟩,
      fun ⟨hfib, hload⟩ ↦ ⟨fun j hj ↦ ?_, hfib⟩⟩
    by_cases hjb : j = b
    · subst hjb; rw [load_one_apply, hfib]; exact (mem_powersetCard.1 hT).right
    · exact hload j (mem_erase.2 ⟨hjb, hj⟩)
  · intro ω hω
    dsimp only
    rw [mem_coe, mem_powersetCard]
    exact ⟨subset_univ _, by simpa [load_one_apply] using (mem_filter.1 hω).right b hbS⟩

/-- Exact count of assignments `ω : α → β` in which every bin in `S` holds load `m`. -/
private theorem card_filter_forall_mem_load_eq.{u, v} {α : Type u} {β : Type v} [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β] (S : Finset β) (m : ℕ) :
    #{ω : α → β | ∀ j ∈ S, load 1 ω j = m} =
      (∏ t ∈ range #S, (Fintype.card α - t * m).choose m) *
        (Fintype.card β - #S) ^ (Fintype.card α - m * #S) := by
  suffices ∀ k : ℕ, ∀ {α : Type u} {β : Type v} [Fintype α] [Fintype β] [DecidableEq α]
      [DecidableEq β] (S : Finset β), #S = k →
      #{ω : α → β | ∀ j ∈ S, load 1 ω j = m} =
        (∏ t ∈ range k, (Fintype.card α - t * m).choose m) *
          (Fintype.card β - k) ^ (Fintype.card α - m * k) from this #S S rfl
  intro k
  induction k with
  | zero =>
    intro α β _ _ _ _ S hS
    obtain rfl : S = ∅ := card_eq_zero.1 hS
    simp
  | succ k ih =>
    intro α β _ _ _ _ S hS
    obtain ⟨b, hbS⟩ := card_pos.1 (by omega : 0 < #S)
    have hS' : #(S.erase b) = k := by rw [card_erase_of_mem hbS, hS, Nat.add_sub_cancel]
    rw [card_filter_forall_mem_load_eq_sum_fiber S hbS m]
    have hterm (T : Finset α) (hT : T ∈ (univ : Finset α).powersetCard m) :
        #{ω : α → β | univ.filter (fun i ↦ ω i = b) = T ∧ ∀ j ∈ S.erase b, load 1 ω j = m} =
          (∏ t ∈ range k, (Fintype.card α - m - t * m).choose m) *
            (Fintype.card β - (k + 1)) ^ (Fintype.card α - m * (k + 1)) := by
      rw [card_filter_fiber_eq_and_forall_load_eq b (S.erase b) (notMem_erase b S) T m]
      have hsub : #((S.erase b).subtype (· ≠ b)) = k := by
        rw [card_subtype, filter_true_of_mem fun j hj ↦ ne_of_mem_erase hj, hS']
      rw [ih ((S.erase b).subtype (· ≠ b)) hsub, Fintype.card_subtype_compl, Fintype.card_coe,
        (mem_powersetCard.1 hT).right, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      rw [show Fintype.card β - 1 - k = Fintype.card β - (k + 1) by omega,
        show Fintype.card α - m - m * k = Fintype.card α - m * (k + 1) by
          rw [Nat.sub_sub, Nat.mul_succ, add_comm]]
    rw [sum_congr rfl hterm, sum_const, card_powersetCard, card_univ, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [prod_range_succ', Nat.zero_mul, Nat.sub_zero, mul_comm]
    congr 1
    refine prod_congr rfl fun t _ ↦ ?_
    rw [Nat.sub_sub, Nat.succ_mul, add_comm]

/-- **Exact multinomial probability for prescribed bin loads.** When `m * #S ≤ card α`, the
probability under the uniform law on `α → β` (with `β` nonempty) that every bin in `S` holds
exactly `m` balls is
`(N! / (m! ^ #S * (N - m * #S)!)) * n⁻¹ ^ (m * #S) * (1 - #S / n) ^ (N - m * #S)`. -/
theorem uniformOn_real_forall_mem_load_eq_of_le {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    [DecidableEq β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (S : Finset β) {m : ℕ} (hm : m * #S ≤ Fintype.card α) :
    (uniformOn (Set.univ : Set (α → β))).real {ω | ∀ j ∈ S, load 1 ω j = m} =
      ((Fintype.card α).factorial : ℝ) /
        ((m.factorial : ℝ) ^ #S * ((Fintype.card α - m * #S).factorial : ℝ)) *
        (Fintype.card β : ℝ)⁻¹ ^ (m * #S) *
        (1 - (#S : ℝ) / Fintype.card β) ^ (Fintype.card α - m * #S) := by
  classical
  have hn : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hS : #S ≤ Fintype.card β := card_le_univ S
  rw [measureReal_def, uniformOn_toReal, Set.univ_inter, Nat.card_univ, Nat.card_fun,
    Nat.card_eq_fintype_card (α := α), Nat.card_eq_fintype_card (α := β),
    Nat.card_eq_fintype_card]
  have hcard : Fintype.card {ω : α → β // ω ∈ {ω | ∀ j ∈ S, load 1 ω j = m}} =
      #{ω : α → β | ∀ j ∈ S, load 1 ω j = m} := by
    rw [Fintype.card_subtype]; simp only [Set.mem_ofPred_eq]
  rw [hcard, card_filter_forall_mem_load_eq S m]
  have hprod : ((∏ t ∈ range #S, (Fintype.card α - t * m).choose m : ℕ) : ℝ) =
      ((Fintype.card α).factorial : ℝ) /
        ((m.factorial : ℝ) ^ #S * ((Fintype.card α - m * #S).factorial : ℝ)) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast prod_choose_sub_mul_factorial (Fintype.card α) m #S hm
  rw [Nat.cast_mul, hprod, Nat.cast_pow, Nat.cast_sub hS, Nat.cast_pow]
  have hpow : (Fintype.card β : ℝ) ^ Fintype.card α =
      (Fintype.card β : ℝ) ^ (m * #S) * (Fintype.card β : ℝ) ^ (Fintype.card α - m * #S) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  rw [hpow, one_sub_div hn, div_pow, inv_pow]
  field_simp

/-- If `m * #S > card α`, no assignment can place `m` balls in each bin of `S`, so the event has
probability `0`. -/
theorem uniformOn_real_forall_mem_load_eq_zero_of_lt {α β : Type*} [Fintype α] [DecidableEq β]
    [MeasurableSpace β] (S : Finset β) {m : ℕ} (hm : Fintype.card α < m * #S) :
    (uniformOn (Set.univ : Set (α → β))).real {ω | ∀ j ∈ S, load 1 ω j = m} = 0 := by
  classical
  have hempty : {ω : α → β | ∀ j ∈ S, load 1 ω j = m} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have hdisj : (S : Set β).PairwiseDisjoint fun j ↦ univ.filter fun i : α ↦ ω i = j := by
      intro j₁ _ j₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
      intro i h₁ h₂
      exact hne (h₁.symm.trans h₂)
    have hsum : m * #S ≤ Fintype.card α := by
      calc
        m * #S = ∑ _ ∈ S, m := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = ∑ j ∈ S, #(univ.filter fun i : α ↦ ω i = j) :=
          sum_congr rfl fun j hj ↦ by simpa [load_one_apply] using (h j hj).symm
        _ = #(S.biUnion fun j ↦ univ.filter fun i : α ↦ ω i = j) := (card_biUnion hdisj).symm
        _ ≤ #(univ : Finset α) := card_le_card (subset_univ _)
        _ = Fintype.card α := card_univ
    omega
  rw [hempty, measureReal_empty]

/-- **Exact `r = 1` inclusion–exclusion formula.** The probability that every bin receives at least
one ball under the uniform law on `α → β` (with `β` nonempty) is
`∑ k ≤ card β, (-1) ^ k * C(card β, k) * (1 - k / card β) ^ card α`. -/
theorem uniformOn_real_forall_one_le_load {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    [DecidableEq β] [MeasurableSpace β] [MeasurableSingletonClass β] :
    (uniformOn (Set.univ : Set (α → β))).real {ω | ∀ j : β, (1 : ℕ) ≤ load 1 ω j} =
      ∑ k ∈ range (Fintype.card β + 1), (-1 : ℝ) ^ k * (Fintype.card β).choose k *
        (1 - (k : ℝ) / Fintype.card β) ^ Fintype.card α := by
  have heq : {ω : α → β | ∀ j : β, (1 : ℕ) ≤ load 1 ω j} = {ω | Function.Surjective ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, load_one_apply, Nat.cast_id, Finset.one_le_card,
      Finset.filter_nonempty_iff, mem_univ, true_and, Function.Surjective]
  rw [heq, uniformOn_real_surjective]

/-! ### Bonferroni truncation bounds -/

/-- The `k`-th symmetric inclusion–exclusion sum `S_k = C(n, k) * P(A_1 ∩ ⋯ ∩ A_k)` for `k` fixed
bins out of `n` each holding exactly `m` of `N` uniformly thrown balls. -/
def loadEqBonferroniTerm (N n m k : ℕ) : ℝ :=
  if m * k ≤ N then
    (n.choose k : ℝ) * ((N ! : ℝ) / ((m ! : ℝ) ^ k * ((N - m * k)! : ℝ))) *
      (n : ℝ)⁻¹ ^ (m * k) * (1 - (k : ℝ) / n) ^ (N - m * k)
  else 0

/-- The defining formula of `loadEqBonferroniTerm`, for use across module boundaries. -/
theorem loadEqBonferroniTerm_def (N n m k : ℕ) :
    loadEqBonferroniTerm N n m k =
      if m * k ≤ N then
        (n.choose k : ℝ) * ((N ! : ℝ) / ((m ! : ℝ) ^ k * ((N - m * k)! : ℝ))) *
          (n : ℝ)⁻¹ ^ (m * k) * (1 - (k : ℝ) / n) ^ (N - m * k)
      else 0 := (rfl)

/-- Summing `P(∀ j ∈ S, load 1 ω j = m)` over all `k`-subsets `S` of bins produces
`loadEqBonferroniTerm (card α) (card β) m k`. -/
private theorem sum_powersetCard_uniformOn_real_load_eq {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty β] [DecidableEq β] [MeasurableSpace β] [MeasurableSingletonClass β] (m k : ℕ) :
    ∑ S ∈ (univ : Finset β).powersetCard k,
        (uniformOn (Set.univ : Set (α → β))).real {ω | ∀ j ∈ S, load 1 ω j = m} =
      loadEqBonferroniTerm (Fintype.card α) (Fintype.card β) m k := by
  unfold loadEqBonferroniTerm
  split_ifs with hm
  · have hterm (S : Finset β) (hS : S ∈ (univ : Finset β).powersetCard k) :
        (uniformOn (Set.univ : Set (α → β))).real {ω | ∀ j ∈ S, load 1 ω j = m} =
          ((Fintype.card α)! : ℝ) /
            ((m ! : ℝ) ^ k * ((Fintype.card α - m * k)! : ℝ)) *
            (Fintype.card β : ℝ)⁻¹ ^ (m * k) *
            (1 - (k : ℝ) / Fintype.card β) ^ (Fintype.card α - m * k) := by
      have hk : #S = k := (mem_powersetCard.1 hS).right
      rw [uniformOn_real_forall_mem_load_eq_of_le S (hk.symm ▸ hm), hk]
    rw [sum_congr rfl hterm, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
    ring
  · refine sum_eq_zero fun S hS ↦ ?_
    have hk : #S = k := (mem_powersetCard.1 hS).right
    exact uniformOn_real_forall_mem_load_eq_zero_of_lt S (by rw [hk]; omega)

/-- Grouping the truncated alternating sum over subsets of `B(ω) = {j | load 1 ω j = m}` by subset
cardinality `k ≤ K`. -/
private theorem sum_powerset_filter_card_le_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (ω : α → β) (m K : ℕ) :
    ((∑ G ∈ (univ.filter fun j : β ↦ load 1 ω j = m).powerset with #G ≤ K,
        (-1 : ℤ) ^ #G : ℤ) : ℝ) =
      ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k *
        ∑ G ∈ (univ : Finset β).powersetCard k,
          if ∀ j ∈ G, load 1 ω j = m then (1 : ℝ) else 0 := by
  let B : Finset β := univ.filter fun j ↦ load 1 ω j = m
  have hpart : (B.powerset.filter fun G ↦ #G ≤ K) =
      (range (K + 1)).biUnion fun k ↦ B.powersetCard k := by
    ext G
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨fun ⟨hsub, hle⟩ ↦ ⟨#G, Nat.lt_succ_of_le hle, hsub, rfl⟩,
      fun ⟨k, hk, hsub, hcard⟩ ↦ ⟨hsub, hcard ▸ Nat.lt_succ_iff.1 hk⟩⟩
  have hdisj : ((range (K + 1) : Set ℕ).PairwiseDisjoint fun k ↦ B.powersetCard k) := by
    intro k₁ _ k₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    exact fun G h₁ h₂ ↦ hne ((mem_powersetCard.1 h₁).right.symm.trans (mem_powersetCard.1 h₂).right)
  rw [hpart, sum_biUnion hdisj]
  push_cast
  refine sum_congr rfl fun k _ ↦ ?_
  have hsub : B.powersetCard k =
      ((univ : Finset β).powersetCard k).filter (fun G ↦ ∀ j ∈ G, load 1 ω j = m) := by
    ext G
    simp only [mem_powersetCard, mem_filter, subset_univ, true_and, B]
    exact ⟨fun ⟨hGB, hk⟩ ↦ ⟨hk, fun j hj ↦ (mem_filter.1 (hGB hj)).right⟩,
      fun ⟨hk, hG⟩ ↦ ⟨fun j hj ↦ mem_filter.2 ⟨mem_univ _, hG j hj⟩, hk⟩⟩
  rw [hsub, sum_filter, mul_sum]
  refine sum_congr rfl fun G hG ↦ ?_
  split_ifs <;> simp [(mem_powersetCard.1 hG).right]

/-- Averaging the truncated alternating sum over all outcomes `ω : α → β` yields the truncated
alternating sum of `loadEqBonferroniTerm`. -/
private theorem avg_sum_powerset_filter_card_le {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace β] [MeasurableSingletonClass β] (m K : ℕ) :
    (∑ ω : α → β, ((∑ G ∈ (univ.filter fun j : β ↦ load 1 ω j = m).powerset with #G ≤ K,
        (-1 : ℤ) ^ #G : ℤ) : ℝ)) / Fintype.card (α → β) =
      ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k *
        loadEqBonferroniTerm (Fintype.card α) (Fintype.card β) m k := by
  simp_rw [sum_powerset_filter_card_le_eq, ← sum_powersetCard_uniformOn_real_load_eq]
  rw [sum_comm, Finset.sum_div]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← mul_sum, mul_div_assoc]
  congr 1
  rw [sum_comm, Finset.sum_div]
  refine sum_congr rfl fun G _ ↦ ?_
  rw [measureReal_def, uniformOn_toReal, Set.univ_inter, Nat.card_univ, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [Set.mem_ofPred_eq]

/-- Expressing `P(∀ j, load 1 ω j ≠ m)` as the average of the indicator that no bin has load `m`. -/
private theorem uniformOn_real_forall_load_ne_eq_avg {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace β] [MeasurableSingletonClass β] (m : ℕ) :
    (uniformOn (Set.univ : Set (α → β))).real {ω | ∀ j : β, load 1 ω j ≠ m} =
      (∑ ω : α → β, ((if (univ.filter fun j : β ↦ load 1 ω j = m) = ∅ then (1 : ℤ)
        else 0 : ℤ) : ℝ)) / Fintype.card (α → β) := by
  rw [measureReal_def, uniformOn_toReal, Set.univ_inter, Nat.card_univ, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Nat.cast_sum]
  congr 1
  refine sum_congr rfl fun ω _ ↦ ?_
  simp [Finset.filter_eq_empty_iff]

/-- **Upper Bonferroni bound.** The probability that no bin holds exactly `m` balls is bounded above
by every even truncation `∑ k ≤ 2 * v, (-1) ^ k * S_k`. -/
theorem uniformOn_real_forall_load_ne_le_sum_even {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [MeasurableSpace β] [MeasurableSingletonClass β] (m v : ℕ) :
    (uniformOn (Set.univ : Set (α → β))).real {ω | ∀ j : β, load 1 ω j ≠ m} ≤
      ∑ k ∈ range (2 * v + 1), (-1 : ℝ) ^ k *
        loadEqBonferroniTerm (Fintype.card α) (Fintype.card β) m k := by
  classical
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have hsum : ∑ k ∈ range (2 * v + 1), (-1 : ℝ) ^ k *
        loadEqBonferroniTerm (Fintype.card α) (Fintype.card β) m k = 1 := by
      rw [sum_eq_single 0]
      · simp [loadEqBonferroniTerm, Fintype.card_eq_zero, Nat.factorial_ne_zero]
      · intro k _ hk0
        simp [loadEqBonferroniTerm, Fintype.card_eq_zero,
          Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk0)]
      · exact fun h ↦ absurd (mem_range.2 (Nat.succ_pos _)) h
    rw [hsum]
    rcases isEmpty_or_nonempty (α → β) with hαβ | hαβ
    · simp [Measure.eq_zero_of_isEmpty (uniformOn _)]
    · rw [measureReal_def, uniformOn_toReal, div_le_one (Nat.cast_pos.2 Nat.card_pos)]
      exact_mod_cast Nat.card_mono (Set.toFinite _) Set.inter_subset_left
  · rw [← avg_sum_powerset_filter_card_le m (2 * v), uniformOn_real_forall_load_ne_eq_avg]
    refine div_le_div_of_nonneg_right (sum_le_sum fun ω _ ↦ ?_) (Nat.cast_nonneg _)
    exact_mod_cast Finset.le_sum_powerset_filter_card_le_two_mul
      (univ.filter fun j : β ↦ load 1 ω j = m) v

/-- **Lower Bonferroni bound.** For nonempty `β`, every odd truncation
`∑ k < 2 * v, (-1) ^ k * S_k` bounds the probability that no bin holds exactly `m` balls from
below. -/
theorem sum_odd_le_uniformOn_real_forall_load_ne {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    [DecidableEq β] [MeasurableSpace β] [MeasurableSingletonClass β] (m v : ℕ) :
    ∑ k ∈ range (2 * v), (-1 : ℝ) ^ k *
        loadEqBonferroniTerm (Fintype.card α) (Fintype.card β) m k ≤
      (uniformOn (Set.univ : Set (α → β))).real {ω | ∀ j : β, load 1 ω j ≠ m} := by
  classical
  cases v with
  | zero => simp [measureReal_nonneg]
  | succ v =>
    rw [show 2 * (v + 1) = (2 * v + 1) + 1 by omega,
      ← avg_sum_powerset_filter_card_le m (2 * v + 1), uniformOn_real_forall_load_ne_eq_avg]
    refine div_le_div_of_nonneg_right (sum_le_sum fun ω _ ↦ ?_) (Nat.cast_nonneg _)
    exact_mod_cast Finset.sum_powerset_filter_card_le_two_mul_add_one_le
      (univ.filter fun j : β ↦ load 1 ω j = m) v

/-! ### Asymptotics in the Erdős–Rényi regime -/

/-- In the Erdős–Rényi regime, `N(n) / (n * log n) → 1`. -/
private theorem tendsto_div_mul_log {m : ℕ} {x : ℝ} {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ ((N n : ℝ) - n * log n - m * n * log (log n) - x * n) / n)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (N n : ℝ) / (n * log n)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ ↦ log (log n) / log n) atTop (𝓝 0) :=
    ((tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hlog).congr fun n ↦ by simp
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add (hloglog.const_mul (m : ℝ))).add
    (((tendsto_const_nhds (x := x)).div_atTop hlog).add (hN.div_atTop hlog))
  rw [mul_zero, add_zero, add_zero, add_zero] at h
  refine h.congr' ((eventually_gt_atTop 1).mono fun n hn ↦ ?_)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hln : log (n : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hn)).ne'
  field_simp
  ring

/-- In the Erdős–Rényi regime, the mean load per bin `N(n) / n` tends to `+∞`. -/
private theorem tendsto_div_atTop {m : ℕ} {x : ℝ} {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ ((N n : ℝ) - n * log n - m * n * log (log n) - x * n) / n)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (N n : ℝ) / n) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (tendsto_div_mul_log hN).pos_mul_atTop zero_lt_one hlog
  refine h.congr' ((eventually_gt_atTop 1).mono fun n hn ↦ ?_)
  have hln : log (n : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hn)).ne'
  field_simp

/-- In the Erdős–Rényi regime, the ball count `N(n)` tends to `+∞`. -/
private theorem tendsto_balls_atTop {m : ℕ} {x : ℝ} {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ ((N n : ℝ) - n * log n - m * n * log (log n) - x * n) / n)
      atTop (𝓝 0)) :
    Tendsto N atTop atTop := by
  have hreal : Tendsto (fun n : ℕ ↦ (N n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_div_atTop hN)
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hn)
  exact tendsto_natCast_atTop_iff.1 hreal

/-- In the Erdős–Rényi regime, `N(n) / n² → 0`. -/
private theorem tendsto_div_sq {m : ℕ} {x : ℝ} {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ ((N n : ℝ) - n * log n - m * n * log (log n) - x * n) / n)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (N n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ log n / n) atTop (𝓝 0) :=
    ((tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ by simp
  have h := (tendsto_div_mul_log hN).mul hlog
  rw [one_mul] at h
  refine h.congr' ((eventually_gt_atTop 1).mono fun n hn ↦ ?_)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hln : log (n : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hn)).ne'
  field_simp

/-- In the Erdős–Rényi regime, `n * (N(n) / n) ^ m * exp (-N(n) / n) → exp (-x)`. -/
private theorem tendsto_natCast_mul_pow_mul_exp_neg {m : ℕ} {x : ℝ} {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ ((N n : ℝ) - n * log n - m * n * log (log n) - x * n) / n)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ((N n : ℝ) / n) ^ m * exp (-((N n : ℝ) / n)))
      atTop (𝓝 (exp (-x))) := by
  have hexp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (log n) ^ m * exp (-((N n : ℝ) / n)))
      atTop (𝓝 (exp (-x))) := by
    have h := (continuous_exp.tendsto _).comp (hN.neg.sub (tendsto_const_nhds (x := x)))
    rw [neg_zero, zero_sub] at h
    refine h.congr' ((eventually_gt_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hln : 0 < log (n : ℝ) := log_pos (by exact_mod_cast hn)
    have harg : -(((N n : ℝ) - n * log n - m * n * log (log n) - x * n) / n) - x =
        log n + m * log (log n) + -((N n : ℝ) / n) := by
      field_simp [hn0.ne']
      ring
    rw [Function.comp_apply, harg, exp_add, exp_add, exp_log hn0, exp_natCast_mul, exp_log hln]
  have h := hexp.mul ((tendsto_div_mul_log hN).pow m)
  rw [one_pow, mul_one] at h
  refine h.congr' ((eventually_gt_atTop 1).mono fun n hn ↦ ?_)
  have hln : log (n : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hn)).ne'
  rw [mul_right_comm, mul_assoc (n : ℝ), ← mul_pow]
  congr 3
  field_simp

/-! ### Vanishing of underfilled bins and convergence of factorial moments -/

/-- Upper bound for a single binomial term `n * C(N, i) * n⁻¹ ^ i * (1 - 1 / n) ^ (N - i)`. -/
private theorem single_underfilled_term_le {m i n N : ℕ} (hi : i < m) (hn : 1 ≤ n) (hiN : i ≤ N)
    (hμ : 0 < (N : ℝ) / n) :
    (n : ℝ) * (N.choose i : ℝ) * (n : ℝ)⁻¹ ^ i * (1 - 1 / (n : ℝ)) ^ (N - i) ≤
      ((n : ℝ) * ((N : ℝ) / n) ^ m * exp (-((N : ℝ) / n))) *
        (exp ((i : ℝ) / n) / i !) / ((N : ℝ) / n) ^ (m - i) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) := by rw [sub_nonneg, div_le_one hn']; exact_mod_cast hn
  have hpow : (1 - 1 / (n : ℝ)) ^ (N - i) ≤ exp (-((N : ℝ) / n)) * exp ((i : ℝ) / n) := by
    calc
      (1 - 1 / (n : ℝ)) ^ (N - i) ≤ (exp (-(1 / (n : ℝ)))) ^ (N - i) :=
        pow_le_pow_left₀ h1 (by linarith [add_one_le_exp (-(1 / (n : ℝ)))]) _
      _ = exp (-((N : ℝ) / n)) * exp ((i : ℝ) / n) := by
        rw [← exp_natCast_mul, ← exp_add, Nat.cast_sub hiN]; congr 1; ring
  calc
    (n : ℝ) * (N.choose i : ℝ) * (n : ℝ)⁻¹ ^ i * (1 - 1 / (n : ℝ)) ^ (N - i)
        ≤ (n : ℝ) * ((N : ℝ) ^ i / i !) * (n : ℝ)⁻¹ ^ i *
            (exp (-((N : ℝ) / n)) * exp ((i : ℝ) / n)) := by
          gcongr
          exact Nat.choose_le_pow_div i N
    _ = ((n : ℝ) * ((N : ℝ) / n) ^ m * exp (-((N : ℝ) / n))) *
          (exp ((i : ℝ) / n) / i !) / ((N : ℝ) / n) ^ (m - i) := by
          have hmi : ((N : ℝ) / n) ^ m = ((N : ℝ) / n) ^ i * ((N : ℝ) / n) ^ (m - i) := by
            rw [← pow_add, Nat.add_sub_of_le hi.le]
          have hden0 : ((N : ℝ) / n) ^ (m - i) ≠ 0 := pow_ne_zero _ hμ.ne'
          rw [hmi, div_pow, inv_pow]
          field_simp

/-- Each individual underfilled-bin term `i < m` in the union bound tends to `0`. -/
private theorem tendsto_underfilled_term {m i : ℕ} (hi : i < m) {x : ℝ} {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ ((N n : ℝ) - n * log n - m * n * log (log n) - x * n) / n)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ((N n).choose i : ℝ) * (n : ℝ)⁻¹ ^ i *
      (1 - 1 / (n : ℝ)) ^ (N n - i)) atTop (𝓝 0) := by
  have hnonneg : ∀ᶠ n : ℕ in atTop,
      0 ≤ (n : ℝ) * ((N n).choose i : ℝ) * (n : ℝ)⁻¹ ^ i * (1 - 1 / (n : ℝ)) ^ (N n - i) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
      rw [sub_nonneg, div_le_one (Nat.cast_pos.2 hn)]; exact_mod_cast hn
    positivity
  have hinv : Tendsto (fun n : ℕ ↦ exp ((i : ℝ) / n) / i !) atTop (𝓝 (1 / i !)) := by
    simpa using ((continuous_exp.tendsto 0).comp
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).div_const (i ! : ℝ)
  have hnum := (tendsto_natCast_mul_pow_mul_exp_neg hN).mul hinv
  have hden : Tendsto (fun n : ℕ ↦ ((N n : ℝ) / n) ^ (m - i)) atTop atTop :=
    (tendsto_pow_atTop (by omega : m - i ≠ 0)).comp (tendsto_div_atTop hN)
  refine squeeze_zero' hnonneg ?_ (hnum.div_atTop hden)
  filter_upwards [eventually_ge_atTop 1, (tendsto_balls_atTop hN).eventually_ge_atTop i,
    (tendsto_div_atTop hN).eventually_gt_atTop 0] with n hn hiN hμ
  exact single_underfilled_term_le hi hn hiN hμ

/-- **Vanishing of underfilled bins.** In the Erdős–Rényi regime with parameter `m = r - 1`, the
probability that any bin receives strictly fewer than `m` balls tends to `0`. -/
theorem tendsto_uniformOn_real_exists_load_lt (m : ℕ) (x : ℝ) {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ ((N n : ℝ) - n * log n - m * n * log (log n) - x * n) / n)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (uniformOn (Set.univ : Set (Fin (N n) → Fin n))).real
      {ω | ∃ j : Fin n, load 1 ω j < m}) atTop (𝓝 0) := by
  have hsum_lim : Tendsto (fun n : ℕ ↦ ∑ i ∈ range m,
      (n : ℝ) * ((N n).choose i : ℝ) * (n : ℝ)⁻¹ ^ i * (1 - 1 / (n : ℝ)) ^ (N n - i))
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range m) fun i hi ↦
      tendsto_underfilled_term (mem_range.1 hi) hN
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_lim
  filter_upwards [eventually_ge_atTop 1, (tendsto_balls_atTop hN).eventually_ge_atTop m]
    with n hn hm
  have : NeZero n := ⟨by omega⟩
  have hsub : {ω : Fin (N n) → Fin n | ∃ j : Fin n, load 1 ω j < m} =
      ⋃ j : Fin n, ⋃ i ∈ range m, {ω | ∀ b ∈ ({j} : Finset (Fin n)), load 1 ω b = i} := by
    ext ω; simp [mem_range]
  rw [hsub]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    ∑ j : Fin n, (uniformOn (Set.univ : Set (Fin (N n) → Fin n))).real
        (⋃ i ∈ range m, {ω | ∀ b ∈ ({j} : Finset (Fin n)), load 1 ω b = i})
        ≤ ∑ j : Fin n, ∑ i ∈ range m,
            (uniformOn (Set.univ : Set (Fin (N n) → Fin n))).real
              {ω | ∀ b ∈ ({j} : Finset (Fin n)), load 1 ω b = i} :=
          sum_le_sum fun j _ ↦ measureReal_biUnion_finset_le _ _
    _ = ∑ i ∈ range m, (n : ℝ) * ((N n).choose i : ℝ) * (n : ℝ)⁻¹ ^ i *
          (1 - 1 / (n : ℝ)) ^ (N n - i) := by
          rw [sum_comm]
          refine sum_congr rfl fun i hi ↦ ?_
          have hiN : i ≤ N n := (mem_range.1 hi).le.trans hm
          have hsingle (j : Fin n) :
              (uniformOn (Set.univ : Set (Fin (N n) → Fin n))).real
                {ω | ∀ b ∈ ({j} : Finset (Fin n)), load 1 ω b = i} =
                ((N n).choose i : ℝ) * (n : ℝ)⁻¹ ^ i * (1 - 1 / (n : ℝ)) ^ (N n - i) := by
            rw [uniformOn_real_forall_mem_load_eq_of_le {j} (by simpa using hiN)]
            simp only [card_singleton, mul_one, pow_one, Fintype.card_fin, Nat.cast_one]
            congr 2
            rw [div_eq_iff (by positivity), ← mul_assoc]
            exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hiN).symm
          simp only [sum_congr rfl fun j _ ↦ hsingle j, sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_assoc]

/-- The ratio `(N n)! / ((N n - d)! * (N n) ^ d)` tends to `1` whenever `N n → ∞`. -/
private theorem tendsto_factorial_div_factorial_mul_pow {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (d : ℕ) :
    Tendsto (fun n : ℕ ↦ ((N n)! : ℝ) / (((N n - d)! : ℝ) * (N n : ℝ) ^ d)) atTop (𝓝 1) := by
  have hreal : Tendsto (fun n : ℕ ↦ (N n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hratio : Tendsto (fun n : ℕ ↦ (N n : ℝ) / (N n : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((hreal.eventually_gt_atTop 0).mono fun n hn ↦ (div_self hn.ne').symm)
  have hinv : Tendsto (fun n : ℕ ↦ (N n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hreal
  have hch := (TauCeti.tendsto_choose_div_pow_of_tendsto_div hratio hinv d).const_mul (d ! : ℝ)
  rw [one_pow, mul_one_div_cancel (by positivity)] at hch
  refine hch.congr' ((hN.eventually_ge_atTop (d + 1)).mono fun n hd ↦ ?_)
  have hd' : d ≤ N n := by omega
  have hN0 : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hfac : ((N n).choose d : ℝ) * (d ! : ℝ) * ((N n - d)! : ℝ) = ((N n)! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hd'
  have hd0 : ((N n - d)! : ℝ) ≠ 0 := by positivity
  field_simp
  linarith [hfac]

/-- The exponential correction `((1 - k / n) * exp (k / n)) ^ (N n - m * k) * exp ((m * k) * k / n)`
tends to `1` in the Erdős–Rényi regime. -/
private theorem tendsto_one_sub_mul_exp_correction {m k : ℕ} {x : ℝ} {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ ((N n : ℝ) - n * log n - m * n * log (log n) - x * n) / n)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((1 - (k : ℝ) / n) * exp ((k : ℝ) / n)) ^ (N n - m * k) *
      exp (((m * k : ℕ) : ℝ) * ((k : ℝ) / n))) atTop (𝓝 1) := by
  have h4a : Tendsto (fun n : ℕ ↦ ((1 - (k : ℝ) / n) * exp ((k : ℝ) / n)) ^ (N n - m * k))
      atTop (𝓝 1) := by
    refine Filter.Tendsto.one_sub_mul_exp_pow
      (squeeze_zero (g := fun n : ℕ ↦ (N n : ℝ) / (n : ℝ) ^ 2 * (k : ℝ) ^ 2)
        (fun _ ↦ by positivity) (fun n ↦ ?_) ?_)
    · calc
        ((N n - m * k : ℕ) : ℝ) * ((k : ℝ) / n) ^ 2 ≤ (N n : ℝ) * ((k : ℝ) / n) ^ 2 := by
          gcongr; exact_mod_cast Nat.sub_le (N n) (m * k)
        _ = (N n : ℝ) / (n : ℝ) ^ 2 * (k : ℝ) ^ 2 := by rw [div_pow]; ring
    · simpa using (tendsto_div_sq hN).mul_const ((k : ℝ) ^ 2)
  have h4b : Tendsto (fun n : ℕ ↦ exp (((m * k : ℕ) : ℝ) * ((k : ℝ) / n))) atTop (𝓝 1) := by
    have harg : Tendsto (fun n : ℕ ↦ ((m * k : ℕ) : ℝ) * ((k : ℝ) / n)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (k : ℝ)).div_atTop
        tendsto_natCast_atTop_atTop).const_mul ((m * k : ℕ) : ℝ)
    simpa [Function.comp_def] using (continuous_exp.tendsto 0).comp harg
  simpa using h4a.mul h4b

/-- Algebraic factorisation of `loadEqBonferroniTerm` into the four asymptotic factors. -/
private theorem loadEqBonferroniTerm_eq_prod_factors {n N m k : ℕ} (hn : 1 ≤ n)
    (hNk : m * k + 1 ≤ N) :
    (n.choose k : ℝ) / (n : ℝ) ^ k *
      ((N ! : ℝ) / (((N - m * k)! : ℝ) * (N : ℝ) ^ (m * k))) *
      ((n : ℝ) * ((N : ℝ) / n) ^ m * exp (-((N : ℝ) / n)) / m !) ^ k *
      (((1 - (k : ℝ) / n) * exp ((k : ℝ) / n)) ^ (N - m * k) *
        exp (((m * k : ℕ) : ℝ) * ((k : ℝ) / n))) =
      loadEqBonferroniTerm N n m k := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hn)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ((Nat.zero_lt_succ (m * k)).trans_le hNk).ne'
  have hmk : m * k ≤ N := Nat.le_of_succ_le hNk
  have hexp : exp (-((N : ℝ) / n)) ^ k *
      (exp ((k : ℝ) / n) ^ (N - m * k) * exp (((m * k : ℕ) : ℝ) * ((k : ℝ) / n))) = 1 := by
    rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, ← exp_add, exp_eq_one_iff,
      Nat.cast_sub hmk]
    ring
  have hf : (m ! : ℝ) ^ k ≠ 0 := by positivity
  have hfk : ((N - m * k)! : ℝ) ≠ 0 := by positivity
  rw [loadEqBonferroniTerm, ite_eq_left_iff.2 (fun h ↦ absurd hmk h),
    ← mul_one ((n.choose k : ℝ) * _ * _ * _), ← hexp]
  simp only [mul_pow, div_pow, ← pow_mul, inv_pow]
  field_simp

/-- **Convergence of factorial moments / Bonferroni sums.** For every fixed `k`,
`loadEqBonferroniTerm (N n) n m k → (exp (-x) / m!) ^ k / k!`. -/
theorem tendsto_loadEqBonferroniTerm (m k : ℕ) (x : ℝ) {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ ((N n : ℝ) - n * log n - m * n * log (log n) - x * n) / n)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ loadEqBonferroniTerm (N n) n m k)
      atTop (𝓝 ((exp (-x) / m !) ^ k / k !)) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n.choose k : ℝ) / (n : ℝ) ^ k) atTop (𝓝 (1 / k !)) := by
    have hrr : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn ↦
        (div_self (Nat.cast_ne_zero.2 hn)).symm)
    simpa using TauCeti.tendsto_choose_div_pow_of_tendsto_div hrr
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) k
  have h2 := tendsto_factorial_div_factorial_mul_pow (tendsto_balls_atTop hN) (m * k)
  have h3 := ((tendsto_natCast_mul_pow_mul_exp_neg hN).div_const (m ! : ℝ)).pow k
  have h4 := tendsto_one_sub_mul_exp_correction (m := m) (k := k) hN
  have hprod := ((h1.mul h2).mul h3).mul h4
  have hlim : (1 / (k ! : ℝ) * 1) * (exp (-x) / (m ! : ℝ)) ^ k * 1 =
      (exp (-x) / (m ! : ℝ)) ^ k / (k ! : ℝ) := by ring
  rw [hlim] at hprod
  refine hprod.congr' (((eventually_ge_atTop 1).and
    ((tendsto_balls_atTop hN).eventually_ge_atTop (m * k + 1))).mono fun n ⟨hn, hNk⟩ ↦ ?_)
  exact loadEqBonferroniTerm_eq_prod_factors hn hNk

/-! ### The Erdős–Rényi covering limit -/

/-- The alternating partial sums of `(l ^ k / k!)` converge to `exp (-l)`. -/
private theorem tendsto_alternating_exp_partial (l : ℝ) :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ range K, (-1 : ℝ) ^ k * (l ^ k / k !))
      atTop (𝓝 (exp (-l))) := by
  have hsum : HasSum (fun k : ℕ ↦ (-l) ^ k / (k ! : ℝ)) (exp (-l)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-l)
  refine hsum.tendsto_sum_nat.congr fun K ↦ sum_congr rfl fun k _ ↦ ?_
  rw [neg_pow l, mul_div_assoc]

/-- **No bin has exact load `m`.** In the Erdős–Rényi regime, the probability that no bin receives
exact load `m` converges to `exp (-exp (-x) / m!)`. -/
theorem tendsto_forall_load_ne (m : ℕ) (x : ℝ) {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ ((N n : ℝ) - n * log n - m * n * log (log n) - x * n) / n)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (uniformOn (Set.univ : Set (Fin (N n) → Fin n))).real
      {ω | ∀ j : Fin n, load 1 ω j ≠ m}) atTop (𝓝 (exp (-exp (-x) / m !))) := by
  let l : ℝ := exp (-x) / (m ! : ℝ)
  have htarget : exp (-exp (-x) / (m ! : ℝ)) = exp (-l) := by rw [neg_div]
  rw [htarget, Metric.tendsto_atTop]
  intro ε hε
  have hpart := tendsto_alternating_exp_partial l
  obtain ⟨v₁, hv₁⟩ := Metric.tendsto_atTop.1
    (hpart.comp (tendsto_atTop_mono (fun v : ℕ ↦ by omega : ∀ v, v ≤ 2 * v) tendsto_id))
    (ε / 2) (half_pos hε)
  obtain ⟨v₂, hv₂⟩ := Metric.tendsto_atTop.1
    (hpart.comp (tendsto_atTop_mono (fun v : ℕ ↦ by omega : ∀ v, v ≤ 2 * v + 1) tendsto_id))
    (ε / 2) (half_pos hε)
  let v := max v₁ v₂
  have hvL := hv₁ v (le_max_left v₁ v₂)
  have hvU := hv₂ v (le_max_right v₁ v₂)
  have hlow := tendsto_finsetSum (range (2 * v)) fun k _ ↦
    (tendsto_loadEqBonferroniTerm m k x hN).const_mul ((-1 : ℝ) ^ k)
  have hup := tendsto_finsetSum (range (2 * v + 1)) fun k _ ↦
    (tendsto_loadEqBonferroniTerm m k x hN).const_mul ((-1 : ℝ) ^ k)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hlow (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hup (ε / 2) (half_pos hε)
  refine ⟨max 1 (max N₁ N₂), fun n hn ↦ ?_⟩
  have : NeZero n := ⟨by omega⟩
  have hdnL := hN₁ n (by omega)
  have hdnU := hN₂ n (by omega)
  have hle := sum_odd_le_uniformOn_real_forall_load_ne (α := Fin (N n)) (β := Fin n) m v
  have hge := uniformOn_real_forall_load_ne_le_sum_even (α := Fin (N n)) (β := Fin n) m v
  simp only [Fintype.card_fin] at hle hge
  dsimp only [Function.comp_apply] at hvL hvU
  rw [Real.dist_eq, abs_lt] at hvL hvU hdnL hdnU ⊢
  constructor <;> linarith

/-- **The Erdős–Rényi covering limit.** For `r ≥ 1`, `x : ℝ`, and `N : ℕ → ℕ` satisfying
`(N(n) - n * log n - (r - 1) * n * log (log n) - x * n) / n → 0`, the probability that every one
of `n` bins receives at least `r` of `N(n)` uniformly thrown balls tends to
`exp (-exp (-x) / (r - 1)!)`. -/
theorem tendsto_forall_le_load {r : ℕ} (hr : 1 ≤ r) (x : ℝ) {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦
      ((N n : ℝ) - n * log n - ((r : ℝ) - 1) * n * log (log n) - x * n) / n)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (uniformOn (Set.univ : Set (Fin (N n) → Fin n))).real
      {ω | ∀ j : Fin n, r ≤ load 1 ω j})
      atTop (𝓝 (exp (-exp (-x) / (r - 1)!))) := by
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub hr, Nat.cast_one]
  have hN' : Tendsto (fun n : ℕ ↦
      ((N n : ℝ) - n * log n - (r - 1 : ℕ) * n * log (log n) - x * n) / n) atTop (𝓝 0) := by
    simpa only [hcast] using hN
  have hne := tendsto_forall_load_ne (r - 1) x hN'
  have hlt := tendsto_uniformOn_real_exists_load_lt (r - 1) x hN'
  have hlow : Tendsto (fun n : ℕ ↦
      (uniformOn (Set.univ : Set (Fin (N n) → Fin n))).real {ω | ∀ j : Fin n, load 1 ω j ≠ r - 1} -
      (uniformOn (Set.univ : Set (Fin (N n) → Fin n))).real {ω | ∃ j : Fin n, load 1 ω j < r - 1})
      atTop (𝓝 (exp (-exp (-x) / (r - 1)!))) := by
    simpa using hne.sub hlt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hne (fun n ↦ ?_) (fun n ↦ ?_)
  · have hsub : {ω : Fin (N n) → Fin n | ∀ j : Fin n, load 1 ω j ≠ r - 1} ⊆
        {ω | ∀ j : Fin n, r ≤ load 1 ω j} ∪ {ω | ∃ j : Fin n, load 1 ω j < r - 1} := by
      intro ω hω
      by_cases hall : ∀ j : Fin n, r ≤ load 1 ω j
      · exact Or.inl hall
      · push Not at hall
        obtain ⟨j, hj⟩ := hall
        exact Or.inr ⟨j, by have := hω j; omega⟩
    have hle :=
      (measureReal_mono (μ := uniformOn (Set.univ : Set (Fin (N n) → Fin n))) hsub).trans
        (measureReal_union_le _ _)
    linarith
  · exact measureReal_mono fun ω hω j ↦ by have := hω j; omega

/-- **The coupon collector Gumbel limit (`r = 1`).** If `N(n) = n * log n + x * n + o(n)`, the
probability that every bin receives at least one ball tends to `exp (-exp (-x))`. -/
theorem tendsto_forall_one_le_load (x : ℝ) {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ ((N n : ℝ) - n * log n - x * n) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (uniformOn (Set.univ : Set (Fin (N n) → Fin n))).real
      {ω | ∀ j : Fin n, (1 : ℕ) ≤ load 1 ω j}) atTop (𝓝 (exp (-exp (-x)))) := by
  have h := tendsto_forall_le_load (r := 1) le_rfl x (by simpa using hN)
  simpa using h

/-! ### Finite-sample checks and sharpness examples -/

/-- Exact coupon collector probabilities for `(n, N) = (2, 3)`, `(3, 4)`, `(3, 5)`. -/
example :
    (uniformOn (Set.univ : Set (Fin 3 → Fin 2))).real {ω | ∀ j : Fin 2, (1 : ℕ) ≤ load 1 ω j} =
      3 / 4 ∧
    (uniformOn (Set.univ : Set (Fin 4 → Fin 3))).real {ω | ∀ j : Fin 3, (1 : ℕ) ≤ load 1 ω j} =
      4 / 9 ∧
    (uniformOn (Set.univ : Set (Fin 5 → Fin 3))).real {ω | ∀ j : Fin 3, (1 : ℕ) ≤ load 1 ω j} =
      50 / 81 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [uniformOn_real_forall_one_le_load]
      simp [Finset.sum_range_succ]
      norm_num

/-- Sharpness of `1 ≤ r` in `tendsto_forall_le_load`: at `r = 0` and `x = 0`, the sequence
`N(n) = ⌊n * log n - n * log (log n)⌋₊` satisfies the asymptotic scaling hypothesis, yet every bin
trivially holds at least `0` balls with probability `1 ≠ exp (-exp (-0) / (0 - 1)!)`. -/
example :
    let N : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) * log n - n * log (log n)⌋₊
    Tendsto (fun n : ℕ ↦
      ((N n : ℝ) - n * log n - (((0 : ℕ) : ℝ) - 1) * n * log (log n) - (0 : ℝ) * n) / n)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (uniformOn (Set.univ : Set (Fin (N n) → Fin n))).real
      {ω | ∀ j : Fin n, (0 : ℕ) ≤ load 1 ω j}) atTop (𝓝 1) ∧
    (1 : ℝ) ≠ exp (-exp (-0) / ((0 - 1 : ℕ)! : ℝ)) := by
  intro N
  have hnonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ (n : ℝ) * log n - n * log (log n) := by
    intro n hn
    rcases eq_or_lt_of_le hn with rfl | hgt
    · simp
    · have hln : 0 < log (n : ℝ) := log_pos (by exact_mod_cast hgt)
      have hll : log (log (n : ℝ)) ≤ log (n : ℝ) := by linarith [log_le_sub_one_of_pos hln]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).neg)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hfl := Nat.sub_one_lt_floor ((n : ℝ) * log n - n * log (log n))
      rw [show -((n : ℝ)⁻¹) = (-1 : ℝ) / n by ring,
        show ((N n : ℝ) - n * log n - (((0 : ℕ) : ℝ) - 1) * n * log (log n) - (0 : ℝ) * n) =
          (N n : ℝ) - ((n : ℝ) * log n - n * log (log n)) by ring]
      exact div_le_div_of_nonneg_right (by linarith) hn0.le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hfl := Nat.floor_le (hnonneg n hn)
      rw [show ((N n : ℝ) - n * log n - (((0 : ℕ) : ℝ) - 1) * n * log (log n) - (0 : ℝ) * n) =
        (N n : ℝ) - ((n : ℝ) * log n - n * log (log n)) by ring]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hn0.le
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have : NeZero n := ⟨by omega⟩
    dsimp only
    rw [show {ω : Fin (N n) → Fin n | ∀ j : Fin n, (0 : ℕ) ≤ load 1 ω j} = Set.univ by
      ext ω; simp, measureReal_def, uniformOn_toReal, Set.inter_self,
      div_self (Nat.cast_ne_zero.2 Nat.card_pos.ne')]
  · simp only [neg_zero, exp_zero, Nat.zero_sub, Nat.factorial_zero, Nat.cast_one, div_one]
    exact (exp_lt_one_iff.2 (by norm_num)).ne'

/-- Sharpness of `[Nonempty β]` in `uniformOn_real_forall_mem_load_eq_of_le`: on `Fin 1 → Fin 0`,
the uniform measure is zero, whereas the multinomial formula evaluates to `1` for `S = ∅`. -/
example :
    (uniformOn (Set.univ : Set (Fin 1 → Fin 0))).real
      {ω | ∀ j ∈ (∅ : Finset (Fin 0)), load 1 ω j = 0} = 0 ∧
    ((Fintype.card (Fin 1))! : ℝ) /
      ((0 ! : ℝ) ^ #(∅ : Finset (Fin 0)) *
        ((Fintype.card (Fin 1) - 0 * #(∅ : Finset (Fin 0)))! : ℝ)) *
      (Fintype.card (Fin 0) : ℝ)⁻¹ ^ (0 * #(∅ : Finset (Fin 0))) *
      (1 - (#(∅ : Finset (Fin 0)) : ℝ) / Fintype.card (Fin 0)) ^
        (Fintype.card (Fin 1) - 0 * #(∅ : Finset (Fin 0))) = 1 := by
  constructor
  · simp [Measure.eq_zero_of_isEmpty (uniformOn _)]
  · norm_num

end TauCeti.Probability
