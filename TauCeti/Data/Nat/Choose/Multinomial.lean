/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Factorization

/-!
# Multiplicities of primes in multinomial coefficients, and fiber counts

Successively choosing the parts of a multinomial coefficient lets us apply the binomial
multiplicity bound from Kummer's theorem to each choice. The resulting size bound is useful
for clearing multinomial denominators in a local ring.

Inducting on the target finset by successive choices of fibers counts functions `e : ι → α` whose
fiber cardinalities equal a given tuple `k` with `∑ j, k j = Fintype.card ι`: there are
`Nat.multinomial Finset.univ k` such functions (`TauCeti.card_filter_count_eq_multinomial`).
-/

public section

namespace Finset

/-- The multiplicity of `p` in a multinomial coefficient for `s.card` parts is bounded by
`s.card - 1` times the base-`p` logarithm of the sum of the parts. -/
theorem factorization_multinomial_le_mul_log {ι : Type*} (s : Finset ι) (a : ι → ℕ) (p : ℕ) :
    (Nat.multinomial s a).factorization p ≤ (s.card - 1) * Nat.log p (∑ i ∈ s, a i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have hcard : 1 ≤ s.card := hs.card_pos
    rw [Nat.multinomial_cons hi, Nat.factorization_mul
      (Nat.choose_pos (Nat.le_add_right _ _)).ne' (Nat.multinomial_pos s a).ne', Finsupp.add_apply,
      sum_cons, card_cons, Nat.add_sub_cancel]
    calc
      _ ≤ Nat.log p (a i + ∑ j ∈ s, a j) + (s.card - 1) * Nat.log p (a i + ∑ j ∈ s, a j) :=
        add_le_add Nat.factorization_choose_le_log
          (ih.trans (Nat.mul_le_mul_left _ (Nat.log_mono_right (Nat.le_add_left _ _))))
      _ = _ := by rw [← one_add_mul, Nat.add_comm 1, Nat.sub_add_cancel hcard]

end Finset

namespace TauCeti

open Finset

private lemma card_filter_eq_sdiff {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {a : α} {s : Finset α} (ha : a ∉ s) (t A : Finset ι) (e : ↥t → α) (e' : ↥(t \ A) → α)
    (he : ∀ x : ↥(t \ A), e ⟨x.val, (mem_sdiff.mp x.property).1⟩ = e' x)
    (ha_eq : ∀ x : ↥t, e x = a ↔ x.val ∈ A) {j : α} (hj : j ∈ s) :
    #{x : ↥t | e x = j} = #{x : ↥(t \ A) | e' x = j} := by
  classical
  have hja : j ≠ a := ne_of_mem_of_not_mem hj ha
  refine card_bij (fun x hx => ⟨x.val, mem_sdiff.mpr ⟨x.property, fun hxA =>
      hja ((mem_filter.mp hx).2.symm.trans ((ha_eq x).mpr hxA))⟩⟩)
    (fun x hx => mem_filter.mpr ⟨mem_univ _, by rw [← he]; exact (mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : ↥(t \ A) → ι) h))
    fun y hy => ⟨⟨y.val, (mem_sdiff.mp y.property).1⟩,
      mem_filter.mpr ⟨mem_univ _, by rw [he]; exact (mem_filter.mp hy).2⟩, rfl⟩

private lemma card_fiber_count_cons_fiber_ext {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {a : α} {s : Finset α} (ha : a ∉ s) (t : Finset ι) (k : α → ℕ) {A : Finset ι}
    (hAt : A ⊆ t) (hAc : #A = k a) {e' : ↥(t \ A) → α}
    (he' : e' ∈ (Fintype.piFinset fun _ : ↥(t \ A) => s).filter
      (fun e' => ∀ j ∈ s, #{x : ↥(t \ A) | e' x = j} = k j)) :
    ∃ e ∈ {e ∈ (Fintype.piFinset fun _ : ↥t => insert a s).filter
        (fun e => ∀ j ∈ insert a s, #{x : ↥t | e x = j} = k j) |
        (t.filter fun i => ∃ hi : i ∈ t, e ⟨i, hi⟩ = a) = A},
      (fun x : ↥(t \ A) => e ⟨x.val, (mem_sdiff.mp x.property).1⟩) = e' := by
  classical
  rcases mem_filter.mp he' with ⟨hpi', hk'⟩
  let e : ↥t → α := fun x =>
    if hx : x.val ∈ A then a else e' ⟨x.val, mem_sdiff.mpr ⟨x.property, hx⟩⟩
  have ha_eq (x : ↥t) : e x = a ↔ x.val ∈ A := by
    dsimp only [e]; split_ifs with hx
    · exact ⟨fun _ => hx, fun _ => rfl⟩
    · exact ⟨fun h => (ha (by rw [← h]; exact Fintype.mem_piFinset.mp hpi' _)).elim,
        fun hx' => (hx hx').elim⟩
  refine ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun x => ?_, ?_⟩, ?_⟩,
      funext fun x => by dsimp only [e]; simp [(mem_sdiff.mp x.property).2]⟩
  · dsimp only [e]; split_ifs with hx
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (Fintype.mem_piFinset.mp hpi' _)
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · rw [← hAc]
      exact card_bij (fun x _ => x.val) (fun x hx => (ha_eq x).mp (mem_filter.mp hx).2)
        (fun _ _ _ _ h => Subtype.ext h) fun i hi => ⟨⟨i, hAt hi⟩, mem_filter.mpr
          ⟨mem_univ _, (ha_eq ⟨i, hAt hi⟩).mpr hi⟩, rfl⟩
    · rw [card_filter_eq_sdiff ha t A e e' (fun x => by
          dsimp only [e]; simp [(mem_sdiff.mp x.property).2]) ha_eq hj]
      exact hk' j hj
  · ext i; simp only [mem_filter]
    exact ⟨fun ⟨hi, _, h⟩ => (ha_eq ⟨i, hi⟩).mp h, fun hiA => ⟨hAt hiA, hAt hiA,
      (ha_eq ⟨i, hAt hiA⟩).mpr hiA⟩⟩

private lemma card_fiber_count_cons_fiber {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {a : α} {s : Finset α} (ha : a ∉ s) (t : Finset ι) (k : α → ℕ) (A : Finset ι)
    (hA : A ∈ t.powersetCard (k a)) :
    #{e ∈ (Fintype.piFinset fun _ : ↥t => insert a s).filter
        (fun e => ∀ j ∈ insert a s, #{x : ↥t | e x = j} = k j) |
        (t.filter fun i => ∃ hi : i ∈ t, e ⟨i, hi⟩ = a) = A} =
      #((Fintype.piFinset fun _ : ↥(t \ A) => s).filter
        (fun e' => ∀ j ∈ s, #{x : ↥(t \ A) | e' x = j} = k j)) := by
  classical
  have hAt : A ⊆ t := (mem_powersetCard.mp hA).1
  have hAc : #A = k a := (mem_powersetCard.mp hA).2
  refine card_bij (fun e _ x => e ⟨x.val, (mem_sdiff.mp x.property).1⟩) ?_ ?_ fun _ he' => by
    obtain ⟨e, he, h⟩ := card_fiber_count_cons_fiber_ext ha t k hAt hAc he'
    exact ⟨e, by convert he, h⟩
  · intro e he
    rcases mem_filter.mp he with ⟨heE, hfA⟩
    rcases mem_filter.mp heE with ⟨hpi, hk⟩
    have ha_eq (x : ↥t) : e x = a ↔ x.val ∈ A := by
      rw [← hfA, mem_filter]; exact ⟨fun h => ⟨x.property, x.property, h⟩, fun ⟨_, _, h⟩ => h⟩
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun x => ?_, fun j hj => ?_⟩
    · rcases mem_insert.mp (Fintype.mem_piFinset.mp hpi ⟨x.val, (mem_sdiff.mp x.property).1⟩) with
          h | h
      · exact ((mem_sdiff.mp x.property).2 ((ha_eq _).mp h)).elim
      · exact h
    · rw [← card_filter_eq_sdiff ha t A e _ (fun _ => rfl) ha_eq hj]
      exact hk j (mem_insert_of_mem hj)
  · intro e₁ he₁ e₂ he₂ h
    rcases mem_filter.mp he₁ with ⟨_, hf₁⟩
    rcases mem_filter.mp he₂ with ⟨_, hf₂⟩
    ext x
    by_cases hxA : x.val ∈ A
    · have h1 : e₁ x = a := by rw [← hf₁] at hxA; exact (mem_filter.mp hxA).2.choose_spec
      have h2 : e₂ x = a := by rw [← hf₂] at hxA; exact (mem_filter.mp hxA).2.choose_spec
      exact h1.trans h2.symm
    · exact congr_fun h ⟨x.val, mem_sdiff.mpr ⟨x.property, hxA⟩⟩

private lemma piAntidiag_update_zero {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {a : α} {s : Finset α} (ha : a ∉ s) {t A : Finset ι} {k : α → ℕ}
    (hk : k ∈ piAntidiag (cons a s ha) t.card) (hA : A ∈ t.powersetCard (k a)) :
    Function.update k a 0 ∈ piAntidiag s (t \ A).card := by
  rcases mem_piAntidiag.mp hk with ⟨hsum, hsupp⟩
  have hsum_ins : k a + ∑ j ∈ s, k j = t.card := by rw [← sum_cons (f := k) ha, hsum]
  have hk'_eq : ∀ j ∈ s, Function.update k a 0 j = k j := fun j hj =>
    Function.update_of_ne (ne_of_mem_of_not_mem hj ha) 0 k
  rw [mem_piAntidiag]
  have hsum' : ∑ j ∈ s, Function.update k a 0 j = (t \ A).card := by
    rw [sum_congr rfl hk'_eq, card_sdiff_of_subset (mem_powersetCard.mp hA).1,
      (mem_powersetCard.mp hA).2, ← hsum_ins]
    exact (Nat.add_sub_cancel_left _ _).symm
  refine ⟨hsum', fun j hj => ?_⟩
  rcases eq_or_ne j a with rfl | hja
  · exact absurd (Function.update_self j 0 k) hj
  · rw [Function.update_of_ne hja 0 k] at hj
    exact (mem_insert.mp (by rw [← cons_eq_insert a s ha]; exact hsupp j hj)).resolve_left hja

private lemma card_fiber_count_aux {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset α) : ∀ (t : Finset ι) (k : α → ℕ),
    k ∈ piAntidiag s t.card →
    #{e ∈ Fintype.piFinset fun _ : ↥t => s |
        ∀ j ∈ s, #{x : ↥t | e x = j} = k j} = Nat.multinomial s k := by
  induction s using Finset.cons_induction with
  | empty =>
    intro t k hk
    have : IsEmpty ↥t := ⟨fun x => by
      have h0 : t.card = 0 := (mem_piAntidiag.mp hk).1.symm.trans sum_empty
      have := card_pos.mpr ⟨x.val, x.property⟩
      omega⟩
    have huniv : (Fintype.piFinset fun _ : ↥t => (∅ : Finset α)).filter
        (fun e => ∀ j ∈ (∅ : Finset α), #{x : ↥t | e x = j} = k j) = univ := by
      ext e; simp only [mem_filter, Fintype.mem_piFinset, mem_univ, iff_true]
      exact ⟨fun x => IsEmpty.elim this x, fun j hj => absurd hj (notMem_empty j)⟩
    let _ : Unique (↥t → α) :=
      ⟨⟨fun x => IsEmpty.elim this x⟩, fun _ => funext fun x => IsEmpty.elim this x⟩
    rw [huniv, card_univ, Fintype.card_unique, Nat.multinomial_empty]
  | cons a s ha ih =>
    intro t k hk
    have hsum : (cons a s ha).sum k = t.card := (mem_piAntidiag.mp hk).1
    rw [cons_eq_insert]
    let E := (Fintype.piFinset fun _ : ↥t => insert a s).filter
      (fun e => ∀ j ∈ insert a s, #{x : ↥t | e x = j} = k j)
    let f (e : ↥t → α) : Finset ι := t.filter fun i => ∃ hi : i ∈ t, e ⟨i, hi⟩ = a
    have hmaps : ∀ e ∈ E, f e ∈ t.powersetCard (k a) := fun e he => by
      rw [mem_powersetCard]; refine ⟨filter_subset _ _, ?_⟩
      rw [← (mem_filter.mp he).2 a (mem_insert_self _ _)]
      exact card_bij (fun i hi => ⟨i, (mem_filter.mp hi).1⟩)
        (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.choose_spec⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h) fun x hx =>
          ⟨x.val, mem_filter.mpr ⟨x.property, x.property, (mem_filter.mp hx).2⟩, rfl⟩
    rw [card_eq_sum_card_fiberwise hmaps]
    have hconst : ∀ A ∈ t.powersetCard (k a), #{e ∈ E | f e = A} = Nat.multinomial s k := by
      intro A hA
      rw [card_fiber_count_cons_fiber ha t k A hA]
      have hk'_eq : ∀ j ∈ s, Function.update k a 0 j = k j := fun j hj =>
        Function.update_of_ne (ne_of_mem_of_not_mem hj ha) 0 k
      have hih := ih (t \ A) (Function.update k a 0) (piAntidiag_update_zero ha hk hA)
      rw [Nat.multinomial_congr hk'_eq] at hih
      rw [← hih]
      exact congrArg card (filter_congr fun _ _ => forall₂_congr fun j hj => by rw [hk'_eq j hj])
    rw [sum_congr rfl hconst, sum_const, card_powersetCard, smul_eq_mul]
    rw [← cons_eq_insert a s ha, Nat.multinomial_cons ha, ← sum_cons ha, ← hsum]

/-- The number of functions `e : ι → α` whose fiber cardinalities `j ↦ #{i | e i = j}` equal a
given tuple `k ∈ piAntidiag Finset.univ (Fintype.card ι)` is `Nat.multinomial Finset.univ k`. -/
theorem card_filter_count_eq_multinomial {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {k : α → ℕ}
    (hk : k ∈ piAntidiag (univ : Finset α) (Fintype.card ι)) :
    #{e : ι → α | (fun j : α => #{i : ι | e i = j}) = k} = Nat.multinomial univ k := by
  have hk' : k ∈ piAntidiag (univ : Finset α) (univ : Finset ι).card := by
    simpa [card_univ] using hk
  rw [← card_fiber_count_aux (univ : Finset α) (univ : Finset ι) k hk']
  refine card_bij (fun e _ x => e x.val) (fun e he => ?_)
    (fun e₁ _ e₂ _ h => funext fun i => congr_fun h ⟨i, mem_univ i⟩)
    fun e he => ⟨fun i => e ⟨i, mem_univ i⟩, ?_, rfl⟩
  · have hke := (mem_filter.mp he).2
    simp only [mem_filter]
    refine ⟨Fintype.mem_piFinset.mpr fun _ => mem_univ _, fun j _ => ?_⟩
    rw [← congr_fun hke j]
    exact card_bij (fun x _ => x.val)
      (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
      (fun x₁ _ x₂ _ h => Subtype.ext h) fun i hi =>
        ⟨⟨i, mem_univ i⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, rfl⟩
  · simp only [mem_filter] at he
    have hke := he.2
    simp only [mem_filter]
    refine ⟨mem_univ _, funext fun j => ?_⟩
    rw [← hke j (mem_univ j)]
    exact card_bij (fun i _ => ⟨i, mem_univ i⟩)
      (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h) fun x hx =>
        ⟨x.val, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, rfl⟩

end TauCeti
