/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Cover
public import Mathlib.Order.RelSeries
import Mathlib.Data.Fintype.EquivFin

/-!
# Sums over the strictly increasing chains between two elements

In a finite preordered set `α`, the strictly increasing chains `a = k₀ < k₁ < ⋯ < k_m = b` are the
`LTSeries α` with head `a` and last element `b`, and there are finitely many of them. A chain of
positive length is its first element followed by a chain starting strictly above it, so a sum over
the chains from `a` to `b` of a quantity read off the list of vertices of the chain, vanishing on
the chains of length zero, is a sum over the chains from the elements above `a` to `b`, with `a`
put in front. This is the recursion along which sums over strictly increasing paths, such as the
terms of homological perturbation along a triangular perturbation, are computed.

A strict chain enumerating the entire preorder forces totality and ends at a greatest element.

The file also has the evaluation lemmas for parts of a series, and the chain read backwards.
Mathlib's `RelSeries.reverse` is a series for the inverse relation, and `LTSeries.dual` is the same
series as a strictly increasing chain in the order dual.

## Main definitions

* `LTSeries.dual`: the chain in `αᵒᵈ` with the terms in the opposite order.

## Main results

* `RelSeries.eq_singleton_last`: a series of length zero is the singleton of its last element.
* `RelSeries.exists_succ_eq_last_and_castSucc_eq_last_eraseLast`: a series of nonzero length has a
  last step, from `p.eraseLast.last` to `p.last`.
* `RelSeries.take_apply`: evaluating `p.take i` at index `k` gives `p k`.
* `RelSeries.drop_apply`: evaluating `p.drop i` at index `k` gives `p (i + k)`.
* `RelSeries.apply_eq_of_eq`: equal series agree at every common index.
* `LTSeries.map_apply`: evaluating `p.map f` at index `i` gives `f (p i)`.
* `RelSeries.finite_covBy`: instance: a finite preorder has finitely many saturated chains.
* `LTSeries.sum_toList_eq_sum_cons`: the recursion for sums over the chains from `a` to `b`.
* `RelSeries.apply_head_add_length_nsmul_le`, `LTSeries.apply_head_add_length_nsmul_le`: a function
  which grows by at least `c` from each term to the next grows by at least `n • c` along a series of
  length `n`.
-/

public section

open Finset

namespace RelSeries

variable {α : Type*} {r : SetRel α α}

/-- A series of length zero is the singleton series of its last element. -/
theorem eq_singleton_last (p : RelSeries r) (hp : p.length = 0) :
    p = RelSeries.singleton r p.last := by
  apply RelSeries.toList_injective
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (show p.toList.length = 1 by simp [hp])
  have hlast := p.getLast_toList
  simp only [ha, List.getLast_singleton] at hlast
  rw [ha, RelSeries.toList_singleton, hlast]

/-- A series of nonzero length has a last step, from `p.eraseLast.last` to `p.last`. -/
theorem exists_succ_eq_last_and_castSucc_eq_last_eraseLast (p : RelSeries r) (hp : p.length ≠ 0) :
    ∃ j : Fin p.length, p j.succ = p.last ∧ p j.castSucc = p.eraseLast.last := by
  refine ⟨⟨p.length - 1, by omega⟩, ?_, ?_⟩
  · rw [← p.apply_last]
    exact congrArg p (Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega))
  · rw [p.last_eraseLast]
    simp [Fin.castSucc_mk, Nat.pred_eq_sub_one]

/-- Evaluating `p.take i` at index `k` gives the `k`-th entry of `p`. -/
@[simp]
theorem take_apply (p : RelSeries r) (i : Fin (p.length + 1))
    (k : Fin ((p.take i).length + 1)) :
    p.take i k = p ⟨k, by have := k.isLt; have := p.take_length i; omega⟩ :=
  -- Unfolds Mathlib's `RelSeries.take` once; Mathlib has no evaluation lemma for `take`.
  congrArg p (Fin.ext rfl)

/-- Evaluating `p.drop i` at index `k` gives the `(i + k)`-th entry of `p`. -/
@[simp]
theorem drop_apply (p : RelSeries r) (i : Fin (p.length + 1))
    (k : Fin ((p.drop i).length + 1)) :
    p.drop i k = p ⟨(i : ℕ) + k, by have := k.isLt; have := p.drop_length i; omega⟩ := by
  -- Unfolds Mathlib's `RelSeries.drop` once; Mathlib has no evaluation lemma for `drop`.
  exact congrArg p (Fin.ext (by dsimp only [RelSeries.drop, Fin.val_cast]; omega))

/-- Equal series agree at every common index. -/
theorem apply_eq_of_eq {p q : RelSeries r} (h : p = q) {m : ℕ} (hp : m < p.length + 1)
    (hq : m < q.length + 1) : p ⟨m, hp⟩ = q ⟨m, hq⟩ := by
  subst h
  rfl

/-- A function `f` with `f a + c ≤ f b` whenever `a` is related to `b` satisfies
`f x₀ + n • c ≤ f xₙ` for every series `x₀, x₁, …, xₙ` of the relation. -/
theorem apply_head_add_length_nsmul_le {G : Type*} [AddMonoid G] [Preorder G] [AddRightMono G]
    {f : α → G} {c : G} (p : RelSeries r) (hf : ∀ ⦃a b⦄, (a, b) ∈ r → f a + c ≤ f b) :
    f p.head + p.length • c ≤ f p.last := by
  suffices h : ∀ i : Fin (p.length + 1), f p.head + (i : ℕ) • c ≤ f (p i) from h (Fin.last _)
  intro i
  induction i using Fin.induction with
  | zero => simp [RelSeries.head]
  | succ i ih =>
    rw [Fin.val_succ, succ_nsmul, ← add_assoc]
    rw [Fin.val_castSucc] at ih
    exact (add_le_add_left ih c).trans (hf (p.step i))

/-- A finite preorder has only finitely many saturated chains: forgetting that the steps
are covers embeds them into the finite type `LTSeries α`. -/
instance finite_covBy {α : Type*} [Preorder α] [Finite α] :
    Finite (RelSeries {(a, b) : α × α | a ⋖ b}) := by
  classical
  have := Fintype.ofFinite α
  exact Finite.of_injective (fun s : RelSeries {(a, b) : α × α | a ⋖ b} =>
    (s.map ⟨id, fun h => CovBy.lt h⟩ : LTSeries α)) fun s₁ s₂ h => by
    have hlen : s₁.length = s₂.length := by
      simpa using congrArg RelSeries.length h
    refine RelSeries.ext hlen (funext fun k => ?_)
    have h1 : (s₁.map ⟨id, fun h => CovBy.lt h⟩ : LTSeries α) k =
        (s₂.map ⟨id, fun h => CovBy.lt h⟩ : LTSeries α)
          (k.cast (congrArg (· + 1) hlen) : Fin (s₂.length + 1)) :=
      apply_eq_of_eq h (by simp) (by simp [← hlen])
    simpa using h1

end RelSeries

namespace LTSeries

/-- A strict chain with as many entries as the type has elements visits every element. -/
theorem surjective_of_length_succ_eq_card {α : Type*} [Preorder α] [Fintype α]
    (c : LTSeries α) (hc : c.length + 1 = Fintype.card α) : Function.Surjective c :=
  ((Fintype.bijective_iff_injective_and_card c).mpr
    ⟨c.strictMono.injective, by simpa only [Fintype.card_fin] using hc⟩).surjective

/-- The last entry of a surjective strict chain is greatest. -/
theorem isGreatest_last_of_surjective {α : Type*} [Preorder α]
    (c : LTSeries α) (hs : Function.Surjective c) : IsGreatest Set.univ c.last := by
  refine ⟨Set.mem_univ _, ?_⟩
  intro i _
  obtain ⟨k, rfl⟩ := hs i
  exact c.monotone (Fin.le_last k)

/-- A preorder admitting a surjective strict chain is total. -/
theorem total_of_surjective {α : Type*} [Preorder α]
    (c : LTSeries α) (hs : Function.Surjective c) : Std.Total (α := α) (· ≤ ·) := by
  constructor
  intro i j
  obtain ⟨k, rfl⟩ := hs i
  obtain ⟨l, rfl⟩ := hs j
  exact (le_total k l).imp (fun hkl ↦ c.monotone hkl) (fun hlk ↦ c.monotone hlk)

/-- Evaluating `p.map f` at index `i` gives the image under `f` of the `i`-th entry of `p`.

The index runs over `Fin ((p.map f hf).length + 1)`, the type of the indices in a statement about
the series `p.map f hf`. Mathlib's `LTSeries.map_toFun` has the index type `Fin (p.length + 1)`,
and so `simp` does not use it there. -/
@[simp]
theorem map_apply {α β : Type*} [Preorder α] [Preorder β] (p : LTSeries α) (f : α → β)
    (hf : StrictMono f) (i : Fin ((p.map f hf).length + 1)) : p.map f hf i = f (p i) :=
  (rfl)

section Dual

open OrderDual

variable {α : Type*} [Preorder α]

/-- The chain `p` read backwards, as a strictly increasing chain in the order dual. -/
-- Exposed so that `p.dual.length` reduces to `p.length` in the types of indices.
@[expose, simps! length]
def dual (p : LTSeries α) : LTSeries αᵒᵈ :=
  p.reverse.map ⟨toDual, fun h ↦ toDual_lt_toDual.2 (SetRel.mem_inv.1 h)⟩

/-- The term `i` of the dual chain is the term `i.rev` of the chain. -/
@[simp]
theorem dual_apply (p : LTSeries α) (i : Fin (p.length + 1)) : p.dual i = toDual (p i.rev) :=
  (rfl)

/-- The dual chain starts at the last term of the chain. -/
@[simp]
theorem head_dual (p : LTSeries α) : p.dual.head = toDual p.last := by
  rw [dual, RelSeries.head_map, RelSeries.head_reverse]
  -- The relation homomorphism in `dual` is `toDual` on terms.
  rfl

/-- The dual chain ends at the head of the chain. -/
@[simp]
theorem last_dual (p : LTSeries α) : p.dual.last = toDual p.head := by
  rw [dual, RelSeries.last_map, RelSeries.last_reverse]
  -- The relation homomorphism in `dual` is `toDual` on terms.
  rfl

/-- Reading a chain backwards twice gives the chain. -/
@[simp]
theorem dual_dual (p : LTSeries α) : p.dual.dual = p :=
  -- `αᵒᵈᵒᵈ` is `α` by definition, and the term `i` of the double dual is the term `i.rev.rev`.
  RelSeries.ext rfl (funext fun i ↦ congrArg p (Fin.rev_rev i))

end Dual

/-- A function `f` with `f a + c ≤ f b` for all `a < b` satisfies `f k₀ + n • c ≤ f kₙ` for every
strictly increasing chain `k₀ < k₁ < ⋯ < kₙ`. -/
theorem apply_head_add_length_nsmul_le {α G : Type*} [Preorder α] [AddMonoid G] [Preorder G]
    [AddRightMono G] {f : α → G} {c : G} (p : LTSeries α) (hf : ∀ ⦃a b⦄, a < b → f a + c ≤ f b) :
    f p.head + p.length • c ≤ f p.last :=
  RelSeries.apply_head_add_length_nsmul_le p fun _ _ h ↦ hf (by simpa using h)

variable {α : Type*} [Preorder α] [Fintype α] [DecidableLT α] [DecidableEq α]
  {M : Type*} [AddCommMonoid M]

/-- **Sums over strictly increasing chains, recursing from the start.** Let `F` be a function of
lists vanishing on the lists with one entry, that is, on the vertex lists of the chains of length
zero. Then the sum of `F` over the vertex lists of the strictly increasing chains from `a` to `b`
is the sum, over the chains `q` from an element strictly above `a` to `b`, of `F (a :: q)`. -/
theorem sum_toList_eq_sum_cons (F : List α → M) (hF : ∀ x, F [x] = 0) (a b : α) :
    ∑ p : LTSeries α with p.head = a ∧ p.last = b, F p.toList =
      ∑ q : LTSeries α with a < q.head ∧ q.last = b, F (a :: q.toList) := by
  rw [← sum_filter_add_sum_filter_not _ fun p : LTSeries α ↦ p.length = 0]
  -- The chains of length zero contribute nothing.
  rw [sum_eq_zero fun p hp ↦ by
    rw [p.eq_singleton_last (mem_filter.1 hp).2, RelSeries.toList_singleton, hF], zero_add]
  -- The chains of positive length are the chains from above `a`, with `a` put in front.
  refine sum_bij' (fun p hp ↦ p.tail (mem_filter.1 hp).2)
    (fun q hq ↦ q.cons a (mem_filter.1 hq).2.1) (fun p hp ↦ ?_) (fun q hq ↦ ?_)
    (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
  · have hp' := mem_filter.1 hp
    simp only [mem_filter, mem_univ, true_and] at hp' ⊢
    refine ⟨hp'.1.1 ▸ p.step ⟨0, Nat.pos_of_ne_zero hp'.2⟩, ?_⟩
    rw [RelSeries.last_tail, hp'.1.2]
  · have hq' := mem_filter.1 hq
    simp only [mem_filter, mem_univ, true_and] at hq' ⊢
    exact ⟨⟨RelSeries.head_cons _ _ _, by rw [RelSeries.last_cons, hq'.2]⟩, by simp⟩
  · have hp' := mem_filter.1 hp
    simp only [mem_filter, mem_univ, true_and] at hp'
    obtain ⟨⟨rfl, -⟩, h0⟩ := hp'
    exact RelSeries.cons_self_tail h0
  · exact RelSeries.tail_cons _ _ _
  · have hp' := mem_filter.1 hp
    simp only [mem_filter, mem_univ, true_and] at hp'
    have h := List.cons_head_tail p.toList_ne_nil
    rw [RelSeries.head_toList, hp'.1.1] at h
    rw [RelSeries.toList_tail, h]

end LTSeries
