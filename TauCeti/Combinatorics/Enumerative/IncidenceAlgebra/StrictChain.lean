/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Chain
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.GeometricInverse
import Mathlib.Order.RelSeries
import Mathlib.Data.List.ChainOfFn
import TauCeti.Order.Interval.Finset.Basic

/-!
# Powers of a zero-diagonal incidence function as sums over strict chains

In a locally finite partial order, `TauCeti.strictChains a b m` is the finite set of strictly
increasing lists `[a₀, a₁, …, a_m]` with `a₀ = a` and `a_m = b`; such a chain has `m` steps
(`TauCeti.mem_strictChains`). It is finite because every entry lies in the interval `[a, b]`,
even when the order itself is infinite. For a relation contained in `<`, the chains whose steps all
lie in it may also be counted as sequences indexed by `Fin (m + 1)`
(`TauCeti.card_filter_strictChains_eq_natCard`).

For an incidence function `f` with zero diagonal, the `m`th power of `f` in the incidence
algebra expands as a sum over these chains of the products of `f` along their steps
(`IncidenceAlgebra.pow_apply_eq_sum_strictChains`):
`f^m(a, b) = ∑_{a = a₀ < ⋯ < a_m = b} f(a₀, a₁) ⋯ f(a_{m-1}, a_m)`.
Repeated vertices do not occur because the diagonal terms vanish. The coefficients form an
arbitrary, possibly noncommutative, semiring; the product is taken in the order of the chain.

This turns a finite geometric inverse of `1 - f` into a sum over strict chains of products
of `f`. When `f = -(g - 1)` for a function `g` with unit diagonal, as for the Kazhdan–Lusztig
incidence inverse, the sum alternates in the number of steps and the products are those of `g`
(`IncidenceAlgebra.geometricInverse_neg_sub_one_apply_eq_sum_strictChains`).
-/

public section

open Finset

namespace TauCeti

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

/-- The strict chains `a = a₀ < a₁ < ⋯ < a_m = b` with `m` steps, stored as the lists
`[a₀, a₁, …, a_m]`. -/
def strictChains (a b : α) : ℕ → Finset (List α)
  | 0 => if a = b then {[a]} else ∅
  | m + 1 => (Ioc a b).biUnion fun c =>
      (strictChains c b m).map ⟨List.cons a, List.cons_injective⟩

/-- The strict chains with no step: the one-element chain when the endpoints agree. -/
theorem strictChains_zero (a b : α) :
    strictChains a b 0 = if a = b then {[a]} else ∅ := by
  rw [strictChains]

/-- A strict chain with `m + 1` steps is a first step `a < c` followed by a strict chain with
`m` steps from `c`. -/
theorem strictChains_succ (a b : α) (m : ℕ) :
    strictChains a b (m + 1) = (Ioc a b).biUnion fun c =>
      (strictChains c b m).map ⟨List.cons a, List.cons_injective⟩ := by
  rw [strictChains]

/-- A strict chain with no step is the one-element chain on equal endpoints. -/
@[simp]
theorem mem_strictChains_zero {a b : α} {l : List α} :
    l ∈ strictChains a b 0 ↔ a = b ∧ l = [a] := by
  rw [strictChains_zero]
  split_ifs with hab <;> simp [hab]

/-- Membership in the strict chains with `m + 1` steps, by the first step. -/
theorem mem_strictChains_succ {a b : α} {m : ℕ} {l : List α} :
    l ∈ strictChains a b (m + 1) ↔
      ∃ c ∈ Ioc a b, ∃ l' ∈ strictChains c b m, a :: l' = l := by
  simp [strictChains_succ]

/-- The single strict chain with no step from `a` to itself. -/
@[simp]
theorem strictChains_self_zero (a : α) : strictChains a a 0 = {[a]} := by
  simp [strictChains_zero]

/-- There is no strict chain with a step from an element to itself. -/
@[simp]
theorem strictChains_self_succ (a : α) (m : ℕ) : strictChains a a (m + 1) = ∅ := by
  simp [strictChains_succ]

/-- A strict chain with one step is the two-element chain on strictly comparable endpoints. -/
@[simp]
theorem mem_strictChains_one {a b : α} {l : List α} :
    l ∈ strictChains a b 1 ↔ a < b ∧ l = [a, b] := by
  rw [mem_strictChains_succ]
  constructor
  · rintro ⟨c, hc, l', hl', rfl⟩
    obtain ⟨rfl, rfl⟩ := mem_strictChains_zero.1 hl'
    exact ⟨(mem_Ioc.1 hc).1, rfl⟩
  · rintro ⟨hab, rfl⟩
    exact ⟨b, mem_Ioc.2 ⟨hab, le_rfl⟩, [b], mem_strictChains_zero.2 ⟨rfl, rfl⟩, rfl⟩

/-- On strictly comparable endpoints, the only strict chain with one step is `[a, b]`. -/
@[simp]
theorem strictChains_one_of_lt {a b : α} (hab : a < b) : strictChains a b 1 = {[a, b]} := by
  ext l
  simp [hab]

/-- A strict chain starts at its lower endpoint. -/
theorem head?_eq_of_mem_strictChains {a b : α} {m : ℕ} {l : List α}
    (hl : l ∈ strictChains a b m) : l.head? = some a := by
  cases m with
  | zero =>
    obtain ⟨rfl, rfl⟩ := mem_strictChains_zero.1 hl
    rfl
  | succ m =>
    obtain ⟨c, -, l', -, rfl⟩ := mem_strictChains_succ.1 hl
    rfl

/-- A strict chain is the cons of its lower endpoint and its tail. -/
private theorem eq_cons_tail_of_mem_strictChains {a b : α} {m : ℕ} {l : List α}
    (hl : l ∈ strictChains a b m) : l = a :: l.tail := by
  have h := head?_eq_of_mem_strictChains hl
  cases l with
  | nil => simp at h
  | cons x l => simp_all

/-- The endpoints of a strict chain are comparable. -/
theorem le_of_mem_strictChains {a b : α} {m : ℕ} {l : List α}
    (hl : l ∈ strictChains a b m) : a ≤ b := by
  induction m generalizing a l with
  | zero => exact (mem_strictChains_zero.1 hl).1.le
  | succ m ih =>
    obtain ⟨c, hc, l', hl', -⟩ := mem_strictChains_succ.1 hl
    exact (mem_Ioc.1 hc).1.le.trans (ih hl')

/-- A strict chain with `m` steps from `a` to `b` has `m + 1` elements in `[a, b]`, so there is
none when `#[a, b] ≤ m`. -/
theorem strictChains_eq_empty_of_card_le {a b : α} {m : ℕ} (hm : #(Icc a b) ≤ m) :
    strictChains a b m = ∅ := by
  induction m generalizing a with
  | zero =>
    have hab : a ≠ b := by
      rintro rfl
      simp at hm
    rw [strictChains_zero, ite_eq_right hab]
  | succ m ih =>
    refine eq_empty_of_forall_notMem fun l hl => ?_
    obtain ⟨c, hc, l', hl', -⟩ := mem_strictChains_succ.1 hl
    obtain ⟨hac, hcb⟩ := mem_Ioc.1 hc
    have := card_Icc_lt_card_Icc_left (hac.le.trans hcb) hac le_rfl
    simp [ih (a := c) (by omega)] at hl'

/-- The elements of a strict chain from `a` to `b` lie in the interval `[a, b]`. -/
theorem mem_Icc_of_mem_strictChains {a b x : α} {m : ℕ} {l : List α}
    (hl : l ∈ strictChains a b m) (hx : x ∈ l) : x ∈ Icc a b := by
  induction m generalizing a l with
  | zero =>
    obtain ⟨rfl, rfl⟩ := mem_strictChains_zero.1 hl
    simpa using hx
  | succ m ih =>
    have hab := le_of_mem_strictChains hl
    obtain ⟨c, hc, l', hl', rfl⟩ := mem_strictChains_succ.1 hl
    rcases List.mem_cons.1 hx with rfl | hx
    · exact left_mem_Icc.2 hab
    · exact Icc_subset_Icc_left (mem_Ioc.1 hc).1.le (ih hl' hx)

/-- A list is a strict chain with `m` steps from `a` to `b` exactly when it has `m + 1`
entries, starts at `a`, ends at `b`, and is strictly increasing. -/
theorem mem_strictChains {a b : α} {m : ℕ} {l : List α} :
    l ∈ strictChains a b m ↔
      l.length = m + 1 ∧ l.head? = some a ∧ l.getLast? = some b ∧ l.IsChain (· < ·) := by
  induction m generalizing a l with
  | zero =>
    rw [mem_strictChains_zero]
    constructor
    · rintro ⟨rfl, rfl⟩
      simp
    · rintro ⟨hlen, hhead, hlast, -⟩
      match l, hlen with
      | [x], _ =>
        simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hhead hlast
        subst hhead hlast
        simp
  | succ m ih =>
    rw [mem_strictChains_succ]
    constructor
    · rintro ⟨c, hc, l', hl', rfl⟩
      obtain ⟨hlen, hhead, hlast, hchain⟩ := ih.1 hl'
      match l', hhead with
      | c' :: t, hhead =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        refine ⟨by simpa using hlen, rfl, ?_, List.isChain_cons_cons.2 ⟨(mem_Ioc.1 hc).1, hchain⟩⟩
        rwa [List.getLast?_cons_cons]
    · rintro ⟨hlen, hhead, hlast, hchain⟩
      match l, hlen with
      | x :: c :: t, hlen =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        rw [List.getLast?_cons_cons] at hlast
        obtain ⟨hxc, hchain⟩ := List.isChain_cons_cons.1 hchain
        have hl' : c :: t ∈ strictChains c b m :=
          ih.2 ⟨by simpa using hlen, rfl, hlast, hchain⟩
        exact ⟨c, mem_Ioc.2 ⟨hxc, le_of_mem_strictChains hl'⟩, c :: t, hl', rfl⟩

/-- Along a strict chain with `m` steps from `a` to `b`, a strictly monotone rank function into
`ℕ` increases by at least `m`. -/
theorem add_le_of_mem_strictChains {ρ : α → ℕ} (hρ : StrictMono ρ) {a b : α} {m : ℕ}
    {l : List α} (hl : l ∈ strictChains a b m) : ρ a + m ≤ ρ b := by
  obtain ⟨hlen, hhead, hlast, hchain⟩ := mem_strictChains.1 hl
  have hne : l ≠ [] := List.ne_nil_of_length_eq_add_one hlen
  have := (LTSeries.map (RelSeries.fromListIsChain l hne hchain) ρ hρ).head_add_length_le_nat
  rw [List.head?_eq_some_head hne, Option.some_inj] at hhead
  rw [List.getLast?_eq_some_getLast hne, Option.some_inj] at hlast
  rw [LTSeries.head_map, LTSeries.last_map, RelSeries.head_fromListIsChain,
    ← RelSeries.getLast_toList] at this
  simpa [RelSeries.toList_fromListIsChain, hhead, hlast, hlen] using this

/-- A sum over the strict chains with `m + 1` steps splits by the first step `a < c`, followed by
a strict chain with `m` steps from `c`. -/
theorem sum_strictChains_succ {M : Type*} [AddCommMonoid M] (f : List α → M) (a b : α)
    (m : ℕ) :
    ∑ l ∈ strictChains a b (m + 1), f l =
      ∑ c ∈ Ioc a b, ∑ l ∈ strictChains c b m, f (a :: l) := by
  rw [strictChains_succ, sum_biUnion]
  · exact sum_congr rfl fun c _ => sum_map _ _ _
  · intro c _ d _ hcd
    refine (disjoint_map _).2 <| disjoint_left.2 fun l hlc hld => hcd ?_
    exact Option.some_injective _
      ((head?_eq_of_mem_strictChains hlc).symm.trans (head?_eq_of_mem_strictChains hld))

/-- A sum over the strict chains from `a` to `b` with at least one and at most `N` steps only
depends on `N` up to `ρ b - ρ a`, for a strictly monotone rank function `ρ` into `ℕ`. -/
theorem sum_range_strictChains_succ_eq {M : Type*} [AddCommMonoid M] {ρ : α → ℕ}
    (hρ : StrictMono ρ) {a b : α} {N : ℕ} (hN : ρ b - ρ a ≤ N) (f : ℕ → List α → M) :
    ∑ m ∈ range N, ∑ l ∈ strictChains a b (m + 1), f m l =
      ∑ m ∈ range (ρ b - ρ a), ∑ l ∈ strictChains a b (m + 1), f m l := by
  refine (sum_subset (range_subset_range.2 hN) fun m _ hm => ?_).symm
  refine sum_eq_zero fun l hl => absurd ?_ hm
  have h := add_le_of_mem_strictChains hρ hl
  rw [mem_range]
  omega

/-- A sum over positive-length strict chains vanishes when the lower endpoint is not strictly
less than the upper endpoint. -/
theorem sum_range_strictChains_succ_eq_zero {M : Type*} [AddCommMonoid M] {a b : α}
    (hab : ¬a < b) (N : ℕ) (f : ℕ → List α → M) :
    ∑ m ∈ range N, ∑ l ∈ strictChains a b (m + 1), f m l = 0 := by
  simp [strictChains_succ, Finset.Ioc_eq_empty hab]

/-- Prepending a first step multiplies the product along a strict chain by that step. -/
theorem prod_zipWith_cons_of_mem_strictChains {R : Type*} [Monoid R] (f : α → α → R)
    (a : α) {c b : α} {m : ℕ} {l : List α} (hl : l ∈ strictChains c b m) :
    ((a :: l).zipWith f (a :: l).tail).prod = f a c * (l.zipWith f l.tail).prod := by
  rw [eq_cons_tail_of_mem_strictChains hl]
  simp

/-- The product along a strict chain only depends on the values at strictly comparable
pairs. -/
theorem prod_zipWith_congr_of_mem_strictChains {R : Type*} [Monoid R] {f g : α → α → R}
    (h : ∀ x y, x < y → f x y = g x y) {a b : α} {m : ℕ} {l : List α}
    (hl : l ∈ strictChains a b m) :
    (l.zipWith f l.tail).prod = (l.zipWith g l.tail).prod := by
  induction m generalizing a l with
  | zero =>
    obtain ⟨rfl, rfl⟩ := mem_strictChains_zero.1 hl
    rfl
  | succ m ih =>
    obtain ⟨c, hc, l', hl', rfl⟩ := mem_strictChains_succ.1 hl
    rw [prod_zipWith_cons_of_mem_strictChains f a hl',
      prod_zipWith_cons_of_mem_strictChains g a hl', h a c (mem_Ioc.1 hc).1, ih hl']

/-- For a relation `r` contained in the strict order, there are as many strict chains with `m` steps
from `a` to `b` whose steps all lie in `r` as sequences `a = x₀, x₁, …, x_m = b` with `r xᵢ xᵢ₊₁`
for every `i`. -/
theorem card_filter_strictChains_eq_natCard {r : α → α → Prop} [DecidableRel r]
    (hr : ∀ a b, r a b → a < b) (m : ℕ) (a b : α) :
    #{l ∈ strictChains a b m | l.IsChain r} = Nat.card {x : Fin (m + 1) → α //
      x 0 = a ∧ x (Fin.last m) = b ∧ ∀ i : Fin m, r (x i.castSucc) (x i.succ)} := by
  -- a sequence corresponds to the list of its entries
  have hmem (x : Fin (m + 1) → α) : List.ofFn x ∈ {l ∈ strictChains a b m | l.IsChain r} ↔
      x 0 = a ∧ x (Fin.last m) = b ∧ ∀ i : Fin m, r (x i.castSucc) (x i.succ) := by
    have hchain (s : α → α → Prop) :
        (List.ofFn x).IsChain s ↔ ∀ i : Fin m, s (x i.castSucc) (x i.succ) :=
      List.isChain_ofFn.trans ⟨fun h i => h i (by omega), fun h i hi => h ⟨i, by omega⟩⟩
    have hhead : (List.ofFn x).head? = some (x 0) := by simp
    have hlast : (List.ofFn x).getLast? = some (x (Fin.last m)) := by
      rw [List.ofFn_succ', List.concat_eq_append, List.getLast?_concat]
    simp only [mem_filter, mem_strictChains, hchain, hhead, hlast, List.length_ofFn,
      Option.some_inj, true_and]
    exact ⟨fun ⟨⟨h0, hm, _⟩, h⟩ => ⟨h0, hm, h⟩,
      fun ⟨h0, hm, h⟩ => ⟨⟨h0, hm, fun i => hr _ _ (h i)⟩, h⟩⟩
  rw [← Nat.card_eq_finsetCard]
  symm
  refine Nat.card_eq_of_bijective (fun x => ⟨List.ofFn x.val, (hmem x).2 x.property⟩)
    ⟨fun x y hxy => Subtype.ext (List.ofFn_injective (congrArg Subtype.val hxy)), fun ⟨l, hl⟩ => ?_⟩
  have hlen : l.length = m + 1 := (mem_strictChains.1 (mem_filter.1 hl).1).1
  obtain ⟨x, rfl⟩ : ∃ x : Fin (m + 1) → α, List.ofFn x = l :=
    ⟨fun i => l[i], List.ext_getElem (by simp [hlen]) fun i _ _ => by
      rw [List.getElem_ofFn, Fin.getElem_fin]⟩
  exact ⟨⟨x, (hmem x).1 hl⟩, rfl⟩

end TauCeti

namespace IncidenceAlgebra

open TauCeti

variable {R α : Type*} [Semiring R] [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

/-- *Path expansion of powers*: for an incidence function with zero diagonal, the `m`th
power at `(a, b)` is the sum over the strict chains `a = a₀ < ⋯ < a_m = b` of the products
`f(a₀, a₁) ⋯ f(a_{m-1}, a_m)`. -/
theorem pow_apply_eq_sum_strictChains (f : IncidenceAlgebra R α) (hf : ∀ a, f a a = 0)
    (m : ℕ) (a b : α) :
    (f ^ m) a b = ∑ l ∈ strictChains a b m, (l.zipWith f l.tail).prod := by
  induction m generalizing a with
  | zero =>
    rw [pow_zero, one_apply, strictChains_zero]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ', mul_apply, sum_strictChains_succ]
    have hsub : ∑ c ∈ Ioc a b, f a c * (f ^ m) c b = ∑ c ∈ Icc a b, f a c * (f ^ m) c b := by
      rw [← Icc_erase_left]
      exact sum_erase _ (by rw [hf, zero_mul])
    rw [← hsub]
    refine sum_congr rfl fun c _ => ?_
    rw [ih, mul_sum]
    exact sum_congr rfl fun l hl => (prod_zipWith_cons_of_mem_strictChains _ a hl).symm

/-- *Alternating strict-chain formula* for a finite geometric inverse: for an incidence
function `g` with unit diagonal, the finite geometric series `(-(g - 1)).geometricInverse ρ`,
which inverts `g` when `ρ` is strictly monotone, is the sum over the strict chains
`a = a₀ < ⋯ < a_m = b` with at most `ρ b - ρ a` steps of `(-1)^m g(a₀, a₁) ⋯ g(a_{m-1}, a_m)`. -/
theorem geometricInverse_neg_sub_one_apply_eq_sum_strictChains {R : Type*} [Ring R]
    (g : IncidenceAlgebra R α) (hg : ∀ a, g a a = 1) (ρ : α → ℕ) (a b : α) :
    (-(g - 1)).geometricInverse ρ a b =
      ∑ m ∈ range (ρ b - ρ a + 1), ∑ l ∈ strictChains a b m,
        (-1) ^ m * (l.zipWith g l.tail).prod := by
  rw [geometricInverse_apply]
  refine sum_congr rfl fun m _ => ?_
  rw [pow_apply_eq_sum_strictChains _ fun x => by simp [sub_apply, hg]]
  refine sum_congr rfl fun l hl => ?_
  have hneg : l.zipWith (fun x y => -g x y) l.tail = (l.zipWith g l.tail).map Neg.neg := by
    rw [List.map_zipWith]
  rw [prod_zipWith_congr_of_mem_strictChains (g := fun x y => -g x y)
    (fun x y hxy => by simp [sub_apply, hxy.ne]) hl, hneg, List.prod_map_neg,
    List.length_zipWith, List.length_tail, (mem_strictChains.1 hl).1]
  simp

end IncidenceAlgebra
