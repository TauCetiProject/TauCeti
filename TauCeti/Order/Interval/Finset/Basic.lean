/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.SuccPred
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Interval.Finset.SuccPred
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Data.Finset.Max

/-!
# Finite interval partitions and cardinalities

Every closed interval `[a, b]` together with the open lower ray `(-∞, a)` covers the closed lower
ray `(-∞, b]`, and the two pieces are disjoint whenever `a ≤ b`. Also records the two-element
successor interval `Icc a (Order.succ a) = {a, Order.succ a}` and cardinality decrease for nested
closed intervals `Icc a₁ b₁ ⊂ Icc a₂ b₂`, and that an order embedding with order-connected
range maps open intervals and intervals `Ico x y` onto intervals of the same kind. It also counts
elements below a point and shows that this count separates points in different gaps of a finset,
shows that a finite family has no value between two thresholds which equally many values exceed,
and records that a locally finite order with a top and a bottom element is finite.

## Main results

* `Finset.apply_notMem_Ioc_of_card_filter_le`, `Finset.apply_notMem_Ico_of_card_filter_le`: if at
  least as many values of a finite family exceed `y` as exceed `x`, then none lies in `(x, y]`, and
  likewise for the values below two points and `[x, y)`.
* `Finset.Ico_subset_compl_of_card_filter_lt_eq`: equal lower-cut counts in `s` exclude `s`
  from the intervening half-open interval.
* `Finset.injOn_card_filter_lt_of_uIcc_subset_compl_imp_eq`: lower-cut counts distinguish
  points in different complementary intervals.
* `Finset.Iio_one_eq_empty`, `Finset.Iio_zero_eq_empty`: there is nothing below a least element
  `1` or `0`.
* `Finset.Iio_disjoint_Icc`: `Finset.Iio a` and `Finset.Icc b c` are disjoint when `a ≤ b`.
* `Finset.Iio_union_Icc_eq_Iic`: `Finset.Iio a ∪ Finset.Icc a b = Finset.Iic b` when `a ≤ b`.
* `Finset.Icc_self_succ`: `Finset.Icc a (Order.succ a) = {a, Order.succ a}`.
* `Finset.Icc_self_add_one`: `Finset.Icc a (a + 1) = {a, a + 1}` in a `SuccAddOrder`.
* `Finset.card_Icc_lt_card_Icc_left`, `Finset.card_Icc_lt_card_Icc_right`: moving either endpoint
  strictly inwards on a nonempty closed interval strictly decreases its cardinality.
* `OrderEmbedding.map_Ioo`, `OrderEmbedding.map_Ico`: an order embedding with order-connected
  range maps `Finset.Ioo x y` onto `Finset.Ioo (e x) (e y)`, and likewise for `Finset.Ico`, the
  finite set forms of `OrderEmbedding.image_Ioo` and `OrderEmbedding.image_Ico`.
* `Finite.of_locallyFiniteOrder_of_boundedOrder`: a locally finite order with a top and a bottom
  element is finite.
* `Finset.exists_forall_Ico_and_not`: for `k ≤ n` in a locally finite preorder and a predicate
  `P`, some `m ∈ [k, n]` satisfies `P` on `[k, m)` and fails `P` whenever `m < n`.
-/

public section

namespace Finset

variable {α : Type*}

/-- If `1` is a least element, there is nothing below it.
Without `IsBotOneClass`, the interval can be nonempty, as `Iio (1 : ℕ) = {0}`. -/
@[to_additive (attr := simp) /-- If `0` is a least element, there is nothing below it.
Without `IsBotZeroClass`, `Iio 0` can contain `1`, as in `Fin 2` with the order reversed. -/]
theorem Iio_one_eq_empty [Preorder α] [LocallyFiniteOrderBot α] [One α] [IsBotOneClass α] :
    Iio (1 : α) = ∅ :=
  Iio_eq_empty.mpr isBot_one.isMin

/-- If at least as many of the values `f i`, `i ∈ s`, exceed `y` as exceed `x`, then none of them
lies in `Set.Ioc x y`. -/
@[to_dual (rename := x ↔ y)
/-- If at least as many of the values `f i`, `i ∈ s`, lie below `x` as below `y`, then none of them
lies in `Set.Ico x y`. -/]
theorem apply_notMem_Ioc_of_card_filter_le {ι : Type*} [Preorder α] {s : Finset ι} {f : ι → α}
    {x y : α} [DecidablePred (x < f ·)] [DecidablePred (y < f ·)]
    (h : #{i ∈ s | x < f i} ≤ #{i ∈ s | y < f i}) {i : ι} (hi : i ∈ s) : f i ∉ Set.Ioc x y := by
  intro hxy
  have heq := eq_of_subset_of_card_le
    (monotone_filter_right s fun _ _ hj ↦ (hxy.1.trans_le hxy.2).trans hj) h
  exact hxy.2.not_gt (mem_filter.1 (heq.ge (mem_filter.2 ⟨hi, hxy.1⟩))).2

/-- If `s` has equally many elements below `x` and below `y`, then `Set.Ico x y`
contains no element of `s`. -/
theorem Ico_subset_compl_of_card_filter_lt_eq [Preorder α]
    (s : Finset α) {x y : α} [DecidablePred (· < x)] [DecidablePred (· < y)]
    (h : (s.filter (· < x)).card = (s.filter (· < y)).card) :
    Set.Ico x y ⊆ (s : Set α)ᶜ :=
  fun _ hz hzs ↦ apply_notMem_Ico_of_card_filter_le (f := id) h.ge hzs hz

/-- Counting elements of `s` strictly below a point is injective on any set disjoint
from `s` with at most one point in each complementary interval. -/
theorem injOn_card_filter_lt_of_uIcc_subset_compl_imp_eq [LinearOrder α]
    (s : Finset α) {u : Set α} (hu : Disjoint u (s : Set α))
    (h : ∀ ⦃x y⦄, x ∈ u → y ∈ u → Set.uIcc x y ⊆ (s : Set α)ᶜ → x = y) :
    Set.InjOn (fun x => (s.filter (· < x)).card) u := by
  intro x hx y hy heq
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx heq.symm (le_of_not_ge hxy)).symm
  apply h hx hy
  rw [Set.uIcc_of_le hxy]
  intro z hz hzs
  exact (eq_or_lt_of_le hz.2).elim (fun hzy => Set.disjoint_left.mp hu hy (hzy ▸ hzs))
    (fun hzy => s.Ico_subset_compl_of_card_filter_lt_eq heq ⟨hz.1, hzy⟩ hzs)

section Preorder

variable [Preorder α] [LocallyFiniteOrder α]

section LocallyFiniteOrderBot

variable [LocallyFiniteOrderBot α] {a b c : α}

/-- `Iio a` and `Icc b c` are disjoint whenever `a ≤ b`. -/
theorem Iio_disjoint_Icc (h : a ≤ b) : Disjoint (Iio a) (Icc b c) :=
  disjoint_left.2 fun _ hxa hbcx ↦ (mem_Iio.1 hxa).not_ge <| h.trans (mem_Icc.1 hbcx).1

end LocallyFiniteOrderBot

variable {a₁ a₂ b₁ b₂ : α}

/-- If `[a₂, b₂]` is nonempty (`a₂ ≤ b₂`) and `[a₁, b₁]` is obtained from it by moving the left
endpoint strictly inwards (`a₂ < a₁`) and the right endpoint not outwards (`b₁ ≤ b₂`), then
`[a₁, b₁]` has strictly fewer elements than `[a₂, b₂]`. This is the cardinality form of
`Finset.Icc_ssubset_Icc_left`. -/
@[to_dual (rename := a₁ ↔ b₁, a₂ ↔ b₂, ha ↔ hb) (reorder := ha hb) card_Icc_lt_card_Icc_right
/-- If `[a₂, b₂]` is nonempty (`a₂ ≤ b₂`) and `[a₁, b₁]` is obtained from it by moving the left
endpoint not outwards (`a₂ ≤ a₁`) and the right endpoint strictly inwards (`b₁ < b₂`), then
`[a₁, b₁]` has strictly fewer elements than `[a₂, b₂]`. This is the cardinality form of
`Finset.Icc_ssubset_Icc_right`. -/]
theorem card_Icc_lt_card_Icc_left (hI : a₂ ≤ b₂) (ha : a₂ < a₁) (hb : b₁ ≤ b₂) :
    #(Icc a₁ b₁) < #(Icc a₂ b₂) :=
  card_lt_card (Icc_ssubset_Icc_left hI ha hb)

/-- An order embedding whose range is order-connected maps the open interval `Ioo x y` onto the
open interval `Ioo (e x) (e y)` between the images. This is the finite set form of
`OrderEmbedding.image_Ioo`. -/
theorem _root_.OrderEmbedding.map_Ioo {β : Type*} [Preorder β] [LocallyFiniteOrder β]
    (e : α ↪o β) (he : (Set.range e).OrdConnected) (x y : α) :
    (Ioo x y).map e.toEmbedding = Ioo (e x) (e y) := by
  rw [← coe_inj, coe_map, coe_Ioo, coe_Ioo]
  exact e.image_Ioo he x y

/-- An order embedding whose range is order-connected maps the half-open interval `Ico x y` onto
the half-open interval `Ico (e x) (e y)` between the images. This is the finite set form of
`OrderEmbedding.image_Ico`. -/
theorem _root_.OrderEmbedding.map_Ico {β : Type*} [Preorder β] [LocallyFiniteOrder β]
    (e : α ↪o β) (he : (Set.range e).OrdConnected) (x y : α) :
    (Ico x y).map e.toEmbedding = Ico (e x) (e y) := by
  rw [← coe_inj, coe_map, coe_Ico, coe_Ico]
  exact e.image_Ico he x y

/-- A locally finite order with a top and a bottom element is finite. -/
theorem _root_.Finite.of_locallyFiniteOrder_of_boundedOrder [BoundedOrder α] : Finite α :=
  Set.finite_univ_iff.1 (Set.Icc_bot_top (α := α) ▸ Set.finite_Icc ⊥ ⊤)

/-- Some `m ∈ [k, n]` satisfies `P` on `[k, m)` and fails `P` whenever `m < n`. -/
theorem exists_forall_Ico_and_not (P : α → Prop) {k n : α} (hkn : k ≤ n) :
    ∃ m ∈ Icc k n, (∀ i ∈ Ico k m, P i) ∧ (m < n → ¬ P m) := by
  classical
  by_cases h : ((Ico k n).filter fun i ↦ ¬ P i).Nonempty
  · obtain ⟨m, hm, hmin⟩ := ((Ico k n).filter fun i ↦ ¬ P i).exists_minimal h
    have hm' := mem_filter.1 hm
    have hmIco := mem_Ico.1 hm'.1
    refine ⟨m, mem_Icc.2 ⟨hmIco.1, hmIco.2.le⟩, fun i hi ↦ ?_, fun _ ↦ hm'.2⟩
    by_contra hPi
    have hiIco := mem_Ico.1 hi
    have hi' : i ∈ (Ico k n).filter fun i ↦ ¬ P i :=
      mem_filter.2 ⟨mem_Ico.2 ⟨hiIco.1, hiIco.2.trans hmIco.2⟩, hPi⟩
    exact hiIco.2.not_ge (hmin hi' hiIco.2.le)
  · rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    exact ⟨n, mem_Icc.2 ⟨hkn, le_rfl⟩, fun i hi ↦ not_not.1 (h hi),
      fun hlt ↦ (lt_irrefl n hlt).elim⟩

end Preorder

section LinearOrder

variable [LinearOrder α] [LocallyFiniteOrder α]

section LocallyFiniteOrderBot

variable [LocallyFiniteOrderBot α] {a b : α}

/-- The union of `Iio a` and `Icc a b` is `Iic b` whenever `a ≤ b`. -/
theorem Iio_union_Icc_eq_Iic (h : a ≤ b) : Iio a ∪ Icc a b = Iic b :=
  coe_injective <| by simpa using Set.Iio_union_Icc_eq_Iic h

end LocallyFiniteOrderBot

section SuccOrder

variable [SuccOrder α]

/-- The closed interval `[a, Order.succ a]` equals `{a, Order.succ a}`. -/
theorem Icc_self_succ (a : α) : Icc a (Order.succ a) = {a, Order.succ a} := by
  rw [← insert_Icc_right_eq_Icc_succ (Order.le_succ a), Icc_self, pair_comm]

end SuccOrder

section SuccAddOrder

/-- The closed interval `[a, a + 1]` equals `{a, a + 1}` in a `SuccAddOrder`. -/
theorem Icc_self_add_one [Add α] [One α] [SuccAddOrder α] (a : α) :
    Icc a (a + 1) = {a, a + 1} := by
  simpa only [Order.succ_eq_add_one] using Icc_self_succ a

end SuccAddOrder

end LinearOrder

end Finset
