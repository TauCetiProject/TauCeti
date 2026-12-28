/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.SuccPred.Limit
public import Mathlib.Order.WithBot

import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Data.Fin.Basic
import TauCeti.Data.Fin.Rev

/-!
# Suprema and infima in complete lattices

This file adds supremum and infimum identities for complete lattices that are not in Mathlib.

## Main declarations

### Reindexing and finite index sets

* `TauCeti.iSup_comp_ne_top` / `TauCeti.iInf_comp_ne_bot`: a supremum different from `⊤` stays
  different from `⊤` along any reindexing, for instance along a subsequence (and dually for `⨅`
  and `⊥`).
* `Function.Surjective.iSup_swap_congr` / `Function.Surjective.iInf_swap_congr`: reindexing and
  swapping a doubly indexed supremum or infimum along a surjection matching two relations in
  reverse order.
* `TauCeti.iSup_fin_succ` / `TauCeti.iInf_fin_succ`: a supremum or infimum over `Fin (n + 1)`
  splits into its first member and its tail.
* `TauCeti.iSup_ne_fin_two` / `TauCeti.iInf_ne_fin_two`: a supremum or infimum over the indices
  `j ≠ i` of `Fin 2` is the value at the other index `i.rev`.

### Arithmetic index sets

* `TauCeti.iSup_eq_sup_pos_mul_sup_zero_sup_pos_mul_neg` /
  `TauCeti.iInf_eq_inf_pos_mul_inf_zero_inf_pos_mul_neg`: for `c ≠ 0` in a linearly ordered ring
  without zero divisors, a supremum or infimum splits by the sign of `n * c` into the parts with
  `n * c` positive, `n = 0`, and `n * -c` positive.
* `TauCeti.iSup_mul_add_eq_iSup` / `TauCeti.iInf_mul_add_eq_iInf`: for `k ≠ 0`, a supremum or
  infimum over `ℕ` is the supremum or infimum of its `k` subsequences along the residues modulo
  `k`.
* `TauCeti.biSup_Iic_tsub_eq_biSup_Icc` / `TauCeti.biInf_Iic_tsub_eq_biInf_Icc`: for `n ≤ m`,
  reversing the indices up to `m` turns a supremum or infimum over `k ≤ m - n` into one over
  `i ∈ [n, m]`.

### Restricting and cutting off bounded suprema and infima

* `TauCeti.biSup_eq_of_subset_of_forall_eq_bot` / `TauCeti.biInf_eq_of_subset_of_forall_eq_top`:
  a supremum over `s` equals its supremum over `t ⊆ s` if the family vanishes on `s \ t` (and
  dually for `⨅` and `⊤`).
* `TauCeti.biSup_Ici_eq_biSup_Icc` / `TauCeti.biInf_Ici_eq_biInf_Icc`: a supremum over `i ≥ k`
  of a family vanishing for `i ≥ k` above `m` is the supremum over `i ∈ [k, m]` (and dually).
* `TauCeti.biSup_inter_Iic_eq_of_forall_gt_le` / `TauCeti.biInf_inter_Iic_eq_of_forall_gt_ge`:
  cutting off a supremum or infimum over `s` at `b ∈ s` when all values on `s` above `b` are
  dominated by the value at `b`.
* `TauCeti.biSup_le_eq_iSup_of_forall_gt_le` / `TauCeti.biInf_le_eq_iInf_of_forall_gt_ge`:
  specialization to `s = Set.univ`.
* `TauCeti.biSup_gt_eq_biSup_Ioc_of_forall_gt_le` /
  `TauCeti.biInf_gt_eq_biInf_Ioc_of_forall_gt_ge` and `TauCeti.biSup_gt_eq_of_eqOn_Ioc` /
  `TauCeti.biInf_gt_eq_of_eqOn_Ioc`: specializations to `s = Set.Ioi a`, and to families
  constant on `(a, b]`.

### Cofinal exhaustions and successor prelimits

* `Order.IsSuccPrelimit.biSup_lt_eq_iSup_Iio_biSup_lt` /
  `Order.IsSuccPrelimit.biInf_lt_eq_iInf_Iio_biInf_lt`: below a successor prelimit `m`, the
  supremum or infimum over `j < m` is the supremum or infimum over `k < m` of those over `j < k`.
* `IsLowerSet.biSup_eq_biSup_biSup_le` / `IsLowerSet.biInf_eq_biInf_biInf_le`: if `t ⊆ s` is
  cofinal in a lower set `s`, the supremum or infimum over `s` equals the supremum or infimum
  over `q ∈ t` of those up to `q`.
* `WithTop.biSup_lt_eq_biSup_biSup_le` / `WithTop.biInf_lt_eq_biInf_biInf_le`: if `S` meets
  `[s, t)` for every `s < t`, the supremum or infimum strictly before `t` equals the supremum or
  infimum over `q ∈ S` with `q < t` of those up to `q`.
-/

public section

/-! ### Reindexing and finite index sets -/

namespace TauCeti

/-- A supremum different from `⊤` stays different from `⊤` along any reindexing `g`, for instance
along a subsequence. -/
@[to_dual /-- An infimum different from `⊥` stays different from `⊥` along any reindexing `g`, for
instance along a subsequence. -/]
theorem iSup_comp_ne_top {ι ι' : Sort*} {α : Type*} [CompleteLattice α] {f : ι' → α}
    (hf : ⨆ y, f y ≠ ⊤) (g : ι → ι') : ⨆ x, f (g x) ≠ ⊤ :=
  ne_top_of_le_ne_top hf (iSup_comp_le f g)

/-- Reindexing and swapping a doubly indexed supremum along a surjection `e` that matches a
relation `r` with `r'` in reverse order. -/
@[to_dual /-- Reindexing and swapping a doubly indexed infimum along a surjection `e` that matches
a relation `r` with `r'` in reverse order. -/]
theorem _root_.Function.Surjective.iSup_swap_congr {ι ι' : Sort*} {α : Type*} [CompleteLattice α]
    {e : ι → ι'} (he : Function.Surjective e) {r : ι → ι → Prop} {r' : ι' → ι' → Prop}
    (hr : ∀ i j, r' (e j) (e i) ↔ r i j) (f : ι' → ι' → α) :
    (⨆ (i : ι) (j : ι) (_ : r i j), f (e j) (e i)) =
      ⨆ (i : ι') (j : ι') (_ : r' i j), f i j := by
  rw [iSup_comm]
  refine he.iSup_congr e fun j ↦ ?_
  exact (he.iSup_congr e fun i ↦ by simp only [hr]).symm

/-- Splitting the supremum of a family indexed by `Fin (n + 1)` off its first member. -/
@[to_dual iInf_fin_succ /-- Splitting the infimum of a family indexed by `Fin (n + 1)` off its
first member. -/]
theorem iSup_fin_succ {α : Type*} [CompleteLattice α] {n : ℕ}
    (f : Fin (n + 1) → α) : (⨆ i, f i) = f 0 ⊔ ⨆ i : Fin n, f i.succ :=
  eq_of_forall_ge_iff fun _ ↦ by simp only [iSup_le_iff, Fin.forall_fin_succ, sup_le_iff]

/-- A supremum over the indices `j ≠ i` of `Fin 2` is the value at `i.rev`, the only such
index. -/
@[to_dual (attr := simp) /-- An infimum over the indices `j ≠ i` of `Fin 2` is the value at
`i.rev`, the only such index. -/]
theorem iSup_ne_fin_two {α : Type*} [CompleteLattice α] (f : Fin 2 → α) (i : Fin 2) :
    ⨆ (j) (_ : j ≠ i), f j = f i.rev := by
  have key (j : Fin 2) : j ≠ i ↔ j = i.rev :=
    ⟨(Fin.fin_two_eq_or_eq_rev i j).resolve_left, fun h ↦ h ▸ (Fin.ne_rev_of_even i even_two).symm⟩
  simp only [key, iSup_iSup_eq_left]

/-! ### Arithmetic index sets -/

/-- **Splitting a supremum by the sign of `n * c`.** For `c ≠ 0` in a linearly ordered ring
without zero divisors, the supremum of `f n` over all `n` is the join of the suprema over
`0 < n * c` and over `0 < n * -c` with the middle term `f 0`. -/
@[to_dual (dont_translate := R) /-- **Splitting an infimum by the sign of `n * c`.** For `c ≠ 0`
in a linearly ordered ring without zero divisors, the infimum of `f n` over all `n` is the meet
of the infima over `0 < n * c` and over `0 < n * -c` with the middle term `f 0`. -/]
theorem iSup_eq_sup_pos_mul_sup_zero_sup_pos_mul_neg {R α : Type*} [NonUnitalNonAssocRing R]
    [LinearOrder R] [IsOrderedAddMonoid R] [NoZeroDivisors R] [CompleteLattice α]
    (f : R → α) {c : R} (hc : c ≠ 0) :
    ⨆ n : R, f n = (⨆ (n : R) (_ : 0 < n * c), f n) ⊔ f 0 ⊔ ⨆ (n : R) (_ : 0 < n * -c), f n := by
  refine le_antisymm (iSup_le fun n ↦ ?_) (sup_le (sup_le (iSup₂_le fun n _ ↦ le_iSup f n)
    (le_iSup f 0)) (iSup₂_le fun n _ ↦ le_iSup f n))
  rcases lt_trichotomy (n * c) 0 with h | h | h
  · exact le_sup_of_le_right (le_iSup₂_of_le n (by rwa [mul_neg, neg_pos]) le_rfl)
  · obtain rfl : n = 0 := (mul_eq_zero.mp h).resolve_right hc
    exact le_sup_of_le_left le_sup_right
  · exact le_sup_of_le_left (le_sup_of_le_left (le_iSup₂_of_le n h le_rfl))

/-- A supremum over `ℕ` is the supremum, over the residues `r` modulo `k ≠ 0`, of its subsequences
`n ↦ f (k * n + r)`. -/
@[to_dual /-- An infimum over `ℕ` is the infimum, over the residues `r` modulo `k ≠ 0`, of its
subsequences `n ↦ f (k * n + r)`. -/]
theorem iSup_mul_add_eq_iSup {α : Type*} [CompleteLattice α] {k : ℕ} (hk : k ≠ 0) (f : ℕ → α) :
    ⨆ (r : Fin k) (n : ℕ), f (k * n + r) = ⨆ n, f n := by
  refine le_antisymm (iSup₂_le fun r n ↦ le_iSup f _) (iSup_le fun n ↦ ?_)
  -- `n = k * (n / k) + n % k`, with `n % k < k`.
  exact le_iSup₂_of_le (⟨n % k, Nat.mod_lt n (Nat.pos_of_ne_zero hk)⟩ : Fin k) (n / k)
    (by rw [Fin.val_mk, Nat.div_add_mod])

/-- **Reversing the indices up to `m`.** For `n ≤ m`, the supremum over `k ≤ m - n` of
`k ↦ f (m - k)` is the supremum of `f` over `[n, m]`. -/
@[to_dual biInf_Iic_tsub_eq_biInf_Icc /-- **Reversing the indices up to `m`.** For `n ≤ m`, the
infimum over `k ≤ m - n` of `k ↦ f (m - k)` is the infimum of `f` over `[n, m]`. -/]
theorem biSup_Iic_tsub_eq_biSup_Icc {α : Type*} [CompleteLattice α] (f : ℕ → α) {n m : ℕ}
    (hnm : n ≤ m) :
    ⨆ k ∈ Set.Iic (m - n), f (m - k) = ⨆ i ∈ Set.Icc n m, f i :=
  le_antisymm (iSup₂_le fun k hk ↦ le_biSup f ⟨by simp only [Set.mem_Iic] at hk; omega,
      Nat.sub_le m k⟩)
    (iSup₂_le fun i hi ↦ le_iSup₂_of_le (m - i) (Nat.sub_le_sub_left hi.1 m)
      (by rw [Nat.sub_sub_self hi.2]))

/-! ### Restricting and cutting off bounded suprema and infima -/

/-- If `f` vanishes on `s \ t` with `t ⊆ s`, then its supremum over `s` equals its supremum
over `t`. -/
@[to_dual /-- If `f` equals `⊤` on `s \ t` with `t ⊆ s`, then its infimum over `s` equals its
infimum over `t`. -/]
theorem biSup_eq_of_subset_of_forall_eq_bot {ι α : Type*} [CompleteLattice α] {s t : Set ι}
    (hts : t ⊆ s) {f : ι → α} (hf : ∀ i ∈ s, i ∉ t → f i = ⊥) :
    ⨆ i ∈ s, f i = ⨆ i ∈ t, f i := by
  refine le_antisymm (iSup₂_le fun i hi ↦ ?_) (biSup_mono hts)
  by_cases hit : i ∈ t
  · exact le_biSup f hit
  · rw [hf i hi hit]
    exact bot_le

/-- **Cutting a supremum over `Set.Ici k` at `m`.** If `f` vanishes on `i ≥ k` above `m`, its
supremum over `i ≥ k` is its supremum over `[k, m]`. -/
@[to_dual (dont_translate := ι) biInf_Ici_eq_biInf_Icc /-- **Cutting an infimum over `Set.Ici k`
at `m`.** If `f` equals `⊤` on `i ≥ k` above `m`, its infimum over `i ≥ k` is its infimum over
`[k, m]`. -/]
theorem biSup_Ici_eq_biSup_Icc {ι α : Type*} [LinearOrder ι] [CompleteLattice α] (f : ι → α)
    {k m : ι} (hf : ∀ i, k ≤ i → m < i → f i = ⊥) :
    ⨆ i ∈ Set.Ici k, f i = ⨆ i ∈ Set.Icc k m, f i :=
  biSup_eq_of_subset_of_forall_eq_bot Set.Icc_subset_Ici_self fun i hi hni ↦
    hf i hi (lt_of_not_ge fun him ↦ hni ⟨hi, him⟩)

/-- **Cutting off a supremum over `s` at `b ∈ s`.** If `f x ≤ f b` for every `x ∈ s` with `b < x`,
then the supremum of `f` over `s ∩ (-∞, b]` equals its supremum over `s`. -/
@[to_dual (dont_translate := ι) biInf_inter_Iic_eq_of_forall_gt_ge /-- **Cutting off an infimum
over `s` at `b ∈ s`.** If `f b ≤ f x` for every `x ∈ s` with `b < x`, then the infimum of `f` over
`s ∩ (-∞, b]` equals its infimum over `s`. -/]
theorem biSup_inter_Iic_eq_of_forall_gt_le {ι α : Type*} [LinearOrder ι] [CompleteLattice α]
    {s : Set ι} {f : ι → α} {b : ι} (hb : b ∈ s) (hf : ∀ x ∈ s, b < x → f x ≤ f b) :
    ⨆ x ∈ s ∩ Set.Iic b, f x = ⨆ x ∈ s, f x := by
  refine le_antisymm (biSup_mono Set.inter_subset_left) (iSup₂_le fun x hx ↦ ?_)
  rcases le_or_gt x b with hxb | hxb
  · exact le_biSup f ⟨hx, hxb⟩
  · exact (hf x hx hxb).trans (le_biSup f ⟨hb, le_rfl⟩)

/-- If `f j ≤ f j₀` for all `j > j₀`, then the supremum of `f` over `j ≤ j₀` is the supremum of
all members. -/
@[to_dual (dont_translate := ι) biInf_le_eq_iInf_of_forall_gt_ge /-- If `f j₀ ≤ f j` for all
`j > j₀`, then the infimum of `f` over `j ≤ j₀` is the infimum of all members. -/]
theorem biSup_le_eq_iSup_of_forall_gt_le {ι α : Type*} [LinearOrder ι] [CompleteLattice α]
    (f : ι → α) (j₀ : ι) (hf : ∀ j, j₀ < j → f j ≤ f j₀) :
    ⨆ j ≤ j₀, f j = ⨆ j, f j := by
  simpa only [Set.univ_inter, Set.mem_Iic, iSup_univ] using
    biSup_inter_Iic_eq_of_forall_gt_le (s := Set.univ) (f := f) (Set.mem_univ j₀)
      fun j _ hj ↦ hf j hj

/-- If `a < b` and `f x ≤ f b` for all `x > b`, then the supremum of `f` over `x > a` equals its
supremum over `(a, b]`. -/
@[to_dual (dont_translate := ι) biInf_gt_eq_biInf_Ioc_of_forall_gt_ge /-- If `a < b` and
`f b ≤ f x` for all `x > b`, then the infimum of `f` over `x > a` equals its infimum over
`(a, b]`. -/]
theorem biSup_gt_eq_biSup_Ioc_of_forall_gt_le {ι α : Type*} [LinearOrder ι] [CompleteLattice α]
    {f : ι → α} {a b : ι} (hab : a < b) (hf : ∀ x, b < x → f x ≤ f b) :
    ⨆ (x) (_ : a < x), f x = ⨆ x ∈ Set.Ioc a b, f x := by
  simpa only [Set.Ioi_inter_Iic, Set.mem_Ioi] using
    (biSup_inter_Iic_eq_of_forall_gt_le (s := Set.Ioi a) (f := f) hab
      fun x _ hbx ↦ hf x hbx).symm

/-- If `a < b`, `f x ≤ f b` for all `x > b`, and `f` takes the constant value `c` on `(a, b]`,
then its supremum over all `x > a` is `c`. -/
@[to_dual (dont_translate := ι) biInf_gt_eq_of_eqOn_Ioc /-- If `a < b`, `f b ≤ f x` for all
`x > b`, and `f` takes the constant value `c` on `(a, b]`, then its infimum over all `x > a` is
`c`. -/]
theorem biSup_gt_eq_of_eqOn_Ioc {ι α : Type*} [LinearOrder ι] [CompleteLattice α]
    {f : ι → α} {a b : ι} (hab : a < b) (hf : ∀ x, b < x → f x ≤ f b) {c : α}
    (h : Set.EqOn f (fun _ ↦ c) (Set.Ioc a b)) : ⨆ (x) (_ : a < x), f x = c := by
  rw [biSup_gt_eq_biSup_Ioc_of_forall_gt_le hab hf, biSup_congr h,
    biSup_const (s := Set.Ioc a b) ⟨b, hab, le_rfl⟩]

end TauCeti

/-! ### Cofinal exhaustions and successor prelimits -/

namespace Order.IsSuccPrelimit

/-- **Suprema below a successor prelimit.** If `m` is a successor prelimit, the supremum of `f`
over `j < m` is the supremum, over `k < m`, of the suprema of `f` over `j < k`. -/
@[to_dual (dont_translate := ι) _root_.Order.IsSuccPrelimit.biInf_lt_eq_iInf_Iio_biInf_lt
/-- **Infima below a successor prelimit.** If `m` is a successor prelimit, the infimum of `f` over
`j < m` is the infimum, over `k < m`, of the infima of `f` over `j < k`. -/]
theorem biSup_lt_eq_iSup_Iio_biSup_lt {ι α : Type*} [Preorder ι] [CompleteLattice α]
    {m : ι} (hm : IsSuccPrelimit m) (f : ι → α) :
    ⨆ (j) (_ : j < m), f j = ⨆ k : Set.Iio m, ⨆ (j) (_ : j < (k : ι)), f j := by
  refine le_antisymm (iSup₂_le fun j hj ↦ ?_)
    (iSup_le fun k ↦ iSup₂_mono' fun j hj ↦ ⟨j, hj.trans k.property, le_rfl⟩)
  obtain ⟨k, hjk, hkm⟩ := hm.nonempty_Ioo_of_lt hj
  exact le_iSup_of_le ⟨k, hkm⟩ (le_iSup₂_of_le j hjk le_rfl)

end Order.IsSuccPrelimit

namespace IsLowerSet

/-- If `t ⊆ s` is cofinal in a lower set `s`, then the supremum of `g` over `s` is the supremum,
over `q ∈ t`, of the suprema of `g` up to `q`. -/
@[to_dual (dont_translate := ι) _root_.IsLowerSet.biInf_eq_biInf_biInf_le
/-- If `t ⊆ s` is cofinal in a lower set `s`, then the infimum of `g` over `s` is the infimum,
over `q ∈ t`, of the infima of `g` up to `q`. -/]
theorem biSup_eq_biSup_biSup_le {ι β : Type*} [LE ι] [CompleteLattice β] {s t : Set ι}
    (hs : IsLowerSet s) (hts : t ⊆ s) (hcof : IsCofinalFor s t) (g : ι → β) :
    ⨆ x ∈ s, g x = ⨆ q ∈ t, ⨆ x ≤ q, g x := by
  refine le_antisymm (iSup₂_le fun x hx ↦ ?_)
    (iSup₂_le fun q hq ↦ iSup₂_le fun x hxq ↦ le_biSup g (hs hxq (hts hq)))
  obtain ⟨q, hq, hxq⟩ := hcof hx
  exact le_iSup₂_of_le q hq (le_iSup₂_of_le x hxq le_rfl)

end IsLowerSet

namespace WithTop

/-- If `S` contains a point of `[s, t)` for all `s < t`, then the supremum of `g` strictly before
`t` is the supremum, over `q ∈ S` with `q < t`, of the suprema of `g` up to `q`. A countable `S`
with this property for all `t` is provided by `WithTop.exists_countable_forall_lt_exists_mem`. -/
@[to_dual (dont_translate := ι) _root_.WithTop.biInf_lt_eq_biInf_biInf_le
/-- If `S` contains a point of `[s, t)` for all `s < t`, then the infimum of `g` strictly before
`t` is the infimum, over `q ∈ S` with `q < t`, of the infima of `g` up to `q`. A countable `S`
with this property for all `t` is provided by `WithTop.exists_countable_forall_lt_exists_mem`. -/]
theorem biSup_lt_eq_biSup_biSup_le {ι β : Type*} [Preorder ι] [CompleteLattice β] {S : Set ι}
    {t : WithTop ι} (hS : ∀ s : ι, s < t → ∃ q ∈ S, s ≤ q ∧ q < t) (g : ι → β) :
    ⨆ (s : ι) (_ : (s : WithTop ι) < t), g s =
      ⨆ (q ∈ S) (_ : (q : WithTop ι) < t), ⨆ s ≤ q, g s := by
  have h := IsLowerSet.biSup_eq_biSup_biSup_le
    (s := {s : ι | (s : WithTop ι) < t}) (t := {q ∈ S | (q : WithTop ι) < t})
    (fun _ _ hxy hy ↦ (coe_le_coe.2 hxy).trans_lt hy)
    (fun _ hq ↦ hq.2)
    (fun s hs ↦ let ⟨q, hq, hsq, hqt⟩ := hS s hs; ⟨q, ⟨hq, hqt⟩, hsq⟩)
    g
  simpa only [Set.mem_ofPred_eq, iSup_and] using h

end WithTop
