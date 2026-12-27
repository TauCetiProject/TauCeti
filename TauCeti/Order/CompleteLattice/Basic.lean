/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Finset.Range
public import Mathlib.Order.SuccPred.Limit
public import Mathlib.Order.WithBot

import Mathlib.Data.Fin.Basic
import TauCeti.Data.Fin.Rev

/-!
# Suprema and infima in complete lattices

This file adds supremum and infimum identities for complete lattices that are not in Mathlib.

## Main declarations

* `TauCeti.iSup_comp_ne_top`: a supremum different from `⊤` stays different from `⊤` along any
  reindexing, for instance along a subsequence.
* `TauCeti.iSup_fin_succ`: a supremum over `Fin (n + 1)` splits into its first member and the
  supremum of its tail.
* `TauCeti.iSup_fin_rev_lt`: reversing and swapping the entries of increasing pairs in `Fin n`
  preserves a supremum indexed by those pairs.
* `TauCeti.iInf_ne_fin_two`: an infimum over the indices `j ≠ i` of `Fin 2` is the value at the
  other index `i.rev`.
* `TauCeti.iSup_int_eq_sup_pos_mul_sup_zero_sup_pos_mul_neg`: for `c ≠ 0`, a supremum over
  the integers splits by the sign of `n * c` into the parts with `n * c` positive, `n = 0`, and
  `n * c` negative.
* `TauCeti.iSup_mul_add_eq_iSup`: for `k ≠ 0`, a supremum over `ℕ` is the supremum of its `k`
  subsequences along the residues modulo `k`.
* `TauCeti.biSup_Iic_ite_tsub_eq_biSup_Icc`: reversing the indices up to `m` turns a supremum
  over `k ≤ m - n` into one over `i ∈ [n, m]`.
* `TauCeti.biSup_Ici_eq_biSup_Icc`: a supremum over `i ≥ k` of a family vanishing above `m` is
  the supremum over `i ∈ [k, m]`.
* `TauCeti.iSup_le_two_mul_toNat_add_one_div_two`: reading a family along
  `m ↦ (m.toNat + 1) / 2` over the integers `m ≤ 2 n` reaches exactly the indices `k ≤ n`.
* `TauCeti.biSup_lt_eq_iSup_Iio_biSup_lt`: below a successor prelimit `m`, the supremum over
  `j < m` is the supremum over `k < m` of the suprema over `j < k`.
* `TauCeti.iInf_mem_range_succ_eq_iInf`: for a family with `S j₀ ≤ S j` for all `j ≥ j₀`, the
  infimum of the first `j₀ + 1` members is the infimum of all members.
* `WithTop.lt_biSup_lt_iff_exists_mem`: if `S` contains a point of `[s, t)` for all `s < t`, a
  supremum over `s < t` exceeds `a` if and only if the supremum over `s ≤ q` does for some `q ∈ S`
  with `q < t`.
* `Antitone.biSup_gt_eq_of_eqOn_Ioc`: the supremum over `x > a` of an antitone family that is
  constant on `(a, b]` is that constant.
-/

public section

namespace TauCeti

/-- A supremum different from `⊤` stays different from `⊤` along any reindexing `g`, for instance
along a subsequence. -/
theorem iSup_comp_ne_top {ι ι' α : Type*} [CompleteLattice α] {f : ι' → α} (hf : ⨆ y, f y ≠ ⊤)
    (g : ι → ι') : ⨆ x, f (g x) ≠ ⊤ :=
  ne_top_of_le_ne_top hf (iSup_comp_le f g)

/-- Splitting the supremum of a family indexed by `Fin (n + 1)` off its first member. -/
theorem iSup_fin_succ {α : Type*} [CompleteLattice α] {n : ℕ}
    (f : Fin (n + 1) → α) : (⨆ i, f i) = f 0 ⊔ ⨆ i : Fin n, f i.succ := by
  apply eq_of_forall_ge_iff
  intro a
  simp only [iSup_le_iff, Fin.forall_fin_succ, sup_le_iff]

/-- Reversing and swapping both indices preserves a supremum over increasing pairs in `Fin n`. -/
theorem iSup_fin_rev_lt {α : Type*} [CompleteLattice α] {n : ℕ} (f : Fin n → Fin n → α) :
    (⨆ (i : Fin n) (j : Fin n) (_ : i < j), f j.rev i.rev) =
      ⨆ (i : Fin n) (j : Fin n) (_ : i < j), f i j := by
  rw [iSup_comm]
  refine Fin.revPerm.iSup_congr fun j ↦ ?_
  simp only [Fin.revPerm_apply]
  exact (Fin.revPerm.iSup_congr fun i ↦ by simp only [Fin.revPerm_apply, Fin.rev_lt_rev]).symm

/-- An infimum over the indices `j ≠ i` of `Fin 2` is the value at `i.rev`, the only such
index. -/
@[simp]
theorem iInf_ne_fin_two {α : Type*} [CompleteLattice α] (f : Fin 2 → α) (i : Fin 2) :
    ⨅ (j) (_ : j ≠ i), f j = f i.rev := by
  have key (j : Fin 2) : j ≠ i ↔ j = i.rev :=
    ⟨(Fin.fin_two_eq_or_eq_rev i j).resolve_left, fun h ↦ h ▸ (Fin.ne_rev_of_even i even_two).symm⟩
  simp only [key, iInf_iInf_eq_left]

/-- **Splitting a supremum over `ℤ` by the sign of `n * c`.** For `c ≠ 0`, the supremum of
`f n` over all integers `n` is the join of the suprema over `0 < n * c` and over `0 < n * -c`
with the middle term `f 0`. -/
theorem iSup_int_eq_sup_pos_mul_sup_zero_sup_pos_mul_neg {α : Type*} [CompleteLattice α]
    (f : ℤ → α) {c : ℤ} (hc : c ≠ 0) :
    ⨆ n : ℤ, f n = (⨆ (n : ℤ) (_ : 0 < n * c), f n) ⊔ f 0 ⊔ ⨆ (n : ℤ) (_ : 0 < n * -c), f n := by
  refine le_antisymm (iSup_le fun n ↦ ?_) (sup_le (sup_le (iSup₂_le fun n _ ↦ le_iSup f n)
    (le_iSup f 0)) (iSup₂_le fun n _ ↦ le_iSup f n))
  rcases lt_trichotomy (n * c) 0 with h | h | h
  · exact le_sup_of_le_right (le_iSup₂_of_le n (by rwa [mul_neg, neg_pos]) le_rfl)
  · obtain rfl : n = 0 := (mul_eq_zero.mp h).resolve_right hc
    exact le_sup_of_le_left le_sup_right
  · exact le_sup_of_le_left (le_sup_of_le_left (le_iSup₂_of_le n h le_rfl))

/-- A supremum over `ℕ` is the supremum, over the residues `r` modulo `k ≠ 0`, of its subsequences
`n ↦ f (k * n + r)`. -/
theorem iSup_mul_add_eq_iSup {α : Type*} [CompleteLattice α] {k : ℕ} (hk : k ≠ 0) (f : ℕ → α) :
    ⨆ (r : Fin k) (n : ℕ), f (k * n + r) = ⨆ n, f n := by
  refine le_antisymm (iSup₂_le fun r n ↦ le_iSup f _) (iSup_le fun n ↦ ?_)
  -- `n = k * (n / k) + n % k`, with `n % k < k`.
  exact le_iSup₂_of_le (⟨n % k, Nat.mod_lt n (Nat.pos_of_ne_zero hk)⟩ : Fin k) (n / k)
    (by rw [Fin.val_mk, Nat.div_add_mod])

/-- **Reversing the indices up to `m`.** For `n ≤ m`, the supremum over `k ≤ m - n` of the family
`k ↦ f (m - k)`, extended by `⊥` beyond `m`, is the supremum of `f` over `[n, m]`. -/
theorem biSup_Iic_ite_tsub_eq_biSup_Icc {α : Type*} [CompleteLattice α] (f : ℕ → α) {n m : ℕ}
    (hnm : n ≤ m) :
    ⨆ k ∈ Set.Iic (m - n), (if k ≤ m then f (m - k) else ⊥) = ⨆ i ∈ Set.Icc n m, f i := by
  refine le_antisymm (iSup₂_le fun k hk ↦ ?_) (iSup₂_le fun i hi ↦ ?_)
  · simp only [Set.mem_Iic] at hk
    simp only [show k ≤ m by omega, ↓reduceIte]
    exact le_biSup f (by simp only [Set.mem_Icc]; omega)
  · simp only [Set.mem_Icc] at hi
    have := le_biSup (fun k ↦ if k ≤ m then f (m - k) else ⊥)
      (show m - i ∈ Set.Iic (m - n) by simp only [Set.mem_Iic]; omega)
    simpa [show m - i ≤ m by omega, Nat.sub_sub_self hi.2] using this

/-- **Cutting a supremum over `Set.Ici k` at `m`.** If `f` vanishes above `m`, its supremum over
`i ≥ k` is its supremum over `[k, m]`. -/
theorem biSup_Ici_eq_biSup_Icc {ι α : Type*} [LinearOrder ι] [CompleteLattice α] (f : ι → α)
    {k m : ι} (hf : ∀ i, m < i → f i = ⊥) : ⨆ i ∈ Set.Ici k, f i = ⨆ i ∈ Set.Icc k m, f i := by
  refine le_antisymm (iSup₂_le fun i hi ↦ ?_) (biSup_mono fun i hi ↦ hi.1)
  rcases le_or_gt i m with him | him
  · exact le_biSup f ⟨hi, him⟩
  · rw [hf i him]
    exact bot_le

/-- **Halving the integer times up to `2 n`.** Reading a family `s` along `m ↦ (m.toNat + 1) / 2`
over the integers `m ≤ 2 n` reaches exactly the indices `k ≤ n`. -/
theorem iSup_le_two_mul_toNat_add_one_div_two {α : Type*} [CompleteLattice α] {n : ℕ}
    (s : ℕ → α) : ⨆ m ≤ 2 * (n : ℤ), s ((m.toNat + 1) / 2) = ⨆ k ≤ n, s k :=
  le_antisymm (iSup₂_le fun m hm ↦ le_iSup₂_of_le ((m.toNat + 1) / 2) (by omega) le_rfl)
    (iSup₂_le fun k hk ↦ le_iSup₂_of_le (2 * (k : ℤ)) (by omega)
      (by rw [show ((2 * (k : ℤ)).toNat + 1) / 2 = k by omega]))

/-- **Suprema below a successor prelimit.** If `m` is a successor prelimit, the supremum of `f`
over `j < m` is the supremum, over `k < m`, of the suprema of `f` over `j < k`. -/
theorem biSup_lt_eq_iSup_Iio_biSup_lt {ι α : Type*} [Preorder ι] [CompleteLattice α] (f : ι → α)
    {m : ι} (hm : Order.IsSuccPrelimit m) :
    ⨆ (j) (_ : j < m), f j = ⨆ k : Set.Iio m, ⨆ (j) (_ : j < (k : ι)), f j := by
  refine le_antisymm (iSup₂_le fun j hj ↦ ?_)
    (iSup_le fun k ↦ iSup₂_mono' fun j hj ↦ ⟨j, hj.trans k.property, le_rfl⟩)
  obtain ⟨k, hjk, hkm⟩ := hm.nonempty_Ioo_of_lt hj
  exact le_iSup_of_le ⟨k, hkm⟩ (le_iSup₂_of_le j hjk le_rfl)

/-- If `S j₀ ≤ S j` for all `j ≥ j₀`, then the infimum of the first `j₀ + 1` members of the family
`S` is the infimum of all members. -/
theorem iInf_mem_range_succ_eq_iInf {α : Type*} [CompleteLattice α] (S : ℕ → α) (j₀ : ℕ)
    (hS : ∀ j, j₀ ≤ j → S j₀ ≤ S j) : ⨅ j ∈ Finset.range (j₀ + 1), S j = ⨅ j, S j := by
  refine le_antisymm (le_iInf fun j ↦ ?_) (le_iInf₂ fun j _ ↦ iInf_le S j)
  rcases le_total j j₀ with h | h
  · exact iInf₂_le j (Finset.mem_range.2 (by omega))
  · exact (iInf₂_le j₀ (Finset.mem_range.2 (by omega))).trans (hS j h)

/-- If an antitone family `f` takes the constant value `c` on `(a, b]`, with `a < b`, then its
supremum over all `x > a` is `c`. -/
theorem _root_.Antitone.biSup_gt_eq_of_eqOn_Ioc {ι α : Type*} [LinearOrder ι] [CompleteLattice α]
    {f : ι → α} (hf : Antitone f) {a b : ι} (hab : a < b) {c : α}
    (h : Set.EqOn f (fun _ ↦ c) (Set.Ioc a b)) : ⨆ (x) (_ : a < x), f x = c := by
  refine le_antisymm (iSup₂_le fun x hx ↦ ?_) (le_iSup₂_of_le b hab (h ⟨hab, le_rfl⟩).ge)
  exact (hf (min_le_left x b)).trans_eq (h ⟨lt_min hx hab, min_le_right _ _⟩)

end TauCeti

namespace WithTop

/-- If `S` contains a point of `[s, t)` for all `s < t`, then the supremum of `g` strictly before
`t` exceeds `a` if and only if its supremum up to some `q ∈ S` with `q < t` does. A countable `S`
with this property for all `t` is provided by `WithTop.exists_countable_forall_lt_exists_mem`. -/
theorem lt_biSup_lt_iff_exists_mem {ι β : Type*} [Preorder ι] [CompleteLinearOrder β] {S : Set ι}
    {t : WithTop ι} (hS : ∀ s : ι, s < t → ∃ q ∈ S, s ≤ q ∧ q < t) {g : ι → β} {a : β} :
    a < ⨆ (s : ι) (_ : (s : WithTop ι) < t), g s ↔
      ∃ q ∈ S, (q : WithTop ι) < t ∧ a < ⨆ s ≤ q, g s := by
  simp only [lt_iSup_iff, exists_prop]
  constructor
  · rintro ⟨s, hst, hs⟩
    obtain ⟨q, hq, hsq, hqt⟩ := hS s hst
    exact ⟨q, hq, hqt, s, hsq, hs⟩
  · rintro ⟨q, -, hqt, s, hsq, hs⟩
    exact ⟨s, (coe_le_coe.2 hsq).trans_lt hqt, hs⟩

end WithTop
