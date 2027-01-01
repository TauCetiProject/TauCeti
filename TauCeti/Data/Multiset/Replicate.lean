/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite sums of replicated multisets

Given a finite set `s : Finset α` and a multiplicity function `f : α → ℕ`, the finite sum
`∑ a ∈ s, Multiset.replicate (f a) a` builds the multiset with support contained in `s` in which
each `a ∈ s` occurs with multiplicity `f a`. This arises whenever a divisor, zero multiset, or
weighted collection of points is specified on a finite set with prescribed multiplicities.

## Main results

* `Multiset.mem_sum_replicate`: an element `b` belongs to `∑ a ∈ s, replicate (f a) a` if and only
  if `b ∈ s` and `f b ≠ 0`.
* `Multiset.mem_sum_replicate_of_pos`: `a i ∈ ∑ j, replicate (N j) (a j)` when `0 < N i`.
* `Multiset.map_univ_val_fst_equiv_eq_sum_replicate`: listing `a i` along an enumeration of the
  sigma type `Σ i, Fin (N i)` gives `∑ i, replicate (N i) (a i)`.
* `Multiset.count_sum_replicate`: the multiplicity of `b` in `∑ a ∈ s, replicate (f a) a` is
  `f b` when `b ∈ s` and `0` otherwise.
* `Multiset.count_finsum_replicate`: for injective `c` and finitely supported `f`, the value `c i`
  occurs `f i` times in `∑ᶠ j, replicate (f j) (c j)`.
* `Multiset.mem_sum_nsmul_singleton`, `Multiset.count_sum_nsmul_singleton`,
  `Multiset.toFinset_sum_nsmul_singleton`: the same for a family, the multiset
  `∑ i ∈ s, l i • {u i}` listing the values `u i` with multiplicities `l i`. A value of positive
  multiplicity belongs to it, its multiplicity is `l i` when `u` is injective on `s`, and its
  underlying finite set is the image of `s` when every `l i` is positive.
* `Multiset.eq_replicate_sum_div_of_forall_eq`: a multiset of positive naturals all equal to `k`
  is `replicate (s.sum / k) k`, its number of parts being read off from its sum.
-/

public section

namespace Multiset

variable {α : Type*}

-- Not `@[simp]`: `Multiset.mem_sum` already simplifies the LHS, so `simpNF` rejects it.
/-- An element `b` belongs to `∑ a ∈ s, replicate (f a) a` if and only if `b ∈ s` and
`f b ≠ 0`. -/
theorem mem_sum_replicate {s : Finset α} {f : α → ℕ} {b : α} :
    b ∈ ∑ a ∈ s, replicate (f a) a ↔ b ∈ s ∧ f b ≠ 0 := by
  simp [mem_replicate]

/-- A value `a i` of positive multiplicity `N i` lies in `∑ j, replicate (N j) (a j)`. -/
theorem mem_sum_replicate_of_pos {ι : Type*} [Fintype ι] {N : ι → ℕ} {a : ι → α} {i : ι}
    (hN : 0 < N i) : a i ∈ ∑ j, replicate (N j) (a j) :=
  mem_sum.2 ⟨i, Finset.mem_univ i, mem_replicate.2 ⟨hN.ne', rfl⟩⟩

/-- Listing `a i` once for each point of `Fin (N i)`, through any enumeration `e` of the sigma type
`Σ i, Fin (N i)`, gives the multiset `∑ i, replicate (N i) (a i)`. -/
theorem map_univ_val_fst_equiv_eq_sum_replicate {ι κ : Type*} [Fintype ι] [Fintype κ]
    {N : ι → ℕ} (e : κ ≃ Σ i, Fin (N i)) (a : ι → α) :
    (Finset.univ.val.map fun j ↦ a (e j).1) = ∑ i, replicate (N i) (a i) :=
  calc Finset.univ.val.map (fun j ↦ a (e j).1) = ∑ j, {a (e j).1} := by
        simpa [Finset.sum_eq_multiset_sum, -Finset.sum_map_val] using
          (sum_map_singleton (Finset.univ.val.map fun j ↦ a (e j).1)).symm
    _ = ∑ p : Σ i, Fin (N i), {a p.1} := e.sum_comp fun p ↦ {a p.1}
    _ = ∑ i, replicate (N i) (a i) := by
        simp [Fintype.sum_sigma, nsmul_singleton]

/-- The multiplicity of `b` in `∑ a ∈ s, replicate (f a) a` is `f b` when `b ∈ s` and `0`
otherwise. -/
@[simp]
theorem count_sum_replicate [DecidableEq α] (s : Finset α) (f : α → ℕ) (b : α) :
    (∑ a ∈ s, replicate (f a) a).count b = if b ∈ s then f b else 0 := by
  simp [count_sum', count_replicate]

/-- If `c` is injective and only finitely many multiplicities `f j` are nonzero, then `c i` occurs
`f i` times in `∑ᶠ j, replicate (f j) (c j)`. -/
theorem count_finsum_replicate [DecidableEq α] {ι : Type*} {c : ι → α} (hc : Function.Injective c)
    {f : ι → ℕ} (hf : f.support.Finite) (i : ι) :
    (∑ᶠ j, replicate (f j) (c j)).count (c i) = f i := by
  rw [← coe_countAddMonoidHom, AddMonoidHom.map_finsum, finsum_eq_single _ i]
  · simp
  · intro j hj
    simp [count_replicate, hc.ne hj]
  · exact hf.subset fun j hj hb ↦ hj (by simp only [hb, replicate_zero])

/-- A value `u i`, `i ∈ s`, of nonzero multiplicity `l i` belongs to `∑ j ∈ s, l j • {u j}`. -/
theorem mem_sum_nsmul_singleton {ι : Type*} {s : Finset ι} {u : ι → α} {l : ι → ℕ} {i : ι}
    (hi : i ∈ s) (hl : l i ≠ 0) : u i ∈ ∑ j ∈ s, l j • ({u j} : Multiset α) :=
  mem_sum.2 ⟨i, hi, mem_nsmul.2 ⟨hl, mem_singleton_self _⟩⟩

/-- When `u` is injective on `s`, the value `u i`, `i ∈ s`, occurs `l i` times in
`∑ j ∈ s, l j • {u j}`. -/
theorem count_sum_nsmul_singleton [DecidableEq α] {ι : Type*} {s : Finset ι} {u : ι → α}
    (l : ι → ℕ) (hu : Set.InjOn u s) {i : ι} (hi : i ∈ s) :
    (∑ j ∈ s, l j • ({u j} : Multiset α)).count (u i) = l i := by
  rw [count_sum', Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ count_eq_zero.2 fun h ↦
    hji (hu hj hi (mem_singleton.1 (mem_of_mem_nsmul h)).symm)]
  simp

/-- When every multiplicity `l i`, `i ∈ s`, is nonzero, the values occurring in
`∑ j ∈ s, l j • {u j}` are those of `u` on `s`. -/
theorem toFinset_sum_nsmul_singleton [DecidableEq α] {ι : Type*} {s : Finset ι} {u : ι → α}
    {l : ι → ℕ} (hl : ∀ i ∈ s, l i ≠ 0) :
    (∑ j ∈ s, l j • ({u j} : Multiset α)).toFinset = s.image u := by
  ext w
  simp only [mem_toFinset, mem_sum, mem_nsmul, mem_singleton, Finset.mem_image]
  exact ⟨fun ⟨i, hi, _, hw⟩ ↦ ⟨i, hi, hw.symm⟩, fun ⟨i, hi, hw⟩ ↦ ⟨i, hi, hl i hi, hw.symm⟩⟩

/-- A multiset of positive naturals all of whose elements equal `k` consists of `s.sum / k`
copies of `k`: the number of parts is read off from their sum. -/
theorem eq_replicate_sum_div_of_forall_eq {s : Multiset ℕ} {k : ℕ} (h : ∀ n ∈ s, n = k)
    (h0 : 0 ∉ s) : s = replicate (s.sum / k) k := by
  refine eq_replicate.mpr ⟨?_, h⟩
  conv_rhs => rw [eq_replicate_card.mpr h, sum_replicate, smul_eq_mul]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.div_zero, card_eq_zero, eq_zero_iff_forall_notMem]
    exact fun n hn ↦ h0 (h n hn ▸ hn)
  · rw [Nat.mul_div_cancel _ hk]

end Multiset
