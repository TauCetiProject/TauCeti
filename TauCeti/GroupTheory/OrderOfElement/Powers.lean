/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Powers of elements of prescribed order

In a monoid with zero, an element with multiplicative order `n` in a monoid of size
`n + 1` has exactly the nonzero elements as its powers. For order `q ^ n - 1` with `1 < q`, proper
nonempty subsums of the geometric sum give powers that are not fixed by raising to the `q`-th power.
-/

public section

namespace Submonoid

/-- If the order of an element is one less than the size of a monoid with zero,
its powers are all the nonzero elements. -/
theorem powers_eq_compl_zero_of_orderOf_add_one_eq_natCard {M : Type*}
    [MonoidWithZero M] {x : M} (h : orderOf x + 1 = Nat.card M) :
    (powers x : Set M) = {0}ᶜ := by
  have : Finite M := Nat.finite_of_card_ne_zero (h ▸ Nat.succ_ne_zero _)
  rcases subsingleton_or_nontrivial M with hM | hM
  · simp [Subsingleton.orderOf_eq] at h
  have hx : IsOfFinOrder x := by
    rw [← orderOf_ne_zero_iff]
    have := Finite.one_lt_card (α := M)
    omega
  have hp : (powers x : Set M).ncard = orderOf x := by
    exact (Nat.card_congr (finEquivPowers hx).symm).trans (Nat.card_fin _)
  have hc : ({0}ᶜ : Set M).ncard = orderOf x :=
    Set.ncard_compl_of_ncard_eq_add {0} (by simpa only [Set.ncard_singleton] using h.symm)
  refine Set.eq_of_subset_of_ncard_le ?_ (hc.trans hp.symm).le (Set.toFinite _)
  intro y hy
  obtain ⟨n, rfl⟩ := (mem_powers_iff y x).mp (SetLike.mem_coe.mp hy)
  simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using (hx.isUnit.pow n).ne_zero

end Submonoid

namespace TauCeti

/-- For `1 < q`, if `u` has order `q ^ n - 1` and `e` is the sum of the `q ^ i` over a proper
nonempty set of exponents `i < n`, then `u ^ e` is not fixed by the `q`-th power map. -/
theorem pow_pow_sum_pow_ne {q n : ℕ} (hq : 1 < q) {G : Type*} [Monoid G] {u : G}
    (hu : orderOf u = q ^ n - 1) {I : Finset ℕ} (hI : I ⊂ Finset.range n) (h0 : I.Nonempty) :
    (u ^ q) ^ ∑ i ∈ I, q ^ i ≠ u ^ ∑ i ∈ I, q ^ i := by
  intro h
  set e := ∑ i ∈ I, q ^ i
  have hpos : 0 < e := Finset.sum_pos (fun i _ ↦ Nat.pow_pos (by lia)) h0
  have hlt : e < ∑ i ∈ Finset.range n, q ^ i := by
    obtain ⟨j, hj, hjI⟩ := Finset.exists_of_ssubset hI
    exact Finset.sum_lt_sum_of_subset hI.subset hj hjI
      (Nat.pow_pos (by lia)) fun _ _ _ ↦ Nat.zero_le _
  have hfin : IsOfFinOrder u := by
    rw [← orderOf_ne_zero_iff, hu]
    obtain ⟨i, hi⟩ := h0
    have hin := Finset.mem_range.mp (hI.subset hi)
    exact (Nat.sub_pos_of_lt (one_lt_pow₀ hq (by lia : n ≠ 0))).ne'
  have hdvd : q ^ n - 1 ∣ (q - 1) * e := by
    rw [← hu]
    refine orderOf_dvd_of_pow_eq_one ((hfin.isUnit.pow e).mul_right_cancel ?_)
    rw [one_mul, ← pow_add, ← add_one_mul, Nat.sub_add_cancel hq.le, pow_mul, h]
  refine (Nat.le_of_dvd (Nat.mul_pos (by lia) hpos) hdvd).not_gt ?_
  rw [Nat.geomSum_eq hq] at hlt
  calc (q - 1) * e < (q - 1) * ((q ^ n - 1) / (q - 1)) := Nat.mul_lt_mul_of_pos_left hlt (by lia)
    _ = q ^ n - 1 := Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one q n)

end TauCeti
