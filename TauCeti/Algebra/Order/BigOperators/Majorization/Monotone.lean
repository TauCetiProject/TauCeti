/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Monotone.Monovary
public import TauCeti.Algebra.Order.BigOperators.Majorization
import Mathlib.Order.Monotone.MonovaryOrder

/-!
# Majorization of increasing tuples

For increasing tuples the dominance criterion compares the partial sums of the smallest
coordinates in the reverse direction. This form is useful when invariant factors are
ordered by increasing divisibility.

Majorizations add when the upper bounds are ordered the same way: for monotone tuples this is
`TauCeti.Majorizes.add_of_monotone`, and for vectors on any finite type it is
`TauCeti.Majorizes.add_of_monovary`.

A strictly monotone additive map, such as the inclusion of the integers in the rationals, preserves
and reflects majorization: this is `TauCeti.majorizes_comp_iff_of_strictMono`.
-/

public section

namespace TauCeti

variable {M : Type*} [AddCommMonoid M] [LinearOrder M] {n : ℕ}

/-- For monotone tuples, majorization is equivalent to the reversed inequalities on prefix
sums and equality of the total sums. -/
theorem majorizes_iff_prefixSum_of_monotone [IsOrderedCancelAddMonoid M]
    {x y : Fin n → M} (hx : Monotone x)
    (hy : Monotone y) :
    Majorizes x y ↔ (∀ k, prefixSum k y ≤ prefixSum k x) ∧ ∑ i, x i = ∑ i, y i := by
  have hx' : Antitone (x ∘ Fin.revPerm) := fun _ _ h ↦ hx (Fin.rev_le_rev.mpr h)
  have hy' : Antitone (y ∘ Fin.revPerm) := fun _ _ h ↦ hy (Fin.rev_le_rev.mpr h)
  rw [← majorizes_comp_perm_left_iff Fin.revPerm, ← majorizes_comp_perm_right_iff Fin.revPerm,
    majorizes_iff_prefixSum_of_antitone hx' hy']
  simp only [Function.comp_apply, Equiv.sum_comp]
  have hsplit (a : Fin n → M) (k : ℕ) (hk : k ≤ n) :
      prefixSum (n - k) a + prefixSum k (a ∘ Fin.revPerm) = ∑ i, a i := by
    simp only [Function.comp_def, Fin.revPerm_apply]
    rw [prefixSum_comp_rev hk]
    simpa only [prefixSum_def, not_lt] using
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < n - k) a
  have hcompare (hs : ∑ i, x i = ∑ i, y i) (k : ℕ) (hk : k ≤ n) :
      prefixSum k (x ∘ Fin.revPerm) ≤ prefixSum k (y ∘ Fin.revPerm) ↔
        prefixSum (n - k) y ≤ prefixSum (n - k) x := by
    have heq := (hsplit x k hk).trans (hs.trans (hsplit y k hk).symm)
    exact ⟨fun h ↦ le_of_add_le_add_right ((add_le_add le_rfl h).trans_eq heq.symm),
      fun h ↦ le_of_add_le_add_left ((add_le_add h le_rfl).trans_eq heq)⟩
  constructor
  · rintro ⟨h, hs⟩
    refine ⟨fun k ↦ ?_, hs⟩
    have h' := (hcompare hs (n - k) (Nat.sub_le n k)).mp (h (n - k))
    simpa only [Nat.sub_sub_eq_min, min_comm n k, prefixSum_min] using h'
  · rintro ⟨h, hs⟩
    refine ⟨fun k ↦ ?_, hs⟩
    rcases le_total k n with hk | hk
    · exact (hcompare hs k hk).mpr (h (n - k))
    · simpa only [prefixSum_of_le hk, Function.comp_apply, Equiv.sum_comp] using hs.le

/-- Adding two majorizations preserves majorization when the two upper bounds are monotone. -/
theorem Majorizes.add_of_monotone [IsOrderedAddMonoid M] {x y z w : Fin n → M}
    (hxy : Majorizes x y) (hzw : Majorizes z w) (hy : Monotone y) (hw : Monotone w) :
    Majorizes (x + z) (y + w) := by
  have hy' : Antitone (y ∘ Fin.revPerm) := fun _ _ h ↦ hy (Fin.rev_le_rev.mpr h)
  have hw' : Antitone (w ∘ Fin.revPerm) := fun _ _ h ↦ hw (Fin.rev_le_rev.mpr h)
  have hyw' : Antitone ((y + w) ∘ Fin.revPerm) := hy'.add hw'
  refine ⟨by simp only [Pi.add_apply, Finset.sum_add_distrib, hxy.sum, hzw.sum], fun i ↦ ?_⟩
  calc maxSubsetSum i (x + z) ≤ maxSubsetSum i x + maxSubsetSum i z := maxSubsetSum_add_le i x z
    _ ≤ maxSubsetSum i y + maxSubsetSum i w := add_le_add (hxy.sums i) (hzw.sums i)
    _ = maxSubsetSum i (y + w) := by
      rw [← maxSubsetSum_comp_perm Fin.revPerm i y, ← maxSubsetSum_comp_perm Fin.revPerm i w,
        ← maxSubsetSum_comp_perm Fin.revPerm i (y + w), hy'.maxSubsetSum_eq_prefixSum,
        hw'.maxSubsetSum_eq_prefixSum, hyw'.maxSubsetSum_eq_prefixSum]
      exact (prefixSum_add i (y ∘ Fin.revPerm) (w ∘ Fin.revPerm)).symm

/-- Adding two majorizations preserves majorization when the two upper bounds are ordered the same
way. -/
theorem Majorizes.add_of_monovary {ι : Type*} [Fintype ι] [IsOrderedAddMonoid M] {x y z w : ι → M}
    (hxy : Majorizes x y) (hzw : Majorizes z w) (hyw : Monovary y w) :
    Majorizes (x + z) (y + w) := by
  obtain ⟨_, hy, hw⟩ := hyw.exists_monotone
  let e := Fintype.orderIsoFinOfCardEq ι rfl
  rw [← majorizes_comp_equiv_iff e.toEquiv] at hxy hzw ⊢
  exact hxy.add_of_monotone hzw (hy.comp e.monotone) (hw.comp e.monotone)

/-- **Strictly monotone additive maps preserve and reflect majorization**: applying such a map to
the entries of both vectors does not change whether one majorizes the other. -/
theorem majorizes_comp_iff_of_strictMono {ι N : Type*} [Fintype ι] [AddCommMonoid N]
    [LinearOrder N] {f : M →+ N} (hf : StrictMono f) {x y : ι → M} :
    Majorizes (f ∘ x) (f ∘ y) ↔ Majorizes x y := by
  have key (i : Fin (Fintype.card ι)) (z : ι → M) :
      maxSubsetSum i (f ∘ z) = f (maxSubsetSum i z) := by
    refine le_antisymm (maxSubsetSum_le_iff.2 fun s hs ↦ ?_) ?_
    · simpa using hf.monotone (sum_le_maxSubsetSum hs)
    · obtain ⟨s, hs, h⟩ := exists_sum_eq_maxSubsetSum i z
      exact le_maxSubsetSum_iff.2 ⟨s, hs, by simp [← h]⟩
  simp only [majorizes_iff, key, hf.le_iff_le, Function.comp_apply, ← map_sum, hf.injective.eq_iff]

end TauCeti
