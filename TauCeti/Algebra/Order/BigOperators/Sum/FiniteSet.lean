/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower bounds for sums from finite subsets

A common lower bound on a set contained in the summation finset bounds the sum from
below by the lower bound times the set's cardinality, provided the remaining terms
are nonnegative. In an ordered semifield, this gives a lower bound for the average
in terms of the frequency of a predicate on a subset.
-/

public section

namespace Finset

/-- A sum over a finset contains at least `Nat.card A` terms bounded below by `c` if
its terms on the subset `A` are bounded below by `c`. If the remaining terms are
nonnegative, the total is at least `Nat.card A • c`. -/
theorem natCard_nsmul_le_sum_of_subset {ι M : Type*} [AddCommMonoid M] [Preorder M]
    [IsOrderedAddMonoid M] {s : Finset ι} {A : Set ι} (hA : A ⊆ s)
    {c : M} {f : ι → M} (hc : ∀ x ∈ A, c ≤ f x)
    (hnonneg : ∀ x ∈ s, x ∉ A → 0 ≤ f x) : Nat.card A • c ≤ ∑ x ∈ s, f x := by
  classical
  let hfin := s.finite_toSet.subset hA
  have hsub : hfin.toFinset ⊆ s := fun x hx ↦ hA (hfin.mem_toFinset.mp hx)
  rw [Nat.card_eq_card_finite_toFinset hfin]
  exact (hfin.toFinset.card_nsmul_le_sum f c (fun x hx ↦ hc x (hfin.mem_toFinset.mp hx))).trans
    (sum_le_sum_of_subset_of_nonneg hsub fun x hx hxA ↦
      hnonneg x hx fun hx' ↦ hxA (hfin.mem_toFinset.mpr hx'))

end Finset

namespace TauCeti

variable {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K]

open scoped Finset in
/-- If `s ⊆ u` accounts for at least a fraction `r` of `u`, and `g` is nonnegative on `u`
and at least `t` wherever `p` holds on `s`, its average over `u` is at least `r * t` times
the frequency of `p` in `s`. -/
theorem mul_frequency_le_average {I : Type*} {s u : Finset I} (hsu : s ⊆ u)
    (p : I → Prop) [DecidablePred p] {r t : K} (ht : 0 ≤ t) (hr : r * #u ≤ #s)
    {g : I → K} (hg0 : ∀ i ∈ u, 0 ≤ g i) (hg : ∀ i ∈ s, p i → t ≤ g i) :
    r * t * ((#s : K)⁻¹ * #{i ∈ s | p i}) ≤ (#u : K)⁻¹ * ∑ i ∈ u, g i := by
  set N : K := (#u : K)
  set N₁ : K := (#s : K)
  set NA : K := (#{i ∈ s | p i} : K)
  have hsum : t * NA ≤ ∑ i ∈ u, g i := by
    have hsub := (Finset.filter_subset p s).trans hsu
    have hle := Finset.natCard_nsmul_le_sum_of_subset (Finset.coe_subset.mpr hsub)
      (c := t) (f := g) (fun i hi ↦ (Finset.mem_filter.1 hi).elim (hg i))
      (fun i hi _ ↦ hg0 i hi)
    simpa only [NA, Nat.card_coe_set_eq, Set.ncard_coe_finset, nsmul_eq_mul, mul_comm] using hle
  have hfreq : r * (N₁⁻¹ * NA) ≤ N⁻¹ * NA := by
    have hN₁ : 0 ≤ N₁ := Nat.cast_nonneg _
    rcases hN₁.eq_or_lt' with h0 | h0
    · rw [h0, inv_zero, zero_mul, mul_zero]
      positivity
    · have hN : 0 < N := h0.trans_le <| Nat.cast_le.2 <|
        Finset.card_le_card hsu
      rw [← mul_assoc]
      gcongr
      rwa [← div_eq_mul_inv, div_le_iff₀ h0, inv_mul_eq_div, le_div_iff₀ hN]
  calc r * t * (N₁⁻¹ * NA) = t * (r * (N₁⁻¹ * NA)) := by ring
    _ ≤ t * (N⁻¹ * NA) := by gcongr
    _ = N⁻¹ * (t * NA) := by ring
    _ ≤ _ := by gcongr

end TauCeti
