/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Positivity

/-!
# Maximal dissociated subsets span

A subset of a commutative group is dissociated if its finite subsets have distinct products. If the
dissociated finite subsets of a set `s` have bounded size, then a dissociated subset `t` of largest
size spans `s`: every element of `s` is a product `∏ b ∈ t, b ^ ε b` with exponents
`ε b ∈ {-1, 0, 1}`. In particular `s` is finite.

Mathlib proves this as `Finset.exists_subset_mulSpan_card_le_of_forall_mulDissociated` for finite
subsets of a finite group, in terms of `Finset.mulSpan`, which is only defined in a finite group.
The version here is for arbitrary subsets of an arbitrary commutative group, such as the group of
characters of an infinite compact group.

## Main results

* `TauCeti.exists_prod_zpow_eq_prod_div_prod`: a quotient of products over two subsets of `t` is a
  product of the elements of `t` with exponents in `{-1, 0, 1}`.
* `TauCeti.exists_mulDissociated_forall_eq_prod_zpow`: a set whose dissociated finite subsets have
  bounded size is spanned by one of them.
* `TauCeti.exists_mulDissociated_card_le_of_sum_sq_le`: a bound for the sum of the squares of a
  function over the dissociated subsets of a set on which the function is large gives a spanning
  dissociated subset of bounded size.

## References

* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge University Press (2006), Section 4.5.
* The maximality argument follows the proof of the Mathlib lemma above, by Yaël Dillies.
-/

public section

open Finset

namespace TauCeti

variable {α : Type*} [CommGroup α]

/-- A quotient of products over two subsets of `t` is a product of the elements of `t` with
exponents in `{-1, 0, 1}`. -/
@[to_additive /-- A difference of sums over two subsets of `t` is a combination of the elements of
`t` with coefficients in `{-1, 0, 1}`. -/]
theorem exists_prod_zpow_eq_prod_div_prod {t u v : Finset α} (hu : u ⊆ t) (hv : v ⊆ t) :
    ∃ ε : α → ℤ, (∀ b, ε b = -1 ∨ ε b = 0 ∨ ε b = 1) ∧
      ∏ b ∈ t, b ^ ε b = (∏ b ∈ u, b) / ∏ b ∈ v, b := by
  classical
  refine ⟨fun b ↦ (if b ∈ u then 1 else 0) - if b ∈ v then 1 else 0, fun b ↦ by grind, ?_⟩
  simp_rw [zpow_sub, prod_mul_distrib, prod_inv_distrib, ← div_eq_mul_inv]
  congr 1
  · rw [← prod_subset hu fun b _ hb ↦ by simp [hb]]
    exact prod_congr rfl fun b hb ↦ by simp [hb]
  · rw [← prod_subset hv fun b _ hb ↦ by simp [hb]]
    exact prod_congr rfl fun b hb ↦ by simp [hb]

variable {s : Set α} {d : ℕ}

/-- **A maximal dissociated subset spans.** If every dissociated finite subset of `s` has at most
`d` elements, then there is a dissociated finite subset `t` of `s` such that every element of `s`
is a product of elements of `t` with exponents in `{-1, 0, 1}`. -/
@[to_additive /-- **A maximal dissociated subset spans.** If every dissociated finite subset of `s`
has at most `d` elements, then there is a dissociated finite subset `t` of `s` such that every
element of `s` is a combination of elements of `t` with coefficients in `{-1, 0, 1}`. -/]
theorem exists_mulDissociated_forall_eq_prod_zpow
    (hs : ∀ t : Finset α, (t : Set α) ⊆ s → MulDissociated (t : Set α) → #t ≤ d) :
    ∃ t : Finset α, (t : Set α) ⊆ s ∧ MulDissociated (t : Set α) ∧
      ∀ a ∈ s, ∃ ε : α → ℤ, (∀ b, ε b = -1 ∨ ε b = 0 ∨ ε b = 1) ∧ ∏ b ∈ t, b ^ ε b = a := by
  classical
  -- Take `t` of largest size.
  let N : Set ℕ := {n | ∃ t : Finset α, (t : Set α) ⊆ s ∧ MulDissociated (t : Set α) ∧ #t = n}
  have hN : BddAbove N := ⟨d, by rintro _ ⟨t, hts, ht, rfl⟩; exact hs t hts ht⟩
  obtain ⟨t, hts, ht, hcard⟩ := Nat.sSup_mem (s := N) ⟨0, ∅, by simp, by simp, rfl⟩ hN
  refine ⟨t, hts, ht, fun a ha ↦ ?_⟩
  by_cases hat : a ∈ t
  · simpa using exists_prod_zpow_eq_prod_div_prod (singleton_subset_iff.2 hat) (empty_subset t)
  -- By maximality `insert a t` is not dissociated, so two of its subsets have the same product.
  have hins : ¬ MulDissociated ((insert a t : Finset α) : Set α) := fun h ↦ by
    have := le_csSup hN ⟨insert a t, by simp [Set.insert_subset_iff, ha, hts], h, rfl⟩
    rw [card_insert_of_notMem hat] at this
    omega
  obtain ⟨u, v, hu, hv, huv, hne, hprod⟩ := not_mulDissociated_iff_exists_disjoint.1 hins
  rw [coe_subset] at hu hv
  -- Solve for `a`, which lies in exactly one of the two subsets.
  have key {u v : Finset α} (hu : u ⊆ insert a t) (hv : v ⊆ insert a t) (huv : Disjoint u v)
      (hprod : ∏ b ∈ u, b = ∏ b ∈ v, b) (hau : a ∈ u) :
      ∃ ε : α → ℤ, (∀ b, ε b = -1 ∨ ε b = 0 ∨ ε b = 1) ∧ ∏ b ∈ t, b ^ ε b = a := by
    have hav : a ∉ v := disjoint_left.1 huv hau
    have h : (∏ b ∈ v, b) / ∏ b ∈ u.erase a, b = a := by
      rw [prod_erase_eq_div hau, hprod, div_div_self']
    simpa only [h] using exists_prod_zpow_eq_prod_div_prod
      ((subset_insert_iff_of_notMem hav).1 hv) (subset_insert_iff.1 hu)
  by_cases hau : a ∈ u
  · exact key hu hv huv hprod hau
  by_cases hav : a ∈ v
  · exact key hv hu huv.symm hprod.symm hav
  · exact absurd (ht (coe_subset.2 ((subset_insert_iff_of_notMem hau).1 hu))
      (coe_subset.2 ((subset_insert_iff_of_notMem hav).1 hv)) hprod) hne

/-- **A square-sum bound on dissociated subsets gives a small spanning set.** If `c a` is at least
`η * P` on `s`, and the sum of the squares of `c` over every dissociated finite subset of `s` is at
most `B * P ^ 2`, then `s` has a dissociated finite subset `t` of size at most `B * η⁻²` such that
every element of `s` is a product of elements of `t` with exponents in `{-1, 0, 1}`. -/
@[to_additive /-- **A square-sum bound on dissociated subsets gives a small spanning set.** If `c a`
is at least `η * P` on `s`, and the sum of the squares of `c` over every dissociated finite subset
of `s` is at most `B * P ^ 2`, then `s` has a dissociated finite subset `t` of size at most
`B * η⁻²` such that every element of `s` is a combination of elements of `t` with coefficients in
`{-1, 0, 1}`. -/]
theorem exists_mulDissociated_card_le_of_sum_sq_le {c : α → ℝ} {η P B : ℝ} (hη : 0 < η)
    (hP : 0 < P) (hc : ∀ a ∈ s, η * P ≤ c a)
    (hB : ∀ t : Finset α, (t : Set α) ⊆ s → MulDissociated (t : Set α) →
      ∑ a ∈ t, c a ^ 2 ≤ B * P ^ 2) :
    ∃ t : Finset α, (t : Set α) ⊆ s ∧ MulDissociated (t : Set α) ∧ #t ≤ B * η⁻¹ ^ 2 ∧
      ∀ a ∈ s, ∃ ε : α → ℤ, (∀ b, ε b = -1 ∨ ε b = 0 ∨ ε b = 1) ∧ ∏ b ∈ t, b ^ ε b = a := by
  have hcard (t : Finset α) (hts : (t : Set α) ⊆ s) (ht : MulDissociated (t : Set α)) :
      (#t : ℝ) ≤ B * η⁻¹ ^ 2 := by
    have h : #t * (η * P) ^ 2 ≤ B * P ^ 2 := by
      refine le_trans ?_ (hB t hts ht)
      rw [← nsmul_eq_mul]
      exact t.card_nsmul_le_sum _ _ fun a ha ↦
        pow_le_pow_left₀ (by positivity) (hc a (hts ha)) 2
    rw [mul_pow, ← mul_assoc, mul_le_mul_iff_left₀ (by positivity)] at h
    rwa [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  obtain ⟨t, hts, ht, hspan⟩ := exists_mulDissociated_forall_eq_prod_zpow
    fun t hts ht ↦ Nat.le_floor (hcard t hts ht)
  exact ⟨t, hts, ht, hcard t hts ht, hspan⟩

end TauCeti
