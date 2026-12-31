/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Subsets of small total

Let `g` be an integer function that is positive on a finite set `X`. A subset of `X` has at most
as many elements as its total `g`, so the subsets of small total are few and explicit: only the
empty subset has total `0`, the subsets of total `1` are the singletons of the points where `g`
equals `1`, and the subsets of total `2` are the singletons of the points where `g` equals `2`
and the pairs of points where `g` equals `1`. This evaluates sums over the subsets of `X`
supported on a fixed small total, and over pairs of subsets of two such sets whose totals add up
to `2`.

## Main results

* `Finset.sum_powerset_ite_sum_eq_zero`, `Finset.sum_powerset_ite_sum_eq_one` and
  `Finset.sum_powerset_ite_sum_eq_two`: sums over the subsets of total `0`, `1` and `2`.
* `Finset.sum_powerset_sum_powerset_ite_eq_two`: sums over the pairs of subsets of total `2`.
-/

public section

open scoped Finset

namespace Finset

variable {α : Type*} {X : Finset α} {g : α → ℤ}

/-- A subset of `X`, on which `g` is positive, has at most as many elements as its total `g`. -/
private theorem card_le_sum_of_subset (hX : ∀ a ∈ X, 0 < g a) {M : Finset α} (hM : M ⊆ X) :
    (#M : ℤ) ≤ ∑ a ∈ M, g a := by
  simpa using card_nsmul_le_sum M g 1 fun a ha => hX a (hM ha)

/-- Only the empty subset of `X` has total `g` equal to `0`. -/
theorem sum_powerset_ite_sum_eq_zero (hX : ∀ a ∈ X, 0 < g a) (ψ : ℕ → ℕ) :
    ∑ M ∈ X.powerset, (if ∑ a ∈ M, g a = 0 then ψ #M else 0) = ψ 0 := by
  rw [← sum_filter]
  have : X.powerset.filter (fun M => ∑ a ∈ M, g a = 0) = {∅} := by
    ext M
    simp only [mem_filter, mem_powerset, mem_singleton]
    refine ⟨fun ⟨hM, hsum⟩ => card_eq_zero.mp ?_, fun h => h ▸ ⟨empty_subset _, by simp⟩⟩
    have := card_le_sum_of_subset hX hM
    rw [hsum] at this
    omega
  simp [this]

/-- A subset of `X` with fewer than two elements and nonzero total `g` equal to `j` is the
singleton of a point of `X` where `g` equals `j`. -/
private theorem mem_map_singleton_filter_of_card_lt_two {j : ℤ} (hj : j ≠ 0) {M : Finset α}
    (hM : M ⊆ X) (hsum : ∑ a ∈ M, g a = j) (hcard : #M < 2) :
    M ∈ (X.filter (g · = j)).map ⟨fun a => {a}, singleton_injective⟩ := by
  have hne : M.Nonempty := nonempty_of_sum_ne_zero (by rw [hsum]; exact hj)
  have hone : #M = 1 := by
    have := card_pos.mpr hne
    omega
  obtain ⟨a, rfl⟩ := card_eq_one.mp hone
  exact mem_map.mpr ⟨a, mem_filter.mpr ⟨singleton_subset_iff.mp hM, by simpa using hsum⟩, rfl⟩

/-- The subsets of `X` with total `g` equal to `1` are the singletons of the points where `g`
equals `1`. -/
theorem sum_powerset_ite_sum_eq_one (hX : ∀ a ∈ X, 0 < g a) (ψ : ℕ → ℕ) :
    ∑ M ∈ X.powerset, (if ∑ a ∈ M, g a = 1 then ψ #M else 0) =
      #{a ∈ X | g a = 1} * ψ 1 := by
  rw [← sum_filter]
  have : X.powerset.filter (fun M => ∑ a ∈ M, g a = 1) =
      (X.filter (g · = 1)).map ⟨fun a => {a}, singleton_injective⟩ := by
    ext M
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨hM, hsum⟩ := mem_filter.mp h
      have := card_le_sum_of_subset hX (mem_powerset.mp hM)
      rw [hsum] at this
      exact mem_map_singleton_filter_of_card_lt_two one_ne_zero (mem_powerset.mp hM) hsum
        (by omega)
    · obtain ⟨a, ha, rfl⟩ := mem_map.mp h
      obtain ⟨ha, hga⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha), by simpa using hga⟩
  simp [this, sum_map]

/-- The subsets of `X` with total `g` equal to `2` are the singletons of the points where `g`
equals `2` and the pairs of points where `g` equals `1`. -/
theorem sum_powerset_ite_sum_eq_two (hX : ∀ a ∈ X, 0 < g a) (ψ : ℕ → ℕ) :
    ∑ M ∈ X.powerset, (if ∑ a ∈ M, g a = 2 then ψ #M else 0) =
      #{a ∈ X | g a = 2} * ψ 1 + (#{a ∈ X | g a = 1}).choose 2 * ψ 2 := by
  classical
  rw [← sum_filter]
  have : X.powerset.filter (fun M => ∑ a ∈ M, g a = 2) =
      (X.filter (g · = 2)).map ⟨fun a => {a}, singleton_injective⟩ ∪
        (X.filter (g · = 1)).powersetCard 2 := by
    ext M
    rw [mem_union, mem_filter, mem_powerset]
    constructor
    · rintro ⟨hM, hsum⟩
      rcases Nat.lt_or_ge #M 2 with h | h
      · exact Or.inl (mem_map_singleton_filter_of_card_lt_two two_ne_zero hM hsum h)
      · have := card_le_sum_of_subset hX hM
        obtain ⟨a, b, hab, rfl⟩ : ∃ a b, a ≠ b ∧ M = {a, b} := card_eq_two.mp (by omega)
        have ha := hX a (hM (by simp))
        have hb := hX b (hM (by simp))
        rw [sum_pair hab] at hsum
        refine Or.inr (mem_powersetCard.mpr ⟨fun c hc => ?_, card_pair hab⟩)
        simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact mem_filter.mpr ⟨hM (by simp), by omega⟩
        · exact mem_filter.mpr ⟨hM (by simp), by omega⟩
    · rintro (h | h)
      · obtain ⟨a, ha, rfl⟩ := mem_map.mp h
        obtain ⟨ha, hga⟩ := mem_filter.mp ha
        exact ⟨singleton_subset_iff.mpr ha, by simpa using hga⟩
      · obtain ⟨hM, hcard⟩ := mem_powersetCard.mp h
        refine ⟨hM.trans (filter_subset _ _), ?_⟩
        rw [sum_congr rfl fun a ha => (mem_filter.mp (hM ha)).2]
        simp [hcard]
  have hdisj : Disjoint ((X.filter (g · = 2)).map ⟨fun a => {a}, singleton_injective⟩)
      ((X.filter (g · = 1)).powersetCard 2) := by
    rw [disjoint_left]
    intro M hM hM'
    obtain ⟨a, -, rfl⟩ := mem_map.mp hM
    simpa using (mem_powersetCard.mp hM').2
  rw [this, sum_union hdisj, sum_map,
    sum_congr rfl fun M hM => congrArg ψ (mem_powersetCard.mp hM).2]
  simp

variable {Y : Finset α} {g' : α → ℤ}

/-- Pairs of subsets of `X` and `Y` with total gap `2`: a singleton of gap `2` or a pair of
singletons of gap `1` in `X`, a singleton of gap `1` in each, or a singleton of gap `2` or a pair of
singletons of gap `1` in `Y`. -/
theorem sum_powerset_sum_powerset_ite_eq_two (hX : ∀ a ∈ X, 0 < g a)
    (hY : ∀ a ∈ Y, 0 < g' a) (F : ℕ → ℕ → ℕ) :
    ∑ M ∈ X.powerset, ∑ C ∈ Y.powerset,
        (if ∑ a ∈ M, g a + ∑ a ∈ C, g' a = 2 then F #M #C else 0) =
      #{a ∈ X | g a = 2} * F 1 0 + (#{a ∈ X | g a = 1}).choose 2 * F 2 0 +
        #{a ∈ X | g a = 1} * (#{a ∈ Y | g' a = 1} * F 1 1) +
        (#{a ∈ Y | g' a = 2} * F 0 1 + (#{a ∈ Y | g' a = 1}).choose 2 * F 0 2) := by
  have hsplit : ∀ M ∈ X.powerset, ∀ C ∈ Y.powerset,
      (if ∑ a ∈ M, g a + ∑ a ∈ C, g' a = 2 then F #M #C else 0) =
        (if ∑ a ∈ M, g a = 2 then (if ∑ a ∈ C, g' a = 0 then F #M #C else 0) else 0) +
        (if ∑ a ∈ M, g a = 1 then (if ∑ a ∈ C, g' a = 1 then F #M #C else 0) else 0) +
        (if ∑ a ∈ M, g a = 0 then (if ∑ a ∈ C, g' a = 2 then F #M #C else 0) else 0) :=
    fun M hM C hC => by
      have := card_le_sum_of_subset hX (mem_powerset.mp hM)
      have := card_le_sum_of_subset hY (mem_powerset.mp hC)
      split_ifs <;> omega
  rw [sum_congr rfl fun M hM => sum_congr rfl (hsplit M hM)]
  simp only [sum_add_distrib, sum_ite_irrel, sum_const_zero]
  simp_rw [sum_powerset_ite_sum_eq_zero hY, sum_powerset_ite_sum_eq_one hY,
    sum_powerset_ite_sum_eq_two hY]
  rw [sum_powerset_ite_sum_eq_two hX (fun i => F i 0),
    sum_powerset_ite_sum_eq_one hX (fun i => #{a ∈ Y | g' a = 1} * F i 1),
    sum_powerset_ite_sum_eq_zero hX
      (fun i => #{a ∈ Y | g' a = 2} * F i 1 + (#{a ∈ Y | g' a = 1}).choose 2 * F i 2)]

end Finset
