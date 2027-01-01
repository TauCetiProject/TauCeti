/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Int.ConditionallyCompleteOrder
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import TauCeti.Data.Finsupp.Weight

/-!
# The least weight of a finite set of exponents

For an integer weight vector `ν : K → ℤ` and a finite set `S` of exponents `α : K →₀ ℤ`, the
**least weight** `TauCeti.minWeight ν S` is the minimum of the weights `⟨ν, α⟩ = ∑ᵢ νᵢ αᵢ`, `α ∈ S`,
where `⟨ν, α⟩ = Finsupp.weight ν α`. It is the least value of the linear form of `ν` on the convex
hull of `S`, and the weight of the initial form of a Laurent polynomial with support `S`.

For two weight vectors `ν` and `μ` and every large `N`, the weight vector `N • ν + μ` compares the
exponents in `S` lexicographically, first by `ν`-weight and then by `μ`-weight
(`TauCeti.eventually_weight_nsmul_add_le_iff`). So the exponents of `S` of least weight for
`N • ν + μ` are those of least `μ`-weight among the exponents of least `ν`-weight.

## Main definitions

* `TauCeti.minWeight ν S`: the least weight for `ν` of the exponents in `S`; it is `0` for `S = ∅`.

## Main results

* `TauCeti.minWeight_le`, `TauCeti.exists_weight_eq_minWeight`: the least weight is a lower bound of
  the weights, and it is attained when `S` is nonempty.
* `Finset.Nonempty.le_minWeight_iff`: the least weight is the greatest lower bound of the weights.
* `TauCeti.minWeight_le_minWeight_of_subset`: the least weight is antitone on nonempty sets.
* `TauCeti.eventually_weight_nsmul_add_le_iff`: for large `N`, the weight `N • ν + μ` orders a
  finite set of exponents lexicographically by `ν`-weight and then `μ`-weight.
* `TauCeti.minWeight_nsmul_left`: the least weight scales with the weight vector.
-/

public section

namespace TauCeti

variable {K : Type*} {ν : K → ℤ} {S : Finset (K →₀ ℤ)}

/-- The **least weight** `min_{α ∈ S} ⟨ν, α⟩` of a finite set `S` of exponents for the integer
weight vector `ν`, where `⟨ν, α⟩ = Finsupp.weight ν α`. It is `0` for `S = ∅`. -/
noncomputable def minWeight (ν : K → ℤ) (S : Finset (K →₀ ℤ)) : ℤ :=
  sInf (Finsupp.weight ν '' (S : Set (K →₀ ℤ)))

theorem minWeight_def (ν : K → ℤ) (S : Finset (K →₀ ℤ)) :
    minWeight ν S = sInf (Finsupp.weight ν '' (S : Set (K →₀ ℤ))) :=
  (rfl)

@[simp]
theorem minWeight_empty (ν : K → ℤ) : minWeight ν ∅ = 0 := by
  simp [minWeight_def]

@[simp]
theorem minWeight_singleton (ν : K → ℤ) (α : K →₀ ℤ) :
    minWeight ν {α} = Finsupp.weight ν α := by
  simp [minWeight_def]

/-- No exponent in `S` has smaller weight than `minWeight ν S`. -/
theorem minWeight_le {α : K →₀ ℤ} (hα : α ∈ S) : minWeight ν S ≤ Finsupp.weight ν α :=
  csInf_le (S.finite_toSet.image _).bddBelow (Set.mem_image_of_mem _ hα)

/-- The least weight of a nonempty set is attained. -/
theorem exists_weight_eq_minWeight (ν : K → ℤ) (hS : S.Nonempty) :
    ∃ α ∈ S, Finsupp.weight ν α = minWeight ν S :=
  (S.coe_nonempty.2 hS |>.image _).csInf_mem (S.finite_toSet.image _)

/-- For the zero weight vector every exponent has weight `0`, and so has the empty set. -/
@[simp]
theorem minWeight_zero_left (S : Finset (K →₀ ℤ)) : minWeight 0 S = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact minWeight_empty 0
  · obtain ⟨α, -, hα⟩ := exists_weight_eq_minWeight 0 hS
    simpa [Finsupp.weight_apply] using hα.symm

/-- The least weight is the greatest lower bound of the weights. -/
theorem _root_.Finset.Nonempty.le_minWeight_iff (hS : S.Nonempty) {m : ℤ} :
    m ≤ minWeight ν S ↔ ∀ α ∈ S, m ≤ Finsupp.weight ν α := by
  refine ⟨fun h α hα ↦ h.trans (minWeight_le hα), fun h ↦ ?_⟩
  obtain ⟨α, hα, hαm⟩ := exists_weight_eq_minWeight ν hS
  exact hαm ▸ h α hα

/-- Enlarging a nonempty set of exponents does not increase the least weight. This fails for
`S = ∅`, whose least weight is `0` by convention. -/
theorem minWeight_le_minWeight_of_subset {T : Finset (K →₀ ℤ)} (hS : S.Nonempty) (h : S ⊆ T) :
    minWeight ν T ≤ minWeight ν S :=
  hS.le_minWeight_iff.2 fun _ hα ↦ minWeight_le (h hα)

/-- For every large `N`, the weight vector `N • ν + μ` compares the exponents in a finite set `S`
lexicographically: first by their `ν`-weight, and then, among exponents of the same `ν`-weight, by
their `μ`-weight. -/
theorem eventually_weight_nsmul_add_le_iff (ν μ : K → ℤ) (S : Finset (K →₀ ℤ)) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ α ∈ S, ∀ β ∈ S,
      (Finsupp.weight (N • ν + μ) α ≤ Finsupp.weight (N • ν + μ) β ↔
        Finsupp.weight ν α < Finsupp.weight ν β ∨
          Finsupp.weight ν α = Finsupp.weight ν β ∧ Finsupp.weight μ α ≤ Finsupp.weight μ β) := by
  have hw (N : ℕ) (α : K →₀ ℤ) :
      Finsupp.weight (N • ν + μ) α = N * Finsupp.weight ν α + Finsupp.weight μ α := by
    simp [Finsupp.weight_apply, mul_add, Finsupp.sum_add, Finsupp.mul_sum, mul_left_comm]
  -- It suffices that `N` exceeds every difference of `μ`-weights of elements of `S`.
  refine (Filter.eventually_all_finset S).2 fun α _ ↦ (Filter.eventually_all_finset S).2
    fun β _ ↦ ?_
  filter_upwards [Filter.eventually_gt_atTop (Finsupp.weight μ α - Finsupp.weight μ β).toNat,
    Filter.eventually_gt_atTop (Finsupp.weight μ β - Finsupp.weight μ α).toNat] with N hαβ hβα
  have hαβ' : Finsupp.weight μ α - Finsupp.weight μ β < N := by omega
  have hβα' : Finsupp.weight μ β - Finsupp.weight μ α < N := by omega
  rw [hw, hw]
  rcases lt_trichotomy (Finsupp.weight ν α) (Finsupp.weight ν β) with h | h | h
  · simp only [h, true_or, iff_true]
    nlinarith [mul_le_mul_of_nonneg_left (Int.add_one_le_iff.2 h) N.cast_nonneg]
  · simp [h]
  · simp only [h.not_gt, h.ne', false_and, or_self, iff_false, not_le]
    nlinarith [mul_le_mul_of_nonneg_left (Int.add_one_le_iff.2 h) N.cast_nonneg]

/-- Multiplying the weight vector by a natural number multiplies the least weight. -/
theorem minWeight_nsmul_left (d : ℕ) (ν : K → ℤ) (S : Finset (K →₀ ℤ)) :
    minWeight (d • ν) S = d * minWeight ν S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hw (α : K →₀ ℤ) : Finsupp.weight (d • ν) α = d * Finsupp.weight ν α := by
    rw [Finsupp.weight_smul_left, nsmul_eq_mul]
  obtain ⟨α, hα, hαm⟩ := exists_weight_eq_minWeight ν hS
  refine le_antisymm (hαm ▸ hw α ▸ minWeight_le hα) (hS.le_minWeight_iff.2 fun β hβ ↦ ?_)
  rw [hw]
  exact mul_le_mul_of_nonneg_left (minWeight_le hβ) (Int.natCast_nonneg d)

end TauCeti
