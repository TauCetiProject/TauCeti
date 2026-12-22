/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.Dominance
public import TauCeti.Algebra.Order.BigOperators.Sum.MaxSubsetSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Rearranging a vector after an antitone shift

Let `x y z : Fin n → M` with `y` antitone. If `x + y`, rearranged by a permutation, is `z + y`,
then every prefix sum of `z` is at most the corresponding prefix sum of the decreasing
rearrangement of `x` (`TauCeti.dominates_of_add_comp_eq_add`). The first `k` coordinates of
`z + y` are `k` coordinates of `x + y`, and the largest sum of `k` coordinates is subadditive.

For a strictly antitone `y` there is an equality case: if `x + y` is a rearrangement of
`x ∘ e + y` for an antitone rearrangement `x ∘ e` of `x`, then `x` is already antitone
(`TauCeti.comp_eq_of_add_comp_eq_add`). Comparing the sums of squares shows that `x` and `x ∘ e`
have the same pairing with `y`, so `x` monovaries with `y` by the equality case of the
rearrangement inequality.

On beta-numbers, these say that sorting the shifted exponents `dᵢ + (N - 1 - i)` of a
rearrangement `d` of the parts of a partition `λ` gives the beta-numbers of a partition dominated
by `λ`, equal to `λ` only when `d` is decreasing.

## Main results

* `TauCeti.dominates_of_add_comp_eq_add`: rearranging `x + y` as `z + y`, for an antitone `y`,
  puts `z` below the antitone rearrangements of `x` in the dominance order.
* `TauCeti.comp_eq_of_add_comp_eq_add`: the equality case for a strictly antitone shift.
-/

public section

open Finset

namespace TauCeti

/-- **Rearranging after a shift by an antitone vector.** If `x + y`, rearranged by `w`, is
`z + y` for an antitone `y`, then `z` lies below every antitone rearrangement `x ∘ e` of `x` in the
dominance order: each prefix sum of `z` is at most the corresponding one of `x ∘ e`. -/
theorem dominates_of_add_comp_eq_add {M : Type*} [AddCommMonoid M] [LinearOrder M]
    [IsOrderedCancelAddMonoid M] {n : ℕ} {x y z : Fin n → M}
    {e w : Equiv.Perm (Fin n)} (he : Antitone (x ∘ e)) (hy : Antitone y)
    (h : (x + y) ∘ w = z + y) : Dominates z (x ∘ e) := by
  have htot : ∑ i, z i + ∑ i, y i = ∑ i, x i + ∑ i, y i := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← Pi.add_def z y, ← h]
    exact Equiv.sum_comp w (x + y)
  refine dominates_iff_forall_prefixSum_le.2
    ⟨(Equiv.sum_comp e x).trans (add_right_cancel htot).symm, fun k ↦ ?_⟩
  rcases lt_or_ge k n with hk | hk
  · -- The first `k` coordinates of `z + y` are `k` coordinates of `x + y`.
    set i : Fin (Fintype.card (Fin n)) := ⟨k, by rwa [Fintype.card_fin]⟩
    refine le_of_add_le_add_right (a := prefixSum k y) ?_
    calc prefixSum k z + prefixSum k y = prefixSum i ((x + y) ∘ w) := by rw [h, prefixSum_add]
      _ ≤ maxSubsetSum i (x + y) := (prefixSum_le_maxSubsetSum i _).trans_eq
          (maxSubsetSum_comp_perm w i _)
      _ ≤ maxSubsetSum i x + maxSubsetSum i y := maxSubsetSum_add_le i x y
      _ = prefixSum k (x ∘ e) + prefixSum k y := by
          rw [← maxSubsetSum_comp_perm e, he.maxSubsetSum_eq_prefixSum,
            hy.maxSubsetSum_eq_prefixSum]
  · simp only [prefixSum_of_le hk, Function.comp_apply, Equiv.sum_comp e x, add_right_cancel htot,
      le_rfl]

/-- **Equality in the shifted rearrangement.** Let `x ∘ e` be an antitone rearrangement of
`x : Fin n → R` and let `y` be strictly antitone. If `x + y`, rearranged by `w`, is `x ∘ e + y`,
then `x` is already antitone: `x ∘ e = x`. -/
theorem comp_eq_of_add_comp_eq_add {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] [ExistsAddOfLE R] {n : ℕ} {x y : Fin n → R}
    {e w : Equiv.Perm (Fin n)} (he : Antitone (x ∘ e)) (hy : StrictAnti y)
    (h : (x + y) ∘ w = x ∘ e + y) : x ∘ e = x := by
  -- Comparing the sums of squares of the two sides of `h` gives `∑ xᵢ yᵢ = ∑ (x ∘ e)ᵢ yᵢ`.
  have hsq : ∑ i, (x i + y i) ^ 2 = ∑ i, (x (e i) + y i) ^ 2 := by
    rw [← Equiv.sum_comp w fun j ↦ (x j + y j) ^ 2]
    exact sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (congrFun h i)
  have hx2 : ∑ i, x (e i) ^ 2 = ∑ i, x i ^ 2 := Equiv.sum_comp e fun j ↦ x j ^ 2
  have hxy : ∑ i, x i * y i = ∑ i, x (e i) * y i :=
    mul_left_cancel₀ two_ne_zero <| add_left_cancel (a := ∑ i, x i ^ 2) <|
      add_right_cancel (b := ∑ i, y i ^ 2) <| by
        simpa only [add_sq, sum_add_distrib, hx2, mul_assoc, ← mul_sum] using hsq
  -- By the equality case of the rearrangement inequality, `x` monovaries with `y`.
  have key := (he.monovary hy.antitone).sum_comp_perm_mul_eq_sum_mul_iff (σ := e.symm)
  rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at key
  have hx : Antitone x := hy.trans_monovary
    (key.1 (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hxy))
  simpa using Tuple.unique_antitone (τ := 1) he hx

end TauCeti
