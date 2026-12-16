/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.ArithmeticFunction.FinMulAntidiag

/-!
# The hyperbolic cross

The hyperbolic cross `Γ_d(N)` is the finite set of the integer vectors `k ∈ ℤᵈ` with
`∏ⱼ max(1, |kⱼ|) ≤ N`. It is the set of frequencies that is adapted to periodic functions of
dominating mixed smoothness. This file counts it.

A vector of the cross is determined by the set of its `j` nonzero coordinates, their signs, and
their absolute values, which form a `j`-tuple of positive integers with product at most `N`. Hence
`#Γ_d(N) = ∑_{j ≤ d} C(d, j) 2ʲ D_j(N)`, where `D_j(N)` is the number of these tuples. The bound
`D_j(N) ≤ N (1 + log N) ^ (j - 1)` for the summatory function of the `j`-fold divisor function then
gives `#Γ_d(N) ≤ 3ᵈ N (1 + log N) ^ (d - 1)`.

## Main definitions

* `TauCeti.hyperbolicCross d N`: the hyperbolic cross, as a finite set of vectors `Fin d → ℤ`.

## Main results

* `TauCeti.mem_hyperbolicCross`: membership is the product condition.
* `TauCeti.card_hyperbolicCross`: the count by the number of nonzero coordinates.
* `TauCeti.card_hyperbolicCross_le`: the bound `3ᵈ N (1 + log N) ^ (d - 1)`.

## References

* D. Dung, V. Temlyakov and T. Ullrich, *Hyperbolic Cross Approximation*, Advanced Courses in
  Mathematics, CRM Barcelona, Birkhäuser, 2018, (2.3.1) and (2.3.2), pp. 21–22.
-/

public section

open Finset

namespace TauCeti

/-- The **hyperbolic cross** `Γ_d(N) = {k ∈ ℤᵈ : ∏ⱼ max(1, |kⱼ|) ≤ N}`. It is computed inside the
box `|kⱼ| ≤ N`, which contains it; see `TauCeti.mem_hyperbolicCross`. -/
def hyperbolicCross (d N : ℕ) : Finset (Fin d → ℤ) :=
  {k ∈ Fintype.piFinset fun _ ↦ Icc (-(N : ℤ)) N | ∏ j, max 1 |k j| ≤ N}

variable {d N : ℕ}

/-- The product condition of the hyperbolic cross, in terms of natural absolute values. -/
private theorem prod_max_abs_le_iff {k : Fin d → ℤ} :
    ∏ j, max 1 |k j| ≤ (N : ℤ) ↔ ∏ j, max 1 (k j).natAbs ≤ N := by
  simp only [Int.abs_eq_natAbs]
  norm_cast

/-- The product condition bounds every coordinate. -/
private theorem le_of_prod_max_le {b : Fin d → ℕ} (hb : ∏ j, max 1 (b j) ≤ N) (j : Fin d) :
    b j ≤ N :=
  ((le_max_right 1 _).trans (single_le_prod (f := fun j ↦ max 1 (b j))
    (fun _ _ ↦ le_max_left _ _) (mem_univ j))).trans hb

/-- A vector is in the hyperbolic cross exactly when the product of the `max(1, |kⱼ|)` is at most
`N`. -/
@[simp]
theorem mem_hyperbolicCross {k : Fin d → ℤ} :
    k ∈ hyperbolicCross d N ↔ ∏ j, max 1 |k j| ≤ N := by
  rw [hyperbolicCross, mem_filter, and_iff_right_iff_imp]
  refine fun h ↦ Fintype.mem_piFinset.mpr fun j ↦ mem_Icc.mpr (abs_le.mp ?_)
  rw [Int.abs_eq_natAbs, Int.ofNat_le]
  exact le_of_prod_max_le (prod_max_abs_le_iff.mp h) j

/-- The hyperbolic cross `Γ_d(0)` is empty. -/
@[simp]
theorem hyperbolicCross_zero_right (d : ℕ) : hyperbolicCross d 0 = ∅ := by
  ext k
  have : 0 < ∏ j, max 1 |k j| := prod_pos fun j _ ↦ zero_lt_one.trans_le (le_max_left _ _)
  simpa using this

/-- The hyperbolic crosses increase with `N`. -/
theorem hyperbolicCross_mono (d : ℕ) : Monotone (hyperbolicCross d) := fun _ _ h _ hk ↦
  mem_hyperbolicCross.mpr ((mem_hyperbolicCross.mp hk).trans (Int.ofNat_le.mpr h))

/-- The number of vectors of the hyperbolic cross with given absolute values `b` is `2 ^ j`, where
`j` is the number of nonzero coordinates. -/
private theorem card_filter_natAbs_eq {b : Fin d → ℕ} (hb : ∏ j, max 1 (b j) ≤ N) :
    #{k ∈ hyperbolicCross d N | (fun j ↦ (k j).natAbs) = b} = 2 ^ #{j | b j ≠ 0} := by
  have h : {k ∈ hyperbolicCross d N | (fun j ↦ (k j).natAbs) = b} =
      Fintype.piFinset fun j ↦ {(b j : ℤ), -(b j : ℤ)} := by
    ext k
    simp only [mem_filter, mem_hyperbolicCross, Fintype.mem_piFinset, mem_insert, mem_singleton,
      ← Int.natAbs_eq_iff, funext_iff, and_iff_right_iff_imp]
    intro hk
    simpa only [prod_max_abs_le_iff, hk] using hb
  rw [h, Fintype.card_piFinset, ← prod_filter_mul_prod_filter_not univ fun j ↦ b j ≠ 0]
  rw [prod_congr rfl (g := fun _ ↦ 2) fun j hj ↦ card_pair ?_,
    prod_congr rfl (s₁ := {j | ¬ b j ≠ 0}) (g := fun _ ↦ 1) fun j hj ↦ ?_]
  · simp
  · simp [not_not.mp (mem_filter.mp hj).2]
  · have := (mem_filter.mp hj).2
    omega

/-- The vectors of natural numbers with support `s` and `∏ⱼ max(1, bⱼ) ≤ N` correspond to the
tuples of positive integers indexed by `Fin #s` with product at most `N`. -/
private theorem card_filter_support_eq (s : Finset (Fin d)) :
    #{b ∈ Fintype.piFinset fun _ : Fin d ↦ range (N + 1) |
        ∏ j, max 1 (b j) ≤ N ∧ ({j | b j ≠ 0} : Finset (Fin d)) = s} =
      #{a ∈ Fintype.piFinset fun _ : Fin #s ↦ Icc 1 N | ∏ i, a i ≤ N} := by
  have hprod (b : Fin d → ℕ) (hb : ({j | b j ≠ 0} : Finset (Fin d)) = s) :
      ∏ j, max 1 (b j) = ∏ i, b (s.equivFin.symm i) := by
    have hsupp (j : Fin d) : j ∈ s ↔ b j ≠ 0 := by simp [← hb]
    rw [Equiv.prod_comp s.equivFin.symm fun j : s ↦ b j, prod_coe_sort s b,
      ← prod_subset (subset_univ s) fun j _ hj ↦ by simp [not_not.mp (mt (hsupp j).mpr hj)]]
    exact prod_congr rfl fun j hj ↦ max_eq_right (Nat.one_le_iff_ne_zero.mpr ((hsupp j).mp hj))
  let ext0 (a : Fin #s → ℕ) (j : Fin d) : ℕ := if h : j ∈ s then a (s.equivFin ⟨j, h⟩) else 0
  have hext (a : Fin #s → ℕ) (i : Fin #s) : ext0 a (s.equivFin.symm i) = a i := by simp [ext0]
  refine card_nbij' (fun b i ↦ b (s.equivFin.symm i)) ext0 (fun b hb ↦ ?_) (fun a ha ↦ ?_)
    (fun b hb ↦ ?_) fun a _ ↦ funext (hext a)
  · simp only [coe_filter, Fintype.mem_piFinset, mem_range, Set.mem_ofPred_eq] at hb
    obtain ⟨hbN, hb1, hbs⟩ := hb
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · have := (s.equivFin.symm i).property
      simp only [← hbs, mem_filter, mem_univ, true_and] at this
      exact Nat.one_le_iff_ne_zero.mpr this
    · exact Nat.lt_succ_iff.mp (hbN _)
    · rwa [← hprod b hbs]
  · simp only [coe_filter, Fintype.mem_piFinset, mem_Icc, Set.mem_ofPred_eq] at ha
    obtain ⟨haN, ha1⟩ := ha
    have hs : ({j | ext0 a j ≠ 0} : Finset (Fin d)) = s := by
      ext j
      by_cases hj : j ∈ s
      · simpa [ext0, hj] using Nat.one_le_iff_ne_zero.mp (haN _).1
      · simp [ext0, hj]
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ mem_range.mpr ?_, ?_, hs⟩
    · by_cases hj : j ∈ s
      · simpa [ext0, hj] using Nat.lt_succ_iff.mpr (haN _).2
      · simp [ext0, hj]
    · rw [hprod _ hs]
      simpa only [hext] using ha1
  · have hbs := (mem_filter.mp hb).2.2
    funext j
    by_cases hj : j ∈ s
    · simp [ext0, hj]
    · have : b j = 0 := by simpa [← hbs] using hj
      simp [ext0, hj, this]

/-- **The hyperbolic cross counted by the number of nonzero coordinates**: `#Γ_d(N)` is the sum over
`j ≤ d` of `C(d, j) 2ʲ` times the number of `j`-tuples of positive integers with product at most
`N`. -/
theorem card_hyperbolicCross (d N : ℕ) :
    #(hyperbolicCross d N) = ∑ j ∈ range (d + 1), d.choose j * 2 ^ j *
      #{a ∈ Fintype.piFinset fun _ : Fin j ↦ Icc 1 N | ∏ i, a i ≤ N} := by
  -- Sort the vectors by absolute values `b`, and these by support.
  set B : Finset (Fin d → ℕ) :=
    {b ∈ Fintype.piFinset fun _ ↦ range (N + 1) | ∏ j, max 1 (b j) ≤ N}
  have hB (k : Fin d → ℤ) (hk : k ∈ (hyperbolicCross d N : Set (Fin d → ℤ))) :
      (fun j ↦ (k j).natAbs) ∈ (B : Set (Fin d → ℕ)) := by
    have hk1 := prod_max_abs_le_iff.mp (mem_hyperbolicCross.mp (mem_coe.mp hk))
    exact mem_coe.mpr (mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
      mem_range.mpr (Nat.lt_succ_iff.mpr (le_of_prod_max_le hk1 j)), hk1⟩)
  calc #(hyperbolicCross d N) = ∑ b ∈ B, 2 ^ #{j | b j ≠ 0} := by
        rw [card_eq_sum_card_fiberwise hB]
        exact sum_congr rfl fun b hb ↦ card_filter_natAbs_eq (mem_filter.mp hb).2
    _ = ∑ s ∈ (univ : Finset (Fin d)).powerset,
          ∑ b ∈ B with ({j | b j ≠ 0} : Finset (Fin d)) = s, 2 ^ #{j | b j ≠ 0} :=
        (sum_fiberwise_of_maps_to (fun b _ ↦ mem_powerset.mpr (subset_univ _)) _).symm
    _ = ∑ s ∈ (univ : Finset (Fin d)).powerset,
          2 ^ #s * #{a ∈ Fintype.piFinset fun _ : Fin #s ↦ Icc 1 N | ∏ i, a i ≤ N} := by
        refine sum_congr rfl fun s _ ↦ ?_
        rw [sum_congr rfl (g := fun _ ↦ 2 ^ #s) fun b hb ↦ by rw [(mem_filter.mp hb).2],
          sum_const, smul_eq_mul, mul_comm, filter_filter, card_filter_support_eq]
    _ = _ := by
        rw [sum_powerset_apply_card fun j ↦
          2 ^ j * #{a ∈ Fintype.piFinset fun _ : Fin j ↦ Icc 1 N | ∏ i, a i ≤ N}]
        simp [mul_assoc]

/-- The hyperbolic cross satisfies `#Γ_d(N) ≤ 3ᵈ N (1 + log N) ^ (d - 1)`
(Dung–Temlyakov–Ullrich, the upper bound in (2.3.2)). -/
theorem card_hyperbolicCross_le (d N : ℕ) :
    (#(hyperbolicCross d N) : ℝ) ≤ 3 ^ d * N * (1 + Real.log N) ^ (d - 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hlog : 1 ≤ 1 + Real.log N := le_add_of_nonneg_right (Real.log_nonneg hN1)
  rw [card_hyperbolicCross]
  calc ((∑ j ∈ range (d + 1), d.choose j * 2 ^ j *
        #{a ∈ Fintype.piFinset fun _ : Fin j ↦ Icc 1 N | ∏ i, a i ≤ N} : ℕ) : ℝ)
      ≤ ∑ j ∈ range (d + 1), d.choose j * 2 ^ j * (N * (1 + Real.log N) ^ (d - 1)) := by
        push_cast
        refine sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [ArithmeticFunction.card_piFinset_Icc_filter_prod_le, Nat.cast_sum]
        have h := ArithmeticFunction.sum_Ioc_zeta_pow_le_mul_one_add_log_pow j hN1
        rw [Nat.floor_natCast] at h
        have hjd : j - 1 ≤ d - 1 := Nat.sub_le_sub_right (Nat.lt_succ_iff.mp (mem_range.mp hj)) 1
        exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog hjd) (by positivity))
    _ = 3 ^ d * N * (1 + Real.log N) ^ (d - 1) := by
        rw [← sum_mul, mul_assoc]
        congr 1
        have h := add_pow (2 : ℝ) 1 d
        rw [two_add_one_eq_three] at h
        rw [h]
        exact sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_comm]

end TauCeti
