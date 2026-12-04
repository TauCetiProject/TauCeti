/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyadic bounds for clipped power weights

A bound on the mass up to each dyadic cutoff controls a sum with a weight that is one below the
first cutoff and decays as a power above it. The estimate is uniform in the finite carrier.
-/

public section

namespace Finset

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Above the lower edge of the `k`-th block, the clipped weight is at most `2 ^ (-k * s)`. -/
private theorem min_div_pow_le_of_dyadic_lt {x y : F} {k s : ℕ} (hy : 0 < y)
    (hx : (2 : F) ^ k * y < x) : min 1 (y / x) ^ s ≤ (((2 : F) ^ k)⁻¹) ^ s := by
  have hx₀ : 0 < x := (by positivity : 0 < (2 : F) ^ k * y).trans hx
  have hdiv : y / x ≤ ((2 : F) ^ k)⁻¹ := by
    apply (div_le_iff₀ hx₀).mpr
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    simpa [mul_comm] using hx.le
  exact pow_le_pow_left₀ (le_min zero_le_one (div_nonneg hy.le hx₀.le))
    ((min_le_right _ _).trans hdiv) _

/-- If nonnegative mass up to `2 ^ k * y` is at most `A * r ^ k` with `0 ≤ r < 2 ^ s`, then
its sum weighted by `min 1 (y / x) ^ s` is at most `A + A * r / (1 - r / 2 ^ s)`. -/
theorem sum_mul_min_div_pow_le_of_dyadic [Archimedean F] {ι : Type*} (S : Finset ι)
    {x c : ι → F} {A r y : F} {s : ℕ} (hy : 0 < y) (hx : ∀ n ∈ S, 0 ≤ x n)
    (hc : ∀ n ∈ S, 0 ≤ c n) (hr : 0 ≤ r) (hrs : r < (2 : F) ^ s)
    (hmass : ∀ k : ℕ, ∑ n ∈ S.filter (fun n ↦ x n ≤ (2 : F) ^ k * y), c n ≤ A * r ^ k) :
    ∑ n ∈ S, c n * min 1 (y / x n) ^ s ≤ A + A * r / (1 - r / (2 : F) ^ s) := by
  classical
  let T (k : ℕ) := S.filter (fun n ↦ x n ≤ (2 : F) ^ k * y)
  let w (n : ι) := c n * min 1 (y / x n) ^ s
  let b := r / (2 : F) ^ s
  have hb₀ : 0 ≤ b := by positivity
  have hb₁ : b < 1 := (div_lt_one (by positivity)).mpr hrs
  have hA : 0 ≤ A := (sum_nonneg fun n hn ↦ hc n (mem_filter.mp hn).1).trans
    (by simpa using hmass 0)
  have hsum (k : ℕ) : ∑ n ∈ T k, w n ≤ A + A * r * ∑ j ∈ range k, b ^ j := by
    induction k with
    | zero =>
      rw [range_zero, sum_empty, mul_zero, add_zero]
      exact (sum_le_sum fun n hn ↦ mul_le_of_le_one_right (hc n (mem_filter.mp hn).1)
        (pow_le_one₀ (le_min zero_le_one (div_nonneg hy.le (hx n (mem_filter.mp hn).1)))
          (min_le_left _ _))).trans (by simpa [T] using hmass 0)
    | succ k ih =>
      have hsub : T k ⊆ T (k + 1) := by
        intro n hn
        obtain ⟨hnS, hnx⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨hnS, hnx.trans (by
          rw [pow_succ]
          nlinarith [show 0 ≤ (2 : F) ^ k * y by positivity])⟩
      rw [← sum_sdiff hsub, sum_range_succ, mul_add, ← add_assoc]
      rw [add_comm (∑ n ∈ T (k + 1) \ T k, w n)]
      refine add_le_add ih ?_
      calc
        ∑ n ∈ T (k + 1) \ T k, w n ≤ ∑ n ∈ T (k + 1) \ T k, c n * (((2 : F) ^ k)⁻¹) ^ s := by
          refine sum_le_sum fun n hn ↦ ?_
          have hnS := (mem_filter.mp (mem_sdiff.mp hn).1).1
          exact mul_le_mul_of_nonneg_left (min_div_pow_le_of_dyadic_lt hy
            (lt_of_not_ge fun h ↦ (mem_sdiff.mp hn).2 (mem_filter.mpr ⟨hnS, h⟩))) (hc n hnS)
        _ = (∑ n ∈ T (k + 1) \ T k, c n) * (((2 : F) ^ k)⁻¹) ^ s := (sum_mul ..).symm
        _ ≤ (A * r ^ (k + 1)) * (((2 : F) ^ k)⁻¹) ^ s := by
          gcongr
          exact (sum_le_sum_of_subset_of_nonneg sdiff_subset
            (fun n hn _ ↦ hc n (mem_filter.mp hn).1)).trans (hmass (k + 1))
        _ = A * r * b ^ k := by
          simp only [b, pow_succ' r, inv_pow, div_eq_mul_inv, ← pow_mul]
          ring
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (insert 0 (S.image x)).sup' (by simp) id / y < (2 : F) ^ k :=
    pow_unbounded_of_one_lt _ (by norm_num : (1 : F) < 2)
  have hT : T k = S := filter_eq_self.mpr fun n hn ↦
    (le_sup' id (mem_insert_of_mem (mem_image_of_mem x hn))).trans ((div_lt_iff₀ hy).mp hk).le
  calc
    _ ≤ A + A * r * ∑ j ∈ range k, b ^ j := hT ▸ hsum k
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      gcongr
      simpa [Nat.Ico_zero_eq_range, one_div] using
        geom_sum_Ico_le_of_lt_one (m := 0) (n := k) hb₀ hb₁

end Finset
