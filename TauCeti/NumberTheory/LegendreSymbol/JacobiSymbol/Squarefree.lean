/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Rat.Squarefree

/-!
# Removing square factors from Jacobi denominators

The proof of Corollary 4 in D. R. Heath-Brown, *A mean value estimate for real character
sums* (1995), §9, groups odd denominators by their square part. Within each group the
coprimality restriction on the numerator is independent of the remaining squarefree modulus.
-/

public section

open Finset

namespace Finset

/-- Group odd integers up to `M` by the largest square dividing them. The square root `r`
and the squarefree quotient `k` need not be coprime. -/
theorem sum_Icc_filter_odd_eq_sum_squarefree {A : Type*} [AddCommMonoid A] (M : ℕ)
    (f : ℕ → A) :
    ∑ m ∈ Icc 1 M with Odd m, f m =
      ∑ r ∈ Icc 1 M.sqrt with Odd r,
        ∑ k ∈ Icc 1 (M / r ^ 2) with Odd k ∧ Squarefree k, f (r ^ 2 * k) := by
  rw [sum_sigma']
  symm
  refine sum_bij (fun p _ ↦ p.1 ^ 2 * p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨r, k⟩ h
    simp only [mem_sigma, mem_filter, mem_Icc] at h
    obtain ⟨⟨⟨hr, -⟩, hor⟩, ⟨hk, hle⟩, hok, -⟩ := h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (pow_pos hr _) hk,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (pow_pos hr _)).mp hle⟩,
      hor.pow.mul hok⟩
  · rintro ⟨r, k⟩ h ⟨s, l⟩ h' (he : r ^ 2 * k = s ^ 2 * l)
    simp only [mem_sigma, mem_filter, mem_Icc] at h h'
    obtain ⟨⟨⟨hr, -⟩, -⟩, ⟨hk, -⟩, -, hsk⟩ := h
    have hkl : k = l := by
      have he' := Rat.sq_mul_squarefree_unique (Int.squarefree_natCast.mpr hsk)
        (Int.squarefree_natCast.mpr h'.2.2.2) r s (by positivity) (by exact_mod_cast he)
      exact_mod_cast he'
    subst l
    have hrs : r = s :=
      Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.mul_right_cancel hk he)
    subst s
    rfl
  · intro m hm
    obtain ⟨⟨hm, hM⟩, ho⟩ := mem_filter.mp hm |>.imp_left mem_Icc.mp
    obtain ⟨k, r, hk, hr, rfl, hs⟩ := Nat.sq_mul_squarefree_of_pos hm
    obtain ⟨hor, hok⟩ := Nat.odd_mul.mp ho
    refine ⟨⟨r, k⟩, ?_, rfl⟩
    simp only [mem_sigma, mem_filter, mem_Icc]
    refine ⟨⟨⟨hr, Nat.le_sqrt.mpr ?_⟩, (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp hor⟩,
      ⟨hk, (Nat.le_div_iff_mul_le (pow_pos hr _)).mpr (by rwa [mul_comm])⟩, hok, hs⟩
    rw [← sq]
    exact (Nat.le_mul_of_pos_right _ hk).trans hM

end Finset

namespace TauCeti

/-- Reduce odd Jacobi denominators to squarefree ones. Taking `F m z = b m * z` gives
the bilinear decomposition, while `F m z = ‖z‖ ^ 2` gives the second moment.
For complex coefficients `zsmul_eq_mul` converts the integer action to multiplication. -/
theorem sum_Icc_filter_odd_jacobiSym_eq_sum_squarefree {A R : Type*} [AddCommMonoid A]
    [AddCommMonoid R] [SMulWithZero ℤ R] (M : ℕ) (T : Finset ℕ) (a : ℕ → R) (F : ℕ → R → A) :
    ∑ m ∈ Icc 1 M with Odd m, F m (∑ n ∈ T, jacobiSym n m • a n) =
      ∑ r ∈ Icc 1 M.sqrt with Odd r,
        ∑ k ∈ Icc 1 (M / r ^ 2) with Odd k ∧ Squarefree k,
          F (r ^ 2 * k) (∑ n ∈ T with n.Coprime r, jacobiSym n k • a n) := by
  rw [sum_Icc_filter_odd_eq_sum_squarefree]
  refine sum_congr rfl fun r hr ↦ sum_congr rfl fun k hk ↦ congrArg (F _) ?_
  have hr₀ : r ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hr).1).1
  have hk₀ : k ≠ 0 := (mem_filter.mp hk).2.2.ne_zero
  rw [sum_filter]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [jacobiSym.mul_right' _ (pow_ne_zero _ hr₀) hk₀, jacobiSym.pow_right]
  by_cases hn : n.Coprime r
  · rw [ite_eq_left hn, jacobiSym.sq_one (by rwa [Int.gcd_natCast_natCast]), one_mul]
  · have : NeZero r := ⟨hr₀⟩
    rw [ite_eq_right hn, jacobiSym.eq_zero_iff_not_coprime.mpr (by rwa [Int.gcd_natCast_natCast])]
    simp

end TauCeti
