/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Triangular sublevels of two weights

A strict weight cutoff selects exactly the lattice triangle of total multiplicity at most
`d` if and only if it separates the heaviest vertex of that triangle from the lightest
vertex of the next diagonal.

For the two simple orbits of the irrational ellipsoid with actions `1` and `√2`, the cutoff
`3` therefore selects precisely the six multiplicity pairs of total degree at most two.
-/

public section

/-- Sharp criterion for a strict weighted sublevel to be a closed lattice triangle.
The endpoint conditions already force both weights to be positive. -/
theorem nsmul_add_nsmul_lt_iff_triangle {M : Type*} [AddCommMonoid M] [LinearOrder M]
    [IsOrderedAddMonoid M] (a b L : M) (d : ℕ) :
    (∀ m n : ℕ, m • a + n • b < L ↔ m + n ≤ d) ↔
      d • max a b < L ∧ L ≤ (d + 1) • min a b := by
  constructor
  · intro h
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, min_eq_left hab]
      exact ⟨by simpa using (h 0 d).mpr (by simp),
        by simpa using (h (d + 1) 0).not.mpr (by simp)⟩
    · rw [max_eq_left hba, min_eq_right hba]
      exact ⟨by simpa using (h d 0).mpr (by simp),
        by simpa using (h 0 (d + 1)).not.mpr (by simp)⟩
  rintro ⟨hu, hl⟩ m n
  have hpos : 0 ≤ min a b := by
    by_contra! hn
    apply (hu.trans_le hl).not_ge
    rw [succ_nsmul]
    exact (add_le_of_nonpos_right hn.le).trans (by gcongr; exact min_le_max)
  constructor
  · intro h
    by_contra! hd
    apply h.not_ge
    calc
      L ≤ (d + 1) • min a b := hl
      _ ≤ (m + n) • min a b := by gcongr ?_ • _; exact hd
      _ ≤ m • a + n • b := by rw [add_nsmul]; gcongr <;> simp
  · intro hd
    have : 0 ≤ max a b := hpos.trans min_le_max
    calc
      m • a + n • b ≤ (m + n) • max a b := by rw [add_nsmul]; gcongr <;> simp
      _ ≤ d • max a b := by gcongr
      _ < L := hu

/-- The strict action cutoff at three for weights one and the square root of two. -/
theorem Real.natCast_add_mul_sqrt_two_lt_three_iff (m n : ℕ) :
    (m : ℝ) + n * √2 < 3 ↔ m + n ≤ 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h : (1 : ℝ) ≤ √2 := by nlinarith [Real.sqrt_nonneg 2]
  have ht : ∀ i j : ℕ, i • (1 : ℝ) + j • √2 < 3 ↔ i + j ≤ 2 := by
    apply (nsmul_add_nsmul_lt_iff_triangle _ _ _ _).mpr
    rw [max_eq_right h, min_eq_left h]
    norm_num [nsmul_eq_mul]
    nlinarith
  simpa [nsmul_eq_mul] using ht m n
