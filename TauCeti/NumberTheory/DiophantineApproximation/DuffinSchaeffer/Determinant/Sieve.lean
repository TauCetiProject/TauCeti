/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Coprimality of normalized determinants of reduced fractions
-/

public section

namespace DuffinSchaeffer

/-- A normalized determinant of two reduced fractions is coprime to both stripped
denominators; prime factors from their product cannot occur in its absolute value. -/
theorem coprime_normalized_det {a b q r : ℕ} (hg : 0 < q.gcd r)
    (ha : a.Coprime q) (hb : b.Coprime r) :
    let g := q.gcd r
    (((a : ℤ) * (r / g : ℕ) - b * (q / g : ℕ)).natAbs).Coprime ((q / g) * (r / g)) := by
  intro g
  let u := q / g
  let v := r / g
  have huv : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  have hau : a.Coprime u := ha.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q r))
  have hbv : b.Coprime v := hb.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right q r))
  have h₁ := (Nat.isCoprime_iff_coprime.mpr (hau.mul_left huv.symm)).add_mul_right_left (-(b : ℤ))
  have h₂ := (Nat.isCoprime_iff_coprime.mpr (hbv.mul_left huv)).neg_left.add_mul_right_left (a : ℤ)
  have A : IsCoprime ((a : ℤ) * v - b * u) (u : ℤ) := by
    simpa [sub_eq_add_neg, neg_mul] using h₁
  have B : IsCoprime ((a : ℤ) * v - b * u) (v : ℤ) := by
    simpa [sub_eq_add_neg, add_comm] using h₂
  have H := Int.isCoprime_iff_gcd_eq_one.mp (A.mul_right B)
  change Nat.gcd ((a : ℤ) * v - b * u).natAbs (u * v) = 1
  simpa only [Int.gcd, Int.natAbs_mul, Int.natAbs_natCast] using H

end DuffinSchaeffer
