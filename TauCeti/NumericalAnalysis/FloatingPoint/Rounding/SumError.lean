/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.Sterbenz

/-!
# The error of a rounded sum

For two numbers of a format, the residual `a + b - rnd (a + b)` of rounding to nearest
is itself a number. This makes it possible to recover the error in a second floating-point
word. The result allows gradual underflow and arbitrary tie breaking. It even holds beyond
the finite range for the nearest-point convention, which saturates at the endpoints.

The key is to compare exponents. An inexact sum must move to a higher exponent than the
smaller operand exponent, unless rounding saturates. A nonzero residual is no larger in
magnitude than either operand, so all three terms are integer multiples of its quantum.

## References

* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., 2018,
  §4.3, pp. 103–107.
* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), (3.1), p. 304.
-/

public section

namespace TauCeti.FloatingPointFormat

variable {F : FloatingPointFormat} {a b : ℝ}

/-- A sum outside the format has exponent strictly above the smaller input exponent. -/
theorem min_exponent_lt_of_add_not_mem_numbers (ha : a ∈ F.numbers) (hb : b ∈ F.numbers)
    (hs : a + b ∉ F.numbers) :
    min (F.exponent a) (F.exponent b) < F.exponent (a + b) := by
  by_contra! he
  apply hs
  rw [← sub_neg_eq_add]
  exact sub_mem_numbers_of_exponent_le ha (F.neg_mem_numbers_iff.2 hb) (by simpa using he)

namespace IsRoundToNearest

variable {rnd : ℝ → ℝ}

/-- The rounding error of a sum is bounded by the magnitude of either summand. -/
theorem abs_sub_add_le_min (h : F.IsRoundToNearest rnd) (ha : a ∈ F.numbers)
    (hb : b ∈ F.numbers) : |rnd (a + b) - (a + b)| ≤ min |a| |b| := by
  apply le_min
  · simpa only [abs_sub_comm b, add_sub_cancel_right] using h.abs_sub_le (a + b) hb
  · simpa only [abs_sub_comm a, add_sub_cancel_left] using h.abs_sub_le (a + b) ha

/-- **The error of a rounded sum is representable.** Any tie rule is allowed. Outside the
finite range this uses saturation, as specified by `IsRoundToNearest`. -/
theorem add_sub_mem_numbers (h : F.IsRoundToNearest rnd) (ha : a ∈ F.numbers)
    (hb : b ∈ F.numbers) : a + b - rnd (a + b) ∈ F.numbers := by
  by_cases hs : a + b ∈ F.numbers
  · rw [h.eq_of_mem hs, sub_self]
    exact F.zero_mem_numbers
  set e := a + b - rnd (a + b) with he
  have he0 : e ≠ 0 := fun hz ↦ hs ((sub_eq_zero.mp hz).symm ▸ h.mem_numbers _)
  have herr := h.abs_sub_add_le_min ha hb
  rw [abs_sub_comm, ← he] at herr
  obtain ⟨hea, heb⟩ := le_min_iff.mp herr
  have heΩ := exponent_le_emax_of_abs_le_maxFinite he0 (hea.trans (F.abs_le_maxFinite ha))
  have hlt := min_exponent_lt_of_add_not_mem_numbers ha hb hs
  have ea := exponent_mono (F := F) he0 hea
  have eb := exponent_mono (F := F) he0 heb
  have es := (le_min ((le_min ea eb).trans hlt.le) heΩ).trans (h.min_exponent_emax_le _)
  obtain ⟨m, hm⟩ := exists_int_mul_quantum ha ea
  obtain ⟨n, hn⟩ := exists_int_mul_quantum hb eb
  obtain ⟨k, hk⟩ := exists_int_mul_quantum (h.mem_numbers _) es
  refine (mem_numbers_iff_exists_int_mul_quantum heΩ).2 ⟨m + n - k, ?_⟩
  rw [Int.cast_sub, Int.cast_add, sub_mul, add_mul, ← hm, ← hn, ← hk, he]

end IsRoundToNearest

end TauCeti.FloatingPointFormat
