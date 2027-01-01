/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Holder

/-!
# Splitting a Hölder exponent with a gap

If `1 / r < 1 / p + 1 / q`, then `r` is the third exponent of a Hölder triple whose first two
exponents are larger than `p` and `q`. The exponents may be zero or infinite: an exponent `p = ∞`
is not changed.
-/

public section

open scoped ENNReal

namespace ENNReal.HolderTriple

/-- **Splitting with a gap.** If `1 / r < 1 / p + 1 / q`, there are `p'` and `q'` with
`1 / p' + 1 / q' = 1 / r`, with `p < p'` unless `p = p' = ∞`, and with `q < q'` unless
`q = q' = ∞`. -/
theorem exists_of_inv_lt_inv_add_inv {p q r : ℝ≥0∞} (h : r⁻¹ < p⁻¹ + q⁻¹) :
    ∃ p' q' : ℝ≥0∞, HolderTriple p' q' r ∧ (p < p' ∨ p' = ∞) ∧ (q < q' ∨ q' = ∞) := by
  -- An infinite exponent is kept, and the other one is `r`.
  rcases eq_or_ne p ∞ with rfl | hp
  · exact ⟨∞, r, inferInstance, .inr rfl, .inl (ENNReal.inv_lt_inv.1 (by simpa using h))⟩
  rcases eq_or_ne q ∞ with rfl | hq
  · exact ⟨r, ∞, inferInstance, .inl (ENNReal.inv_lt_inv.1 (by simpa using h)), .inr rfl⟩
  -- Decrease both reciprocals to `a` and `b`, and split `1 / r` as `(1 / r - b) + min (1 / r) b`.
  obtain ⟨a, ha, b, hb, hab⟩ :=
    ENNReal.exists_lt_add_of_lt_add h (ENNReal.inv_ne_zero.2 hp) (ENNReal.inv_ne_zero.2 hq)
  refine ⟨(r⁻¹ - b)⁻¹, (min r⁻¹ b)⁻¹, ⟨by simpa only [inv_inv] using tsub_add_min⟩,
    .inl (ENNReal.inv_lt_inv.1 ?_), .inl (ENNReal.inv_lt_inv.1 ?_)⟩
  · simpa only [inv_inv] using (tsub_le_iff_right.2 hab.le).trans_lt ha
  · simpa only [inv_inv] using (min_le_right _ _).trans_lt hb

end ENNReal.HolderTriple
