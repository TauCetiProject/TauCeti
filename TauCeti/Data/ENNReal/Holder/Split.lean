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
  -- An exponent zero can be increased slightly.
  have hpos {a b : ℝ≥0∞} (h : r⁻¹ < a⁻¹ + b⁻¹) : ∃ a₁, a₁ ≠ 0 ∧ a ≤ a₁ ∧ r⁻¹ < a₁⁻¹ + b⁻¹ := by
    rcases eq_or_ne a 0 with rfl | ha
    · obtain ⟨a₁, h₀, h₁⟩ := exists_between (pos_iff_ne_zero.2 (ENNReal.inv_ne_top.1 h.ne_top))
      exact ⟨a₁, h₀.ne', h₀.le, (ENNReal.inv_lt_inv.2 h₁).trans_le le_self_add⟩
    · exact ⟨a, ha, le_rfl, h⟩
  obtain ⟨p₁, hp, hpp₁, h⟩ := hpos h
  rw [add_comm] at h
  obtain ⟨q₁, hq, hqq₁, h⟩ := hpos h
  rw [add_comm] at h
  have hsum : p₁⁻¹ + q₁⁻¹ ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.inv_ne_top.2 hp, ENNReal.inv_ne_top.2 hq⟩
  -- Scale both reciprocals by the same factor `θ < 1`.
  let θ : ℝ≥0∞ := r⁻¹ / (p₁⁻¹ + q₁⁻¹)
  have hθ : θ < 1 := ENNReal.div_lt_of_lt_mul (by rwa [one_mul])
  have key {a a₁ : ℝ≥0∞} (haa₁ : a ≤ a₁) (ha : a₁ ≠ 0) :
      a < (θ * a₁⁻¹)⁻¹ ∨ (θ * a₁⁻¹)⁻¹ = ∞ := by
    rcases eq_or_ne a₁ ∞ with rfl | ha'
    · simp
    · refine .inl (haa₁.trans_lt ?_)
      rw [← ENNReal.inv_lt_inv, inv_inv]
      simpa using ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.2 ha') (ENNReal.inv_ne_top.2 ha) hθ
  refine ⟨(θ * p₁⁻¹)⁻¹, (θ * q₁⁻¹)⁻¹, ⟨?_⟩, key hpp₁ hp, key hqq₁ hq⟩
  rw [inv_inv, inv_inv, ← mul_add, ENNReal.div_mul_cancel (bot_le.trans_lt h).ne' hsum]

end ENNReal.HolderTriple
