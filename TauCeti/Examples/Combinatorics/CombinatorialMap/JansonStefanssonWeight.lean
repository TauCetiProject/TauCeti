/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.JansonStefanssonWeight

/-!
# Examples of total weights of Janson–Stefánsson trees

Let `Z` be the total weight of the plane trees for the Janson–Stefánsson weights of face weights
`q`.

* Quadrangulations, where only the faces of degree `4` have nonzero weight `a`: `Z = 1 + 3 a Z²`,
  and `Z` is finite exactly when `a ≤ 1/12`. At `a = 1/12` it is `2`, and at `a = 2/27` it is `3/2`.
* When only the faces of degree `2` have nonzero weight `a`, `Z = 1 / (1 - a)`, which is infinite
  for `a ≥ 1`.
* When all weights vanish, `Z = 1`, the weight of the tree with one vertex.
* When all weights are `1`, `Z` is infinite.
* The criterion `f(z) + z⁻¹ = 1` cannot be written with the truncated subtraction of `ℝ≥0∞`: for
  `q = 0`, the value `z = 1/2` satisfies `f(z) = 1 - z⁻¹`, although `Z = 1`.
-/

public section

namespace TauCeti.Examples.JansonStefansson

open PlaneTree CombinatorialMap
open scoped ENNReal

/-! ### Quadrangulations -/

/-- The fixed-point equation for quadrangulations of weight `a` per face. -/
theorem jsPartition_quadrangulation_eq (a : ℝ≥0∞) :
    jsPartition (Pi.single 2 a) = 1 + 3 * a * jsPartition (Pi.single 2 a) ^ 2 := by
  have h := tsum_jsWeight_single_mul_pow two_ne_zero a (jsPartition (Pi.single 2 a))
  rw [tsum_mul_totalWeight_pow] at h
  simpa using h

/-- The fixed-point equation for quadrangulations, for real numbers. -/
private theorem toReal_jsPartition_quadrangulation_eq {a : ℝ≥0∞}
    (h : IsAdmissible (Pi.single 2 a)) :
    (jsPartition (Pi.single 2 a)).toReal =
      1 + 3 * a.toReal * (jsPartition (Pi.single 2 a)).toReal ^ 2 := by
  have ha : a ≠ ∞ := by simpa using h.apply_ne_top two_ne_zero
  have hZ := isAdmissible_iff.1 h
  conv_lhs => rw [jsPartition_quadrangulation_eq, ENNReal.toReal_add (by simp) (by finiteness)]
  simp

/-- Quadrangulations of weight `a` per face are admissible exactly when `a ≤ 1/12`. -/
theorem isAdmissible_quadrangulation_iff {a : ℝ≥0∞} :
    IsAdmissible (Pi.single 2 a) ↔ a ≤ 12⁻¹ := by
  constructor
  · intro h
    have ha : a ≠ ∞ := by simpa using h.apply_ne_top two_ne_zero
    have hZ := toReal_jsPartition_quadrangulation_eq h
    rw [← ENNReal.toReal_le_toReal ha (by simp)]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    by_contra! hlt
    have hpos : 0 < (jsPartition (Pi.single 2 a)).toReal := by
      rw [hZ]
      positivity
    nlinarith [sq_nonneg ((jsPartition (Pi.single 2 a)).toReal - 2),
      mul_pos (sub_pos.2 hlt) (pow_pos hpos 2)]
  · intro h
    refine isAdmissible_iff.2 (totalWeight_ne_top_iff.2 ⟨2, by simp, ?_⟩)
    rw [tsum_jsWeight_single_mul_pow two_ne_zero]
    have h12 : 1 + 3 * 12⁻¹ * 2 ^ 2 = (2 : ℝ≥0∞) := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp), ENNReal.toReal_add (by simp)
        (by finiteness)]
      norm_num
    calc _ = 1 + 3 * a * 2 ^ 2 := by simp
      _ ≤ 1 + 3 * 12⁻¹ * 2 ^ 2 := by gcongr
      _ = 2 := h12

/-- At the largest admissible weight `1/12`, the total weight is `2`. -/
theorem jsPartition_quadrangulation_critical : jsPartition (Pi.single 2 12⁻¹) = 2 := by
  have hq : IsAdmissible (Pi.single 2 12⁻¹) := isAdmissible_quadrangulation_iff.2 le_rfl
  have hZ := toReal_jsPartition_quadrangulation_eq hq
  rw [← ENNReal.toReal_eq_toReal_iff' (isAdmissible_iff.1 hq) (by simp)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hZ ⊢
  nlinarith [sq_nonneg ((jsPartition (Pi.single 2 12⁻¹)).toReal - 2)]

/-- At the weight `2/27`, the total weight is `3/2`. -/
theorem jsPartition_quadrangulation_subcritical :
    jsPartition (Pi.single 2 (2 / 27)) = 3 / 2 := by
  have hle : jsPartition (Pi.single 2 (2 / 27)) ≤ 3 / 2 := by
    refine totalWeight_le_of_tsum_mul_pow_le (Eq.le ?_)
    rw [tsum_jsWeight_single_mul_pow two_ne_zero,
      ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by simp) (by finiteness)]
    norm_num
  have hZ' : jsPartition (Pi.single 2 (2 / 27)) ≠ ∞ := ne_top_of_le_ne_top (by finiteness) hle
  have hZ := toReal_jsPartition_quadrangulation_eq (isAdmissible_iff.2 hZ')
  have hle' := (ENNReal.toReal_le_toReal hZ' (by finiteness)).2 hle
  rw [← ENNReal.toReal_eq_toReal_iff' hZ' (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat] at hZ hle' ⊢
  nlinarith [sq_nonneg ((jsPartition (Pi.single 2 (2 / 27))).toReal - 3 / 2)]

/-- For quadrangulations of weight `a` per face, the derivative
`f'(z) = ∑ (k + 1) C(2k + 3, k + 1) q_{k+2} z^k` of `f(z) = ∑ C(2k + 1, k) q_{k+1} z^k` is constant,
equal to `3 a`. -/
theorem tsum_natCast_mul_choose_mul_quadrangulation (a z : ℝ≥0∞) :
    ∑' k : ℕ, (k + 1) * ((2 * k + 3).choose (k + 1) * (Pi.single 2 a : ℕ → ℝ≥0∞) (k + 2)) * z ^ k =
      3 * a := by
  rw [tsum_eq_single 0 fun k hk ↦ by simp [hk]]
  simp

/-! ### Faces of degree two only -/

/-- When only the faces of degree `2` have nonzero weight `a`, the total weight is `1 / (1 - a)`. It
is infinite for `a ≥ 1`. -/
theorem jsPartition_digon (a : ℝ≥0∞) : jsPartition (Pi.single 1 a) = (1 - a)⁻¹ := by
  have hZ : jsPartition (Pi.single 1 a) = 1 + a * jsPartition (Pi.single 1 a) := by
    have h := tsum_jsWeight_single_mul_pow one_ne_zero a (jsPartition (Pi.single 1 a))
    rw [tsum_mul_totalWeight_pow] at h
    simpa using h
  rcases lt_or_ge a 1 with ha | ha
  · have hinv : (1 - a) * (1 - a)⁻¹ = 1 := ENNReal.mul_inv_cancel (tsub_pos_of_lt ha).ne' (by simp)
    have hle : jsPartition (Pi.single 1 a) ≤ (1 - a)⁻¹ := by
      refine totalWeight_le_of_tsum_mul_pow_le (Eq.le ?_)
      rw [tsum_jsWeight_single_mul_pow one_ne_zero]
      nth_rw 1 [← hinv]
      simp [← add_mul, tsub_add_cancel_of_le ha.le]
    have hfin : jsPartition (Pi.single 1 a) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt ha).ne') hle
    refine ENNReal.eq_inv_of_mul_eq_one_left ?_
    rw [ENNReal.mul_sub fun _ _ ↦ hfin, mul_one, mul_comm _ a]
    nth_rw 1 [hZ]
    exact ENNReal.add_sub_cancel_right (ENNReal.mul_ne_top ha.ne_top hfin)
  · rw [tsub_eq_zero_of_le ha, ENNReal.inv_zero]
    exact totalWeight_eq_top_of_one_le_apply_one (by simp) (by simpa [jsWeight_of_ne_zero] using ha)

/-- When only the faces of degree `2` have nonzero weight `a`, the face weights are admissible
exactly when `a < 1`. -/
theorem isAdmissible_digon_iff {a : ℝ≥0∞} : IsAdmissible (Pi.single 1 a) ↔ a < 1 := by
  rw [isAdmissible_iff, jsPartition_digon, ENNReal.inv_ne_top, Ne, tsub_eq_zero_iff_le, not_le]

/-! ### Degenerate weights -/

/-- When all face weights vanish, only the tree with one vertex has nonzero weight. -/
theorem jsPartition_zero : jsPartition 0 = 1 :=
  ((one_le_jsPartition 0).eq_or_lt.resolve_right (by simp [one_lt_jsPartition_iff])).symm

-- When all face weights are `1`, the total weight is infinite.
example : ¬IsAdmissible 1 := by
  rw [isAdmissible_iff, not_not, ← top_le_iff]
  -- Each term of the series `∑ w_k Z^k = Z` is at least `1`.
  refine ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero).ge.trans
    (tsum_le_tsum fun k ↦ ?_)).trans_eq (tsum_mul_totalWeight_pow (jsWeight 1))
  refine one_le_mul ?_ (one_le_pow₀ (one_le_jsPartition 1))
  cases k with
  | zero => simp
  | succ k => simp [Nat.one_le_iff_ne_zero, Nat.choose_eq_zero_iff, show k ≤ 2 * k + 1 by lia]

-- For `q = 0` the total weight is `1`, but `z = 1/2` satisfies the equation `f(z) = 1 - z⁻¹` with
-- truncated subtraction.
example : ∑' k, (2 * k + 1).choose k * (0 : ℕ → ℝ≥0∞) (k + 1) * (2⁻¹ : ℝ≥0∞) ^ k = 1 - 2⁻¹⁻¹ := by
  simp [tsub_eq_zero_of_le one_le_two]

end TauCeti.Examples.JansonStefansson
