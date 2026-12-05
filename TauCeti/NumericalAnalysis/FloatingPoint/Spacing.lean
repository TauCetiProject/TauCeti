/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.Format

/-!
# Spacing of floating-point numbers

The *quantum* of a real number `x` in a format of radix `β` and precision `p` is
`β ^ (e - p + 1)`, with `e = TauCeti.FloatingPointFormat.exponent x` the canonical exponent: the
unit in the last place of the canonical representation, so that a number of the format is its
integral significand times its quantum. This file computes the spacing of the numbers of a format
with it.

* The successor of a positive number `x < Ω` is `x + quantum x`: it is a number and no number lies
  strictly between them. At the top of a binade, `x + quantum x` is the next radix power, which
  is represented with the next exponent.
* The numbers in a binade `[β ^ e, β ^ (e + 1))` are the multiples of `β ^ (e - p + 1)` there,
  and the numbers of magnitude below `β ^ emin` are the multiples of the subnormal spacing `α`.
* Adjacent numbers `x ≠ y` with `x` normal satisfy `β ^ (-p) |x| ≤ |y - x| ≤ β ^ (1 - p) |x|`.

The proof of the successor uses that the canonical exponent grows with the magnitude, so that a
number above `x` is an integral multiple of `quantum x`.

## Main definitions

* `TauCeti.FloatingPointFormat.quantum`: the quantum `β ^ (exponent x - p + 1)`.

## Main results

* `TauCeti.FloatingPointFormat.integralSignificand_mul_quantum`: a number is its integral
  significand times its quantum.
* `TauCeti.FloatingPointFormat.exists_eq_intCast_mul_quantum`: a number whose exponent is at
  least that of `x` is an integral multiple of `quantum x`.
* `TauCeti.FloatingPointFormat.succ_eq_add_quantum`: the successor of a positive number below
  `Ω` is `x + quantum x`.
* `TauCeti.FloatingPointFormat.mem_numbers_iff_of_mem_Ico`,
  `TauCeti.FloatingPointFormat.mem_numbers_iff_of_abs_lt_minNormal`: uniform spacing in a binade
  and in the subnormal range.
* `TauCeti.FloatingPointFormat.abs_sub_le_of_adjacent`: the relative spacing of adjacent
  numbers, the first of them normal.

## References

* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., proof of Theorem 2.2,
  pp. 26–27.
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1996, Lemma 2.1, p. 41.

The successor follows the representation step of `value_succ_mem_numbers` in B. Braams,
`lean-NASC`, file `NASC/FloatingPoint/Basic.lean` (<https://github.com/bjbraams/lean-NASC>).
-/

public section

namespace TauCeti

namespace FloatingPointFormat

variable (F : FloatingPointFormat)

/-- The **quantum** `β ^ (exponent x - p + 1)` of `x`: the unit in the last place of the canonical
representation of a number of the format. -/
noncomputable def quantum (x : ℝ) : ℝ :=
  (F.radix : ℝ) ^ (F.exponent x - (F.precision : ℤ) + 1)

/-- The quantum as a radix power. -/
theorem quantum_def (x : ℝ) :
    F.quantum x = (F.radix : ℝ) ^ (F.exponent x - (F.precision : ℤ) + 1) := (rfl)

/-- The quantum is positive. -/
theorem quantum_pos (x : ℝ) : 0 < F.quantum x := zpow_pos F.radix_pos _

/-- Negation preserves the quantum. -/
@[simp] theorem quantum_neg (x : ℝ) : F.quantum (-x) = F.quantum x := by
  simp only [quantum_def, exponent_neg]

/-- Passing to the magnitude preserves the quantum. -/
@[simp] theorem quantum_abs (x : ℝ) : F.quantum |x| = F.quantum x := by
  simp only [quantum_def, exponent_abs]

/-- The integral significand is the floor of `x / quantum x`. -/
theorem integralSignificand_eq_floor_div_quantum (x : ℝ) :
    F.integralSignificand x = ⌊x / F.quantum x⌋ := by
  rw [integralSignificand_def, quantum_def]

/-- A significand at the canonical exponent of `x` has value `M * quantum x`. -/
theorem value_exponent (M : ℤ) (x : ℝ) : F.value M (F.exponent x) = M * F.quantum x := by
  rw [value_def, quantum_def]

/-- A number of the format is its integral significand times its quantum. -/
theorem integralSignificand_mul_quantum {x : ℝ} (hx : x ∈ F.numbers) :
    (F.integralSignificand x : ℝ) * F.quantum x = x := by
  rw [← value_exponent]
  exact F.value_integralSignificand hx

variable {F}

/-- The canonical exponent grows with the magnitude, away from zero. -/
theorem exponent_mono {x y : ℝ} (hx : x ≠ 0) (h : |x| ≤ |y|) : F.exponent x ≤ F.exponent y := by
  simp only [exponent_def]
  exact max_le_max le_rfl (Int.log_mono_right (abs_pos.2 hx) h)

/-- The quantum grows with the magnitude, away from zero. -/
theorem quantum_mono {x y : ℝ} (hx : x ≠ 0) (h : |x| ≤ |y|) : F.quantum x ≤ F.quantum y := by
  have := exponent_mono (F := F) hx h
  rw [quantum_def, quantum_def]
  exact zpow_le_zpow_right₀ F.one_le_radix (by omega)

/-- A number whose canonical exponent is at least that of `x` is an integral multiple of
`quantum x`. -/
theorem exists_eq_intCast_mul_quantum {x y : ℝ} (hy : y ∈ F.numbers)
    (h : F.exponent x ≤ F.exponent y) : ∃ N : ℤ, y = N * F.quantum x := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, F.exponent y = F.exponent x + d :=
    ⟨(F.exponent y - F.exponent x).toNat, by omega⟩
  refine ⟨F.integralSignificand y * (F.radix : ℤ) ^ d, ?_⟩
  rw [← value_exponent, value_mul_radix_pow, ← hd, F.value_integralSignificand hy]

variable (F) in
/-- Every real `x` has magnitude below `β ^ p · quantum x`. -/
theorem abs_lt_radix_pow_mul_quantum (x : ℝ) :
    |x| < (F.radix : ℝ) ^ F.precision * F.quantum x := by
  have hlog : Int.log F.radix |x| ≤ F.exponent x := by
    rw [exponent_def]
    exact le_max_right _ _
  calc |x| < (F.radix : ℝ) ^ (Int.log F.radix |x| + 1) :=
        Int.lt_zpow_succ_log_self F.one_lt_radix_nat _
    _ ≤ (F.radix : ℝ) ^ (F.exponent x + 1) := zpow_le_zpow_right₀ F.one_le_radix (by omega)
    _ = (F.radix : ℝ) ^ F.precision * F.quantum x := by
        rw [quantum_def, ← zpow_natCast, ← zpow_add₀ F.radix_pos.ne']
        congr 1
        ring

/-- The quantum of a number of normal magnitude is at most `β ^ (1 - p) |x|`. -/
theorem quantum_le_mul_abs {x : ℝ} (hx : F.minNormal ≤ |x|) :
    F.quantum x ≤ (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) * |x| := by
  have h0 : 0 < |x| := F.minNormal_pos.trans_le hx
  have hlog : F.emin ≤ Int.log F.radix |x| :=
    (Int.zpow_le_iff_le_log F.one_lt_radix_nat h0).1 (F.minNormal_def ▸ hx)
  have hq : F.quantum x =
      (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) * (F.radix : ℝ) ^ Int.log F.radix |x| := by
    rw [quantum_def, exponent_def, max_eq_right hlog, ← zpow_add₀ F.radix_pos.ne']
    congr 1
    ring
  rw [hq]
  exact mul_le_mul_of_nonneg_left (Int.zpow_log_le_self F.one_lt_radix_nat h0)
    (zpow_pos F.radix_pos _).le

/-- In a binade `[β ^ e, β ^ (e + 1))` with `emin ≤ e`, the quantum is `β ^ (e - p + 1)`. -/
theorem quantum_eq_of_mem_Ico {e : ℤ} (he : F.emin ≤ e) {x : ℝ}
    (hx : |x| ∈ Set.Ico ((F.radix : ℝ) ^ e) ((F.radix : ℝ) ^ (e + 1))) :
    F.quantum x = (F.radix : ℝ) ^ (e - (F.precision : ℤ) + 1) := by
  have h0 : 0 < |x| := (zpow_pos F.radix_pos _).trans_le hx.1
  have hlog : Int.log F.radix |x| = e :=
    le_antisymm (by have := (Int.lt_zpow_iff_log_lt F.one_lt_radix_nat h0).1 hx.2; omega)
      ((Int.zpow_le_iff_le_log F.one_lt_radix_nat h0).1 hx.1)
  rw [quantum_def, exponent_def, hlog, max_eq_right he]

/-- **Successor.** For a number `0 < x < Ω`, `x + quantum x` is a number, and it is at most every
number above `x`. -/
theorem succ_eq_add_quantum {x : ℝ} (hx : x ∈ F.numbers) (h₀ : 0 < x) (hΩ : x < F.maxFinite) :
    x + F.quantum x ∈ F.numbers ∧ ∀ y ∈ F.numbers, x < y → x + F.quantum x ≤ y := by
  set M := F.integralSignificand x
  have hxM : x = M * F.quantum x := (F.integralSignificand_mul_quantum hx).symm
  obtain ⟨hMlt, hemin, hemax⟩ := F.valid_iff.1 (F.valid_integralSignificand hx h₀.ne')
  have hsum : x + F.quantum x = F.value (M + 1) (F.exponent x) := by
    rw [value_exponent, Int.cast_add, Int.cast_one, add_mul, one_mul, ← hxM]
  refine ⟨?_, fun y hy hxy => ?_⟩
  · have h1 : 0 < (M : ℝ) * F.quantum x := by rw [← hxM]; exact h₀
    have hM0 : 0 < M := by exact_mod_cast (pos_iff_pos_of_mul_pos h1).2 (F.quantum_pos x)
    rcases (Int.add_one_le_iff.2 (abs_lt.1 hMlt).2).lt_or_eq with hlt | heq
    · exact hsum ▸ F.value_mem_numbers (F.valid_iff.2 ⟨abs_lt.2 ⟨by omega, hlt⟩, hemin, hemax⟩)
    -- at the top of the binade, `x + quantum x = β ^ (e + 1)` has the next exponent
    have he : F.exponent x < F.emax := by
      refine lt_of_le_of_ne hemax fun h => hΩ.ne ?_
      rw [maxFinite_def, ← h, ← heq, add_sub_cancel_right]
      exact (F.value_integralSignificand hx).symm
    have hpow : (F.radix : ℤ) ^ F.precision =
        (F.radix : ℤ) ^ (F.precision - 1) * (F.radix : ℤ) ^ 1 := by
      rw [← pow_add]
      congr 1
      have := F.two_le_precision
      omega
    rw [hsum, heq, hpow, F.value_mul_radix_pow, Nat.cast_one]
    refine F.value_mem_numbers (F.valid_iff.2 ⟨?_, by omega, by omega⟩)
    rw [abs_of_nonneg (pow_nonneg (by positivity) _)]
    exact pow_lt_pow_right₀ (by exact_mod_cast F.one_lt_radix_nat)
      (by have := F.two_le_precision; omega)
  · obtain ⟨N, rfl⟩ := exists_eq_intCast_mul_quantum hy
      (exponent_mono h₀.ne' (by rw [abs_of_pos h₀, abs_of_pos (h₀.trans hxy)]; exact hxy.le))
    have hlt : (M : ℝ) * F.quantum x < N * F.quantum x := by rw [← hxM]; exact hxy
    have hMN : M < N := by exact_mod_cast (mul_lt_mul_iff_left₀ (F.quantum_pos x)).1 hlt
    calc x + F.quantum x = ((M : ℝ) + 1) * F.quantum x := by rw [add_mul, one_mul, ← hxM]
      _ ≤ N * F.quantum x := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Int.add_one_le_iff.2 hMN) (F.quantum_pos x).le

/-- **Uniform spacing in a binade.** For `emin ≤ e ≤ emax`, the numbers in `[β ^ e, β ^ (e + 1))`
are exactly the multiples of `β ^ (e - p + 1)` there. -/
theorem mem_numbers_iff_of_mem_Ico {e : ℤ} (he : F.emin ≤ e) (he' : e ≤ F.emax) {x : ℝ}
    (hx : x ∈ Set.Ico ((F.radix : ℝ) ^ e) ((F.radix : ℝ) ^ (e + 1))) :
    x ∈ F.numbers ↔ ∃ M : ℤ, x = M * (F.radix : ℝ) ^ (e - (F.precision : ℤ) + 1) := by
  have hpos : 0 < x := (zpow_pos F.radix_pos _).trans_le hx.1
  refine ⟨fun h => ⟨F.integralSignificand x, ?_⟩, fun ⟨M, hM⟩ => ?_⟩
  · rw [← quantum_eq_of_mem_Ico he (abs_of_pos hpos ▸ hx), F.integralSignificand_mul_quantum h]
  · have hv : F.value M e = x := by rw [value_def, hM]
    refine F.mem_numbers_iff.2
      ⟨M, e, F.valid_iff.2 ⟨(F.abs_value_lt_radix_zpow_iff M e F.precision).1 ?_, he, he'⟩, hv⟩
    rw [hv, abs_of_pos hpos]
    convert hx.2 using 2
    ring

/-- **Uniform spacing of the subnormal numbers.** The numbers of magnitude below `β ^ emin` are
exactly the multiples of the subnormal spacing `α` there. -/
theorem mem_numbers_iff_of_abs_lt_minNormal {x : ℝ} (hx : |x| < F.minNormal) :
    x ∈ F.numbers ↔ ∃ m : ℤ, x = m * F.spacing := by
  refine ⟨F.exists_int_mul_spacing, fun ⟨m, hm⟩ => ?_⟩
  have hv : F.value m F.emin = x := by rw [value_def, hm, spacing_def]
  refine F.mem_numbers_iff.2 ⟨m, F.emin, F.valid_iff.2
    ⟨(F.abs_value_lt_radix_zpow_iff m F.emin F.precision).1 ?_, le_rfl, F.emin_lt_emax.le⟩, hv⟩
  rw [hv]
  refine hx.trans_le ?_
  rw [minNormal_def]
  exact zpow_le_zpow_right₀ F.one_le_radix (by omega)

/-- The positive case of `TauCeti.FloatingPointFormat.abs_sub_le_of_adjacent`. -/
private theorem abs_sub_le_of_adjacent_of_pos {x y : ℝ} (hx : x ∈ F.numbers)
    (hy : y ∈ F.numbers) (hxy : x ≠ y) (hxn : F.minNormal ≤ x) (hy0 : 0 < y)
    (hadj : ∀ z ∈ F.numbers, ¬ (min x y < z ∧ z < max x y)) :
    (F.radix : ℝ) ^ (-(F.precision : ℤ)) * |x| ≤ |y - x| ∧
      |y - x| ≤ (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) * |x| := by
  have hx0 := F.minNormal_pos.trans_le hxn
  have hβ : (F.radix : ℝ) ^ (-(F.precision : ℤ)) * (F.radix : ℝ) ^ F.precision = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ F.radix_pos.ne', neg_add_cancel, zpow_zero]
  have hβp : 0 < (F.radix : ℝ) ^ (-(F.precision : ℤ)) := zpow_pos F.radix_pos _
  -- adjacent positive numbers `a < b` satisfy `b = a + quantum a`
  have hsucc {a b : ℝ} (ha : a ∈ F.numbers) (hb : b ∈ F.numbers) (ha0 : 0 < a) (hab : a < b)
      (hadj' : ∀ z ∈ F.numbers, ¬ (a < z ∧ z < b)) : b = a + F.quantum a := by
    obtain ⟨hmem, hle⟩ := succ_eq_add_quantum ha ha0
      (hab.trans_le ((le_abs_self b).trans (F.abs_le_maxFinite hb)))
    exact le_antisymm (not_lt.1 fun h => hadj' _ hmem ⟨by linarith [F.quantum_pos a], h⟩)
      (hle b hb hab)
  rw [abs_of_pos hx0]
  rcases lt_or_gt_of_ne hxy with h | h
  · have hb := hsucc hx hy hx0 h (by simpa [min_eq_left h.le, max_eq_right h.le] using hadj)
    rw [hb, add_sub_cancel_left, abs_of_pos (F.quantum_pos x)]
    refine ⟨?_, by simpa [abs_of_pos hx0] using quantum_le_mul_abs (x := x) (by
      rwa [abs_of_pos hx0])⟩
    have := F.abs_lt_radix_pow_mul_quantum x
    rw [abs_of_pos hx0] at this
    nlinarith
  · have hb := hsucc hy hx hy0 h (by simpa [min_eq_right h.le, max_eq_left h.le] using hadj)
    have hup : F.quantum y ≤ (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) * x :=
      (quantum_mono (y := x) hy0.ne' (by rw [abs_of_pos hy0, abs_of_pos hx0]; exact h.le)).trans
        (by simpa [abs_of_pos hx0] using quantum_le_mul_abs (x := x) (by rwa [abs_of_pos hx0]))
    have hyx : y - x = -F.quantum y := by rw [hb]; ring
    rw [hyx, abs_neg, abs_of_pos (F.quantum_pos y)]
    refine ⟨?_, hup⟩
    -- `x = (M + 1) quantum y` with `M + 1 ≤ β ^ p`
    have hM : F.integralSignificand y + 1 ≤ (F.radix : ℤ) ^ F.precision :=
      Int.add_one_le_iff.2 (abs_lt.1 (F.valid_iff.1 (F.valid_integralSignificand hy hy0.ne')).1).2
    have hMr : (F.integralSignificand y : ℝ) + 1 ≤ (F.radix : ℝ) ^ F.precision := by
      exact_mod_cast hM
    have hxle : x ≤ (F.radix : ℝ) ^ F.precision * F.quantum y := by
      calc x = ((F.integralSignificand y : ℝ) + 1) * F.quantum y := by
            rw [hb, add_mul, one_mul, F.integralSignificand_mul_quantum hy]
        _ ≤ (F.radix : ℝ) ^ F.precision * F.quantum y :=
            mul_le_mul_of_nonneg_right hMr (F.quantum_pos y).le
    nlinarith

/-- **Relative spacing of normal numbers.** Adjacent numbers `x ≠ y` with `x` normal satisfy
`β ^ (-p) |x| ≤ |y - x| ≤ β ^ (1 - p) |x|`. The neighbour `y` need not be normal: a subnormal
neighbour of a normal `x` is `x ∓ α` with `|x| = β ^ emin`. -/
theorem abs_sub_le_of_adjacent {x y : ℝ} (hx : x ∈ F.numbers) (hy : y ∈ F.numbers) (hxy : x ≠ y)
    (hxn : F.minNormal ≤ |x|) (hadj : ∀ z ∈ F.numbers, ¬ (min x y < z ∧ z < max x y)) :
    (F.radix : ℝ) ^ (-(F.precision : ℤ)) * |x| ≤ |y - x| ∧
      |y - x| ≤ (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) * |x| := by
  have hx0 : x ≠ 0 := abs_pos.1 (F.minNormal_pos.trans_le hxn)
  -- `±α` lies strictly between `0` and a normal number, so `y ≠ 0`
  have hy0 : y ≠ 0 := by
    rintro rfl
    have hα : F.spacing < |x| := by
      refine lt_of_lt_of_le ?_ hxn
      rw [minNormal_def, spacing_def]
      exact zpow_lt_zpow_right₀ F.one_lt_radix (by have := F.two_le_precision; omega)
    rcases hx0.lt_or_gt with hx' | hx'
    · rw [abs_of_neg hx'] at hα
      exact hadj _ (F.neg_mem_numbers_iff.2 F.spacing_mem_numbers)
        ⟨by rw [min_eq_left hx'.le]; linarith,
          by rw [max_eq_right hx'.le]; linarith [F.spacing_pos]⟩
    · rw [abs_of_pos hx'] at hα
      exact hadj _ F.spacing_mem_numbers
        ⟨by rw [min_eq_right hx'.le]; exact F.spacing_pos, by rw [max_eq_left hx'.le]; exact hα⟩
  -- `0` is a number, so adjacent nonzero numbers have the same sign
  have hsame : (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0) := by
    rcases hx0.lt_or_gt with hx' | hx' <;> rcases hy0.lt_or_gt with hy' | hy'
    · exact Or.inr ⟨hx', hy'⟩
    · exact absurd ⟨by simp [hx'], by simp [hy']⟩ (hadj 0 F.zero_mem_numbers)
    · exact absurd ⟨by simp [hy'], by simp [hx']⟩ (hadj 0 F.zero_mem_numbers)
    · exact Or.inl ⟨hx', hy'⟩
  rcases hsame with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
  · rw [abs_of_pos hx'] at hxn
    exact abs_sub_le_of_adjacent_of_pos hx hy hxy hxn hy' hadj
  · rw [abs_of_neg hx'] at hxn
    have h := abs_sub_le_of_adjacent_of_pos (F.neg_mem_numbers_iff.2 hx)
      (F.neg_mem_numbers_iff.2 hy) (neg_injective.ne hxy) hxn (neg_pos.2 hy') fun z hz hzb =>
        hadj (-z)
        (F.neg_mem_numbers_iff.2 hz) (by
          rw [min_neg_neg, max_neg_neg] at hzb
          exact ⟨by linarith [hzb.2], by linarith [hzb.1]⟩)
    rwa [abs_neg, neg_sub_neg, abs_sub_comm] at h

end FloatingPointFormat

end TauCeti
