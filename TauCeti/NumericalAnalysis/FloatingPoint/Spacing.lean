/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.Format

/-!
# Spacing of floating-point numbers

This file computes the spacing of the numbers of a format of radix `β` and precision `p` with the
quantum `TauCeti.FloatingPointFormat.quantum x = β ^ (exponent x - p + 1)`, the unit in the last
place of the canonical representation. Write `α = TauCeti.FloatingPointFormat.spacing` for the
least positive (subnormal) number and `Ω = TauCeti.FloatingPointFormat.maxFinite` for the
largest finite number.

* The successor of a positive number `x < Ω` is `x + quantum x`: it is a number and no number lies
  strictly between them. At the top of a binade, `x + quantum x` is the next radix power, which
  is represented with the next exponent.
* The numbers of magnitude in a binade `[β ^ e, β ^ (e + 1))` are the multiples of
  `β ^ (e - p + 1)` there, and the numbers of magnitude below `β ^ emin` are the multiples of
  the subnormal spacing `α`.
* Adjacent numbers `x ≠ y` with `x` normal satisfy `β ^ (-p) |x| ≤ |y - x| ≤ β ^ (1 - p) |x|`.

The proof of the successor uses that the canonical exponent grows with the magnitude, so that a
number above `x` is an integral multiple of `quantum x`.

## Main results

* `TauCeti.FloatingPointFormat.exists_int_mul_quantum`: a number whose exponent is at
  least that of `x` is an integral multiple of `quantum x`.
* `TauCeti.FloatingPointFormat.succ_eq_add_quantum`: the successor of a positive number below
  `Ω` is `x + quantum x`; `TauCeti.FloatingPointFormat.eq_add_quantum_of_adjacent`: a positive
  number and the next number above it differ by its quantum.
* `TauCeti.FloatingPointFormat.mem_numbers_iff_of_abs_mem_Ico`,
  `TauCeti.FloatingPointFormat.mem_numbers_iff_of_abs_lt_minNormal`: uniform spacing in a binade
  and in the subnormal range.
* `TauCeti.FloatingPointFormat.abs_sub_le_of_adjacent`: the relative spacing of adjacent
  numbers, the first of them normal.
* `TauCeti.FloatingPointFormat.sub_le_mul_min_abs_of_adjacent`,
  `TauCeti.FloatingPointFormat.sub_le_spacing_of_adjacent`: the gap between the two neighbours of
  a real `x`, at most `β ^ (1 - p)` times the smaller of their magnitudes when `|x| ≥ β ^ emin`,
  and at most `α` when `|x| < β ^ emin`.
* `TauCeti.FloatingPointFormat.mem_numbers_of_eq_intCast_mul_quantum`,
  `TauCeti.FloatingPointFormat.mem_numbers_of_eq_intCast_mul_quantum_of_abs_le`: an integral
  multiple of `quantum y` of magnitude below `β ^ p * quantum y`, or at most `|y|` for a number
  `y`, is a number; `TauCeti.FloatingPointFormat.zpow_mem_numbers`: the radix powers `β ^ e`
  with `emin ≤ e ≤ emax` are numbers;
  `TauCeti.FloatingPointFormat.mem_numbers_of_eq_intCast_mul_quantum_of_abs_le_radix_pow`: the
  same for `|N| ≤ β ^ p` below the top exponent;
  `TauCeti.FloatingPointFormat.abs_le_radix_pow_sub_one_mul_quantum`: `|x| ≤ (β ^ p - 1) quantum x`
  for every number `x`.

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

variable {F : FloatingPointFormat}

/-- A number whose canonical exponent is at least that of `x` is an integral multiple of
`quantum x`. -/
theorem exists_int_mul_quantum {x y : ℝ} (hy : y ∈ F.numbers)
    (h : F.exponent x ≤ F.exponent y) : ∃ N : ℤ, y = N * F.quantum x := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, F.exponent y = F.exponent x + d :=
    ⟨(F.exponent y - F.exponent x).toNat, by omega⟩
  refine ⟨F.integralSignificand y * (F.radix : ℤ) ^ d, ?_⟩
  rw [← value_exponent, value_mul_radix_pow, ← hd, F.value_integralSignificand hy]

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

/-- **Successor.** For a number `0 < x < maxFinite`, `x + quantum x` is a number, and it is at
most every number above `x`. -/
theorem succ_eq_add_quantum {x : ℝ} (hx : x ∈ F.numbers) (h₀ : 0 < x) (hΩ : x < F.maxFinite) :
    x + F.quantum x ∈ F.numbers ∧ ∀ y ∈ F.numbers, x < y → x + F.quantum x ≤ y := by
  set M := F.integralSignificand x
  have hxM : x = M * F.quantum x := (F.integralSignificand_mul_quantum hx).symm
  obtain ⟨-, hemin, hemax⟩ := F.valid_iff.1 (F.valid_integralSignificand hx h₀.ne')
  have hsum : x + F.quantum x = F.value (M + 1) (F.exponent x) := by
    rw [value_exponent, Int.cast_add, Int.cast_one, add_mul, one_mul, ← hxM]
  refine ⟨?_, fun y hy hxy => ?_⟩
  · have h1 : 0 < (M : ℝ) * F.quantum x := by rw [← hxM]; exact h₀
    have hM0 : 0 < M := by exact_mod_cast (pos_iff_pos_of_mul_pos h1).2 (F.quantum_pos x)
    rcases (F.integralSignificand_add_one_le x).lt_or_eq with hlt | heq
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
  · obtain ⟨N, rfl⟩ := exists_int_mul_quantum hy
      (exponent_mono h₀.ne' (by rw [abs_of_pos h₀, abs_of_pos (h₀.trans hxy)]; exact hxy.le))
    have hlt : (M : ℝ) * F.quantum x < N * F.quantum x := by rw [← hxM]; exact hxy
    have hMN : M < N := by exact_mod_cast (mul_lt_mul_iff_left₀ (F.quantum_pos x)).1 hlt
    calc x + F.quantum x = ((M : ℝ) + 1) * F.quantum x := by rw [add_mul, one_mul, ← hxM]
      _ ≤ N * F.quantum x := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Int.add_one_le_iff.2 hMN) (F.quantum_pos x).le

/-- A positive number `x` and the next number `y` above it differ by the quantum of `x`. -/
theorem eq_add_quantum_of_adjacent {x y : ℝ} (hx : x ∈ F.numbers) (hy : y ∈ F.numbers)
    (hx0 : 0 < x) (hxy : x < y) (hadj : ∀ z ∈ F.numbers, ¬ (x < z ∧ z < y)) :
    y = x + F.quantum x := by
  obtain ⟨hmem, hle⟩ := succ_eq_add_quantum hx hx0
    (hxy.trans_le ((le_abs_self y).trans (F.abs_le_maxFinite hy)))
  exact le_antisymm (not_lt.1 fun h => hadj _ hmem ⟨by linarith [F.quantum_pos x], h⟩)
    (hle y hy hxy)

/-- **Uniform spacing in a binade.** For `emin ≤ e ≤ emax`, the numbers of magnitude in
`[β ^ e, β ^ (e + 1))` are exactly the multiples of `β ^ (e - p + 1)` there. -/
theorem mem_numbers_iff_of_abs_mem_Ico {e : ℤ} (he : F.emin ≤ e) (he' : e ≤ F.emax) {x : ℝ}
    (hx : |x| ∈ Set.Ico ((F.radix : ℝ) ^ e) ((F.radix : ℝ) ^ (e + 1))) :
    x ∈ F.numbers ↔ ∃ M : ℤ, x = M * (F.radix : ℝ) ^ (e - (F.precision : ℤ) + 1) := by
  refine ⟨fun h => ⟨F.integralSignificand x, ?_⟩, fun ⟨M, hM⟩ => ?_⟩
  · rw [← quantum_eq_of_mem_Ico he hx, F.integralSignificand_mul_quantum h]
  · have hv : F.value M e = x := by rw [value_def, hM]
    refine F.mem_numbers_iff.2
      ⟨M, e, F.valid_iff.2 ⟨(F.abs_value_lt_radix_zpow_iff M e F.precision).1 ?_, he, he'⟩, hv⟩
    rw [hv]
    convert hx.2 using 2
    ring

/-- **Uniform spacing of the subnormal numbers.** The numbers of magnitude below `β ^ emin` are
exactly the multiples of `spacing` there. -/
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

/-- An integral multiple `m α` of the subnormal spacing with `|m| < β ^ p` is a number of the
format. -/
theorem intCast_mul_spacing_mem_numbers {m : ℤ} (hm : |m| < (F.radix : ℤ) ^ F.precision) :
    (m : ℝ) * F.spacing ∈ F.numbers := by
  have hv : F.value m F.emin = m * F.spacing := by rw [value_def, spacing_def]
  exact hv ▸ F.value_mem_numbers (F.valid_iff.2 ⟨hm, le_rfl, F.emin_lt_emax.le⟩)

/-- **The gap below the normal range.** If no number lies strictly between `l` and `r`, and
`l ≤ x ≤ r` for a real `x` of magnitude below `β ^ emin`, then `r - l` is at most the subnormal
spacing. -/
theorem sub_le_spacing_of_adjacent {l r x : ℝ} (hlx : l ≤ x) (hxr : x ≤ r)
    (hx : |x| < F.minNormal) (hadj : ∀ z ∈ F.numbers, ¬ (l < z ∧ z < r)) :
    r - l ≤ F.spacing := by
  have hα := F.spacing_pos
  -- with `k = ⌊x / α⌋`, the multiples `(k - 1) α`, `k α ≤ x < (k + 1) α` are numbers
  have hpow : (F.radix : ℤ) ^ (F.precision - 1) + 1 < (F.radix : ℤ) ^ F.precision := by
    have h2 : (2 : ℤ) ≤ F.radix := by exact_mod_cast F.two_le_radix
    have h1 : (1 : ℤ) < (F.radix : ℤ) ^ (F.precision - 1) :=
      one_lt_pow₀ (by omega) (by have := F.two_le_precision; omega)
    rw [← Nat.sub_add_cancel (one_le_two.trans F.two_le_precision), pow_succ,
      Nat.add_sub_cancel]
    nlinarith
  have hx' : |x / F.spacing| < (((F.radix : ℤ) ^ (F.precision - 1) : ℤ) : ℝ) := by
    rw [abs_div, abs_of_pos hα, div_lt_iff₀ hα, Int.cast_pow, Int.cast_natCast,
      ← minNormal_eq_mul_spacing]
    exact hx
  have hk1 : -(F.radix : ℤ) ^ (F.precision - 1) ≤ ⌊x / F.spacing⌋ :=
    Int.le_floor.2 (by rw [Int.cast_neg]; exact (abs_lt.1 hx').1.le)
  have hk2 : ⌊x / F.spacing⌋ < (F.radix : ℤ) ^ (F.precision - 1) :=
    Int.floor_lt.2 (abs_lt.1 hx').2
  have hmem (j : ℤ) (hj : |j| ≤ 1) : ((⌊x / F.spacing⌋ + j : ℤ) : ℝ) * F.spacing ∈ F.numbers :=
    intCast_mul_spacing_mem_numbers (by rw [abs_le] at hj; rw [abs_lt]; omega)
  have hkl : ((⌊x / F.spacing⌋ + 0 : ℤ) : ℝ) * F.spacing ≤ x := by
    rw [add_zero]
    exact (le_div_iff₀ hα).1 (Int.floor_le _)
  have hkr : x < ((⌊x / F.spacing⌋ + 1 : ℤ) : ℝ) * F.spacing := by
    rw [Int.cast_add, Int.cast_one]
    exact (div_lt_iff₀ hα).1 (Int.lt_floor_add_one _)
  have h1 := not_lt.1 fun h => hadj _ (hmem 1 (by norm_num)) ⟨hlx.trans_lt hkr, h⟩
  have h2 := not_lt.1 fun h =>
    hadj _ (hmem (-1) (by norm_num)) ⟨h, lt_of_lt_of_le (by push_cast; linarith) (hkl.trans hxr)⟩
  rcases le_or_gt (((⌊x / F.spacing⌋ + 0 : ℤ) : ℝ) * F.spacing) l with h0 | h0
  · push_cast at h0 h1
    linarith
  · have h3 := not_lt.1 fun h => hadj _ (hmem 0 (by norm_num)) ⟨h0, h⟩
    push_cast at h2 h3
    linarith

/-- The positive case of `TauCeti.FloatingPointFormat.abs_sub_le_of_adjacent`. -/
private theorem abs_sub_le_of_adjacent_of_pos {x y : ℝ} (hx : x ∈ F.numbers)
    (hy : y ∈ F.numbers) (hxy : x ≠ y) (hxn : F.minNormal ≤ x)
    (hadj : ∀ z ∈ F.numbers, ¬ (min x y < z ∧ z < max x y)) :
    (F.radix : ℝ) ^ (-(F.precision : ℤ)) * x ≤ |y - x| ∧
      |y - x| ≤ (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) * x := by
  have hx0 := F.minNormal_pos.trans_le hxn
  -- `α` lies strictly between `x` and any `y ≤ 0`
  have hy0 : 0 < y := by
    by_contra! hy0
    have hα : F.spacing < x := F.spacing_lt_minNormal.trans_le hxn
    exact hadj _ F.spacing_mem_numbers ⟨(min_le_right x y).trans_lt
      (hy0.trans_lt F.spacing_pos), hα.trans_le (le_max_left x y)⟩
  have hqx : F.quantum x ≤ (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) * x := by
    simpa only [abs_of_pos hx0] using quantum_le_mul_abs (x := x) (by rwa [abs_of_pos hx0])
  -- multiplying `x ≤ β ^ p * q` by `β ^ (-p)` gives the lower bound
  have hlow {q : ℝ} (hq : x ≤ (F.radix : ℝ) ^ F.precision * q) :
      (F.radix : ℝ) ^ (-(F.precision : ℤ)) * x ≤ q := by
    rw [zpow_neg, zpow_natCast, inv_mul_le_iff₀ (pow_pos F.radix_pos _)]
    exact hq
  rcases lt_or_gt_of_ne hxy with h | h
  · have hb := eq_add_quantum_of_adjacent hx hy hx0 h
      (by simpa only [min_eq_left h.le, max_eq_right h.le] using hadj)
    rw [hb, add_sub_cancel_left, abs_of_pos (F.quantum_pos x)]
    refine ⟨hlow ?_, hqx⟩
    simpa only [abs_of_pos hx0] using (F.abs_lt_radix_pow_mul_quantum x).le
  · have hb := eq_add_quantum_of_adjacent hy hx hy0 h
      (by simpa only [min_eq_right h.le, max_eq_left h.le] using hadj)
    have hyx : y - x = -F.quantum y := by rw [hb]; ring
    rw [hyx, abs_neg, abs_of_pos (F.quantum_pos y)]
    refine ⟨hlow ?_, (quantum_mono hy0.ne' ?_).trans hqx⟩
    · -- `x = (M + 1) quantum y` with `M + 1 ≤ β ^ p`
      calc x = ((F.integralSignificand y : ℝ) + 1) * F.quantum y := by
            rw [hb, add_mul, one_mul, F.integralSignificand_mul_quantum hy]
        _ ≤ (F.radix : ℝ) ^ F.precision * F.quantum y :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast F.integralSignificand_add_one_le y)
              (F.quantum_pos y).le
    · rw [abs_of_pos hy0, abs_of_pos hx0]
      exact h.le

/-- **Relative spacing of normal numbers.** Adjacent numbers `x ≠ y` with `x` normal satisfy
`β ^ (-p) |x| ≤ |y - x| ≤ β ^ (1 - p) |x|`. The neighbour `y` need not be normal: a subnormal
neighbour of a normal `x` is `x ∓ spacing` with `|x| = minNormal`. -/
theorem abs_sub_le_of_adjacent {x y : ℝ} (hx : x ∈ F.numbers) (hy : y ∈ F.numbers) (hxy : x ≠ y)
    (hxn : F.minNormal ≤ |x|) (hadj : ∀ z ∈ F.numbers, ¬ (min x y < z ∧ z < max x y)) :
    (F.radix : ℝ) ^ (-(F.precision : ℤ)) * |x| ≤ |y - x| ∧
      |y - x| ≤ (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) * |x| := by
  rcases le_or_gt 0 x with hx' | hx'
  · rw [abs_of_nonneg hx'] at hxn ⊢
    exact abs_sub_le_of_adjacent_of_pos hx hy hxy hxn hadj
  · rw [abs_of_neg hx'] at hxn ⊢
    have h := abs_sub_le_of_adjacent_of_pos (F.neg_mem_numbers_iff.2 hx)
      (F.neg_mem_numbers_iff.2 hy) (neg_injective.ne hxy) hxn fun z hz hzb =>
        hadj (-z) (F.neg_mem_numbers_iff.2 hz) (by
          rw [min_neg_neg, max_neg_neg] at hzb
          exact ⟨by linarith [hzb.2], by linarith [hzb.1]⟩)
    rwa [neg_sub_neg, abs_sub_comm] at h

/-- **The gap on the normal range.** Let `l < r` be adjacent numbers and `l < x < r` for a real
`x` of normal magnitude. Then the smaller of `|l|` and `|r|` is at least `β ^ emin`, its sum with
the smaller of `x - l` and `r - x` is at most `|x|`, and `r - l` is at most `β ^ (1 - p)` times
it. -/
theorem sub_le_mul_min_abs_of_adjacent {l r x : ℝ} (hl : l ∈ F.numbers) (hr : r ∈ F.numbers)
    (hlx : l < x) (hxr : x < r) (hx : F.minNormal ≤ |x|)
    (hadj : ∀ z ∈ F.numbers, ¬ (l < z ∧ z < r)) :
    F.minNormal ≤ min |l| |r| ∧ min |l| |r| + min (x - l) (r - x) ≤ |x| ∧
      r - l ≤ (F.radix : ℝ) ^ (1 - (F.precision : ℤ)) * min |l| |r| := by
  have hlr : l < r := hlx.trans hxr
  rcases le_or_gt 0 x with h0 | h0
  · -- `β ^ emin` is not strictly between `l` and `r`, so `β ^ emin ≤ l`
    rw [abs_of_nonneg h0] at hx ⊢
    have hml : F.minNormal ≤ l := not_lt.1 fun h =>
      hadj _ F.minNormal_mem_numbers ⟨h, hx.trans_lt hxr⟩
    have hl0 : 0 < l := F.minNormal_pos.trans_le hml
    have h := (abs_sub_le_of_adjacent hl hr hlr.ne (by rwa [abs_of_pos hl0])
      (by simpa only [min_eq_left hlr.le, max_eq_right hlr.le] using hadj)).2
    rw [abs_of_pos (sub_pos.2 hlr), abs_of_pos hl0] at h
    rw [abs_of_pos hl0, abs_of_pos (hl0.trans hlr), min_eq_left hlr.le]
    exact ⟨hml, by linarith [min_le_left (x - l) (r - x)], h⟩
  · -- `-β ^ emin` is not strictly between `l` and `r`, so `r ≤ -β ^ emin`
    rw [abs_of_neg h0] at hx ⊢
    have hmr : r ≤ -F.minNormal := not_lt.1 fun h =>
      hadj _ (F.neg_mem_numbers_iff.2 F.minNormal_mem_numbers) ⟨by linarith, h⟩
    have hr0 : r < 0 := by linarith [F.minNormal_pos]
    have h := (abs_sub_le_of_adjacent hr hl hlr.ne' (by rw [abs_of_neg hr0]; linarith)
      (by simpa only [min_eq_right hlr.le, max_eq_left hlr.le] using hadj)).2
    rw [abs_of_neg (sub_neg.2 hlr), abs_of_neg hr0] at h
    rw [abs_of_neg hr0, abs_of_neg (hlr.trans hr0), min_eq_right (by linarith)]
    exact ⟨by linarith, by linarith [min_le_right (x - l) (r - x)], by linarith⟩

/-- The canonical exponent of a nonzero number of the format is at most `emax`. -/
theorem exponent_le_emax {x : ℝ} (hx : x ∈ F.numbers) (h0 : x ≠ 0) : F.exponent x ≤ F.emax :=
  (F.valid_iff.1 (F.valid_integralSignificand hx h0)).2.2

/-- `β ^ p` times the quantum of `x` is the radix power `β ^ (exponent x + 1)`. -/
theorem radix_pow_mul_quantum (x : ℝ) :
    (F.radix : ℝ) ^ F.precision * F.quantum x = (F.radix : ℝ) ^ (F.exponent x + 1) := by
  rw [F.quantum_def, ← zpow_natCast, ← zpow_add₀ F.radix_pos.ne']
  congr 1
  ring

/-- Every radix power `β ^ e` with `emin ≤ e ≤ emax` is a number of the format. -/
theorem zpow_mem_numbers {e : ℤ} (he : F.emin ≤ e) (he' : e ≤ F.emax) :
    (F.radix : ℝ) ^ e ∈ F.numbers := by
  have hp : F.precision - 1 < F.precision := by have := F.two_le_precision; omega
  refine F.mem_numbers_iff.2 ⟨(F.radix : ℤ) ^ (F.precision - 1), e, F.valid_iff.2 ⟨?_, he, he'⟩, ?_⟩
  · rw [abs_of_nonneg (pow_nonneg (by positivity) _)]
    exact pow_lt_pow_right₀ (by exact_mod_cast F.one_lt_radix) hp
  · rw [value_def, Int.cast_pow, Int.cast_natCast, ← zpow_natCast, ← zpow_add₀ F.radix_pos.ne']
    congr 1
    have := F.two_le_precision
    omega

/-- An integral multiple `N * quantum y` with `|N| < β ^ p`, that is of magnitude less than
`β ^ p * quantum y`, is a number of the format, provided that `exponent y ≤ emax` (which holds
for every nonzero number `y`). -/
theorem mem_numbers_of_eq_intCast_mul_quantum {x y : ℝ} (hy : F.exponent y ≤ F.emax) {N : ℤ}
    (hxN : x = N * F.quantum y) (hxy : |x| < (F.radix : ℝ) ^ F.precision * F.quantum y) :
    x ∈ F.numbers := by
  have hN : |N| < (F.radix : ℤ) ^ F.precision := by
    rw [hxN, abs_mul, abs_of_pos (F.quantum_pos y)] at hxy
    exact_mod_cast lt_of_mul_lt_mul_right hxy (F.quantum_pos y).le
  rw [hxN, ← value_exponent]
  exact F.value_mem_numbers (F.valid_iff.2 ⟨hN, F.emin_le_exponent y, hy⟩)

/-- An integral multiple of the quantum of a number `y` that is no larger than `y` in magnitude
is a number of the format. -/
theorem mem_numbers_of_eq_intCast_mul_quantum_of_abs_le {x y : ℝ} (hy : y ∈ F.numbers) {N : ℤ}
    (hxN : x = N * F.quantum y) (hxy : |x| ≤ |y|) : x ∈ F.numbers := by
  obtain rfl | hy0 := eq_or_ne y 0
  · rw [abs_nonpos_iff.1 (hxy.trans_eq abs_zero)]
    exact F.zero_mem_numbers
  exact mem_numbers_of_eq_intCast_mul_quantum (exponent_le_emax hy hy0) hxN
    (hxy.trans_lt (F.abs_lt_radix_pow_mul_quantum y))

/-- An integral multiple `N * quantum y` with `|N| ≤ β ^ p` is a number of the format when
`exponent y < emax`: for `|N| = β ^ p` it is `± β ^ (exponent y + 1)`, represented with the
next exponent. -/
theorem mem_numbers_of_eq_intCast_mul_quantum_of_abs_le_radix_pow {x y : ℝ}
    (hy : F.exponent y < F.emax) {N : ℤ} (hxN : x = N * F.quantum y)
    (hN : |N| ≤ (F.radix : ℤ) ^ F.precision) : x ∈ F.numbers := by
  rcases hN.lt_or_eq with hN | hN
  · refine mem_numbers_of_eq_intCast_mul_quantum hy.le hxN ?_
    rw [hxN, abs_mul, abs_of_pos (F.quantum_pos y), ← Int.cast_abs]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hN) (F.quantum_pos y)
  have hP := F.zpow_mem_numbers (e := F.exponent y + 1) (by linarith [F.emin_le_exponent y])
    (by omega)
  rw [← radix_pow_mul_quantum] at hP
  rcases abs_eq (pow_nonneg (Int.natCast_nonneg _) _) |>.1 hN with rfl | rfl
  · simpa only [hxN, Int.cast_pow, Int.cast_natCast] using hP
  · simpa only [hxN, Int.cast_neg, Int.cast_pow, Int.cast_natCast, neg_mul,
      neg_mem_numbers_iff] using hP

/-- A number `x` of the format satisfies `|x| ≤ (β ^ p - 1) * quantum x`. -/
theorem abs_le_radix_pow_sub_one_mul_quantum {x : ℝ} (hx : x ∈ F.numbers) :
    |x| ≤ ((F.radix : ℝ) ^ F.precision - 1) * F.quantum x := by
  have hlt := F.abs_lt_radix_pow_mul_quantum x
  have hM := F.integralSignificand_mul_quantum hx
  set q := F.quantum x with hq
  have hq0 : 0 < q := F.quantum_pos x
  rw [← hM, abs_mul, abs_of_pos hq0] at hlt ⊢
  have hM' : |F.integralSignificand x| < (F.radix : ℤ) ^ F.precision := by
    rw [← Int.cast_lt (R := ℝ), Int.cast_abs]
    exact_mod_cast lt_of_mul_lt_mul_right hlt hq0.le
  have hM'' : (|F.integralSignificand x| : ℝ) ≤ (F.radix : ℝ) ^ F.precision - 1 := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.le_sub_one_of_lt hM'
  exact mul_le_mul_of_nonneg_right hM'' hq0.le

end FloatingPointFormat

end TauCeti
