/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.AAcceptable
public import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Basic
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Contiguous

/-!
# A-acceptable Padé approximants of the exponential

Let `p_km / q_km` be the `[k/m]` Padé approximant of `eᶻ`, with numerator of degree `k` and
denominator of degree `m`. This file proves that it is A-acceptable, that is, without poles and
bounded by `1` in modulus on the closed left half-plane, for `k ≤ m ≤ k + 2`, and that it is not
A-acceptable for `m < k`. (It is not A-acceptable for `m > k + 2` either; that is not proved here.)

As `q_km(z) = p_mk(-z)`, both parts of A-acceptability are statements about the numerators on the
closed right half-plane: `p_mk` has no zero there, and `‖p_km‖ ≤ ‖p_mk‖` there.

## Main results

* `TauCeti.eval_padeNum_ne_zero_of_re_nonneg`: `p_km` has no zero with `Re z ≥ 0` if `k ≤ m + 2`.
* `TauCeti.eval_padeDen_ne_zero_of_re_nonpos`: `q_km` has no zero with `Re z ≤ 0` if `m ≤ k + 2`.
* `TauCeti.norm_eval_padeNum_le_norm_eval_padeNum_swap`: `‖p_km(z)‖ ≤ ‖p_mk(z)‖` for `Re z ≥ 0`
  and `k ≤ m ≤ k + 2`.
* `TauCeti.isAAcceptable_padeNum_padeDen`: A-acceptability for `k ≤ m ≤ k + 2`.
* `TauCeti.not_isAAcceptable_padeNum_padeDen_of_lt`: its failure for `m < k`.

## Implementation notes

The usual proof is by order stars, or by the order condition and the signs of the coefficients of
the denominator. Here the three-term recurrence on a descending diagonal of the Padé table gives,
for `w_k = p_{k+1,m+1}(z) / (z p_{k,m}(z))` with `m - k` fixed,

`w_{k+1} = 1 / z + e + a / w_k` with `e ≥ 0` and `a > 0` if `k ≤ m`,

so that `Re w_k > 0` for all `k` when `Re z ≥ 0` and `z ≠ 0`. The entries next to the main diagonal
are expressed through the diagonal ones by the contiguous relations.

## References

* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II. Stiff and
  Differential-Algebraic Problems*, 2nd ed., Springer, 1996, Theorem IV.4.12, p. 58.
-/

public section

open Complex ComplexConjugate Polynomial

namespace TauCeti

/-- The numerators have real coefficients: `p_km(conj z) = conj p_km(z)`. -/
theorem eval_padeNum_conj (k m : ℕ) (z : ℂ) :
    (padeNum k m).eval (conj z) = conj ((padeNum k m).eval z) := by
  simp [padeNum_def, eval_finsetSum]

/-- For `k ≤ m`, at a point `z ≠ 0` of the closed right half-plane, `p_{k,m}` does not vanish and
`p_{k+1,m+1}(z) / (z p_{k,m}(z))` has positive real part. -/
private theorem eval_padeNum_ne_zero_and_re_div_pos {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
    ∀ {k m : ℕ}, k ≤ m → (padeNum k m).eval z ≠ 0 ∧
      0 < ((padeNum (k + 1) (m + 1)).eval z / (z * (padeNum k m).eval z)).re
  | 0, m, _ => by
    have h0 (m : ℕ) : (padeNum 0 m).eval z = 1 := by
      simp [padeNum_def, Nat.factorial_ne_zero]
    have hm : (m + 1 : ℂ) ≠ 0 := m.cast_add_one_ne_zero
    have hm' : (m + 2 : ℂ) ≠ 0 := by exact_mod_cast (m + 1).succ_ne_zero
    have h : (padeNum (0 + 1) (m + 1)).eval z / (z * (padeNum 0 m).eval z) =
        z⁻¹ + ((1 / (m + 2) : ℝ) : ℂ) := by
      simp only [padeNum_succ_succ, eval_add, eval_mul, eval_C, eval_X, h0, Nat.cast_zero,
        zero_add]
      push_cast
      field_simp
    refine ⟨by simp [h0], ?_⟩
    rw [h, add_re, ofReal_re]
    exact add_pos_of_nonneg_of_pos (inv_re_nonneg.2 hz) (by positivity)
  | k + 1, m, hkm => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hkm)
    have hkm' : k ≤ m := Nat.le_of_succ_le_succ hkm
    obtain ⟨_, hw⟩ := eval_padeNum_ne_zero_and_re_div_pos hz hz0 hkm'
    have h₁ : (padeNum (k + 1) (m + 1)).eval z ≠ 0 := fun h ↦ by simp [h] at hw
    refine ⟨h₁, ?_⟩
    set e : ℝ := (m - k) / ((k + m + 2) * (k + m + 4)) with he
    set a : ℝ := (k + 1) * (m + 1) / ((k + m + 1) * (k + m + 2) ^ 2 * (k + m + 3)) with ha
    have h : (padeNum (k + 1 + 1) (m + 1 + 1)).eval z / (z * (padeNum (k + 1) (m + 1)).eval z) =
        z⁻¹ + e + a * ((padeNum (k + 1) (m + 1)).eval z / (z * (padeNum k m).eval z))⁻¹ := by
      have hrec := congrArg (eval z) (padeNum_add_two_add_two k m)
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one] at hrec
      rw [hrec, he, ha]
      push_cast
      field_simp
    have he0 : 0 ≤ e := div_nonneg (sub_nonneg.2 (by exact_mod_cast hkm')) (by positivity)
    have ha0 : 0 < a := by positivity
    rw [h, add_re, add_re, ofReal_re, re_ofReal_mul]
    have := inv_re_nonneg.2 hz
    have := mul_pos ha0 (inv_re_pos.2 hw)
    linarith

/-- `p_{m+1,m}` and `p_{m,m+1}` through the diagonal entries. -/
private theorem eval_padeNum_succ_self_and_self_succ (m : ℕ) (z : ℂ) :
    (padeNum (m + 1) m).eval z = (padeNum (m + 1) (m + 1)).eval z +
        ((1 / (2 * (2 * m + 1)) : ℝ) : ℂ) * (z * (padeNum m m).eval z) ∧
      (padeNum m (m + 1)).eval z = (padeNum (m + 1) (m + 1)).eval z -
        ((1 / (2 * (2 * m + 1)) : ℝ) : ℂ) * (z * (padeNum m m).eval z) := by
  have hm : (m + 1 : ℂ) ≠ 0 := m.cast_add_one_ne_zero
  have : (2 * m + 1 : ℂ) ≠ 0 := by exact_mod_cast (2 * m).succ_ne_zero
  have hc : ((m + 1) / ((m + m + 1) * (m + m + 2)) : ℂ) = 1 / (2 * (2 * m + 1)) := by
    rw [show (m + m + 1 : ℂ) = 2 * m + 1 by ring, show (m + m + 2 : ℂ) = 2 * (m + 1) by ring]
    field_simp
  have h₁ := congrArg (eval z) (padeNum_succ_succ m m)
  have h₂ := congrArg (eval z) (padeNum_succ_succ_eq_sub m m)
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, hc] at h₁ h₂
  push_cast
  exact ⟨by rw [h₂]; ring, by rw [h₁]; ring⟩

/-- `p_{m+2,m}` and `p_{m,m+2}` through entries closer to the diagonal. -/
private theorem eval_padeNum_add_two_self_and_self_add_two (m : ℕ) (z : ℂ) :
    (padeNum (m + 2) m).eval z = (padeNum (m + 1) (m + 1)).eval z +
        ((1 / (2 * m + 2) : ℝ) : ℂ) * (z * (padeNum (m + 1) m).eval z) ∧
      (padeNum m (m + 2)).eval z = (padeNum (m + 1) (m + 1)).eval z -
        ((1 / (2 * m + 2) : ℝ) : ℂ) * (z * (padeNum m (m + 1)).eval z) := by
  have h₁ := congrArg (eval z) (padeNum_succ_left (m + 1) m)
  have h₂ := congrArg (eval z) (padeNum_succ_left m (m + 1))
  simp only [eval_add, eval_mul, eval_C, eval_X, Nat.cast_add, Nat.cast_one,
    show (m + 1 + m + 1 : ℂ) = 2 * m + 2 by ring, show (m + (m + 1) + 1 : ℂ) = 2 * m + 2 by ring]
    at h₁ h₂
  push_cast
  exact ⟨h₁, by rw [h₂]; ring⟩

/-- **The numerator `p_km` has no zero in the closed right half-plane** if `k ≤ m + 2`. -/
theorem eval_padeNum_ne_zero_of_re_nonneg {k m : ℕ} (hkm : k ≤ m + 2) {z : ℂ} (hz : 0 ≤ z.re) :
    (padeNum k m).eval z ≠ 0 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  rcases le_or_gt k m with h | h
  · exact (eval_padeNum_ne_zero_and_re_div_pos hz hz0 h).1
  obtain ⟨ht, hw⟩ := eval_padeNum_ne_zero_and_re_div_pos hz hz0 (le_refl m)
  set w := (padeNum (m + 1) (m + 1)).eval z / (z * (padeNum m m).eval z)
  have hT : (padeNum (m + 1) (m + 1)).eval z = w * (z * (padeNum m m).eval z) :=
    (div_mul_cancel₀ _ (mul_ne_zero hz0 ht)).symm
  have h₁ := (eval_padeNum_succ_self_and_self_succ m z).1
  have h₂ := (eval_padeNum_add_two_self_and_self_add_two m z).1
  set b : ℝ := 1 / (2 * (2 * m + 1))
  have hb : 0 < b := by positivity
  rw [hT, ← add_mul] at h₁
  obtain rfl | rfl : k = m + 1 ∨ k = m + 2 := by omega
  · rw [h₁]
    refine mul_ne_zero (ne_zero_of_re_pos ?_) (mul_ne_zero hz0 ht)
    rw [add_re, ofReal_re]
    exact add_pos hw hb
  · set c : ℝ := 1 / (2 * m + 2)
    have hc : 0 < c := by positivity
    have hv : 0 < (z⁻¹ + c).re := by
      rw [add_re, ofReal_re]
      exact add_pos_of_nonneg_of_pos (inv_re_nonneg.2 hz) hc
    have hv0 : z⁻¹ + c ≠ 0 := ne_zero_of_re_pos hv
    have h₃ : (padeNum (m + 2) m).eval z = (w + ((c * b : ℝ) : ℂ) * (z⁻¹ + c)⁻¹) *
        ((z⁻¹ + c) * (z * (z * (padeNum m m).eval z))) := by
      rw [h₂, h₁, hT]
      push_cast
      linear_combination -(w * z * (padeNum m m).eval z) * mul_inv_cancel₀ hz0 -
        c * b * (z * (z * (padeNum m m).eval z)) * inv_mul_cancel₀ hv0
    rw [h₃]
    refine mul_ne_zero (ne_zero_of_re_pos ?_)
      (mul_ne_zero hv0 (mul_ne_zero hz0 (mul_ne_zero hz0 ht)))
    rw [add_re, re_ofReal_mul]
    exact add_pos hw (mul_pos (mul_pos hc hb) (inv_re_pos.2 hv))

/-- **The denominator `q_km` has no zero in the closed left half-plane** if `m ≤ k + 2`. -/
theorem eval_padeDen_ne_zero_of_re_nonpos {k m : ℕ} (hmk : m ≤ k + 2) {z : ℂ} (hz : z.re ≤ 0) :
    (padeDen k m).eval z ≠ 0 := by
  rw [padeDen_eq_padeNum_comp_neg_X, eval_comp, eval_neg, eval_X]
  exact eval_padeNum_ne_zero_of_re_nonneg hmk (by simpa using hz)

/-- In the closed right half-plane, `‖p_km(z)‖ ≤ ‖p_mk(z)‖` if `k ≤ m ≤ k + 2`. -/
theorem norm_eval_padeNum_le_norm_eval_padeNum_swap {k m : ℕ} (hkm : k ≤ m) (hmk : m ≤ k + 2)
    {z : ℂ} (hz : 0 ≤ z.re) : ‖(padeNum k m).eval z‖ ≤ ‖(padeNum m k).eval z‖ := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  have key {u : ℂ} {r : ℝ} (hu : 0 ≤ u.re) (hr : 0 ≤ r) : ‖u - r‖ ≤ ‖u + r‖ :=
    norm_le_norm_of_im_eq_of_abs_re_le _ (by simp) <| by
      rw [sub_re, add_re, ofReal_re]
      exact abs_le_abs (by linarith) (by linarith)
  obtain ⟨ht, hw⟩ := eval_padeNum_ne_zero_and_re_div_pos hz hz0 (le_refl k)
  have hT0 : (padeNum (k + 1) (k + 1)).eval z ≠ 0 :=
    eval_padeNum_ne_zero_of_re_nonneg (by omega) hz
  obtain ⟨h₁, h₂⟩ := eval_padeNum_succ_self_and_self_succ k z
  obtain ⟨h₃, h₄⟩ := eval_padeNum_add_two_self_and_self_add_two k z
  set T := (padeNum (k + 1) (k + 1)).eval z
  set t := (padeNum k k).eval z
  set b : ℝ := 1 / (2 * (2 * k + 1))
  have hb : 0 ≤ b := by positivity
  obtain rfl | rfl | rfl : m = k ∨ m = k + 1 ∨ m = k + 2 := by omega
  · exact le_rfl
  · have e₁ : T + b * (z * t) = (T / (z * t) + b) * (z * t) := by field_simp
    have e₂ : T - b * (z * t) = (T / (z * t) - b) * (z * t) := by field_simp
    rw [h₁, h₂, e₁, e₂, norm_mul _ (z * t), norm_mul _ (z * t)]
    exact mul_le_mul_of_nonneg_right (key hw.le hb) (norm_nonneg _)
  · set c : ℝ := 1 / (2 * k + 2)
    have hc : 0 ≤ c := by positivity
    have e₁ : T + c * (z * (T + b * (z * t))) =
        (z⁻¹ + ((c * b : ℝ) : ℂ) * (T / (z * t))⁻¹ + c) * (z * T) := by
      push_cast
      field_simp
      ring
    have e₂ : T - c * (z * (T - b * (z * t))) =
        (z⁻¹ + ((c * b : ℝ) : ℂ) * (T / (z * t))⁻¹ - c) * (z * T) := by
      push_cast
      field_simp
      ring
    rw [h₃, h₄, h₁, h₂, e₁, e₂, norm_mul _ (z * T), norm_mul _ (z * T)]
    refine mul_le_mul_of_nonneg_right (key ?_ hc) (norm_nonneg _)
    rw [add_re, re_ofReal_mul]
    exact add_nonneg (inv_re_nonneg.2 hz)
      (mul_nonneg (mul_nonneg hc hb) (inv_re_nonneg.2 hw.le))

/-- **The `[k/m]` Padé approximant of the exponential is A-acceptable for `k ≤ m ≤ k + 2`.** -/
theorem isAAcceptable_padeNum_padeDen {k m : ℕ} (hkm : k ≤ m) (hmk : m ≤ k + 2) :
    IsAAcceptable (padeNum k m) (padeDen k m) := by
  refine isAAcceptable_iff_norm_eval_mul_I_le.2
    ⟨fun z hz ↦ eval_padeDen_ne_zero_of_re_nonpos hmk hz, fun y ↦ ?_⟩
  -- on the imaginary axis `-z = conj z`, so `‖q_km(z)‖ = ‖p_mk(-z)‖ = ‖p_mk(z)‖`
  have hy : -(y * I) = conj (y * I) := by simp
  rw [padeDen_eq_padeNum_comp_neg_X, eval_comp, eval_neg, eval_X, hy, eval_padeNum_conj,
    norm_conj]
  exact norm_eval_padeNum_le_norm_eval_padeNum_swap hkm hmk (by simp)

/-- The `[k/m]` Padé approximant of the exponential is not A-acceptable for `m < k`: it is unbounded
on the closed left half-plane. -/
theorem not_isAAcceptable_padeNum_padeDen_of_lt {k m : ℕ} (hmk : m < k) :
    ¬IsAAcceptable (padeNum k m) (padeDen k m) := fun h ↦ by
  have := h.natDegree_le
  rw [natDegree_padeNum, natDegree_padeDen] at this
  exact this.not_gt hmk

end TauCeti
