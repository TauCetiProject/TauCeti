/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Circle
-- Proof-only: the coefficients of `p(-X)`, `conj z * z = 1` on the circle and the values of
-- conjugate reflections there.
import TauCeti.Algebra.Polynomial.Comp.NegX
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Polynomial.Circle

/-!
# Autocorrelations of the coefficients of a polynomial

For a complex polynomial `p`, the squared modulus `‖p z‖ ^ 2` on the unit circle is the
trigonometric polynomial whose coefficients are the autocorrelations `∑ i, conj (p_i) * p_{i + j}`
of the coefficients of `p`. This file reads them off as the coefficients of the product of `p` and
its conjugate reflection, and characterizes the polynomials whose autocorrelations at the nonzero
even shifts vanish: they are those for which `‖p z‖ ^ 2 + ‖p (-z)‖ ^ 2` is constant on the circle.
In signal processing these are the conjugate quadrature filters; the refinement masks of
orthonormal wavelets are of this kind.

## Main statements

* `Polynomial.coeff_reflect_map_conj_mul`: the coefficients of `reflect d (p.map conj) * p` at and
  above `d` are the autocorrelations of the coefficients of `p`.
* `Polynomial.forall_norm_eval_sq_add_norm_eval_neg_sq_eq_iff`:
  `‖p z‖ ^ 2 + ‖p (-z)‖ ^ 2 = 2 * c` on the circle if and only if
  `∑ i, conj (p_i) * p_{i + 2 * k}` is `c` for `k = 0` and `0` for `k ≥ 1`.

## References

* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its Applications
  32, North-Holland, 2003, §2.6.
-/

public section

open ComplexConjugate

namespace Polynomial

/-- For a complex polynomial `p` of degree at most `d`, the coefficient of `X ^ (d + j)` in the
product of the conjugate reflection `reflect d (p.map conj)` and `p` is the autocorrelation
`∑ i, conj (p_i) * p_{i + j}` of the coefficients of `p`. -/
theorem coeff_reflect_map_conj_mul {p : ℂ[X]} {d : ℕ} (hp : p.natDegree ≤ d) (j : ℕ) :
    (reflect d (p.map (starRingEnd ℂ)) * p).coeff (d + j) =
      ∑ i ∈ Finset.range (d + 1), conj (p.coeff i) * p.coeff (i + j) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun a b ↦
    (reflect d (p.map (starRingEnd ℂ))).coeff a * p.coeff b]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ (d + j).succ)) fun i _ hi ↦ ?_,
    ← Finset.sum_range_reflect]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi := Finset.mem_range.1 hi
    rw [coeff_reflect, coeff_map, revAt_le (by omega)]
    congr 3 <;> omega
  · have hi : d < i := by simpa using hi
    rw [coeff_eq_zero_of_natDegree_lt, zero_mul]
    exact (natDegree_reflect_le.trans (max_le le_rfl (by rwa [natDegree_map]))).trans_lt hi

/-- For odd `d` and a complex polynomial `p` of degree at most `d`, the sum
`‖p z‖ ^ 2 + ‖p (-z)‖ ^ 2` is constant on the circle if and only if the odd part of
`reflect d (p.map conj) * p` is a multiple of `X ^ d`. -/
private lemma forall_norm_eval_sq_add_norm_eval_neg_sq_eq_iff_sub_comp {p : ℂ[X]} {d : ℕ}
    (hd : Odd d) (hp : p.natDegree ≤ d) (c : ℝ) :
    (∀ z : Circle, ‖p.eval (z : ℂ)‖ ^ 2 + ‖p.eval (-(z : ℂ))‖ ^ 2 = 2 * c) ↔
      reflect d (p.map (starRingEnd ℂ)) * p - (reflect d (p.map (starRingEnd ℂ)) * p).comp (-X) =
        C (2 * c : ℂ) * X ^ d := by
  rw [mul_comm (reflect d _)]
  have hK (z : Circle) : (p * reflect d (p.map (starRingEnd ℂ)) -
      (p * reflect d (p.map (starRingEnd ℂ))).comp (-X)).eval (z : ℂ) =
      (z : ℂ) ^ d * ((‖p.eval (z : ℂ)‖ ^ 2 + ‖p.eval (-(z : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
    have h := eval_mul_reflect_map_conj_circle hp (-z)
    rw [Circle.coe_neg, hd.neg_pow] at h
    rw [eval_sub, eval_comp, eval_neg, eval_X, h, eval_mul_reflect_map_conj_circle hp]
    push_cast
    ring
  refine ⟨fun h ↦ funext_on_circle fun z ↦ ?_, fun h z ↦ ?_⟩
  · rw [hK, h]
    simp [mul_comm]
  · have := hK z
    rw [h, eval_C_mul, eval_pow, eval_X, mul_comm] at this
    exact_mod_cast (mul_left_cancel₀ (pow_ne_zero d (Circle.coe_ne_zero z)) this).symm

/-- For odd `d` and a complex polynomial `G` that is equal to its conjugate reflection of index
`2 * d`, the odd part of `G` is `c * X ^ d` if and only if the coefficients of `G` of index
`d + 2 * k` are `c` for `k = 0` and `0` for `k ≥ 1`. -/
private lemma sub_comp_neg_X_eq_iff_coeff {G : ℂ[X]} {d : ℕ} (hd : Odd d)
    (hG : reflect (2 * d) (G.map (starRingEnd ℂ)) = G) (c : ℂ) :
    G - G.comp (-X) = C (2 * c) * X ^ d ↔
      ∀ k : ℕ, G.coeff (d + 2 * k) = if k = 0 then c else 0 := by
  constructor
  · intro h k
    have := congrArg (fun q : ℂ[X] ↦ q.coeff (d + 2 * k)) h
    simp only [coeff_sub, coeff_comp_neg_X, (hd.add_even (even_two_mul k)).neg_one_pow,
      coeff_C_mul, coeff_X_pow, Nat.add_eq_left, mul_eq_zero, two_ne_zero, false_or] at this
    split_ifs at this ⊢ <;> linear_combination this / 2
  · intro h
    ext m
    simp only [coeff_sub, coeff_comp_neg_X, coeff_C_mul, coeff_X_pow]
    rcases Nat.even_or_odd m with hm | hm
    · rw [hm.neg_one_pow, ite_eq_right (by rintro rfl; exact Nat.not_even_iff_odd.2 hd hm)]
      ring
    rw [hm.neg_one_pow]
    rcases le_or_gt d m with hdm | hdm
    · obtain ⟨k, rfl⟩ : ∃ k, m = d + 2 * k := ⟨(m - d) / 2, by grind⟩
      rw [h k]
      split_ifs <;> first | omega | ring
    · -- below the middle, use the symmetry of the coefficients of `G`
      obtain ⟨k, hk⟩ : ∃ k, 2 * d - m = d + 2 * k := ⟨(d - m) / 2, by grind⟩
      have hG0 : G.coeff m = 0 := by
        have := coeff_sub_eq_conj_coeff_of_reflect_map_conj_eq hG (show m ≤ 2 * d by omega)
        rwa [hk, h k, ite_eq_right (by omega), eq_comm, _root_.map_eq_zero] at this
      rw [hG0, ite_eq_right hdm.ne]
      ring

/-- **Conjugate quadrature filters.** For a complex polynomial `p` of degree less than `n`, the sum
`‖p z‖ ^ 2 + ‖p (-z)‖ ^ 2` has the constant value `2 * c` on the unit circle if and only if the
autocorrelations `∑ i, conj (p_i) * p_{i + 2 * k}` at the even shifts are `c` for `k = 0` and `0`
for `k ≥ 1`. -/
theorem forall_norm_eval_sq_add_norm_eval_neg_sq_eq_iff {p : ℂ[X]} {n : ℕ}
    (hp : p.natDegree < n) (c : ℝ) :
    (∀ z : Circle, ‖p.eval (z : ℂ)‖ ^ 2 + ‖p.eval (-(z : ℂ))‖ ^ 2 = 2 * c) ↔
      ∀ k : ℕ, ∑ i ∈ Finset.range n, conj (p.coeff i) * p.coeff (i + 2 * k) =
        if k = 0 then (c : ℂ) else 0 := by
  have hd : Odd (2 * n + 1) := odd_two_mul_add_one n
  have hpd : p.natDegree ≤ 2 * n + 1 := by omega
  rw [forall_norm_eval_sq_add_norm_eval_neg_sq_eq_iff_sub_comp hd hpd,
    sub_comp_neg_X_eq_iff_coeff hd]
  · refine forall_congr' fun k ↦ ?_
    rw [coeff_reflect_map_conj_mul hpd, Finset.sum_subset
      (Finset.range_mono (by omega : n ≤ 2 * n + 1 + 1))]
    intro i _ hi
    rw [coeff_eq_zero_of_natDegree_lt (hp.trans_le (by simpa using hi)), map_zero, zero_mul]
  · refine reflect_map_conj_eq_of_forall_im_eq_zero fun z ↦ ?_
    rw [mul_comm (reflect _ _), eval_mul_reflect_map_conj_circle hpd, ← mul_assoc, ← mul_pow,
      Circle.conj_coe_mul_self, one_pow, one_mul, Complex.ofReal_im]

end Polynomial
