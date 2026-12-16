/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.Fischer
public import TauCeti.Analysis.SpecialFunctions.Zonal.Harmonic

/-!
# Zonal harmonics and the Fischer pairing

On harmonic homogeneous polynomials, a zonal harmonic represents evaluation at its
axis up to a constant. For `n ≥ 2` the matrix of zonal polynomial values on the unit sphere
is a positive multiple of a Gram matrix. In particular, summing its entries gives the
positivity inequality used in the linear programming bound for spherical codes
(Cohn, *Packing, coding, and ground states*, Lecture 4, §5).
-/

public section

open MvPolynomial Finset
open scoped InnerProductSpace

namespace TauCeti

variable {n k : ℕ}

/-- The Fischer pairing with a zonal harmonic on the degree-`k` harmonic subspace
is evaluation at its axis, scaled by `k!` times the degree-`k` coefficient of the zonal
polynomial. -/
theorem fischerRe_zonalHarmonic {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ harmonicSubmodule (Fin n) ℝ k) (x : EuclideanSpace ℝ (Fin n)) :
    fischerRe (zonalHarmonic n k x) p =
      (zonalPolynomial n k).coeff k * k.factorial * eval (fun i ↦ x i) p := by
  obtain ⟨hdeg, hΔ⟩ := mem_harmonicSubmodule_iff.mp hp
  rw [zonalHarmonic_def, map_sum, LinearMap.sum_apply, sum_eq_single_of_mem k (by simp)]
  · simp [← smul_eq_C_mul, hdeg.fischerRe_linearForm_pow, mul_assoc]
  intro j hj hjk
  split_ifs with he
  · obtain ⟨a, ha⟩ := he
    have hj' := mem_range.mp hj
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (k - j) / 2 ≠ 0)
    rw [hb, pow_succ, ← mul_assoc, mul_comm _ (normSq _ _), fischerRe_normSq_mul_left, hΔ,
      map_zero]
  · simp

/-- The sum of a normalized zonal polynomial over ordered pairs of unit vectors
is nonnegative, in every degree. For `n ≥ 2` this is the usual zonal polynomial
inequality. In dimension one the defining sum reduces to the constant `1`. -/
theorem sum_sum_zonalPolynomial_nonneg (k : ℕ)
    {C : Finset (EuclideanSpace ℝ (Fin n))} (hC : ∀ x ∈ C, ‖x‖ = 1) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, (zonalPolynomial n k).eval ⟪x, y⟫_ℝ := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · simp
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n
    · have h := hC z hz
      simp [Subsingleton.elim z 0] at h
    · have hone : zonalPolynomial 1 k = 1 := by
        simp [zonalPolynomial_def, sum_range_succ', ascPochhammer_eval_zero]
      simp only [hone, Polynomial.eval_one]
      exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ zero_le_one
  have hpair (x) (hx : x ∈ C) (y) (hy : y ∈ C) :
      fischerRe (zonalHarmonic n k y) (zonalHarmonic n k x) =
        (zonalPolynomial n k).coeff k * k.factorial * (zonalPolynomial n k).eval ⟪x, y⟫_ℝ := by
    rw [fischerRe_zonalHarmonic (zonalHarmonic_mem_harmonicSubmodule hn k (hC x hx)),
      eval_zonalHarmonic hn k x (hC y hy)]
  have hpos : 0 < (zonalPolynomial n k).coeff k * k.factorial := by
    have he := hpair z hz z hz
    rw [real_inner_self_eq_norm_sq, hC z hz, one_pow, zonalPolynomial_eval_one, mul_one] at he
    rw [← he]
    refine lt_of_le_of_ne (fischerRe_self_nonneg _) (Ne.symm ?_)
    intro h
    have := eval_zonalHarmonic_self hn k (hC z hz)
    simp [fischerRe_self_eq_zero.mp h] at this
  apply nonneg_of_mul_nonneg_right _ hpos
  refine (fischerRe_self_nonneg (∑ x ∈ C, zonalHarmonic n k x)).trans_eq ?_
  simp only [map_sum, LinearMap.sum_apply, mul_sum]
  exact sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ hpair x hx y hy

/-- If the positive-degree zonal coefficients are nonnegative, the degree-zero term
bounds the sum of polynomial values over ordered pairs of unit vectors from below. -/
theorem le_sum_sum_eval_of_zonalPolynomial {d : ℕ} {c : ℕ → ℝ} {h : Polynomial ℝ}
    {S : Finset (EuclideanSpace ℝ (Fin n))} (hS : ∀ x ∈ S, ‖x‖ = 1)
    (hh : h = ∑ k ∈ range (d + 1), Polynomial.C (c k) * zonalPolynomial n k)
    (hc : ∀ k, 0 < k → k ≤ d → 0 ≤ c k) :
    c 0 * (S.card : ℝ) ^ 2 ≤ ∑ x ∈ S, ∑ y ∈ S, h.eval ⟪x, y⟫_ℝ := by
  have he (t : ℝ) : h.eval t =
      ∑ k ∈ range (d + 1), c k * (zonalPolynomial n k).eval t := by
    simp [hh, Polynomial.eval_finsetSum]
  simp_rw [he]
  rw [sum_comm_cycle]
  simp only [← mul_sum]
  rw [sum_range_succ']
  refine le_add_of_nonneg_of_le (sum_nonneg fun k hk ↦ ?_) ?_
  · exact mul_nonneg (hc _ (Nat.succ_pos k) (mem_range.mp hk))
      (sum_sum_zonalPolynomial_nonneg _ hS)
  · simp [sq]

end TauCeti
