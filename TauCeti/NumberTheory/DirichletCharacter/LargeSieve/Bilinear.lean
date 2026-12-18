/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LargeSieve.Basic
import TauCeti.Analysis.Real.Sqrt
import Mathlib.Algebra.Field.GeomSum
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Bilinear large sieve over dyadic bands

For two independently translated intervals, bound the sum of products of absolute character
sums against the *same* primitive character, weighted by the reciprocal totient. The modulus
is `q + 1`, so `q ∈ Ico R Q` represents exactly the moduli in `(R, Q]`. Each band uses
`DirichletCharacter.sum_range_div_totient_mul_sum_isPrimitive_norm_sum_sq_le` twice.

These bounds control large primitive conductors in estimates for convolution discrepancies.
We follow K. S. Kedlaya, *Notes on analytic number theory*, §18.1, proof of Theorem 18.3
after (18.1.2), keeping the contribution of the mixed terms from every band.
-/

public section

open Finset Real

namespace Real

/-- At scales `P = 2^i R` for `0 ≤ i < J`, the sum of `√(H + 8P²) √(K + 8P²) / P` is at most
`9R(2^J − 1) + 3J(√H + √K) + (2/R)(1 − (1/2)^J) √H √K`.
The constant `8` comes from the large sieve with upper cutoff `2P`. -/
theorem sum_range_sqrt_add_mul_sq_mul_sqrt_add_mul_sq_div_le {R : ℝ} (hR : 0 < R)
    (H K : ℝ) (J : ℕ) :
    ∑ i ∈ range J, √(H + 8 * (2 ^ i * R) ^ 2) * √(K + 8 * (2 ^ i * R) ^ 2) /
      (2 ^ i * R) ≤
      9 * R * (2 ^ J - 1) + 3 * J * (√H + √K) +
        2 / R * (1 - (1 / 2) ^ J) * √H * √K := by
  have bound (X P : ℝ) (hP : 0 < P) : √(X + 8 * P ^ 2) ≤ √X + 3 * P := by
    refine (sqrt_add_le_add_sqrt _ _).trans (add_le_add_right ?_ _)
    exact sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg P]⟩
  calc
    _ ≤ ∑ i ∈ range J, (9 * R * 2 ^ i + 3 * (√H + √K) +
          √H * √K / R * (1 / 2) ^ i) := by
      refine sum_le_sum fun i _ ↦ ?_
      have hp : 0 < 2 ^ i * R := by positivity
      refine (div_le_div_of_nonneg_right
        (mul_le_mul (bound H _ hp) (bound K _ hp) (by positivity) (by positivity))
        hp.le).trans_eq ?_
      rw [one_div, inv_pow]
      field_simp
      ring
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      rw [← mul_sum, ← mul_sum]
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1),
        geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      ring

end Real

namespace DirichletCharacter

variable [∀ q, DecidablePred fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive]
  {P R Q : ℕ} (M N : ℤ) (H K : ℕ) (a b : ℤ → ℂ)

/-- For moduli in `(P, 2P]`, the primitive character energy weighted by reciprocal totients
is at most `((H + 8P²) / P) ∑ n ∈ Ico M (M + H), ‖a n‖²`. -/
theorem sum_Ico_two_mul_inv_totient_mul_sum_isPrimitive_norm_sum_sq_le :
    ∑ q ∈ Ico P (2 * P), ((q + 1).totient : ℝ)⁻¹ *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q + 1))).filter (·.IsPrimitive),
          ‖∑ n ∈ Ico M (M + H), a n * χ (n : ZMod (q + 1))‖ ^ 2 ≤
      ((H : ℝ) + 8 * P ^ 2) / P * ∑ n ∈ Ico M (M + H), ‖a n‖ ^ 2 := by
  rcases P.eq_zero_or_pos with rfl | hP
  · simp
  have hp : 0 < (P : ℝ) := by positivity
  have h := sum_range_div_totient_mul_sum_isPrimitive_norm_sum_sq_le (2 * P) M H a
  apply le_of_mul_le_mul_left _ hp
  refine le_trans ?_ (h.trans_eq ?_)
  · rw [mul_sum]
    refine sum_le_sum_of_subset_of_nonneg (s := Ico P (2 * P)) ?_ ?_ |>.trans' ?_
    · exact fun q hq ↦ mem_range.mpr (mem_Ico.mp hq).2
    · intro q _ _
      positivity
    · refine sum_le_sum fun q hq ↦ ?_
      rw [← mul_assoc, ← div_eq_mul_inv]
      have hq' : P ≤ q + 1 := (mem_Ico.mp hq).1.trans (Nat.le_succ _)
      gcongr
  · rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']
    push_cast
    ring

/-- The bilinear large sieve on one band of moduli `(P, 2P]`. -/
theorem sum_Ico_two_mul_inv_totient_mul_sum_isPrimitive_norm_sum_mul_norm_sum_le :
    ∑ q ∈ Ico P (2 * P), ((q + 1).totient : ℝ)⁻¹ *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q + 1))).filter (·.IsPrimitive),
          ‖∑ n ∈ Ico M (M + H), a n * χ (n : ZMod (q + 1))‖ *
          ‖∑ n ∈ Ico N (N + K), b n * χ (n : ZMod (q + 1))‖ ≤
      √((H : ℝ) + 8 * P ^ 2) * √((K : ℝ) + 8 * P ^ 2) / P *
        √(∑ n ∈ Ico M (M + H), ‖a n‖ ^ 2) * √(∑ n ∈ Ico N (N + K), ‖b n‖ ^ 2) := by
  let E (L : ℤ) (D : ℕ) (c : ℤ → ℂ) (q : ℕ) :=
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q + 1))).filter (·.IsPrimitive),
      ‖∑ n ∈ Ico L (L + D), c n * χ (n : ZMod (q + 1))‖ ^ 2
  let w (q : ℕ) := ((q + 1).totient : ℝ)⁻¹
  have hw (q : ℕ) : 0 ≤ w q := by unfold w; positivity
  have cs := Real.sum_sqrt_mul_sqrt_le (Ico P (2 * P))
    (f := fun q ↦ w q * E M H a q) (g := fun q ↦ w q * E N K b q)
    (fun q ↦ mul_nonneg (hw q) (by unfold E; positivity))
    (fun q ↦ mul_nonneg (hw q) (by unfold E; positivity))
  refine le_trans (sum_le_sum fun q _ ↦ ?_) (cs.trans ?_)
  · rw [sqrt_mul (hw q), sqrt_mul (hw q), mul_mul_mul_comm, mul_self_sqrt (hw q)]
    exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (hw q)
  · have ha := sum_Ico_two_mul_inv_totient_mul_sum_isPrimitive_norm_sum_sq_le (P := P) M H a
    have hb := sum_Ico_two_mul_inv_totient_mul_sum_isPrimitive_norm_sum_sq_le (P := P) N K b
    refine (mul_le_mul (sqrt_le_sqrt ha) (sqrt_le_sqrt hb)
      (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq ?_
    -- Pair the two copies of the common denominator before simplifying.
    rw [sqrt_mul (by positivity), sqrt_mul (by positivity), mul_mul_mul_comm]
    rw [sqrt_div (by positivity), sqrt_div (by positivity), div_mul_div_comm,
      mul_self_sqrt (by positivity)]
    ring

/-- The bilinear bound for moduli in `(R, 2^J R]`. The middle term counts all `J` bands. -/
theorem sum_Ico_two_pow_mul_inv_totient_mul_sum_isPrimitive_norm_sum_mul_norm_sum_le
    (J : ℕ) :
    ∑ q ∈ Ico R (2 ^ J * R), ((q + 1).totient : ℝ)⁻¹ *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q + 1))).filter (·.IsPrimitive),
          ‖∑ n ∈ Ico M (M + H), a n * χ (n : ZMod (q + 1))‖ *
          ‖∑ n ∈ Ico N (N + K), b n * χ (n : ZMod (q + 1))‖ ≤
      (9 * (R : ℝ) * (2 ^ J - 1) + 3 * J * (√H + √K) +
        2 / R * (1 - (1 / 2) ^ J) * √H * √K) *
        √(∑ n ∈ Ico M (M + H), ‖a n‖ ^ 2) * √(∑ n ∈ Ico N (N + K), ‖b n‖ ^ 2) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp only [mul_zero, Ico_self, sum_empty, Nat.cast_zero, div_zero, zero_mul, zero_add, add_zero]
    positivity
  -- Shift the existing partition of (R, 2^J R] to the predecessor of each modulus.
  have partition (f : ℕ → ℝ) :
      ∑ q ∈ Ico R (2 ^ J * R), f q =
        ∑ i ∈ range J, ∑ q ∈ Ico (2 ^ i * R) (2 * (2 ^ i * R)), f q := by
    have shift (l u : ℕ) : ∑ q ∈ Ioc l u, f (q - 1) = ∑ q ∈ Ico l u, f q := by
      rw [← Ico_add_one_add_one_eq_Ioc, ← sum_Ico_add']
      simp
    simpa only [shift] using sum_Ioc_two_pow_mul_eq_sum_range (fun q ↦ f (q - 1)) R J
  rw [partition]
  have h := Real.sum_range_sqrt_add_mul_sq_mul_sqrt_add_mul_sq_div_le
    (Nat.cast_pos.mpr hR) H K J
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (sqrt_nonneg _)) (sqrt_nonneg _))
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  have hi := sum_Ico_two_mul_inv_totient_mul_sum_isPrimitive_norm_sum_mul_norm_sum_le
    M N H K a b (P := 2 ^ i * R)
  push_cast at hi
  exact hi

/-- Bilinear large sieve up to an arbitrary cutoff `Q`. The last dyadic band may be
incomplete, provided the covering endpoint is at most twice the cutoff. -/
theorem sum_Ico_inv_totient_mul_sum_isPrimitive_norm_sum_mul_norm_sum_le
    {J : ℕ} (hcover : Q ≤ 2 ^ J * R) (hsize : 2 ^ J * R ≤ 2 * Q) :
    ∑ q ∈ Ico R Q, ((q + 1).totient : ℝ)⁻¹ *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q + 1))).filter (·.IsPrimitive),
          ‖∑ n ∈ Ico M (M + H), a n * χ (n : ZMod (q + 1))‖ *
          ‖∑ n ∈ Ico N (N + K), b n * χ (n : ZMod (q + 1))‖ ≤
      (18 * (Q : ℝ) + 3 * J * (√H + √K) + 2 / R * √H * √K) *
        √(∑ n ∈ Ico M (M + H), ‖a n‖ ^ 2) * √(∑ n ∈ Ico N (N + K), ‖b n‖ ^ 2) := by
  have h := sum_Ico_two_pow_mul_inv_totient_mul_sum_isPrimitive_norm_sum_mul_norm_sum_le
    (R := R) M N H K a b J
  refine le_trans (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hcover)
    (fun _ _ _ ↦ by positivity)) (h.trans ?_)
  have hs : (2 : ℝ) ^ J * R ≤ 2 * Q := by exact_mod_cast hsize
  have hg : 9 * (R : ℝ) * (2 ^ J - 1) ≤ 18 * Q := by
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  have hd : 2 / (R : ℝ) * (1 - (1 / 2) ^ J) ≤ 2 / R :=
    mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  gcongr

end DirichletCharacter
