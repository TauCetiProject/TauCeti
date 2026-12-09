/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LargeSieve.Basic
import Mathlib.Algebra.Field.GeomSum
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Real.Sqrt

/-!
# Bilinear large-sieve bounds for primitive Dirichlet characters

On a modulus band `P < q ≤ 2P`, the primitive-character large sieve bounds the energy with
weight `1 / φ(q)` by `(H + 8P²) / P` times the coefficient energy. Cauchy–Schwarz over the same
primitive characters then bounds the product of two character sums. Summing over dyadic bands
controls the large-conductor part of a Dirichlet convolution discrepancy. The terms growing and
decaying with the band scale sum geometrically, and the mixed term contributes once per band.

An index `q ∈ Ico R Q` represents modulus `q + 1`, so the moduli satisfy `R < q + 1 ≤ Q` and every
character space has its positive-modulus `Fintype` instance. The two coefficient intervals over
the integers can have different starting points and lengths.

## References

* K. S. Kedlaya, [*Notes on analytic number theory*, §18.1, proof of Theorem 18.3][kedlaya-bv].

[kedlaya-bv]: https://kskedlaya.org/ant/chap-bombieri2.html
-/

public section

open Finset Real

namespace DirichletCharacter

open Classical in
/-- The `1 / φ(q)`-weighted primitive character energy on `P < q ≤ 2P` is bounded by
`(H + 8P²) / P` times the coefficient energy on `[M, M + H)`. -/
theorem sum_Ico_inv_totient_mul_sum_isPrimitive_norm_sum_sq_le
    (P : ℕ) (M : ℤ) (H : ℕ) (a : ℤ → ℂ) :
    ∑ q ∈ Ico P (2 * P), (1 / ((q + 1 : ℕ).totient : ℝ)) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q + 1))).filter (·.IsPrimitive),
          ‖∑ n ∈ Ico M (M + H), a n * χ (n : ZMod (q + 1))‖ ^ 2 ≤
      ((H : ℝ) + 8 * (P : ℝ) ^ 2) / P * ∑ n ∈ Ico M (M + H), ‖a n‖ ^ 2 := by
  by_cases hP : P = 0
  · simp [hP]
  have hP' : (0 : ℝ) < P := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hP)
  let energy (q : ℕ) : ℝ :=
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q + 1))).filter (·.IsPrimitive),
      ‖∑ n ∈ Ico M (M + H), a n * χ (n : ZMod (q + 1))‖ ^ 2
  calc
    _ ≤ ∑ q ∈ Ico P (2 * P), (((q + 1 : ℕ) : ℝ) / (q + 1).totient * energy q) / P := by
      apply sum_le_sum
      intro q hq
      have hq' : (P : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
        exact_mod_cast (mem_Ico.mp hq).1.trans (Nat.le_succ q)
      rw [mul_div_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right ((le_div_iff₀ hP').2 (by simpa using hq'))
        (Nat.cast_nonneg _)
    _ ≤ (∑ q ∈ range (2 * P), ((q + 1 : ℕ) : ℝ) / (q + 1).totient * energy q) / P := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (fun q hq ↦ mem_range.mpr (mem_Ico.mp hq).2)
          fun q _ _ ↦ mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)) hP'.le
    _ ≤ (((H : ℝ) + 2 * ((2 * P : ℕ) : ℝ) ^ 2) * ∑ n ∈ Ico M (M + H), ‖a n‖ ^ 2) / P :=
      div_le_div_of_nonneg_right
        (sum_range_div_totient_mul_sum_isPrimitive_norm_sum_sq_le (2 * P) M H a) hP'.le
    _ = _ := by push_cast; ring

open Classical in
/-- The bilinear primitive-character large sieve on one dyadic band `P < q ≤ 2P`.
Each summand pairs the two coefficient sequences against the same character. -/
theorem sum_Ico_inv_totient_mul_sum_isPrimitive_norm_sum_mul_le
    (P : ℕ) (M N : ℤ) (H K : ℕ) (a b : ℤ → ℂ) :
    ∑ q ∈ Ico P (2 * P), (1 / ((q + 1 : ℕ).totient : ℝ)) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q + 1))).filter (·.IsPrimitive),
          ‖∑ m ∈ Ico M (M + H), a m * χ (m : ZMod (q + 1))‖ *
          ‖∑ n ∈ Ico N (N + K), b n * χ (n : ZMod (q + 1))‖ ≤
      (√((H : ℝ) + 8 * (P : ℝ) ^ 2) * √((K : ℝ) + 8 * (P : ℝ) ^ 2) / P) *
        (√(∑ m ∈ Ico M (M + H), ‖a m‖ ^ 2) * √(∑ n ∈ Ico N (N + K), ‖b n‖ ^ 2)) := by
  let primitive (q : ℕ) := (univ : Finset (DirichletCharacter ℂ (q + 1))).filter (·.IsPrimitive)
  let weight (q : ℕ) : ℝ := 1 / ((q + 1 : ℕ).totient : ℝ)
  let A (q : ℕ) (χ : DirichletCharacter ℂ (q + 1)) :=
    ‖∑ m ∈ Ico M (M + H), a m * χ (m : ZMod (q + 1))‖
  let B (q : ℕ) (χ : DirichletCharacter ℂ (q + 1)) :=
    ‖∑ n ∈ Ico N (N + K), b n * χ (n : ZMod (q + 1))‖
  have hw (q : ℕ) : 0 ≤ weight q := by dsimp [weight]; positivity
  have hterm (q : ℕ) (χ : DirichletCharacter ℂ (q + 1)) :
      √(weight q * A q χ ^ 2) * √(weight q * B q χ ^ 2) = weight q * (A q χ * B q χ) := by
    have hA : 0 ≤ A q χ := norm_nonneg _
    have hB : 0 ≤ B q χ := norm_nonneg _
    rw [Real.sqrt_mul (hw q), Real.sqrt_mul (hw q),
      Real.sqrt_sq hA, Real.sqrt_sq hB, mul_mul_mul_comm, Real.mul_self_sqrt (hw q)]
  let f (x : Σ q : ℕ, DirichletCharacter ℂ (q + 1)) := weight x.1 * A x.1 x.2 ^ 2
  let g (x : Σ q : ℕ, DirichletCharacter ℂ (q + 1)) := weight x.1 * B x.1 x.2 ^ 2
  have hf (x : Σ q : ℕ, DirichletCharacter ℂ (q + 1)) : 0 ≤ f x :=
    mul_nonneg (hw x.1) (sq_nonneg (A x.1 x.2))
  have hg (x : Σ q : ℕ, DirichletCharacter ℂ (q + 1)) : 0 ≤ g x :=
    mul_nonneg (hw x.1) (sq_nonneg (B x.1 x.2))
  have hcs := Real.sum_sqrt_mul_sqrt_le ((Ico P (2 * P)).sigma primitive) (f := f) (g := g) hf hg
  simp only [sum_sigma, f, g, hterm, ← mul_sum] at hcs
  let c (L : ℕ) : ℝ := ((L : ℝ) + 8 * (P : ℝ) ^ 2) / P
  let E (S : ℤ) (L : ℕ) (coeff : ℤ → ℂ) := ∑ n ∈ Ico S (S + L), ‖coeff n‖ ^ 2
  have hn (L : ℕ) : 0 ≤ (L : ℝ) + 8 * (P : ℝ) ^ 2 := by positivity
  have hc (L : ℕ) : 0 ≤ c L := by dsimp [c]; positivity
  have ha := Real.sqrt_le_sqrt (sum_Ico_inv_totient_mul_sum_isPrimitive_norm_sum_sq_le P M H a)
  have hb := Real.sqrt_le_sqrt (sum_Ico_inv_totient_mul_sum_isPrimitive_norm_sum_sq_le P N K b)
  calc
    _ ≤ _ := hcs
    _ ≤ √(c H * E M H a) * √(c K * E N K b) :=
      mul_le_mul ha hb (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = (√((H : ℝ) + 8 * (P : ℝ) ^ 2) * √((K : ℝ) + 8 * (P : ℝ) ^ 2) / P) *
          (√(E M H a) * √(E N K b)) := by
      rw [Real.sqrt_mul (hc H), Real.sqrt_mul (hc K), mul_mul_mul_comm]
      simp only [c, Real.sqrt_div (hn H), Real.sqrt_div (hn K),
        div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg P)]

private theorem dyadic_bilinear_coefficient_le (H K : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    √(H + 8 * p ^ 2) * √(K + 8 * p ^ 2) / p ≤
      9 * p + 3 * (√H + √K) + √H * √K / p := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp only [div_zero, mul_zero, zero_add, add_zero]
    positivity
  have hroot : √(8 * p ^ 2) ≤ 3 * p := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg p]
  have ht (x : ℝ) : √(x + 8 * p ^ 2) ≤ √x + 3 * p :=
    (Real.sqrt_add_le_add_sqrt _ _).trans (add_le_add_right hroot _)
  calc
    _ ≤ ((√H + 3 * p) * (√K + 3 * p)) / p :=
      div_le_div_of_nonneg_right (mul_le_mul (ht H) (ht K) (Real.sqrt_nonneg _) (by positivity)) hp
    _ = _ := by field_simp; ring

/-- The sum of the bilinear sieve constants on scales `R * 2 ^ j` for `j < J`.
The mixed square-root term grows linearly in the number of bands `J`. -/
theorem sum_range_dyadic_bilinear_coefficient_le {R : ℝ} (hR : 0 ≤ R) (H K : ℝ) (J : ℕ) :
    ∑ j ∈ range J, √(H + 8 * (R * 2 ^ j) ^ 2) * √(K + 8 * (R * 2 ^ j) ^ 2) / (R * 2 ^ j) ≤
      9 * R * (2 ^ J - 1) + 3 * J * (√H + √K) + 2 / R * (1 - (1 / 2) ^ J) * √H * √K := by
  calc
    _ ≤ ∑ j ∈ range J, (9 * (R * 2 ^ j) + 3 * (√H + √K) + √H * √K / (R * 2 ^ j)) :=
      sum_le_sum fun j _ ↦ dyadic_bilinear_coefficient_le H K (by positivity)
    _ = _ := by
      have hpow : ∑ j ∈ range J, (2 : ℝ) ^ j = 2 ^ J - 1 := by
        rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
        norm_num
      have hinv : ∑ j ∈ range J, (2 : ℝ)⁻¹ ^ j = 2 * (1 - 2⁻¹ ^ J) := by
        rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
        ring
      simp only [sum_add_distrib, mul_assoc, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
        div_eq_mul_inv, mul_inv_rev, ← inv_pow, hpow, ← sum_mul, hinv, one_mul]
      ring

open Classical in
/-- The bilinear primitive-character bound on `R < q ≤ R * 2 ^ J`. The coefficient in front of
the two coefficient norms retains the full contribution from the `J` mixed terms. -/
theorem sum_Ico_inv_totient_mul_sum_isPrimitive_norm_sum_mul_le_dyadic
    (R J : ℕ) (M N : ℤ) (H K : ℕ) (a b : ℤ → ℂ) :
    ∑ q ∈ Ico R (2 ^ J * R), (1 / ((q + 1 : ℕ).totient : ℝ)) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q + 1))).filter (·.IsPrimitive),
          ‖∑ m ∈ Ico M (M + H), a m * χ (m : ZMod (q + 1))‖ *
          ‖∑ n ∈ Ico N (N + K), b n * χ (n : ZMod (q + 1))‖ ≤
      (9 * R * (2 ^ J - 1) + 3 * J * (√H + √K) + 2 / R * (1 - (1 / 2) ^ J) * √H * √K) *
        (√(∑ m ∈ Ico M (M + H), ‖a m‖ ^ 2) * √(∑ n ∈ Ico N (N + K), ‖b n‖ ^ 2)) := by
  let term (q : ℕ) : ℝ := (1 / ((q + 1 : ℕ).totient : ℝ)) *
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q + 1))).filter (·.IsPrimitive),
      ‖∑ m ∈ Ico M (M + H), a m * χ (m : ZMod (q + 1))‖ *
      ‖∑ n ∈ Ico N (N + K), b n * χ (n : ZMod (q + 1))‖
  -- Shift to the actual modulus to use the dyadic partition of `(R, 2 ^ J * R]`.
  have shift (u v : ℕ) : ∑ q ∈ Ico u v, term q = ∑ q ∈ Ioc u v, term (q - 1) := by
    rw [sum_Ico_eq_sum_range, sum_Ioc_eq_sum_range]
    exact sum_congr rfl fun j _ ↦ congrArg term (by omega)
  have partition : ∑ q ∈ Ico R (2 ^ J * R), term q =
      ∑ j ∈ range J, ∑ q ∈ Ico (2 ^ j * R) (2 * (2 ^ j * R)), term q := by
    simp_rw [shift]
    exact sum_Ioc_two_pow_mul_eq_sum_range (fun q ↦ term (q - 1)) R J
  calc
    _ = ∑ j ∈ range J, ∑ q ∈ Ico (2 ^ j * R) (2 * (2 ^ j * R)), term q := partition
    _ ≤ ∑ j ∈ range J,
          (√((H : ℝ) + 8 * (R * 2 ^ j) ^ 2) * √((K : ℝ) + 8 * (R * 2 ^ j) ^ 2) /
            (R * 2 ^ j)) *
          (√(∑ m ∈ Ico M (M + H), ‖a m‖ ^ 2) * √(∑ n ∈ Ico N (N + K), ‖b n‖ ^ 2)) := by
      apply sum_le_sum
      intro j _
      simpa only [term, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm (2 ^ j : ℝ)] using
        sum_Ico_inv_totient_mul_sum_isPrimitive_norm_sum_mul_le (2 ^ j * R) M N H K a b
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (sum_range_dyadic_bilinear_coefficient_le (Nat.cast_nonneg R) H K J) (by positivity)

open Classical in
/-- The bilinear primitive-character tail with an arbitrary upper cutoff `Q`.
If `J` dyadic bands cover `Q`, the linear contribution of the scales is at most `18 * Q`,
including when the last band is partial. -/
theorem sum_Ico_inv_totient_mul_sum_isPrimitive_norm_sum_mul_le_of_le
    {R Q J : ℕ} (hcover : Q ≤ 2 ^ J * R)
    (M N : ℤ) (H K : ℕ) (a b : ℤ → ℂ) :
    ∑ q ∈ Ico R Q, (1 / ((q + 1 : ℕ).totient : ℝ)) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q + 1))).filter (·.IsPrimitive),
          ‖∑ m ∈ Ico M (M + H), a m * χ (m : ZMod (q + 1))‖ *
          ‖∑ n ∈ Ico N (N + K), b n * χ (n : ZMod (q + 1))‖ ≤
      (18 * Q + 3 * J * (√H + √K) + 2 / R * √H * √K) *
        (√(∑ m ∈ Ico M (M + H), ‖a m‖ ^ 2) * √(∑ n ∈ Ico N (N + K), ‖b n‖ ^ 2)) := by
  rcases le_or_gt Q R with hQR | hRQ
  · rw [Ico_eq_empty_of_le hQR, sum_empty]
    positivity
  -- The earliest covering endpoint is at most `2 * Q`, even if `J` overshoots.
  have hex : ∃ j : ℕ, Q ≤ 2 ^ j * R := ⟨J, hcover⟩
  let j := Nat.find hex
  have hj : j ≤ J := Nat.find_min' hex hcover
  have hjcover : Q ≤ 2 ^ j * R := Nat.find_spec hex
  have hsize : 2 ^ j * R ≤ 2 * Q := by
    cases h : j with
    | zero => simpa using hRQ.le.trans (Nat.le_mul_of_pos_left Q (by decide : 0 < 2))
    | succ k =>
      have hmiss : ¬ Q ≤ 2 ^ k * R := Nat.find_min hex (by omega : k < j)
      rw [pow_succ, mul_right_comm]
      omega
  refine (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hjcover) fun q _ _ ↦
    mul_nonneg (by positivity) (sum_nonneg fun χ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      |>.trans (sum_Ico_inv_totient_mul_sum_isPrimitive_norm_sum_mul_le_dyadic R j M N H K a b)
      |>.trans ?_
  have hsize' : (2 : ℝ) ^ j * R ≤ 2 * Q := by exact_mod_cast hsize
  have hlinear : 9 * (R : ℝ) * (2 ^ j - 1) ≤ 18 * Q := by
    linarith [Nat.cast_nonneg (α := ℝ) R]
  have hmid : 3 * (j : ℝ) * (√H + √K) ≤ 3 * (J : ℝ) * (√H + √K) := by
    gcongr
  have hinv : (1 : ℝ) - (1 / 2) ^ j ≤ 1 := by
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j]
  have hrecip : 2 / (R : ℝ) * (1 - (1 / 2) ^ j) * √H * √K ≤ 2 / (R : ℝ) * √H * √K := by
    calc
      _ ≤ 2 / (R : ℝ) * 1 * √H * √K := by gcongr
      _ = _ := by rw [mul_one]
  exact mul_le_mul_of_nonneg_right (add_le_add (add_le_add hlinear hmid) hrecip) (by positivity)

end DirichletCharacter
