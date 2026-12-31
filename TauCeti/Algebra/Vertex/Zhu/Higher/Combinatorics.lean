/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Leonardo Rastelli, The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Binomial.Convolution
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Nat.Factorial.BigOperators

/-!
# Binomial identities for higher Zhu products

The commutator-family calculation for the higher Zhu product uses binomial coefficients whose
lower index is an integer mode number.  Negative lower indices represent absent coefficients and
are therefore zero.  This file supplies that wrapper and identities valid without a positivity
assumption on conformal weights.

The identities adapt the Apache-2.0 combinatorial certificates in Fedor Popov and Leonardo
Rastelli with Claude (Anthropic), _Vertex Operator Algebras in Lean_, v1.1.
-/

public section

noncomputable section

open Finset

namespace TauCeti.Ring

variable {K : Type*} [Field K] [CharZero K]

/-- A generalized binomial coefficient with an integer lower index.  Negative lower indices are
zero; at a nonnegative index this is Mathlib's binomial-ring coefficient. -/
@[expose] def chooseIntLower (x : K) (r : ℤ) : K :=
  if 0 ≤ r then _root_.Ring.choose x r.toNat else 0

@[simp]
theorem chooseIntLower_of_neg (x : K) {r : ℤ} (hr : r < 0) : chooseIntLower x r = 0 := by
  unfold chooseIntLower
  split
  · omega
  · rfl

@[simp]
theorem chooseIntLower_natCast (x : K) (r : ℕ) :
    chooseIntLower x (r : ℤ) = _root_.Ring.choose x r := by
  simp [chooseIntLower]

/-- Pascal's identity, extended across the zero boundary of the integer lower index. -/
theorem chooseIntLower_add_one (x : K) (r : ℤ) :
    chooseIntLower (x + 1) r = chooseIntLower x r + chooseIntLower x (r - 1) := by
  by_cases hr : 0 ≤ r
  · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hr
    cases r with
    | zero => simp [chooseIntLower]
    | succ r =>
        rw [show (((r + 1 : ℕ) : ℤ) - 1) = (r : ℤ) by omega]
        simpa only [chooseIntLower_natCast, add_comm] using
          (_root_.Ring.choose_succ_succ x r)
  · have hr' : r < 0 := lt_of_not_ge hr
    have hrsub : r - 1 < 0 := by omega
    rw [chooseIntLower_of_neg (x + 1) hr', chooseIntLower_of_neg x hr',
      chooseIntLower_of_neg x hrsub, add_zero]

omit [CharZero K] in
/-- Pascal's rule for a whole finite row acting on a sequence. -/
theorem sum_range_choose_succ_mul (n : ℕ) (f : ℕ → K) :
    (∑ j ∈ range (n + 2), (Nat.choose (n + 1) j : K) * f j) =
      (∑ j ∈ range (n + 1), (Nat.choose n j : K) * f j) +
        ∑ j ∈ range (n + 1), (Nat.choose n j : K) * f (j + 1) := by
  have hfirst :
      (∑ j ∈ range (n + 1), (Nat.choose n (j + 1) : K) * f (j + 1)) + f 0 =
        ∑ j ∈ range (n + 1), (Nat.choose n j : K) * f j := by
    rw [sum_range_succ, sum_range_succ']
    simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, zero_mul, add_zero,
      Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [show n + 2 = (n + 1) + 1 by omega, sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [show
    ((∑ j ∈ range (n + 1), (Nat.choose n j : K) * f (j + 1)) +
        ∑ j ∈ range (n + 1), (Nat.choose n (j + 1) : K) * f (j + 1)) + f 0 =
      (∑ j ∈ range (n + 1), (Nat.choose n j : K) * f (j + 1)) +
        ((∑ j ∈ range (n + 1), (Nat.choose n (j + 1) : K) * f (j + 1)) + f 0) by
      abel,
    hfirst, add_comm]

/-- Diagonal Chu--Vandermonde with an arbitrary integer lower index:
`(x+e choose y+e) = ∑_{j=0}^e (e choose j)(x choose y+j)`.
Terms with negative lower index vanish by definition. -/
theorem chooseIntLower_diag_vandermonde (x : K) (y : ℤ) (e : ℕ) :
    chooseIntLower (x + e) (y + e) =
      ∑ j ∈ range (e + 1), (Nat.choose e j : K) * chooseIntLower x (y + j) := by
  induction e generalizing y with
  | zero => simp
  | succ e ih =>
      have ih0 := ih y
      have ih1 := ih (y + 1)
      rw [show x + (e + 1 : ℕ) = (x + e) + 1 by push_cast; ring,
        show y + (e + 1 : ℕ) = (y + 1) + e by push_cast; ring,
        chooseIntLower_add_one, ih1,
        show y + 1 + (e : ℤ) - 1 = y + e by ring,
        ih0, sum_range_choose_succ_mul]
      rw [add_comm]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      congr 2
      push_cast
      ring

/-- Subset-weighted Vandermonde with an arbitrary integer total lower index.  This is the
coefficient convolution needed when the second homogeneous state has arbitrary integer weight. -/
theorem sum_range_choose_mul_chooseIntLower_mul_choose (a r : ℕ) (x : K) (y : ℤ) :
    (∑ p ∈ range (a + 1), (Nat.choose a p : K) * chooseIntLower x (y - p) *
      (Nat.choose p r : K)) =
      (Nat.choose a r : K) * chooseIntLower ((a : K) + x - r) (y - r) := by
  by_cases hy : 0 ≤ y
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hy
    by_cases hr : r ≤ q
    · have hv := sum_antidiagonal_choose_mul_choose_mul_choose
          (R := K) (a : K) x q r hr
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun p i ↦ _root_.Ring.choose (a : K) p * _root_.Ring.choose x i *
          _root_.Ring.choose (p : K) r) q] at hv
      have hq :
          (∑ p ∈ range (q + 1), (Nat.choose a p : K) *
              chooseIntLower x ((q : ℤ) - p) * (Nat.choose p r : K)) =
            (Nat.choose a r : K) * chooseIntLower ((a : K) + x - r) ((q : ℤ) - r) := by
        rw [show chooseIntLower ((a : K) + x - r) ((q : ℤ) - r) =
            _root_.Ring.choose ((a : K) + x - r) (q - r) by
              rw [show (q : ℤ) - r = ((q - r : ℕ) : ℤ) by omega,
                chooseIntLower_natCast]]
        rw [show (Nat.choose a r : K) = _root_.Ring.choose (a : K) r by
          rw [_root_.Ring.choose_natCast]]
        rw [← hv]
        exact sum_congr rfl fun p hp ↦ by
          have hpq : p ≤ q := by simp only [mem_range] at hp; omega
          rw [_root_.Ring.choose_natCast, _root_.Ring.choose_natCast,
            show (q : ℤ) - p = ((q - p : ℕ) : ℤ) by omega,
            chooseIntLower_natCast]
      rcases le_total a q with haq | hqa
      · rw [← hq]
        refine sum_subset (range_mono (by omega : a + 1 ≤ q + 1)) ?_
        intro p hpq hpa
        have hap : a < p := by
          simp only [mem_range] at hpq hpa
          omega
        simp [Nat.choose_eq_zero_of_lt hap]
      · rw [← hq]
        symm
        refine sum_subset (range_mono (by omega : q + 1 ≤ a + 1)) ?_
        intro p hpa hpq
        have hqp : q < p := by
          simp only [mem_range] at hpa hpq
          omega
        rw [chooseIntLower_of_neg x (by omega), mul_zero, zero_mul]
    · rw [chooseIntLower_of_neg ((a : K) + x - r) (by omega), mul_zero]
      exact sum_eq_zero fun p _ ↦ by
        by_cases hpr : r ≤ p
        · rw [chooseIntLower_of_neg x (by omega), mul_zero, zero_mul]
        · rw [Nat.choose_eq_zero_of_lt (by omega : p < r), Nat.cast_zero, mul_zero]
  · rw [chooseIntLower_of_neg ((a : K) + x - r) (by omega), mul_zero]
    exact sum_eq_zero fun p _ ↦ by
      rw [chooseIntLower_of_neg x (by omega), mul_zero, zero_mul]

/-- Peel the shifted upper argument which occurs in the higher Zhu commutator formula. -/
theorem higherZhuGenStepA (n j s : ℕ) (p : K) :
    _root_.Ring.choose (p - (n + j + 1 : ℕ)) s =
      ∑ t ∈ range (s + 1),
        (-1 : K) ^ t * (Nat.choose (n + j + t) t : K) *
          _root_.Ring.choose p (s - t) := by
  have hv := _root_.Ring.add_choose_eq s
    (Commute.all (-((n + j : ℕ) : K) - 1) p)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun t q ↦ _root_.Ring.choose (-((n + j : ℕ) : K) - 1) t *
      _root_.Ring.choose p q) s] at hv
  rw [show p - (n + j + 1 : ℕ) = (-((n + j : ℕ) : K) - 1) + p by push_cast; ring,
    hv]
  exact sum_congr rfl fun t _ ↦ by
    rw [TauCeti.Ring.choose_neg_natCast_sub_one (R := K) (n + j) t]

/-- The generalized Vandermonde collapse for a natural outer weight and an arbitrary integer
inner weight.  Unlike the historical positive-energy version, the second upper argument is an
arbitrary field element and every mode lower index is allowed to be negative. -/
theorem higherZhuGenVandermonde (a n j s : ℕ) (x : K) (m : ℤ) :
    (∑ p ∈ range (a + 1),
        (Nat.choose a p : K) * chooseIntLower x (m - p + 3 * n + 3 + j + s) *
          _root_.Ring.choose ((p : K) - (n + j + 1 : ℕ)) s) =
      ∑ t ∈ range (s + 1),
        (-1 : K) ^ t * (Nat.choose (n + j + t) t : K) * (Nat.choose a (s - t) : K) *
          chooseIntLower ((a : K) + x - (s - t : ℕ)) (m + 3 * n + 3 + j + t) := by
  rw [show (∑ p ∈ range (a + 1),
          (Nat.choose a p : K) * chooseIntLower x (m - p + 3 * n + 3 + j + s) *
            _root_.Ring.choose ((p : K) - (n + j + 1 : ℕ)) s) =
        ∑ p ∈ range (a + 1), ∑ t ∈ range (s + 1),
          ((-1 : K) ^ t * (Nat.choose (n + j + t) t : K)) *
            ((Nat.choose a p : K) * chooseIntLower x
              (m - p + 3 * n + 3 + j + s) * (Nat.choose p (s - t) : K)) by
      exact sum_congr rfl fun p _ ↦ by
        rw [higherZhuGenStepA n j s (p : K), mul_sum]
        exact sum_congr rfl fun t _ ↦ by
          rw [_root_.Ring.choose_natCast]
          ring,
    sum_comm]
  exact sum_congr rfl fun t ht ↦ by
    have hts : t ≤ s := by simp only [mem_range] at ht; omega
    rw [← mul_sum]
    rw [show (-1 : K) ^ t * (Nat.choose (n + j + t) t : K) *
          (Nat.choose a (s - t) : K) *
            chooseIntLower ((a : K) + x - (s - t : ℕ)) (m + 3 * n + 3 + j + t) =
        ((-1 : K) ^ t * (Nat.choose (n + j + t) t : K)) *
          ((Nat.choose a (s - t) : K) *
            chooseIntLower ((a : K) + x - (s - t : ℕ)) (m + 3 * n + 3 + j + t)) by ring]
    congr 1
    rw [show (∑ p ∈ range (a + 1),
          (Nat.choose a p : K) * chooseIntLower x
              (m - p + 3 * n + 3 + j + s) * (Nat.choose p (s - t) : K)) =
        ∑ p ∈ range (a + 1),
          (Nat.choose a p : K) * chooseIntLower x
            ((m + 3 * n + 3 + j + s) - p) * (Nat.choose p (s - t) : K) by
          exact sum_congr rfl fun p _ ↦ by
            congr 2
            ring,
      sum_range_choose_mul_chooseIntLower_mul_choose a (s - t) x
        (m + 3 * n + 3 + j + s)]
    congr 2
    omega

/-! ### The alternating beta sum -/

/-- The recurrence for the alternating beta sum. -/
theorem higherZhuAltBetaRec (k c : ℕ) :
    (∑ f ∈ range (k + 2), (-1 : K) ^ f * (Nat.choose (k + 1) f : K) / (c + f : ℕ)) =
      (∑ f ∈ range (k + 1), (-1 : K) ^ f * (Nat.choose k f : K) / (c + f : ℕ)) -
        ∑ f ∈ range (k + 1),
          (-1 : K) ^ f * (Nat.choose k f : K) / ((c + 1 : ℕ) + f : ℕ) := by
  rw [sum_range_succ' (fun f => (-1 : K) ^ f * (Nat.choose k f : K) / (c + f : ℕ)) k,
    sum_range_succ'
      (fun f => (-1 : K) ^ f * (Nat.choose k f : K) / ((c + 1 : ℕ) + f : ℕ)) k,
    sum_range_succ'
      (fun f => (-1 : K) ^ f * (Nat.choose (k + 1) f : K) / (c + f : ℕ)) (k + 1)]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, add_zero, mul_one]
  have hLHS : ∀ g ∈ range (k + 1),
      (-1 : K) ^ (g + 1) * (Nat.choose (k + 1) (g + 1) : K) / (c + (g + 1) : ℕ) =
        (-1 : K) ^ (g + 1) * (Nat.choose k g : K) / (c + (g + 1) : ℕ) +
          (-1 : K) ^ (g + 1) * (Nat.choose k (g + 1) : K) / (c + (g + 1) : ℕ) := by
    intro g _
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  rw [sum_congr rfl hLHS, sum_add_distrib]
  have hB :
      (∑ x ∈ range (k + 1),
        (-1 : K) ^ (x + 1) * (Nat.choose k (x + 1) : K) / (c + (x + 1) : ℕ)) =
      ∑ x ∈ range k,
        (-1 : K) ^ (x + 1) * (Nat.choose k (x + 1) : K) / (c + (x + 1) : ℕ) := by
    rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : k < k + 1)]
    simp
  have hA :
      (∑ x ∈ range (k + 1),
        (-1 : K) ^ (x + 1) * (Nat.choose k x : K) / (c + (x + 1) : ℕ)) =
      -(∑ x ∈ range k,
          (-1 : K) ^ (x + 1) * (Nat.choose k (x + 1) : K) /
            ((c + 1 : ℕ) + (x + 1) : ℕ)) - 1 / (c + 1 : ℕ) := by
    rw [sum_range_succ'
      (fun x => (-1 : K) ^ (x + 1) * (Nat.choose k x : K) / (c + (x + 1) : ℕ)) k,
      show -(∑ x ∈ range k,
          (-1 : K) ^ (x + 1) * (Nat.choose k (x + 1) : K) /
            ((c + 1 : ℕ) + (x + 1) : ℕ)) =
        ∑ x ∈ range k, -((-1 : K) ^ (x + 1) * (Nat.choose k (x + 1) : K) /
          ((c + 1 : ℕ) + (x + 1) : ℕ)) by rw [sum_neg_distrib],
      show (∑ x ∈ range k,
          (-1 : K) ^ (x + 1 + 1) * (Nat.choose k (x + 1) : K) /
            (c + (x + 1 + 1) : ℕ)) =
        ∑ x ∈ range k, -((-1 : K) ^ (x + 1) * (Nat.choose k (x + 1) : K) /
          ((c + 1 : ℕ) + (x + 1) : ℕ)) by
          refine sum_congr rfl fun x _ ↦ ?_
          push_cast
          ring]
    simp only [Nat.choose_zero_right, Nat.cast_one]
    push_cast
    ring
  rw [hB, hA]
  ring

/-- The alternating beta sum over a characteristic-zero field. -/
theorem higherZhuAltBetaSum (m c : ℕ) (hc : 1 ≤ c) :
    (∑ f ∈ range (m + 1), (-1 : K) ^ f * (Nat.choose m f : K) / (c + f : ℕ)) =
      (m.factorial : K) / ∏ f ∈ range (m + 1), ((c + f : ℕ) : K) := by
  induction m generalizing c with
  | zero => simp
  | succ k ih =>
      have ihc1 :
          (∑ f ∈ range (k + 1),
            (-1 : K) ^ f * (Nat.choose k f : K) / ((c + 1 : ℕ) + f : ℕ)) =
          (k.factorial : K) / ∏ f ∈ range (k + 1), (((c + 1 : ℕ) + f : ℕ) : K) :=
        ih (c + 1) (by omega)
      rw [higherZhuAltBetaRec, ih c hc, ihc1]
      have hposne : ∀ f : ℕ, ((c + f : ℕ) : K) ≠ 0 := by
        intro f
        exact_mod_cast (by omega : 0 < c + f).ne'
      set P : K := ∏ f ∈ range (k + 1), ((c + f : ℕ) : K) with hP
      have hPne : P ≠ 0 := by
        rw [hP]
        exact prod_ne_zero_iff.mpr fun f _ ↦ hposne f
      have hck1 : ((c + (k + 1) : ℕ) : K) ≠ 0 := by
        exact_mod_cast (by omega : 0 < c + (k + 1)).ne'
      have hcne : (c : K) ≠ 0 := by
        exact_mod_cast (by omega : 0 < c).ne'
      have hQ : (∏ f ∈ range (k + 1 + 1), ((c + f : ℕ) : K)) =
          P * ((c + (k + 1) : ℕ) : K) := by
        rw [prod_range_succ]
      have hPc1 : (∏ f ∈ range (k + 1), (((c + 1 : ℕ) + f : ℕ) : K)) =
          P * ((c + (k + 1) : ℕ) : K) / (c : K) := by
        rw [eq_div_iff hcne, ← hQ, prod_range_succ' (fun f => ((c + f : ℕ) : K)) (k + 1)]
        rw [show (∏ f ∈ range (k + 1), (((c + 1 : ℕ) + f : ℕ) : K)) =
          ∏ f ∈ range (k + 1), ((c + (f + 1) : ℕ) : K) by
            exact prod_congr rfl fun f _ ↦ by push_cast; ring]
        push_cast
        ring
      have hden : (1 : K) + c + k ≠ 0 := by
        exact_mod_cast (by omega : 0 < 1 + c + k).ne'
      rw [hQ, hPc1, Nat.factorial_succ]
      push_cast
      field_simp [hPne, hck1, hcne, hden]
      rw [show (c : K) + (k + 1) = ((c + (k + 1) : ℕ) : K) by push_cast; ring]
      field_simp [hck1]
      push_cast
      ring

/-! ### The depth-`n` coefficient collapse -/

/-- The natural-number factorial identity underlying the higher Zhu coefficient collapse. -/
theorem higherZhuGenJsumNat (n t j : ℕ) (hj : j ≤ n) :
    Nat.choose (j + n) n * Nat.choose (n + j + t) t * (2 * n + t + 1).factorial =
      Nat.choose (2 * n + 1 + t) n * Nat.choose (n + t) n * (n + t + 1) *
        Nat.choose n j * (n - j).factorial * (n + t + j).factorial := by
  have goalK :
      (Nat.choose (j + n) n : ℚ) * (Nat.choose (n + j + t) t : ℚ) *
          ((2 * n + t + 1).factorial : ℚ) =
        (Nat.choose (2 * n + 1 + t) n : ℚ) * (Nat.choose (n + t) n : ℚ) *
          ((n + t + 1 : ℕ) : ℚ) * (Nat.choose n j : ℚ) * ((n - j).factorial : ℚ) *
            ((n + t + j).factorial : ℚ) := by
    have F1 : (Nat.choose (j + n) n : ℚ) * (n.factorial : ℚ) * (j.factorial : ℚ) =
        ((j + n).factorial : ℚ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ j + n)
      rw [show j + n - n = j by omega] at h
      exact_mod_cast h
    have F2 : (Nat.choose (n + j + t) t : ℚ) * (t.factorial : ℚ) *
        ((n + j).factorial : ℚ) = ((n + j + t).factorial : ℚ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : t ≤ n + j + t)
      rw [show n + j + t - t = n + j by omega] at h
      exact_mod_cast h
    have F3 : (Nat.choose (2 * n + 1 + t) n : ℚ) * (n.factorial : ℚ) *
        ((n + 1 + t).factorial : ℚ) = ((2 * n + 1 + t).factorial : ℚ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n + 1 + t)
      rw [show 2 * n + 1 + t - n = n + 1 + t by omega] at h
      exact_mod_cast h
    have F4 : (Nat.choose (n + t) n : ℚ) * (n.factorial : ℚ) * (t.factorial : ℚ) =
        ((n + t).factorial : ℚ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ n + t)
      rw [show n + t - n = t by omega] at h
      exact_mod_cast h
    have F5 : (Nat.choose n j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
        (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
    rw [show (n + 1 + t).factorial = (n + t + 1).factorial by congr 1; omega] at F3
    have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    have hj' : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
    have ht : (t.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos t).ne'
    have hnt1 : ((n + t + 1).factorial : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (n + t + 1)).ne'
    have hnj : ((n + j).factorial : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (n + j)).ne'
    have hntp1 : ((n + t + 1 : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (by omega : 0 < n + t + 1).ne'
    have hnjf : ((n - j).factorial : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (n - j)).ne'
    have hsucc : ((n + t + 1).factorial : ℚ) =
        ((n + t + 1 : ℕ) : ℚ) * ((n + t).factorial : ℚ) := by
      rw [show n + t + 1 = (n + t) + 1 by omega, Nat.factorial_succ]
      push_cast
      rfl
    have hC1 : (Nat.choose (j + n) n : ℚ) =
        ((j + n).factorial : ℚ) / ((n.factorial : ℚ) * (j.factorial : ℚ)) := by
      rw [eq_div_iff (mul_ne_zero hn hj')]
      simpa only [mul_assoc] using F1
    have hC2 : (Nat.choose (n + j + t) t : ℚ) =
        ((n + j + t).factorial : ℚ) / ((t.factorial : ℚ) * ((n + j).factorial : ℚ)) := by
      rw [eq_div_iff (mul_ne_zero ht hnj)]
      simpa only [mul_assoc] using F2
    have hC3 : (Nat.choose (2 * n + 1 + t) n : ℚ) =
        ((2 * n + 1 + t).factorial : ℚ) /
          ((n.factorial : ℚ) * ((n + t + 1).factorial : ℚ)) := by
      rw [eq_div_iff (mul_ne_zero hn hnt1)]
      simpa only [mul_assoc] using F3
    have hC4 : (Nat.choose (n + t) n : ℚ) =
        ((n + t).factorial : ℚ) / ((n.factorial : ℚ) * (t.factorial : ℚ)) := by
      rw [eq_div_iff (mul_ne_zero hn ht)]
      simpa only [mul_assoc] using F4
    have hC5 : (Nat.choose n j : ℚ) =
        (n.factorial : ℚ) / ((j.factorial : ℚ) * ((n - j).factorial : ℚ)) := by
      rw [eq_div_iff (mul_ne_zero hj' hnjf)]
      simpa only [mul_assoc] using F5
    rw [hC1, hC2, hC3, hC4, hC5, hsucc,
      show (j + n).factorial = (n + j).factorial by rw [Nat.add_comm],
      show (n + j + t).factorial = (n + t + j).factorial by congr 1; omega]
    field_simp [hntp1, hnjf]
    ring
  exact_mod_cast goalK

/-- The depth-`n` descent coefficient used to express the commutator family as higher-pole
residues. -/
noncomputable def higherZhuNu (n t e : ℕ) : K :=
  (-1 : K) ^ e * (Nat.choose (2 * n + 1 + t) n : K) * (Nat.choose (n + t) n : K) *
    (Nat.choose n e : K) * (n + t + 1 : ℕ) / (n + t + e + 1 : ℕ)

/-- Drop the zero terms below `j` and reindex `e = j + f`. -/
theorem higherZhuReindexDrop {M : Type*} [AddCommMonoid M] (n j : ℕ) (hj : j ≤ n)
    (g : ℕ → M) (hz : ∀ e, e < j → g e = 0) :
    ∑ e ∈ range (n + 1), g e = ∑ f ∈ range (n - j + 1), g (j + f) := by
  rw [range_eq_Ico, ← sum_Ico_consecutive g (Nat.zero_le j) (by omega : j ≤ n + 1),
    show ∑ e ∈ Ico 0 j, g e = 0 from sum_eq_zero fun e he ↦ hz e (by simp at he; omega),
    zero_add, sum_Ico_eq_sum_range]
  simp only [show n + 1 - j = n - j + 1 by omega]

/-- The scalar coefficient identity underlying the depth-`n` commutator collapse. -/
theorem higherZhuGenJsumScalar (n t j : ℕ) (hj : j ≤ n) :
    (-1 : K) ^ j * (Nat.choose (j + n) n : K) * (Nat.choose (n + j + t) t : K) =
      ∑ e ∈ range (n + 1), higherZhuNu n t e * (Nat.choose e j : K) := by
  rw [higherZhuReindexDrop n j hj
    (fun e => higherZhuNu n t e * (Nat.choose e j : K))
    (fun e he => by simp only [Nat.choose_eq_zero_of_lt he, Nat.cast_zero, mul_zero])]
  have hrew : ∀ f ∈ range (n - j + 1),
      higherZhuNu n t (j + f) * (Nat.choose (j + f) j : K) =
        ((-1 : K) ^ j * (Nat.choose (2 * n + 1 + t) n : K) *
          (Nat.choose (n + t) n : K) * (n + t + 1 : ℕ) * (Nat.choose n j : K)) *
          ((-1 : K) ^ f * (Nat.choose (n - j) f : K) / ((n + t + j + 1 : ℕ) + f : ℕ)) := by
    intro f _
    rw [higherZhuNu]
    have hcm : (Nat.choose n (j + f) : K) * (Nat.choose (j + f) j : K) =
        (Nat.choose n j : K) * (Nat.choose (n - j) f : K) := by
      have h : Nat.choose n (j + f) * Nat.choose (j + f) j =
          Nat.choose n j * Nat.choose (n - j) f := by
        rw [Nat.choose_mul (by omega : j ≤ j + f), show j + f - j = f by omega]
      exact_mod_cast h
    have hcast : ((n + t + (j + f) + 1 : ℕ) : K) =
        ((n + t + j + 1 : ℕ) : K) + f := by
      push_cast
      ring
    have hden : ((n + t + j + 1 : ℕ) : K) + f ≠ 0 := by
      rw [← hcast]
      exact_mod_cast (by omega : 0 < n + t + (j + f) + 1).ne'
    have hcast' : ((n + t + j + 1 + f : ℕ) : K) =
        ((n + t + j + 1 : ℕ) : K) + f := by
      push_cast
      ring
    rw [hcast, pow_add]
    field_simp [hden]
    ring_nf at hcm hcast' ⊢
    rw [hcm, hcast']
    ring
  rw [sum_congr rfl hrew, ← mul_sum, higherZhuAltBetaSum (n - j) (n + t + j + 1) (by omega)]
  have hprod :
      (range (n - j + 1)).prod
          (fun f ↦ (((n + t + j + 1 : ℕ) + f : ℕ) : K)) =
        ((2 * n + t + 1).factorial : K) / ((n + t + j).factorial : K) := by
    rw [eq_div_iff (by exact_mod_cast (Nat.factorial_pos (n + t + j)).ne')]
    have hfac :=
      Nat.cast_prod_range_add_mul_factorial (R := K) (n + t + j) (n - j + 1)
    rw [show n + t + j + (n - j + 1) = 2 * n + t + 1 by omega] at hfac
    calc
      (range (n - j + 1)).prod
            (fun f ↦ (((n + t + j + 1 : ℕ) + f : ℕ) : K)) *
          ((n + t + j).factorial : K) =
          (∏ f ∈ range (n - j + 1),
              (((n + t + j : ℕ) : K) + (((f : ℕ) : K) + 1))) *
            ((n + t + j).factorial : K) := by
              congr 1
              exact prod_congr rfl fun f _ ↦ by push_cast; ring
      _ = ((2 * n + t + 1).factorial : K) := hfac
  rw [hprod]
  have hnat := higherZhuGenJsumNat n t j hj
  have hnatK :
      (Nat.choose (j + n) n : K) * (Nat.choose (n + j + t) t : K) *
          ((2 * n + t + 1).factorial : K) =
        (Nat.choose (2 * n + 1 + t) n : K) * (Nat.choose (n + t) n : K) *
          ((n + t + 1 : ℕ) : K) * (Nat.choose n j : K) * ((n - j).factorial : K) *
            ((n + t + j).factorial : K) := by
    exact_mod_cast hnat
  have hfacne : ((2 * n + t + 1).factorial : K) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (2 * n + t + 1)).ne'
  have hfacne2 : ((n + t + j).factorial : K) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (n + t + j)).ne'
  field_simp [hfacne, hfacne2]
  rw [hnatK]

/-- Collapse the full depth-`n` commutator coefficient family to shifted higher-pole
coefficients.  The integer lower index allows the identity to be used for arbitrary conformal
weights, including negative ones. -/
theorem higherZhuGenJsum (n t : ℕ) (x : K) (y : ℤ) :
    (∑ j ∈ range (n + 1),
        ((-1 : K) ^ j * (Nat.choose (j + n) n : K) * (Nat.choose (n + j + t) t : K)) *
          chooseIntLower x (y + j)) =
      ∑ e ∈ range (n + 1),
        higherZhuNu n t e * chooseIntLower (x + e) (y + e) := by
  have hcoeff : ∀ j ∈ Finset.range (n + 1),
      (-1 : K) ^ j * (Nat.choose (j + n) n : K) * (Nat.choose (n + j + t) t : K) =
        ∑ e ∈ range (n + 1), higherZhuNu n t e * (Nat.choose e j : K) := by
    intro j hj
    exact higherZhuGenJsumScalar n t j (by simp only [mem_range] at hj; omega)
  have htruncate : ∀ e ∈ Finset.range (n + 1),
      (∑ j ∈ range (n + 1), (Nat.choose e j : K) * chooseIntLower x (y + j)) =
        ∑ j ∈ range (e + 1), (Nat.choose e j : K) * chooseIntLower x (y + j) := by
    intro e he
    symm
    refine sum_subset (range_mono (by simp only [mem_range] at he; omega)) ?_
    intro j hj hnmem
    have hej : e < j := by
      simp only [mem_range] at hj hnmem
      omega
    simp only [Nat.choose_eq_zero_of_lt hej, Nat.cast_zero, zero_mul]
  calc
    (∑ j ∈ range (n + 1),
        ((-1 : K) ^ j * (Nat.choose (j + n) n : K) * (Nat.choose (n + j + t) t : K)) *
          chooseIntLower x (y + j)) =
        ∑ j ∈ range (n + 1),
          (∑ e ∈ range (n + 1), higherZhuNu n t e * (Nat.choose e j : K)) *
            chooseIntLower x (y + j) := by
              exact sum_congr rfl fun j hj ↦ congrArg
                (fun c : K ↦ c * chooseIntLower x (y + j)) (hcoeff j hj)
    _ = ∑ j ∈ range (n + 1), ∑ e ∈ range (n + 1),
          higherZhuNu n t e * (Nat.choose e j : K) * chooseIntLower x (y + j) := by
            exact sum_congr rfl fun j _ ↦ by rw [sum_mul]
    _ = ∑ e ∈ range (n + 1), ∑ j ∈ range (n + 1),
          higherZhuNu n t e * (Nat.choose e j : K) * chooseIntLower x (y + j) := by
            rw [sum_comm]
    _ = ∑ e ∈ range (n + 1), higherZhuNu n t e *
          (∑ j ∈ range (n + 1), (Nat.choose e j : K) * chooseIntLower x (y + j)) := by
            exact sum_congr rfl fun e _ ↦ by rw [mul_sum]; ring
    _ = ∑ e ∈ range (n + 1), higherZhuNu n t e *
          (∑ j ∈ range (e + 1), (Nat.choose e j : K) * chooseIntLower x (y + j)) := by
            exact sum_congr rfl fun e he ↦ congrArg
              (fun c : K ↦ higherZhuNu n t e * c) (htruncate e he)
    _ = ∑ e ∈ range (n + 1),
          higherZhuNu n t e * chooseIntLower (x + e) (y + e) := by
            exact sum_congr rfl fun e _ ↦ congrArg
              (fun c : K ↦ higherZhuNu n t e * c)
                (chooseIntLower_diag_vandermonde x y e).symm

/-- The complete coefficient collapse for one Borcherds-commutator slice.  The outer exponent
`a` is natural, while `x` and the mode number `m` are unrestricted. -/
theorem higherZhuCommutatorCoefficient (a n s : ℕ) (x : K) (m : ℤ) :
    (∑ j ∈ range (n + 1),
        ((-1 : K) ^ j * (Nat.choose (j + n) n : K)) *
          ∑ p ∈ range (a + 1),
            (Nat.choose a p : K) *
              chooseIntLower x (m - p + 3 * n + 3 + j + s) *
                _root_.Ring.choose ((p : K) - (n + j + 1 : ℕ)) s) =
      ∑ t ∈ range (s + 1),
        ((-1 : K) ^ t * (Nat.choose a (s - t) : K)) *
          ∑ e ∈ range (n + 1), higherZhuNu n t e *
            chooseIntLower ((a : K) + x - (s - t : ℕ) + e)
              (m + 3 * n + 3 + t + e) := by
  calc
    (∑ j ∈ range (n + 1),
        ((-1 : K) ^ j * (Nat.choose (j + n) n : K)) *
          ∑ p ∈ range (a + 1),
            (Nat.choose a p : K) *
              chooseIntLower x (m - p + 3 * n + 3 + j + s) *
                _root_.Ring.choose ((p : K) - (n + j + 1 : ℕ)) s) =
      ∑ j ∈ range (n + 1),
        ((-1 : K) ^ j * (Nat.choose (j + n) n : K)) *
          ∑ t ∈ range (s + 1),
            (-1 : K) ^ t * (Nat.choose (n + j + t) t : K) *
              (Nat.choose a (s - t) : K) *
                chooseIntLower ((a : K) + x - (s - t : ℕ))
                  (m + 3 * n + 3 + j + t) := by
        exact sum_congr rfl fun j _ ↦ congrArg
          (fun c : K ↦ ((-1 : K) ^ j * (Nat.choose (j + n) n : K)) * c)
          (higherZhuGenVandermonde a n j s x m)
    _ = ∑ t ∈ range (s + 1),
        ((-1 : K) ^ t * (Nat.choose a (s - t) : K)) *
          ∑ j ∈ range (n + 1),
            ((-1 : K) ^ j * (Nat.choose (j + n) n : K) *
              (Nat.choose (n + j + t) t : K)) *
                chooseIntLower ((a : K) + x - (s - t : ℕ))
                  ((m + 3 * n + 3 + t) + j) := by
        rw [show (∑ j ∈ range (n + 1),
              ((-1 : K) ^ j * (Nat.choose (j + n) n : K)) *
                ∑ t ∈ range (s + 1),
                  (-1 : K) ^ t * (Nat.choose (n + j + t) t : K) *
                    (Nat.choose a (s - t) : K) *
                      chooseIntLower ((a : K) + x - (s - t : ℕ))
                        (m + 3 * n + 3 + j + t)) =
            ∑ j ∈ range (n + 1), ∑ t ∈ range (s + 1),
              ((-1 : K) ^ j * (Nat.choose (j + n) n : K)) *
                ((-1 : K) ^ t * (Nat.choose (n + j + t) t : K) *
                  (Nat.choose a (s - t) : K) *
                    chooseIntLower ((a : K) + x - (s - t : ℕ))
                      (m + 3 * n + 3 + j + t)) by
              exact sum_congr rfl fun j _ ↦ mul_sum _ _ _]
        rw [sum_comm]
        exact sum_congr rfl fun t _ ↦ by
          rw [mul_sum]
          exact sum_congr rfl fun j _ ↦ by
            rw [show m + 3 * (n : ℤ) + 3 + (j : ℤ) + (t : ℤ) =
              (m + 3 * (n : ℤ) + 3 + (t : ℤ)) + (j : ℤ) by ring]
            ring
    _ = ∑ t ∈ range (s + 1),
        ((-1 : K) ^ t * (Nat.choose a (s - t) : K)) *
          ∑ e ∈ range (n + 1), higherZhuNu n t e *
            chooseIntLower ((a : K) + x - (s - t : ℕ) + e)
              (m + 3 * n + 3 + t + e) := by
        exact sum_congr rfl fun t _ ↦ congrArg
          (fun c : K ↦ ((-1 : K) ^ t * (Nat.choose a (s - t) : K)) * c)
          (higherZhuGenJsum n t ((a : K) + x - (s - t : ℕ))
            (m + 3 * n + 3 + t))

end TauCeti.Ring
