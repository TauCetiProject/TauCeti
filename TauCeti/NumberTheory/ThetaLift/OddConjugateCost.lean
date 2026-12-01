/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.RealSubfield
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.NumberTheory.Chebyshev.ProgressionTail

/-!
# The extra local cost at primes of odd conjugate type

The extra cost has two terms: a cubic-denominator term involving the sum of step weights,
and a logarithmic term involving the number of rows. The first is bounded using the signed
Frobenius restriction to a real dyadic layer, and the second by the size of the prime set.
These are the two corrections in the odd conjugate case of Levent Alpöge's
`Formalism.MainNotions.LocalQuadraticParts.adm11`.
-/

public section

open Finset Real NumberField _root_.IsCyclotomicExtension.Rat

namespace TauCeti

open TauCeti.IsCyclotomicExtension.Rat

/-- The logarithmic correction in the odd conjugate cost uses only the count of primes. -/
private theorem sum_oddConjugateLogCost_le (P : Finset ℕ) {X a b : ℝ} (f rows : ℕ)
    (hP : ∀ p ∈ P, (p : ℝ) ≤ X) (hb : 0 ≤ b)
    (hbudget : X * (rows : ℝ) ^ 2 * log a ≤ b) :
    ∑ p ∈ P, 2 * log p * (12 * f * (rows : ℝ) ^ 2 * logb p a) ≤ 24 * f * b := by
  have herase : ∑ p ∈ P.erase 0, 2 * log p * (12 * f * (rows : ℝ) ^ 2 * logb p a) =
      ∑ p ∈ P, 2 * log p * (12 * f * (rows : ℝ) ^ 2 * logb p a) := by
    refine sum_subset (erase_subset ..) fun p hp hnot ↦ ?_
    have hp0 : p = 0 := by simpa [mem_erase, hp] using hnot
    simp [hp0]
  rw [← herase]
  rcases (P.erase 0).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rw [h, sum_empty]
    positivity
  rcases le_or_gt (log a) 0 with ha | ha
  · refine (sum_nonpos fun q _ ↦ ?_).trans (by positivity)
    rw [← log_div_log]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (div_nonpos_of_nonpos_of_nonneg ha (log_natCast_nonneg q)))
  have hX := (Nat.cast_nonneg p).trans (hP p (mem_of_mem_erase hp))
  have hsub : P.erase 0 ⊆ Icc 1 ⌊X⌋₊ := fun q hq ↦
    mem_Icc.mpr ⟨Nat.pos_of_ne_zero (ne_of_mem_erase hq),
      Nat.le_floor (hP q (mem_of_mem_erase hq))⟩
  have hcard : (P.erase 0).card ≤ ⌊X⌋₊ := by simpa using card_le_card hsub
  have hcount := (Nat.cast_le.mpr hcard).trans (Nat.floor_le hX)
  calc
    _ ≤ ∑ _q ∈ P.erase 0, 24 * f * ((rows : ℝ) ^ 2 * log a) := by
      refine sum_le_sum fun q _ ↦ ?_
      by_cases hq : log (q : ℝ) = 0
      · simp only [hq, mul_zero, zero_mul]
        positivity
      · rw [← log_div_log]
        exact le_of_eq (by field_simp; ring)
    _ = 24 * f * (((P.erase 0).card : ℝ) * (rows : ℝ) ^ 2 * log a) := by
      rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((by gcongr : ((P.erase 0).card : ℝ) * (rows : ℝ) ^ 2 * log a ≤ _).trans hbudget)
      (by positivity)

/-- The extra contribution at primes of odd conjugate type is at most `44 * f * b` per
step, where `f` is the number of places. For each `p ∈ P`, the total step weight `W p` on the
relevant places above `p` is at most `5 * f * b`. More generally, `P` may consist of any
integers (not necessarily prime) at most `X` that are coprime to the ambient level and whose
negative Artin classes have odd order on `E`.
The dyadic size and rank bounds control the cubic term, while the cutoff budget
`X * rows² * log a ≤ b` controls the logarithmic term. -/
theorem sum_oddConjugateCost_le {L : Type*} [Field L] [NumberField L] {N : ℕ} [NeZero N]
    [_root_.IsCyclotomicExtension {N} ℚ L] {n : ℕ} (h : 2 ^ (n + 2) ∣ N)
    (E : IntermediateField ℚ L) [Normal ℚ E] (hE : realCyclotomicSubfield h ≤ E)
    (P : Finset ℕ)
    (hodd : ∀ p ∈ P, ∃ hp : p.Coprime N,
      Odd (orderOf (((galEquivZMod N L).symm (-ZMod.unitOfCoprime p hp)).restrictNormal E)))
    {x X a b : ℝ} {W : ℕ → ℝ} {k f rows : ℕ} (hk : (k : ℝ) ≤ x ^ 5) (hn : x ^ 2 ≤ (2 : ℝ) ^ n)
    (hP : ∀ p ∈ P, (p : ℝ) ≤ X) (hb : 0 ≤ b) (hW : ∀ p ∈ P, W p ≤ 5 * f * b)
    (hbudget : X * (rows : ℝ) ^ 2 * log a ≤ b) :
    ∑ p ∈ P, 2 * log p * (((k - 1 : ℕ) : ℝ) * W p / (p : ℝ) ^ 3 +
      12 * f * (rows : ℝ) ^ 2 * logb p a) ≤ 44 * f * b := by
  have hsign (p : ℕ) (hp : p ∈ P) : (p : ZMod (4 * 2 ^ n)) = 1 ∨
      (p : ZMod (4 * 2 ^ n)) = -1 := by
    obtain ⟨hc, ho⟩ := hodd p hp
    rw [show 4 * (2 : ℕ) ^ n = 2 ^ (n + 2) by rw [pow_add]; ring]
    exact natCast_eq_one_or_neg_one_of_not_two_pow_dvd_orderOf_restrictNormal (k := 0) h hc E hE
      (by rwa [zero_add, pow_one, ← even_iff_two_dvd, Nat.not_even_iff_odd])
  have hlogsum : 0 ≤ ∑ p ∈ P, log p / (p : ℝ) ^ 3 := by positivity
  have hpow : (k : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) ^ (5 / 2 : ℝ) := by
    have hx : 0 ≤ x := by
      by_contra! hneg
      exact (not_le_of_gt (Odd.pow_neg (by decide : Odd (5 : ℕ)) hneg))
        ((Nat.cast_nonneg k).trans hk)
    refine hk.trans ?_
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc
      x ^ (5 : ℕ) = (x ^ (2 : ℝ)) ^ (5 / 2 : ℝ) := by
        rw [← rpow_mul hx]
        norm_num
      _ ≤ _ := by
        rw [rpow_two]
        exact rpow_le_rpow (sq_nonneg x) hn (by norm_num)
  have hcubic := mul_sum_log_div_cube_le_of_natCast_eq_one_or_eq_neg_one hsign hpow
  have hk' : 2 * ((k - 1 : ℕ) : ℝ) * (5 * f * b) ≤ 10 * f * b * k := calc
    _ ≤ 2 * (k : ℝ) * (5 * f * b) := by gcongr; exact_mod_cast Nat.sub_le k 1
    _ = _ := by ring
  have hfirst : ∑ p ∈ P, 2 * log p * (((k - 1 : ℕ) : ℝ) * W p / (p : ℝ) ^ 3) ≤
      20 * f * b := calc
    _ ≤ ∑ p ∈ P, 2 * log p * (((k - 1 : ℕ) : ℝ) * (5 * f * b) / (p : ℝ) ^ 3) :=
      sum_le_sum fun p hp ↦ by gcongr; exact hW p hp
    _ = (2 * ((k - 1 : ℕ) : ℝ) * (5 * f * b)) * (∑ p ∈ P, log p / (p : ℝ) ^ 3) := by
      rw [mul_sum]
      exact sum_congr rfl fun p _ ↦ by ring
    _ ≤ (10 * f * b) * (k * (∑ p ∈ P, log p / (p : ℝ) ^ 3)) :=
      (mul_le_mul_of_nonneg_right hk' hlogsum).trans_eq (by ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hcubic (by positivity)).trans_eq (by ring)
  have hsecond := sum_oddConjugateLogCost_le P f rows hP hb hbudget
  simp only [mul_add, sum_add_distrib]
  linarith only [hfirst, hsecond]

end TauCeti
