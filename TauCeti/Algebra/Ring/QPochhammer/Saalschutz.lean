/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The terminating q-Pfaff–Saalschütz identity

`TauCeti.sum_gaussianBinomial_mul_qPochhammer_saalschutz` gives the denominator-free identity
with native Gaussian binomials and finite q-Pochhammer products over any commutative ring.
It evaluates the inner sum in `TauCeti.mem_baileyPair_baileyStepAlpha_baileyStepBeta`.

## References

* [NIST DLMF, (17.7.4)](https://dlmf.nist.gov/17.7.E4) gives the terminating
  q-Pfaff–Saalschütz sum in quotient form.
* Axiom Math, [denominator-free q-Pfaff–Saalschütz
  identity](https://github.com/AxiomMath/RogersRamanujan-artifacts/blob/c85c657fdcf7f523b0686f815bf6d92da370f36e/pfaff-saalschuetz/solution.lean#L151-L308)
  (MIT-licensed telescoping proof adapted to the native Gaussian and Pochhammer products).
-/

public section

namespace TauCeti

open Finset

variable {R : Type*} [CommRing R]

private noncomputable def saalschutzTerm (a b c q : R) (n k : ℕ) : R :=
  gaussianBinomial q n k * qPochhammer a q k * qPochhammer b q k *
    c ^ k * qPochhammer c q (n - k) * qPochhammer (a * b * c * q ^ k) q (n - k)

private theorem saalschutzTerm_eq_zero_of_lt (a b c q : R) {n k : ℕ} (h : n < k) :
    saalschutzTerm a b c q n k = 0 := by
  simp only [saalschutzTerm, gaussianBinomial_eq_zero_of_lt q h, zero_mul]

private noncomputable def saalschutzBoundary (a b c q : R) (n : ℕ) : ℕ → R
  | 0 => 0
  | k + 1 =>
    -c * q ^ (n - k) * (1 - a * q ^ k) * (1 - b * q ^ k) * saalschutzTerm a b c q n k

private theorem saalschutzTerm_zero (a b c q : R) (n : ℕ) :
    saalschutzTerm a b c q (n + 1) 0 -
        (1 - a * c * q ^ n) * (1 - b * c * q ^ n) * saalschutzTerm a b c q n 0 =
      saalschutzBoundary a b c q n 1 - saalschutzBoundary a b c q n 0 := by
  simp only [saalschutzTerm, saalschutzBoundary, gaussianBinomial_zero_right, qPochhammer_zero,
    pow_zero, mul_one, one_mul, Nat.sub_zero, sub_zero, qPochhammer_succ]
  ring

private theorem saalschutzTerm_last (a b c q : R) (n : ℕ) :
    saalschutzTerm a b c q (n + 1) (n + 1) -
        (1 - a * c * q ^ n) * (1 - b * c * q ^ n) * saalschutzTerm a b c q n (n + 1) =
      saalschutzBoundary a b c q n (n + 2) - saalschutzBoundary a b c q n (n + 1) := by
  simp only [saalschutzBoundary, saalschutzTerm_eq_zero_of_lt a b c q (Nat.lt_succ_self n),
    mul_zero, sub_zero]
  simp only [saalschutzTerm, gaussianBinomial_self, Nat.sub_self, qPochhammer_zero, pow_zero,
    mul_one, one_mul, qPochhammer_succ, pow_succ]
  ring

private theorem saalschutzTerm_inner (a b c q : R) (k m : ℕ) :
    saalschutzTerm a b c q (k + 1 + m + 1) (k + 1) -
        (1 - a * c * q ^ (k + 1 + m)) * (1 - b * c * q ^ (k + 1 + m)) *
          saalschutzTerm a b c q (k + 1 + m) (k + 1) =
      saalschutzBoundary a b c q (k + 1 + m) (k + 2) -
        saalschutzBoundary a b c q (k + 1 + m) (k + 1) := by
  have e₁ : k + 1 + m + 1 - (k + 1) = m + 1 := by omega
  have e₂ : k + 1 + m - (k + 1) = m := by omega
  have e₃ : k + 1 + m - k = m + 1 := by omega
  have hp : q ^ (k + 1 + m) = q ^ k * q * q ^ m := by rw [pow_add, pow_succ]
  have hshift :
      qPochhammer (a * b * c * q ^ k) q (m + 1) =
        (1 - a * b * c * q ^ k) * qPochhammer (a * b * c * q ^ (k + 1)) q m := by
    rw [qPochhammer_succ', pow_succ, mul_assoc (a * b * c)]
  simp only [saalschutzTerm, saalschutzBoundary, gaussianBinomial_succ_succ,
    e₁, e₂, e₃, hp, hshift, qPochhammer_succ, pow_succ]
  have hadj := gaussianBinomial_succ_right_eq q (k + 1 + m) k
  rw [e₃, pow_succ, pow_succ] at hadj
  linear_combination
    (-c * (1 - a * q ^ k) * (1 - b * q ^ k) * (1 - c * q ^ m) *
      qPochhammer a q k * qPochhammer b q k * c ^ k *
      qPochhammer c q m * qPochhammer (a * b * c * (q ^ k * q)) q m) * hadj

private theorem saalschutzTerm_step (a b c q : R) (n k : ℕ) :
    saalschutzTerm a b c q (n + 1) k -
        (1 - a * c * q ^ n) * (1 - b * c * q ^ n) * saalschutzTerm a b c q n k =
      saalschutzBoundary a b c q n (k + 1) - saalschutzBoundary a b c q n k := by
  cases k with
  | zero => exact saalschutzTerm_zero a b c q n
  | succ k =>
    rcases lt_trichotomy k n with h | rfl | h
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_iff.mpr h)
      simpa only [hm, Nat.succ_eq_add_one] using saalschutzTerm_inner a b c q k m
    · exact saalschutzTerm_last a b c q k
    · have h' : n + 1 < k + 1 := Nat.succ_lt_succ h
      simp only [saalschutzBoundary, saalschutzTerm_eq_zero_of_lt a b c q h,
        saalschutzTerm_eq_zero_of_lt a b c q h',
        saalschutzTerm_eq_zero_of_lt a b c q (h.trans (Nat.lt_succ_self k)), mul_zero, sub_zero]

private theorem saalschutzSum_succ (a b c q : R) (n : ℕ) :
    ∑ k ∈ range (n + 2), saalschutzTerm a b c q (n + 1) k =
      (1 - a * c * q ^ n) * (1 - b * c * q ^ n) *
        ∑ k ∈ range (n + 1), saalschutzTerm a b c q n k := by
  have hzero := saalschutzTerm_eq_zero_of_lt a b c q (Nat.lt_succ_self n)
  have hextend : (∑ k ∈ range (n + 1), saalschutzTerm a b c q n k) =
      ∑ k ∈ range (n + 2), saalschutzTerm a b c q n k := by
    rw [sum_range_succ _ (n + 1), hzero, add_zero]
  rw [hextend, ← sub_eq_zero]
  calc
    _ = ∑ k ∈ range (n + 2),
        (saalschutzBoundary a b c q n (k + 1) - saalschutzBoundary a b c q n k) := by
      simp only [mul_sum, ← sum_sub_distrib, saalschutzTerm_step]
    _ = 0 := by
      rw [sum_range_sub]
      simp [saalschutzBoundary, hzero]

/-- The terminating q-Pfaff–Saalschütz identity with all denominators cleared. It holds in
any commutative ring, including at a zero base and at roots of unity. -/
theorem sum_gaussianBinomial_mul_qPochhammer_saalschutz (a b c q : R) (n : ℕ) :
    ∑ k ∈ range (n + 1),
      gaussianBinomial q n k * qPochhammer a q k * qPochhammer b q k *
        c ^ k * qPochhammer c q (n - k) * qPochhammer (a * b * c * q ^ k) q (n - k) =
      qPochhammer (a * c) q n * qPochhammer (b * c) q n := by
  simp only [← saalschutzTerm.eq_def]
  induction n with
  | zero => simp [saalschutzTerm]
  | succ n ih =>
    rw [saalschutzSum_succ, ih, qPochhammer_succ, qPochhammer_succ]
    ring

end TauCeti
