/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.QuantumGroups.UqSl2.Commutator
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.Tactic

/-!
# Central powers at roots of unity

The condition `q ^ (2 * l) = 1` makes the four generator powers central in the
native presentation of `UqSl2 q`. It is sufficient without genericity or primitivity,
and includes the totalized presentation at `q = ±1`. The exponent may be zero.

J. C. Jantzen, *Lectures on Quantum Groups*, GSM 6, AMS, 1996, Proposition 2.10,
printed pp. 22–23, proves this for a primitive root of order at least three.
Its proof uses the vanishing quantum integer and the commutator formulas.
The even-order remark explains the stronger central squares at `q = i`.
The generic Casimir-generated description of the center is a separate theorem.
-/

public section

namespace TauCeti.UqSl2

variable {q : ℂ}

private theorem pow_mul_smul {A : Type*} [Semiring A] [Algebra ℂ A]
    (x y : A) (c : ℂ) (h : x * y = c • (y * x)) (n : ℕ) :
    x ^ n * y = c ^ n • (y * x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih,
      smul_mul_assoc, smul_smul, pow_succ]
    simp only [mul_assoc, mul_comm (c ^ n) c]

/-- The raising power is central when `q ^ (2 * l) = 1`. -/
theorem e_pow_mem_center {l : ℕ} (hl : q ^ (2 * l) = 1) :
    e q ^ l ∈ Subalgebra.center ℂ (UqSl2 q) := by
  by_cases hq : q = 0
  · subst q
    simpa only [e_zero] using pow_mem (zero_mem (Subalgebra.center ℂ (UqSl2 (0 : ℂ)))) l
  have hc : (q ^ 2) ^ l = 1 := by simpa only [← pow_mul] using hl
  apply Subalgebra.mem_center_iff.mpr
  apply commute_of_commute_generators
  · exact (Commute.refl (e q)).pow_right l
  · change f q * e q ^ l = e q ^ l * f q
    have hzero : quantumInteger q l = 0 := by
      apply (quantumInteger_eq_zero_iff hq (l : ℤ)).mpr
      have he : (2 : ℤ) * (l : ℤ) = ((2 * l : ℕ) : ℤ) := by omega
      rw [he, zpow_natCast]
      exact hl
    rw [e_pow_mul_f, hzero]
    simp
  · change k q * e q ^ l = e q ^ l * k q
    rw [k_mul_e_pow, hc, one_smul]

/-- The lowering power is central when `q ^ (2 * l) = 1`. -/
theorem f_pow_mem_center {l : ℕ} (hl : q ^ (2 * l) = 1) :
    f q ^ l ∈ Subalgebra.center ℂ (UqSl2 q) := by
  by_cases hq : q = 0
  · subst q
    simpa only [f_zero] using pow_mem (zero_mem (Subalgebra.center ℂ (UqSl2 (0 : ℂ)))) l
  have hc : (q⁻¹ ^ 2) ^ l = 1 := by simp only [inv_pow, ← pow_mul, hl, inv_one]
  apply Subalgebra.mem_center_iff.mpr
  apply commute_of_commute_generators
  · change e q * f q ^ l = f q ^ l * e q
    have hzero : quantumInteger q l = 0 := by
      apply (quantumInteger_eq_zero_iff hq (l : ℤ)).mpr
      have he : (2 : ℤ) * (l : ℤ) = ((2 * l : ℕ) : ℤ) := by omega
      rw [he, zpow_natCast]
      exact hl
    rw [e_mul_f_pow, hzero]
    simp
  · exact (Commute.refl (f q)).pow_right l
  · change k q * f q ^ l = f q ^ l * k q
    rw [k_mul_f_pow, hc, one_smul]

/-- The weight power is central when `q ^ (2 * l) = 1`, without a nonzero assumption. -/
theorem k_pow_mem_center {l : ℕ} (hl : q ^ (2 * l) = 1) :
    k q ^ l ∈ Subalgebra.center ℂ (UqSl2 q) := by
  have hc : (q ^ 2) ^ l = 1 := by simpa only [← pow_mul] using hl
  have hi : (q⁻¹ ^ 2) ^ l = 1 := by simp only [inv_pow, hc, inv_one]
  apply Subalgebra.mem_center_iff.mpr
  apply commute_of_commute_generators
  · exact (show Commute (k q ^ l) (e q) from
      (pow_mul_smul (k q) (e q) (q ^ 2) k_mul_e l).trans (by rw [hc, one_smul])).symm
  · exact (show Commute (k q ^ l) (f q) from
      (pow_mul_smul (k q) (f q) (q⁻¹ ^ 2) k_mul_f l).trans (by rw [hi, one_smul])).symm
  · exact (Commute.refl (k q)).pow_right l

/-- The inverse weight power is central under the same condition. -/
theorem kInv_pow_mem_center {l : ℕ} (hl : q ^ (2 * l) = 1) :
    kInv q ^ l ∈ Subalgebra.center ℂ (UqSl2 q) := by
  have hc : (q ^ 2) ^ l = 1 := by simpa only [← pow_mul] using hl
  have hi : (q⁻¹ ^ 2) ^ l = 1 := by simp only [inv_pow, hc, inv_one]
  apply Subalgebra.mem_center_iff.mpr
  apply commute_of_commute_generators
  · exact (show Commute (kInv q ^ l) (e q) from
      (pow_mul_smul (kInv q) (e q) (q⁻¹ ^ 2) kInv_mul_e l).trans
        (by rw [hi, one_smul])).symm
  · exact (show Commute (kInv q ^ l) (f q) from
      (pow_mul_smul (kInv q) (f q) (q ^ 2) kInv_mul_f l).trans
        (by rw [hc, one_smul])).symm
  · exact (show Commute (k q) (kInv q) from k_mul_kInv.trans kInv_mul_k.symm).pow_right l

/-- All four generator powers are central under the symmetric root condition. -/
theorem central_powers {l : ℕ} (hl : q ^ (2 * l) = 1) :
    e q ^ l ∈ Subalgebra.center ℂ (UqSl2 q) ∧
    f q ^ l ∈ Subalgebra.center ℂ (UqSl2 q) ∧
    k q ^ l ∈ Subalgebra.center ℂ (UqSl2 q) ∧
    kInv q ^ l ∈ Subalgebra.center ℂ (UqSl2 q) :=
  ⟨e_pow_mem_center hl, f_pow_mem_center hl, k_pow_mem_center hl, kInv_pow_mem_center hl⟩

/-- Jantzen Proposition 2.10 for primitive roots. Neither oddness nor an order bound
is needed by the native totalized presentation. -/
theorem central_powers_of_isPrimitiveRoot {l : ℕ} (hq : IsPrimitiveRoot q l) :
    e q ^ l ∈ Subalgebra.center ℂ (UqSl2 q) ∧
    f q ^ l ∈ Subalgebra.center ℂ (UqSl2 q) ∧
    k q ^ l ∈ Subalgebra.center ℂ (UqSl2 q) ∧
    kInv q ^ l ∈ Subalgebra.center ℂ (UqSl2 q) := by
  apply central_powers
  rw [mul_comm 2 l, pow_mul, hq.pow_eq_one, one_pow]

/-- At `q = i` the four squares are already central, as in Jantzen's even-order remark. -/
theorem central_squares_I :
    e Complex.I ^ 2 ∈ Subalgebra.center ℂ (UqSl2 Complex.I) ∧
    f Complex.I ^ 2 ∈ Subalgebra.center ℂ (UqSl2 Complex.I) ∧
    k Complex.I ^ 2 ∈ Subalgebra.center ℂ (UqSl2 Complex.I) ∧
    kInv Complex.I ^ 2 ∈ Subalgebra.center ℂ (UqSl2 Complex.I) := by
  apply central_powers
  norm_num [pow_mul, Complex.I_sq]

/-- The explicit fourth-power centrality check in QuantumGroups §8.1. -/
theorem k_pow_four_mem_center_I :
    k Complex.I ^ 4 ∈ Subalgebra.center ℂ (UqSl2 Complex.I) := by
  simpa only [← pow_mul] using pow_mem central_squares_I.2.2.1 2

end TauCeti.UqSl2
