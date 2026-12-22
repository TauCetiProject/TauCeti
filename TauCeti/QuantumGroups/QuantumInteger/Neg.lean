/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Factorial

import Mathlib.Data.Nat.Choose.Basic

/-!
# Quantum factorials and divided powers at the parameter `-q`

Changing the sign of the parameter changes the symmetric quantum integers, the quantum factorials
and the quantum divided powers by signs. For the parameters `qᵢ = q^d` of a Cartan datum, the
factorial `[n]!` at `(-q)^d` is `(-1)^(d * n(n-1)/2)` times the one at `q^d`.

## Main results

* `TauCeti.quantumInteger_neg_parameter`: `[r]_(-q) = (-1)^(r+1) [r]_q`.
* `TauCeti.quantumFactorial_neg_pow`: `[n]_((-q)^d)! = (-1)^(d * n(n-1)/2) [n]_(q^d)!`.
* `TauCeti.quantumDividedPower_neg_pow`: the same sign for the divided powers `x^(n)`.
-/

public section

open Finset

namespace TauCeti

section Field

variable {K : Type*} [Field K]

/-- Changing the sign of the parameter multiplies `[r]_q` by `(-1)^(r+1)`. -/
theorem quantumInteger_neg_parameter (q : K) (r : ℤ) :
    quantumInteger (-q) r = (-1) ^ (r + 1) * quantumInteger q r := by
  have h (n : ℤ) : (-q) ^ n = (-1) ^ n * q ^ n := by rw [← mul_zpow, neg_one_mul]
  have hr : (-1 : K) ^ (-r) = (-1) ^ r := by rw [zpow_neg, ← inv_zpow, inv_neg_one]
  rw [quantumInteger_def, quantumInteger_def, h, h, hr, inv_neg, ← mul_sub,
    show -q - -q⁻¹ = -(q - q⁻¹) by ring, div_neg, zpow_add_one₀ (neg_ne_zero.2 one_ne_zero)]
  ring

/-- Changing the sign of the parameter multiplies `[n]_q!` by `(-1)^(n(n-1)/2)`. -/
theorem quantumFactorial_neg (q : K) (n : ℕ) :
    quantumFactorial (-q) n = (-1) ^ n.choose 2 * quantumFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (-1 : K) ^ ((n : ℤ) + 1 + 1) = (-1) ^ n := by
      rw [add_assoc, zpow_add₀ (neg_ne_zero.2 one_ne_zero), zpow_natCast]; norm_num
    rw [quantumFactorial_succ, quantumFactorial_succ, ih, quantumInteger_neg_parameter, h,
      Nat.choose_succ_succ' n 1, Nat.choose_one_right, pow_add]
    ring

/-- The quantum factorial at `(-q)^d` is `(-1)^(d * n(n-1)/2)` times the one at `q^d`. -/
theorem quantumFactorial_neg_pow (q : K) (d n : ℕ) :
    quantumFactorial ((-q) ^ d) n = (-1) ^ (d * n.choose 2) * quantumFactorial (q ^ d) n := by
  rcases d.even_or_odd with hd | hd
  · rw [hd.neg_pow, (hd.mul_right _).neg_one_pow, one_mul]
  · rw [hd.neg_pow, quantumFactorial_neg, pow_mul, hd.neg_one_pow]

/-- The divided power `x^(n)` at `(-q)^d` is `(-1)^(d * n(n-1)/2)` times the one at `q^d`. -/
theorem quantumDividedPower_neg_pow {A : Type*} [Semiring A] [Algebra K A] (q : K) (d : ℕ) (x : A)
    (n : ℕ) :
    quantumDividedPower ((-q) ^ d) x n =
      (-1 : K) ^ (d * n.choose 2) • quantumDividedPower (q ^ d) x n := by
  rw [quantumDividedPower_def, quantumDividedPower_def, quantumFactorial_neg_pow, mul_inv, mul_smul,
    ← inv_pow, inv_neg_one]

/-- Not being a root of unity is unchanged by a change of sign of the parameter. -/
theorem isGenericQuantumParameter_neg_pow {q : K} {d : ℕ}
    (h : IsGenericQuantumParameter (q ^ d)) : IsGenericQuantumParameter ((-q) ^ d) := by
  have h2 : ((-q) ^ d) ^ 2 = (q ^ d) ^ 2 := by rw [pow_right_comm, neg_sq, pow_right_comm]
  refine isGenericQuantumParameter_iff.2 ⟨fun h0 => pow_ne_zero 2 h.ne_zero ?_, fun n hn h1 =>
    h.pow_ne_one (n := 2 * n) (by omega) ?_⟩
  · rw [← h2, h0, zero_pow two_ne_zero]
  · rw [pow_mul, ← h2, pow_right_comm, h1, one_pow]

end Field

section Map

variable {K L : Type*} [Field K] [Field L]

/-- In an algebra over a field extension `L` of `K`, the divided powers over `K` at `q` are those
over `L` at the image of `q`. -/
theorem quantumDividedPower_algebraMap [Algebra K L] {A : Type*} [Semiring A] [Algebra K A]
    [Algebra L A] [IsScalarTower K L A] (q : K) (x : A) (n : ℕ) :
    quantumDividedPower (algebraMap K L q) x n = quantumDividedPower q x n := by
  rw [quantumDividedPower_def, quantumDividedPower_def, ← RingHom.map_quantumFactorial, ← map_inv₀,
    algebraMap_smul]

end Map

end TauCeti
