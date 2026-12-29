/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Basic

import Mathlib.Tactic

/-!
# Quantum integers in power commutators

The power-commutator formula applies to elements of any algebra over a field that satisfy
the indicated raising, lowering, and weight relations. Its rank-one specializations are
the two formulas of J. C. Jantzen, *Lectures on Quantum Groups*, §1.3 (5) and (6).
-/

public section

namespace TauCeti

variable {K : Type*} [Field K] {q : K}

/-- The totalized form of `TauCeti.quantumInteger_succ_mul_inv_pow_sub`: the coefficient of `K`
at power `r + 2`, obtained from the coefficient at power `r + 1`. Both sides vanish when
`q - q⁻¹ = 0`. -/
private theorem commutator_k_coefficient (r : ℕ) :
    (q - q⁻¹)⁻¹ + quantumInteger q (r + 1) * (q - q⁻¹)⁻¹ * q⁻¹ ^ 2 * q⁻¹ ^ r =
    quantumInteger q (r + 1 + 1) * (q - q⁻¹)⁻¹ * q⁻¹ ^ (r + 1) := by
  rcases eq_or_ne (q - q⁻¹) 0 with hq | hq
  · simp [hq]
  have h := quantumInteger_succ_mul_inv_pow_sub hq (r + 1)
  push_cast at h
  linear_combination (-(q - q⁻¹)⁻¹) * h

/-- The coefficient of `K⁻¹`, obtained from `commutator_k_coefficient` at the reciprocal
parameter: `[r]_q` is invariant under `q ↦ q⁻¹` and the denominator only changes sign. -/
private theorem commutator_kInv_coefficient (r : ℕ) :
    (q - q⁻¹)⁻¹ + quantumInteger q (r + 1) * (q - q⁻¹)⁻¹ * q ^ 2 * q ^ r =
    quantumInteger q (r + 1 + 1) * (q - q⁻¹)⁻¹ * q ^ (r + 1) := by
  have h := commutator_k_coefficient (q := q⁻¹) r
  rw [inv_inv, ← neg_sub q q⁻¹, inv_neg] at h
  simp only [quantumInteger_inv] at h
  linear_combination -h

/-- If `x * y - y * x` is a scalar multiple of `u - v` and `u` and `v` scale when
moved past `y` by `q⁻²` and `q²` respectively, the correction to commuting `x` past
`y ^ r` is given by the symmetric quantum integer `quantumInteger q r`. -/
theorem mul_pow_eq_pow_mul_add_quantumInteger {A : Type*} [Ring A] [Algebra K A] {x y u v : A}
    (hxy : x * y = y * x + (q - q⁻¹)⁻¹ • (u - v))
    (hu : u * y = q⁻¹ ^ 2 • (y * u)) (hv : v * y = q ^ 2 • (y * v)) (r : ℕ) :
    x * y ^ r = y ^ r * x +
      (quantumInteger q r * (q - q⁻¹)⁻¹) • (y ^ (r - 1) *
        (q⁻¹ ^ (r - 1) • u - q ^ (r - 1) • v)) := by
  rcases eq_or_ne (q - q⁻¹) 0 with hq | hq
  · -- With zero denominator the given relation says that `x` and `y` commute.
    have hc : Commute x y :=
      (commute_iff_eq x y).mpr (by rw [hxy, hq, inv_zero, zero_smul, add_zero])
    simp [hq, (hc.pow_right r).eq]
  induction r with
  | zero => simp
  | succ r ih =>
    -- The first nontrivial power is precisely the defining commutator relation.
    rcases r with _ | r
    · simpa [quantumInteger_one hq] using hxy
    have hy (n : ℕ) (z : A) : y ^ n * (y * z) = y ^ (n + 1) * z := by
      rw [← mul_assoc, ← pow_succ]
    -- The `K` and `K⁻¹` coefficients are two forms of the quantum-integer recurrence.
    have hk := commutator_k_coefficient (q := q) r
    have hkInv := commutator_kInv_coefficient (q := q) r
    rw [pow_succ, ← mul_assoc, ih]
    simp only [Nat.add_sub_cancel, add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc,
      mul_smul_comm, mul_assoc, hxy, hu, hv, smul_sub, smul_smul, hy]
    push_cast
    linear_combination (norm := module)
      hk • (y ^ (r + 1) * u) - hkInv • (y ^ (r + 1) * v)

end TauCeti
