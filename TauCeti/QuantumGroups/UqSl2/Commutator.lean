/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Basic
public import TauCeti.QuantumGroups.UqSl2.Basic

import Mathlib.Tactic

/-!
# Commuting powers in `U_q(sl₂)`

This file gives both closed formulas for commuting the raising and lowering generators
past powers of each other.  It is the calculation that detects the highest weight of a finite
lowering string, and is also used in the finite-dimensional complete-reducibility argument.
We also record a parameter-free form, valid even at `q = ±1`, that only remembers that the
correction term is `F ^ n` times a combination of `K` and `K⁻¹`.
Finally we commute `F ^ a` past an integer power of the group-like element `K`.

The convention follows A. Virelizier, *Quantum groups*, Section 2.4.
-/

public section

namespace TauCeti.UqSl2

variable {q : ℂ}

/-- Commuting `K` past a natural power of `F`. -/
theorem k_mul_f_pow (r : ℕ) :
    k q * f q ^ r = (q⁻¹ ^ 2) ^ r • (f q ^ r * k q) := by
  have h : SemiconjBy (k q) (f q) (q⁻¹ ^ 2 • f q) := by
    rw [SemiconjBy, k_mul_f, smul_mul_assoc]
  rw [(h.pow_right r).eq, smul_pow, smul_mul_assoc]

/-- Commuting `K⁻¹` past a natural power of `F`. -/
theorem kInv_mul_f_pow (r : ℕ) :
    kInv q * f q ^ r = (q ^ 2) ^ r • (f q ^ r * kInv q) := by
  have h : SemiconjBy (kInv q) (f q) (q ^ 2 • f q) := by
    rw [SemiconjBy, kInv_mul_f, smul_mul_assoc]
  rw [(h.pow_right r).eq, smul_pow, smul_mul_assoc]

private theorem commutator_k_coefficient (r : ℕ) :
    (q - q⁻¹)⁻¹ + quantumInteger q (r + 1) * (q - q⁻¹)⁻¹ * q⁻¹ ^ 2 * q⁻¹ ^ r =
    quantumInteger q (r + 1 + 1) * (q - q⁻¹)⁻¹ * q⁻¹ ^ (r + 1) := by
  rcases eq_or_ne (q - q⁻¹) 0 with hq | hq
  · simp [hq]
  have hq0 := ne_zero_of_sub_inv_ne_zero hq
  have h := quantumInteger_natCast_succ hq (r + 1)
  push_cast at h
  rw [h]
  simp only [inv_pow]
  field_simp [hq0]
  ring

private theorem commutator_kInv_coefficient (r : ℕ) :
    (q - q⁻¹)⁻¹ + quantumInteger q (r + 1) * (q - q⁻¹)⁻¹ * q ^ 2 * q ^ r =
    quantumInteger q (r + 1 + 1) * (q - q⁻¹)⁻¹ * q ^ (r + 1) := by
  rcases eq_or_ne (q - q⁻¹) 0 with hq | hq
  · simp [hq]
  have hq0 := ne_zero_of_sub_inv_ne_zero hq
  have h := quantumInteger_natCast_succ (q := q⁻¹) (by rwa [inv_inv, ← neg_sub, neg_ne_zero])
    (r + 1)
  push_cast [quantumInteger_inv, inv_inv] at h
  rw [h]
  simp only [inv_pow]
  field_simp [hq0]
  ring

/-- The commutator formula for `E` and a natural power of `F`:
`E F^r = F^r E + [r]_q F^(r-1) (q^(1-r) K - q^(r-1) K⁻¹) / (q-q⁻¹)`. -/
theorem e_mul_f_pow (r : ℕ) :
    e q * f q ^ r = f q ^ r * e q +
      (quantumInteger q r * (q - q⁻¹)⁻¹) • (f q ^ (r - 1) *
        (q⁻¹ ^ (r - 1) • k q - q ^ (r - 1) • kInv q)) := by
  rcases eq_or_ne (q - q⁻¹) 0 with hq | hq
  · -- At `q = ±1` the defining relation makes `E` and `F` commute, and `(q - q⁻¹)⁻¹ = 0`.
    have hef : Commute (e q) (f q) := by
      have := e_mul_f_sub_f_mul_e (q := q)
      rw [hq, inv_zero, zero_smul, sub_eq_zero] at this
      exact this
    simp [hq, (hef.pow_right r).eq]
  induction r with
  | zero => simp
  | succ r ih =>
    -- The first nontrivial power is precisely the defining commutator relation.
    have hef : e q * f q = f q * e q + (q - q⁻¹)⁻¹ • (k q - kInv q) :=
      eq_add_of_sub_eq' e_mul_f_sub_f_mul_e
    rcases r with _ | r
    · simpa [quantumInteger_one hq] using hef
    have hf (n : ℕ) (x : UqSl2 q) : f q ^ n * (f q * x) = f q ^ (n + 1) * x := by
      rw [← mul_assoc, ← pow_succ]
    -- The `K` and `K⁻¹` coefficients are two forms of the quantum-integer recurrence.
    have hk := commutator_k_coefficient (q := q) r
    have hkInv := commutator_kInv_coefficient (q := q) r
    rw [pow_succ, ← mul_assoc, ih]
    simp only [Nat.add_sub_cancel, add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc,
      mul_smul_comm, mul_assoc, hef, k_mul_f, kInv_mul_f, smul_sub, smul_smul, hf]
    push_cast
    linear_combination (norm := module)
      hk • (f q ^ (r + 1) * k q) - hkInv • (f q ^ (r + 1) * kInv q)

private theorem f_mul_e_pow (r : ℕ) :
    f q * e q ^ r = e q ^ r * f q +
      (quantumInteger q r * (q - q⁻¹)⁻¹) • (e q ^ (r - 1) *
        (q⁻¹ ^ (r - 1) • kInv q - q ^ (r - 1) • k q)) := by
  have hfe : f q * e q - e q * f q = (q - q⁻¹)⁻¹ • (kInv q - k q) := by
    linear_combination (norm := module) -e_mul_f_sub_f_mul_e (q := q)
  rcases eq_or_ne (q - q⁻¹) 0 with hq | hq
  · -- At `q = ±1` the defining relation makes `E` and `F` commute, and `(q - q⁻¹)⁻¹ = 0`.
    have hef : Commute (f q) (e q) := by
      have := hfe
      rw [hq, inv_zero, zero_smul, sub_eq_zero] at this
      exact this
    simp [hq, (hef.pow_right r).eq]
  induction r with
  | zero => simp
  | succ r ih =>
    -- The first nontrivial power is precisely the defining commutator relation.
    have hef : f q * e q = e q * f q + (q - q⁻¹)⁻¹ • (kInv q - k q) :=
      eq_add_of_sub_eq' hfe
    rcases r with _ | r
    · simpa [quantumInteger_one hq] using hef
    have hf (n : ℕ) (x : UqSl2 q) : e q ^ n * (e q * x) = e q ^ (n + 1) * x := by
      rw [← mul_assoc, ← pow_succ]
    -- The `K` and `K⁻¹` coefficients are two forms of the quantum-integer recurrence.
    have hk := commutator_k_coefficient (q := q) r
    have hkInv := commutator_kInv_coefficient (q := q) r
    rw [pow_succ, ← mul_assoc, ih]
    simp only [Nat.add_sub_cancel, add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc,
      mul_smul_comm, mul_assoc, hef, kInv_mul_e, k_mul_e, smul_sub, smul_smul, hf]
    push_cast
    linear_combination (norm := module)
      hk • (e q ^ (r + 1) * kInv q) - hkInv • (e q ^ (r + 1) * k q)

/-- Commuting a natural power of `E` past `F`. This includes the totalized cases `q = ±1`. -/
theorem e_pow_mul_f (r : ℕ) :
    e q ^ r * f q = f q * e q ^ r +
      (quantumInteger q r * (q - q⁻¹)⁻¹) • (e q ^ (r - 1) *
        (q ^ (r - 1) • k q - q⁻¹ ^ (r - 1) • kInv q)) := by
  have h := f_mul_e_pow (q := q) r
  simp only [mul_sub, smul_sub] at h ⊢
  linear_combination (norm := module) -h

/-- Commuting `K` past a natural power of `E`. -/
theorem k_mul_e_pow (r : ℕ) :
    k q * e q ^ r = (q ^ 2) ^ r • (e q ^ r * k q) := by
  have h : SemiconjBy (k q) (e q) (q ^ 2 • e q) := by
    rw [SemiconjBy, k_mul_e, smul_mul_assoc]
  rw [(h.pow_right r).eq, smul_pow, smul_mul_assoc]

/-- Commuting `E` past a positive power of `F` leaves a correction `F ^ n (α K + β K⁻¹)` for some
`α β : ℂ`, for every `q`, including `q = ±1`, where the correction vanishes and one may take
`α = β = 0`. -/
theorem exists_e_mul_f_pow_succ (n : ℕ) : ∃ α β : ℂ,
    e q * f q ^ (n + 1) = f q ^ (n + 1) * e q + f q ^ n * (α • k q + β • kInv q) := by
  refine ⟨quantumInteger q (n + 1) * (q - q⁻¹)⁻¹ * q⁻¹ ^ n,
    -(quantumInteger q (n + 1) * (q - q⁻¹)⁻¹ * q ^ n), ?_⟩
  rw [e_mul_f_pow, Nat.add_sub_cancel]
  simp only [mul_add, mul_sub, mul_smul_comm, smul_sub, smul_smul, neg_smul, mul_neg,
    Nat.cast_add, Nat.cast_one]
  abel

variable (q) in
/-- Moving `F` past an arbitrary integer power of `K` multiplies by `q ^ (2b)`. -/
theorem f_mul_kUnit_zpow (b : ℤ) :
    f q * ((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q) =
      q ^ (2 * b) •
        (((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q) * f q) := by
  by_cases hq : q = 0
  · subst hq
    simp
  have : Fact (q ≠ 0) := ⟨hq⟩
  have hk : f q * k q = q ^ (2 : ℤ) • (k q * f q) := by
    rw [k_mul_f, smul_smul, zpow_ofNat, ← mul_pow, mul_inv_cancel₀ Fact.out, one_pow, one_smul]
  have hkInv : f q * kInv q = q ^ (-2 : ℤ) • (kInv q * f q) := by
    rw [f_mul_kInv, zpow_neg, zpow_ofNat, inv_pow]
  induction b using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hExp : 2 * ((n : ℤ) + 1) = 2 * n + 2 := by ring
    calc
      f q * ((kUnit q ^ ((n : ℤ) + 1) : (UqSl2 q)ˣ) : UqSl2 q) =
          (f q * ((kUnit q ^ (n : ℤ) : (UqSl2 q)ˣ) : UqSl2 q)) * k q := by
        rw [zpow_add_one, Units.val_mul, val_kUnit, ← mul_assoc]
      _ = (q ^ (2 * (n : ℤ)) •
          (((kUnit q ^ (n : ℤ) : (UqSl2 q)ˣ) : UqSl2 q) * f q)) * k q := by
        rw [ih]
      _ = q ^ (2 * (n : ℤ)) •
          (((kUnit q ^ (n : ℤ) : (UqSl2 q)ˣ) : UqSl2 q) *
            (q ^ (2 : ℤ) • (k q * f q))) := by
        rw [smul_mul_assoc, mul_assoc, hk]
      _ = q ^ (2 * ((n : ℤ) + 1)) •
          (((kUnit q ^ ((n : ℤ) + 1) : (UqSl2 q)ˣ) : UqSl2 q) * f q) := by
        rw [hExp, zpow_add_one, Units.val_mul, val_kUnit]
        simp only [mul_smul_comm, smul_smul, mul_assoc,
          ← zpow_add₀ (Fact.out : q ≠ 0)]
  | pred n ih =>
    have hExp : 2 * (-(n : ℤ) - 1) = 2 * -n + -2 := by ring
    calc
      f q * ((kUnit q ^ (-(n : ℤ) - 1) : (UqSl2 q)ˣ) : UqSl2 q) =
          (f q * ((kUnit q ^ (-(n : ℤ)) : (UqSl2 q)ˣ) : UqSl2 q)) * kInv q := by
        rw [zpow_sub_one, Units.val_mul, val_inv_kUnit, ← mul_assoc]
      _ = (q ^ (2 * -(n : ℤ)) •
          (((kUnit q ^ (-(n : ℤ)) : (UqSl2 q)ˣ) : UqSl2 q) * f q)) * kInv q := by
        rw [ih]
      _ = q ^ (2 * -(n : ℤ)) •
          (((kUnit q ^ (-(n : ℤ)) : (UqSl2 q)ˣ) : UqSl2 q) *
            (q ^ (-2 : ℤ) • (kInv q * f q))) := by
        rw [smul_mul_assoc, mul_assoc, hkInv]
      _ = q ^ (2 * (-(n : ℤ) - 1)) •
          (((kUnit q ^ (-(n : ℤ) - 1) : (UqSl2 q)ˣ) : UqSl2 q) * f q) := by
        rw [hExp, zpow_sub_one, Units.val_mul, val_inv_kUnit]
        simp only [mul_smul_comm, smul_smul, mul_assoc,
          ← zpow_add₀ (Fact.out : q ≠ 0)]

variable (q) in
/-- Moving a natural power of `F` past an integer power of `K`. -/
theorem f_pow_mul_kUnit_zpow (a : ℕ) (b : ℤ) :
    f q ^ a * ((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q) =
      q ^ (2 * b * a) •
        (((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q) * f q ^ a) := by
  by_cases hq : q = 0
  · subst hq
    rcases a with _ | a <;> simp
  have : Fact (q ≠ 0) := ⟨hq⟩
  induction a with
  | zero => simp
  | succ a ih =>
    have hExp : 2 * b * (a + 1 : ℕ) = 2 * b + 2 * b * a := by
      push_cast
      ring
    calc
      f q ^ (a + 1) * ((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q) =
          f q ^ a * (f q * ((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q)) := by
        rw [pow_succ, mul_assoc]
      _ = f q ^ a * (q ^ (2 * b) •
          (((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q) * f q)) := by
        rw [f_mul_kUnit_zpow]
      _ = q ^ (2 * b) •
          ((f q ^ a * ((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q)) * f q) := by
        rw [mul_smul_comm, ← mul_assoc]
      _ = q ^ (2 * b) •
          ((q ^ (2 * b * a) •
            (((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q) * f q ^ a)) * f q) := by
        rw [ih]
      _ = q ^ (2 * b * (a + 1 : ℕ)) •
          (((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q) * f q ^ (a + 1)) := by
        rw [hExp, pow_succ]
        simp only [smul_mul_assoc, smul_smul, mul_assoc,
          ← zpow_add₀ (Fact.out : q ≠ 0)]

end TauCeti.UqSl2
