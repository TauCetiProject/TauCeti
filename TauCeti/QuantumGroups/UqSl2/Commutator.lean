/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Basic
public import TauCeti.QuantumGroups.UqSl2.Basic

import Mathlib.Tactic

/-!
# Commuting powers in `U_q(sl₂)`

This file gives both closed formulas for commuting the raising and lowering generators past
powers of each other. `e_mul_f_pow` is the lowering-string calculation: it moves `E` past
`F ^ r` and so detects the highest weight of a finite lowering string, and it is used in the
finite-dimensional complete-reducibility argument. `e_pow_mul_f` is its mirror image, moving a
power of `E` past `F`. Both formulas are used together to prove that the generator powers
become central at a root of unity (`TauCeti.UqSl2.e_pow_mem_center` and
`TauCeti.UqSl2.f_pow_mem_center`), where the quantum integer in the correction term vanishes.
We also record a parameter-free form, valid even at `q = ±1`, that only remembers that the
correction term is `F ^ n` times a combination of `K` and `K⁻¹`, the four formulas commuting a
weight generator past a power of `E` or of `F`, and finally the commutation of `F ^ a` with an
integer power of the group-like element `K`.

## References

The convention follows A. Virelizier, *Quantum groups*, Section 2.4.

The two power-commutator formulas are the pair of identities
`E F^r - F^r E = [r]_q F^(r-1) (q^(1-r) K - q^(r-1) K⁻¹) / (q - q⁻¹)` and
`E^r F - F E^r = [r]_q (q^(r-1) K - q^(1-r) K⁻¹) E^(r-1) / (q - q⁻¹)`, stated here as
`e_mul_f_pow` and `e_pow_mul_f`; they are J. C. Jantzen, *Lectures on Quantum Groups*,
Graduate Studies in Mathematics 6, AMS, 1996, §1.3 (5) and (6). They are the formulas used by
the proof of Jantzen's Proposition 2.10, the root-of-unity centrality statement credited in
`TauCeti/QuantumGroups/UqSl2/RootOfUnity/CentralPowers.lean`.
-/

public section

namespace TauCeti.UqSl2

variable {q : ℂ}

/-- Commuting `K` past a natural power of `F`. -/
theorem k_mul_f_pow (r : ℕ) :
    k q * f q ^ r = (q⁻¹ ^ 2) ^ r • (f q ^ r * k q) :=
  mul_pow_of_mul_eq_smul_mul k_mul_f r

/-- Commuting `K⁻¹` past a natural power of `F`. -/
theorem kInv_mul_f_pow (r : ℕ) :
    kInv q * f q ^ r = (q ^ 2) ^ r • (f q ^ r * kInv q) :=
  mul_pow_of_mul_eq_smul_mul kInv_mul_f r

/-- The totalized form of `TauCeti.quantumInteger_succ_mul_inv_pow_sub`: the coefficient of `K`
in the power-commutator formula at `r + 1`, read off from the one at `r`. Both sides vanish at
`q = ±1` and at `q = 0`, where `(q - q⁻¹)⁻¹ = 0`. -/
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

/-- The induction shared by the two power-commutator formulas.

Here `x` and `y` are the two opposite generators, and `u`, `v` the two weight elements of their
commutator, `u` being the one that `y` scales by `q⁻²`. Instantiating at `(E, F, K, K⁻¹)` gives
`e_mul_f_pow` and at `(F, E, K⁻¹, K)` gives `f_mul_e_pow`, so the base case, the degenerate
branch at `q = ±1` and the successor normalization are maintained once. -/
private theorem commutator_pow_aux {A : Type*} [Ring A] [Algebra ℂ A] {x y u v : A}
    (hxy : x * y = y * x + (q - q⁻¹)⁻¹ • (u - v))
    (hu : u * y = q⁻¹ ^ 2 • (y * u)) (hv : v * y = q ^ 2 • (y * v)) (r : ℕ) :
    x * y ^ r = y ^ r * x +
      (quantumInteger q r * (q - q⁻¹)⁻¹) • (y ^ (r - 1) *
        (q⁻¹ ^ (r - 1) • u - q ^ (r - 1) • v)) := by
  rcases eq_or_ne (q - q⁻¹) 0 with hq | hq
  · -- At `q = ±1` the defining relation makes `x` and `y` commute, and `(q - q⁻¹)⁻¹ = 0`.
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

/-- The commutator formula for `E` and a natural power of `F`:
`E F^r = F^r E + [r]_q F^(r-1) (q^(1-r) K - q^(r-1) K⁻¹) / (q-q⁻¹)`. -/
theorem e_mul_f_pow (r : ℕ) :
    e q * f q ^ r = f q ^ r * e q +
      (quantumInteger q r * (q - q⁻¹)⁻¹) • (f q ^ (r - 1) *
        (q⁻¹ ^ (r - 1) • k q - q ^ (r - 1) • kInv q)) :=
  commutator_pow_aux (eq_add_of_sub_eq' e_mul_f_sub_f_mul_e) k_mul_f kInv_mul_f r

/-- The same formula with the roles of `E` and `F`, and of `K` and `K⁻¹`, exchanged. -/
private theorem f_mul_e_pow (r : ℕ) :
    f q * e q ^ r = e q ^ r * f q +
      (quantumInteger q r * (q - q⁻¹)⁻¹) • (e q ^ (r - 1) *
        (q⁻¹ ^ (r - 1) • kInv q - q ^ (r - 1) • k q)) :=
  commutator_pow_aux
    (by linear_combination (norm := module) -e_mul_f_sub_f_mul_e (q := q))
    kInv_mul_e k_mul_e r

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
    k q * e q ^ r = (q ^ 2) ^ r • (e q ^ r * k q) :=
  mul_pow_of_mul_eq_smul_mul k_mul_e r

/-- Commuting `K⁻¹` past a natural power of `E`, the fourth weight-generator formula. -/
theorem kInv_mul_e_pow (r : ℕ) :
    kInv q * e q ^ r = (q⁻¹ ^ 2) ^ r • (e q ^ r * kInv q) :=
  mul_pow_of_mul_eq_smul_mul kInv_mul_e r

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
