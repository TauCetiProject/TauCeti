/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Multiplicity
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Natural numbers and integers in `ℤ_p` up to units

A nonzero natural number `N` is `p ^ v_p(N)` times a natural number prime to `p`, and the latter is
a unit of `ℤ_p`. Hence `N` and `p ^ v_p(N)` are associated in `ℤ_[p]`, where `v_p(N)` is Mathlib's
`multiplicity p N`. A nonzero integer `a` is associated to its absolute value, and so to
`p ^ v_p(a)`, where `v_p(a)` is Mathlib's `padicValInt p a`. Consequently nonzero integers `a` and
`b` satisfy `a ∣ b` in `ℤ_[p]` exactly when `v_p(a) ≤ v_p(b)`.

## Main results

* `PadicInt.associated_natCast_pow_multiplicity`: `N` and `p ^ v_p(N)` are associated in `ℤ_[p]`
  for `N ≠ 0`.
* `PadicInt.associated_intCast_pow_padicValInt`: `a` and `p ^ v_p(a)` are associated in `ℤ_[p]`
  for an integer `a ≠ 0`.
* `PadicInt.intCast_dvd_intCast_iff_padicValInt_le`: nonzero integers `a` and `b` satisfy `a ∣ b`
  in `ℤ_[p]` exactly when `v_p(a) ≤ v_p(b)`.
* `PadicInt.natCast_dvd_pow_of_lt`: a nonzero natural number `N < p ^ (k + 1)` divides `p ^ k` in
  `ℤ_[p]`.
* `PadicInt.isSMulRegular_natCast`: on a `ℤ_p`-module without `p`-torsion, every nonzero natural
  number is a nonzerodivisor.
-/

public section

namespace PadicInt

variable {p : ℕ} [Fact p.Prime]

/-- A nonzero natural number `N` is associated in `ℤ_[p]` to `p ^ v_p(N)`: the cofactor of
`p ^ v_p(N)` in `N` is prime to `p`, so it is a unit of `ℤ_[p]`. -/
theorem associated_natCast_pow_multiplicity {N : ℕ} (hN : N ≠ 0) :
    Associated (N : ℤ_[p]) ((p : ℤ_[p]) ^ multiplicity p N) := by
  obtain ⟨c, hc, hpc⟩ := (Nat.finiteMultiplicity_iff.mpr
    ⟨(Fact.out : p.Prime).ne_one, Nat.pos_of_ne_zero hN⟩).exists_eq_pow_mul_and_not_dvd
  conv_lhs => rw [hc, Nat.cast_mul, Nat.cast_pow]
  exact associated_mul_unit_left _ _
    (isUnit_natCast_of_coprime ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hpc))

/-- A nonzero integer `a` is associated in `ℤ_[p]` to `p ^ v_p(a)`, as `a` is associated to its
absolute value. -/
theorem associated_intCast_pow_padicValInt {a : ℤ} (ha : a ≠ 0) :
    Associated (a : ℤ_[p]) ((p : ℤ_[p]) ^ padicValInt p a) := by
  have h := (Int.associated_natAbs a).map (Int.castRingHom ℤ_[p])
  simp only [eq_intCast, Int.cast_natCast] at h
  exact h.trans (associated_natCast_pow_multiplicity (Int.natAbs_ne_zero.2 ha))

/-- Nonzero integers `a` and `b` satisfy `a ∣ b` in `ℤ_[p]` exactly when `v_p(a) ≤ v_p(b)`. -/
theorem intCast_dvd_intCast_iff_padicValInt_le {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a : ℤ_[p]) ∣ (b : ℤ_[p]) ↔ padicValInt p a ≤ padicValInt p b := by
  rw [(associated_intCast_pow_padicValInt ha).dvd_iff_dvd_left, pow_p_dvd_int_iff,
    padicValInt_dvd_iff, or_iff_right hb]

/-- A nonzero natural number `N < p ^ (k + 1)` divides `p ^ k` in `ℤ_[p]`, since `v_p(N) ≤ k`.
For instance `N + 1` divides `p ^ N`. -/
theorem natCast_dvd_pow_of_lt {N k : ℕ} (hN : N ≠ 0) (hNk : N < p ^ (k + 1)) :
    (N : ℤ_[p]) ∣ (p : ℤ_[p]) ^ k := by
  rw [(associated_natCast_pow_multiplicity hN).dvd_iff_dvd_left]
  refine pow_dvd_pow _ (Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right
    (Fact.out : p.Prime).one_lt).mp ?_))
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (pow_multiplicity_dvd p N)).trans_lt hNk

/-- If `p` is a nonzerodivisor on a `ℤ_p`-module, so is every nonzero natural number `N`: such a
module is torsion-free as an abelian group. -/
theorem isSMulRegular_natCast {M : Type*} [AddCommMonoid M] [Module ℤ_[p] M]
    (hM : IsSMulRegular M (p : ℤ_[p])) {N : ℕ} (hN : N ≠ 0) : IsSMulRegular M (N : ℤ_[p]) := by
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨σ, hσ⟩ := natCast_dvd_pow_of_lt (p := p) hN
    ((Nat.lt_pow_self hp).trans (Nat.pow_lt_pow_right hp N.lt_succ_self))
  have hreg := hM.pow N
  rw [hσ, mul_comm] at hreg
  exact hreg.of_mul

end PadicInt
