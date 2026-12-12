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
  rw [eq_intCast, eq_intCast, Int.cast_natCast] at h
  exact h.trans (associated_natCast_pow_multiplicity (Int.natAbs_ne_zero.2 ha))

/-- Nonzero integers `a` and `b` satisfy `a ∣ b` in `ℤ_[p]` exactly when `v_p(a) ≤ v_p(b)`. -/
theorem intCast_dvd_intCast_iff_padicValInt_le {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a : ℤ_[p]) ∣ (b : ℤ_[p]) ↔ padicValInt p a ≤ padicValInt p b := by
  rw [(associated_intCast_pow_padicValInt ha).dvd_iff_dvd_left, pow_p_dvd_int_iff,
    padicValInt_dvd_iff, or_iff_right hb]

end PadicInt
