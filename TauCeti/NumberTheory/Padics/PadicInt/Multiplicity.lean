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
# Natural numbers in `ℤ_p` up to units

A nonzero natural number `N` is `p ^ v_p(N)` times a natural number prime to `p`, and the latter is
a unit of `ℤ_p`. Hence `N` and `p ^ v_p(N)` are associated in `ℤ_[p]`, where `v_p(N)` is Mathlib's
`multiplicity p N`.

## Main results

* `PadicInt.associated_natCast_pow_multiplicity`: `N` and `p ^ v_p(N)` are associated in `ℤ_[p]`
  for `N ≠ 0`.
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

end PadicInt
