/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Multiplicity

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The part of a natural number prime to a base

Writing `n = p ^ v * y` with `v = multiplicity p n`, the cofactor `y = n / p ^ v` is not
divisible by `p`, for any base `p ≠ 1` and `n ≠ 0` (`Nat.not_dvd_div_pow_multiplicity`).
Mathlib's `Nat.not_dvd_ordCompl` is the case of a prime `p`.
-/

public section

namespace Nat

/-- Writing `n = p ^ v * y` with `v = multiplicity p n`, `p` does not divide `y`. -/
theorem not_dvd_div_pow_multiplicity {p n : ℕ} (hp : p ≠ 1) (hn : n ≠ 0) :
    ¬ p ∣ n / p ^ multiplicity p n := by
  obtain ⟨c, hc, hnc⟩ :=
    (Nat.finiteMultiplicity_iff.2 ⟨hp, Nat.pos_of_ne_zero hn⟩).exists_eq_pow_mul_and_not_dvd
  have hpos : 0 < p ^ multiplicity p n :=
    Nat.pos_of_dvd_of_pos (pow_multiplicity_dvd p n) (Nat.pos_of_ne_zero hn)
  rwa [Nat.div_eq_of_eq_mul_right hpos hc]

end Nat
