/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.PNat.Prime

/-!
# Prime factorization of positive integers

This file provides `Nat.factorization` lemmas for positive integers `ℕ+`.

## Main results

* `PNat.factorization_gcd_apply`: the `p`-adic valuation of `PNat.gcd m n` is the minimum of the
  `p`-adic valuations of `m` and `n`.
-/

public section

namespace PNat

/-- The `p`-adic valuation of `PNat.gcd m n` is the minimum of the `p`-adic valuations of `m`
and `n`. -/
theorem factorization_gcd_apply (m n : ℕ+) (p : ℕ) :
    (PNat.gcd m n : ℕ).factorization p =
      min ((m : ℕ).factorization p) ((n : ℕ).factorization p) := by
  rw [PNat.gcd_coe, Nat.factorization_gcd m.ne_zero n.ne_zero, Finsupp.inf_apply]

end PNat
