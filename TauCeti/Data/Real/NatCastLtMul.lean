/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.NNReal.Defs

/-!
# A real number whose multiple exceeds a natural number

If `n < s p` for a natural number `n`, a real number `s` and an exponent `p ≥ 0`, then `s` is
positive (`TauCeti.pos_of_natCast_lt_mul`). With `n` the dimension of the underlying space, this
is the positivity of an order `s > n / p` of a Bessel-potential space `H^{s,p}`, which makes it
embed in `Lᵖ`.
-/

public section

open scoped NNReal

namespace TauCeti

/-- If `n < s p` for a natural number `n` and an exponent `p ≥ 0`, then `s` is positive. -/
theorem pos_of_natCast_lt_mul {n : ℕ} {s : ℝ} {p : ℝ≥0} (h : (n : ℝ) < s * p) : 0 < s :=
  pos_of_mul_pos_left (n.cast_nonneg.trans_lt h) p.coe_nonneg

end TauCeti
