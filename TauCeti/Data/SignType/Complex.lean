/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Sign.Basic

/-!
# Signs of real complex numbers

A nonzero real complex number `x` becomes positive, in the complex order `ComplexOrder`, after
multiplication by the sign of its real part (`Complex.sign_re_mul_pos`).
-/

public section

open scoped ComplexOrder

namespace Complex

/-- A nonzero complex number `x` with zero imaginary part satisfies `0 < sign (re x) * x` in the
complex order. -/
theorem sign_re_mul_pos {x : ℂ} (him : x.im = 0) (hx : x ≠ 0) :
    0 < (SignType.sign x.re : ℂ) * x := by
  have hre : x.re ≠ 0 := fun h0 ↦ hx (Complex.ext h0 him)
  have hcast : (SignType.sign x.re : ℂ) = ((SignType.sign x.re : ℝ) : ℂ) := by
    cases SignType.sign x.re <;> simp
  have hxreal : x = (x.re : ℂ) := Complex.ext (Complex.ofReal_re _).symm him
  calc
    0 < (((SignType.sign x.re : ℝ) * x.re : ℝ) : ℂ) :=
      Complex.zero_lt_real.2 (by rw [sign_mul_self]; exact abs_pos.2 hre)
    _ = (SignType.sign x.re : ℂ) * x := by
      rw [Complex.ofReal_mul, ← hcast]
      exact congrArg (fun t : ℂ ↦ (SignType.sign x.re : ℂ) * t) hxreal.symm

end Complex
