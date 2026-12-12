/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.SpecialFunctions.Exponential.MulPow

/-!
# The generating function of Laguerre polynomials with degree-dependent parameter

For natural numbers `k` and `l`, the Laguerre polynomial `L_l^{(k-l)}` has the binomial form
`L_l^{(k-l)}(x) = ∑_{s ≤ min(k, l)} C(k, s) (-x)^{l-s} / (l - s)!`
(`Polynomial.eval_laguerre_natCast_sub`), which makes sense also for `l > k`, where the parameter
`k - l` is a negative integer. The product of `e^{uz}` with `(z + c)^k` has the Cauchy-product
coefficients `∑_{s ≤ min(k, l)} C(k, s) c^{k-s} u^{l-s} / (l - s)!`
(`TauCeti.hasSum_add_pow_mul_exp_min`), and at `c = 1`, `u = -x` this gives the generating
function `e^{-xz} (1 + z)^m = ∑ₙ L_n^{(m-n)}(x) zⁿ` (Miller, *Lie Theory and Special
Functions*, §4-2 (4.27), p. 87; Wawrzyńczyk (12.2.1), p. 429).

## Main results

* `Polynomial.hasSum_laguerre_generating`: `e^{-xz} (1 + z)^m = ∑ₙ L_n^{(m-n)}(x) zⁿ` for all
  complex `x`, `z`.

The result is adapted from lean-SFVK (<https://github.com/bjbraams/lean-SFVK>),
`SFVK/AffineHeisenberg/Miller.lean` (`hasSum_laguerre_generating`), rewritten for
`Polynomial.laguerre`.
-/

public section

namespace Polynomial

/-- **The generating function of `L_n^{(m-n)}`**: `e^{-xz} (1 + z)^m = ∑ₙ L_n^{(m-n)}(x) zⁿ` for
all complex `x` and `z` (Miller (4.27); Wawrzyńczyk (12.2.1)). -/
theorem hasSum_laguerre_generating (m : ℕ) (x z : ℂ) :
    HasSum (fun n : ℕ ↦ (laguerre ((m : ℂ) - n) n).eval x * z ^ n)
      (Complex.exp (-x * z) * (1 + z) ^ m) := by
  have h := TauCeti.hasSum_add_pow_mul_exp_min m 1 (-x) z
  rw [← Complex.exp_eq_exp_ℂ, mul_comm ((1 + z) ^ m)] at h
  refine h.congr_fun fun n ↦ ?_
  simp [eval_laguerre_natCast_sub, mul_div_assoc]

end Polynomial
