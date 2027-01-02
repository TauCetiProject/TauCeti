/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Whittaker.W
public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Polynomial
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Polynomial

/-!
# The Laguerre polynomials as Whittaker functions

At `κ = α/2 + 1/2 + n` and `μ = α/2`, with `n` a natural number, both Whittaker functions are
multiples of `e^{-z/2} z^{(α + 1)/2} Lₙ^{(α)}(z)`, with the generalized Laguerre polynomial
`Polynomial.laguerre α n` (DLMF 13.18.17):

`W_{κ,μ}(z) = (-1)ⁿ n! e^{-z/2} z^{(α + 1)/2} Lₙ^{(α)}(z) = (-1)ⁿ (α + 1)ₙ M_{κ,μ}(z)`.

The first equality holds for every complex `α`; the second needs `α + 1` outside the nonpositive
integers, where `M_{κ,μ}` is not defined.

## Main results

* `Complex.whittakerW_eq_laguerre`: the first equality of DLMF 13.18.17.
* `Complex.ascPochhammer_eval_mul_whittakerM_eq_laguerre`: the second equality.

## References

* NIST Digital Library of Mathematical Functions, 13.18.17, <https://dlmf.nist.gov/13.18.E17>.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover, 1972, (9.13.10), p. 273.
* G. Kristensson, *Second Order Differential Equations*, Springer, 2010, (7.8), p. 130.
-/

public section

open Polynomial
open scoped Nat

namespace Complex

/-- **DLMF 13.18.17**, first equality:
`W_{α/2+1/2+n,α/2}(z) = (-1)ⁿ n! e^{-z/2} z^{α/2+1/2} Lₙ^{(α)}(z)` for every complex `α` and
`z ≠ 0`. -/
theorem whittakerW_eq_laguerre (n : ℕ) (α : ℂ) {z : ℂ} (hz : z ≠ 0) :
    whittakerW (α / 2 + 1 / 2 + n) (α / 2) z =
      (-1) ^ n * n ! * exp (-z / 2) * z ^ (α / 2 + 1 / 2) * (laguerre α n).eval z := by
  rw [whittakerW_def, show 1 / 2 + α / 2 - (α / 2 + 1 / 2 + n) = -(n : ℂ) by ring,
    show 1 + 2 * (α / 2) = α + 1 by ring, kummerU_neg_natCast_add_one_eq_laguerre n α hz,
    add_comm (1 / 2 : ℂ)]
  ring

/-- **DLMF 13.18.17**, second equality:
`(α + 1)ₙ M_{α/2+1/2+n,α/2}(z) = n! e^{-z/2} z^{α/2+1/2} Lₙ^{(α)}(z)` for every `z` and `α + 1`
outside the nonpositive integers. -/
theorem ascPochhammer_eval_mul_whittakerM_eq_laguerre (n : ℕ) {α : ℂ}
    (hα : ∀ m : ℕ, α + 1 ≠ -m) (z : ℂ) :
    (ascPochhammer ℂ n).eval (α + 1) * whittakerM (α / 2 + 1 / 2 + n) (α / 2) z =
      n ! * exp (-z / 2) * z ^ (α / 2 + 1 / 2) * (laguerre α n).eval z := by
  have hn : (n ! : ℂ) ≠ 0 := mod_cast n.factorial_ne_zero
  rw [whittakerM_def, show 1 / 2 + α / 2 - (α / 2 + 1 / 2 + n) = -(n : ℂ) by ring,
    show 1 + 2 * (α / 2) = α + 1 by ring, eval_laguerre_eq_regularizedHGFun hα, neg_div,
    add_comm (1 / 2 : ℂ)]
  field_simp

end Complex
