/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.RelativeError

/-!
# Hauser's lemma and the standard model for addition

Let `F` be a floating-point format with least positive number `α = F.spacing`, least positive
normal number `β ^ emin = F.minNormal` and largest number `Ω = F.maxFinite`, and let
`u = F.unitRoundoff mode` be the unit roundoff of a rounding mode.

A product, quotient or square root can underflow inexactly, and then its relative error can be as
large as `1`. A sum of two numbers cannot: every number of the format is an integral multiple of
`α`, and the multiples of `α` below `β ^ emin` in magnitude are all numbers, so a sum of two
numbers that falls below the normal range is itself a number (Hauser's lemma) and is not rounded
at all. Together with the relative error of rounding on the normal range, this gives the standard
model of floating-point addition, `∘(a + b) = (a + b)(1 + δ)` with `|δ| ≤ u`, and its inverse form
`a + b = ∘(a + b)(1 + ε)` with `|ε| ≤ u`, for any two numbers `a`, `b` whose sum does not
overflow. These are the hypotheses of the format-free rounding error analysis of summation, which
assumes the standard model at every addition. Subtraction is the case of `a` and `-b`, since the
numbers of a format are symmetric.

## Main results

* `TauCeti.FloatingPointFormat.add_mem_numbers_of_abs_lt`: **Hauser's lemma**. A sum of two numbers
  of magnitude below `β ^ emin` is a number.
* `TauCeti.FloatingPointFormat.IsRounding.hasRelativeError_add`: **the standard model for
  addition**. If `|a + b| ≤ Ω`, a rounding function of any mode returns a finite value `y` with
  `y = (a + b)(1 + δ)` and `a + b = y (1 + ε)`, `|δ|, |ε| ≤ u`, with or without underflow.
* `TauCeti.FloatingPointFormat.IsRoundToNearest.hasRelativeError_add`: the same for a real-valued
  round-to-nearest function.

The other operations need no separate statement: for an exact result in the normal range, both
models are `TauCeti.FloatingPointFormat.IsRounding.relativeError` at that result.

## References

* J.-M. Muller, N. Brunie, F. de Dinechin, C.-P. Jeannerod, M. Joldes, V. Lefèvre, G. Melquiond,
  N. Revol and S. Torres, *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  (2.6)–(2.7), p. 28, and Theorem 4.2, p. 102.
* S. M. Rump, Verification methods: rigorous results using floating-point arithmetic,
  *Acta Numerica* 19 (2010), 287–449, (2.4), p. 302.
* J. R. Hauser, Handling floating-point exceptions in numeric programs, *ACM Trans. Program.
  Lang. Syst.* 18 (1996), 139–174.
-/

public section

namespace TauCeti

namespace FloatingPointFormat

variable {F : FloatingPointFormat} {a b : ℝ}

/-- **Hauser's lemma.** If `a` and `b` are numbers of the format and `|a + b| < β ^ emin`, then
`a + b` is a number of the format: a sum that underflows is exact. -/
theorem add_mem_numbers_of_abs_lt (ha : a ∈ F.numbers) (hb : b ∈ F.numbers)
    (h : |a + b| < F.minNormal) : a + b ∈ F.numbers := by
  obtain ⟨m, rfl⟩ := F.exists_int_mul_spacing ha
  obtain ⟨n, rfl⟩ := F.exists_int_mul_spacing hb
  exact (mem_numbers_iff_of_abs_lt_minNormal h).2 ⟨m + n, by push_cast; ring⟩

/-- **The standard model for addition.** If `a` and `b` are numbers of the format and
`|a + b| ≤ Ω`, then a rounding function of any mode returns a finite value `y` with
`y = (a + b)(1 + δ)` and `a + b = y (1 + ε)`, where `|δ|, |ε| ≤ u`. No hypothesis excludes
underflow: below the normal range the sum is exact by Hauser's lemma. -/
theorem IsRounding.hasRelativeError_add {mode : RoundingMode} {rnd : ℝ → EReal}
    (h : F.IsRounding mode rnd) (ha : a ∈ F.numbers) (hb : b ∈ F.numbers)
    (hab : |a + b| ≤ F.maxFinite) :
    ∃ y : ℝ, rnd (a + b) = y ∧ HasRelativeError (F.unitRoundoff mode) (a + b) y ∧
      HasRelativeError (F.unitRoundoff mode) y (a + b) := by
  have hu := (F.unitRoundoff_pos mode).le
  rcases lt_or_ge |a + b| F.minNormal with hn | hn
  · exact ⟨a + b, h.eq_coe_of_mem (add_mem_numbers_of_abs_lt ha hb hn),
      hasRelativeError_self hu, hasRelativeError_self hu⟩
  · obtain ⟨y, hy, ⟨δ, hδ, hyδ⟩, hinv, -⟩ := h.relativeError (F.mem_normalRange_iff.2 ⟨hn, hab⟩)
    exact ⟨y, hy, hasRelativeError_iff.2 ⟨δ, hδ.le, hyδ⟩, hinv⟩

/-- **The standard model for addition**, for a real round-to-nearest function: if `a` and `b`
are numbers of the format and `|a + b| ≤ Ω`, then `rnd (a + b) = (a + b)(1 + δ)` and
`a + b = rnd (a + b) (1 + ε)` with `|δ|, |ε| ≤ u`. -/
theorem IsRoundToNearest.hasRelativeError_add {rnd : ℝ → ℝ} (h : F.IsRoundToNearest rnd)
    (ha : a ∈ F.numbers) (hb : b ∈ F.numbers) (hab : |a + b| ≤ F.maxFinite) :
    HasRelativeError (F.unitRoundoff .nearest) (a + b) (rnd (a + b)) ∧
      HasRelativeError (F.unitRoundoff .nearest) (rnd (a + b)) (a + b) := by
  obtain ⟨y, hy, h₁, h₂⟩ := (F.isRounding_nearest_coe h).hasRelativeError_add ha hb hab
  obtain rfl : rnd (a + b) = y := EReal.coe_eq_coe_iff.1 hy
  exact ⟨h₁, h₂⟩

end FloatingPointFormat

end TauCeti
