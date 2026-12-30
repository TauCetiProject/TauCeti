/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Order
public import TauCeti.Data.Int.RomanFactorial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The Roman factorial and the leading coefficient of Gamma

The Roman factorial of an integer `j` is the leading Laurent coefficient `Γ*(1 + j)` of
the classical Gamma function. At a pole this takes the residue, so the factor remains
nonzero even at negative interpolation weights. Its rational definition lets us cast it
directly into the coefficient field of a Perrin–Riou regulator.

The normalization follows D. Loeffler and S. L. Zerbes, *Iwasawa theory and p-adic
L-functions over ℤₚ²-extensions*, Appendix B, before Proposition B.1.
-/

public section

/-- At every integral weight the rational Roman factorial gives the first nonzero
Laurent coefficient of the classical Gamma function at `1 + j`. -/
theorem Complex.meromorphicTrailingCoeffAt_Gamma_one_add_intCast (j : ℤ) :
    meromorphicTrailingCoeffAt Gamma (1 + (j : ℂ)) = (j.romanFactorial : ℂ) := by
  cases j with
  | ofNat n =>
    have h := ne_neg_natCast_of_re_pos (b := (n : ℂ) + 1) (by
      simp only [add_re, natCast_re, one_re]
      positivity)
    rw [Int.ofNat_eq_natCast, Int.cast_natCast, add_comm,
      (analyticAt_Gamma h).meromorphicTrailingCoeffAt_of_ne_zero (Gamma_ne_zero h),
      Gamma_nat_eq_factorial, Int.romanFactorial_natCast, Rat.cast_natCast]
  | negSucc n =>
    rw [Int.negSucc_eq, neg_add', Int.romanFactorial_neg_natCast_sub_one]
    push_cast
    rw [show (1 : ℂ) + (-n - 1) = -n by ring, meromorphicTrailingCoeffAt_Gamma_neg_nat]
