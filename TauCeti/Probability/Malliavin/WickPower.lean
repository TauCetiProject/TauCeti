/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Isonormal
public import TauCeti.RingTheory.Polynomial.Hermite.Heat

/-!
# Wick powers of an isonormal process

`IsIsonormal.wickPower` evaluates the variance-parameterized Hermite polynomial
`hermiteHeat` at a coordinate of the process. This homogeneous form is defined even
at zero variance. Order zero is pointwise constant one, and at the zero index the
Wick power agrees almost surely with the corresponding power of zero.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti.IsIsonormal

variable {Ω H : Type*}

/-- The order-`n` Wick power of `W h`, with variance parameter `‖h‖ ^ 2`.
This is the homogeneous Hermite form of Nualart, Exercise 1.1.1. -/
def wickPower [Norm H] (W : H → Ω → ℝ) (n : ℕ) (h : H) (ω : Ω) : ℝ :=
  (hermiteHeat n (‖h‖ ^ 2)).eval (W h ω)

/-- Wick power is computed by evaluating its defining Hermite polynomial. -/
@[simp]
theorem wickPower_apply [Norm H] (W : H → Ω → ℝ) (n : ℕ) (h : H) (ω : Ω) :
    wickPower W n h ω = (hermiteHeat n (‖h‖ ^ 2)).eval (W h ω) := by
  rw [wickPower]

/-- At the zero index of an isonormal process, the Wick power of order `n`
is almost surely `(0 : ℝ) ^ n`. -/
theorem wickPower_zero_input [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : H → Ω → ℝ}
    (hW : IsIsonormal W P) (n : ℕ) :
    wickPower W n 0 =ᵐ[P] fun _ ↦ (0 : ℝ) ^ n := by
  have hZero : W 0 =ᵐ[P] fun _ ↦ 0 := hW.ae_zero
  have hPoly : hermiteHeat n (‖(0 : H)‖ ^ 2) = Polynomial.X ^ n := by
    rw [norm_zero, zero_pow two_ne_zero, hermiteHeat_zero_right]
  filter_upwards [hZero] with ω hω
  rw [wickPower, hPoly, Polynomial.eval_pow, Polynomial.eval_X, hω]

end TauCeti.IsIsonormal
