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
at zero variance. `IsIsonormal.wickPower_eq_mul_hermite` gives the rescaled Hermite
formula at a nonzero index. `IsIsonormal.wickPower_zero` and
`IsIsonormal.wickPower_one` give the first two orders, and
`IsIsonormal.wickPower_zero_right_ae_eq` gives the value at the zero index almost surely.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti.IsIsonormal

variable {Ω H : Type*}

/-- The order-`n` Wick power of `W h`, with variance parameter `‖h‖ ^ 2`,
in the monic probabilists’ normalization. Nualart’s homogeneous Hermite form
(Exercise 1.1.1) is this Wick power divided by `n!`. -/
def wickPower [Norm H] (W : H → Ω → ℝ) (n : ℕ) (h : H) (ω : Ω) : ℝ :=
  (hermiteHeat n (‖h‖ ^ 2)).eval (W h ω)

/-- Wick power is computed by evaluating its defining Hermite polynomial.
This is intentionally not a simp lemma: keeping general Wick powers folded lets the
specialized `@[simp]` rules for orders zero and one fire. -/
theorem wickPower_eq_eval_hermiteHeat [Norm H] (W : H → Ω → ℝ) (n : ℕ) (h : H) (ω : Ω) :
    wickPower W n h ω = (hermiteHeat n (‖h‖ ^ 2)).eval (W h ω) := by
  rfl

/-- At order zero the Wick power is the constant function one. -/
@[simp]
theorem wickPower_zero [Norm H] (W : H → Ω → ℝ) (h : H) : wickPower W 0 h = 1 := by
  funext ω
  simp only [wickPower_eq_eval_hermiteHeat, hermiteHeat_zero, Polynomial.eval_one, Pi.one_apply]

/-- At order one the Wick power is the original process coordinate. -/
@[simp]
theorem wickPower_one [Norm H] (W : H → Ω → ℝ) (h : H) : wickPower W 1 h = W h := by
  funext ω
  simp only [wickPower_eq_eval_hermiteHeat, hermiteHeat_one, Polynomial.eval_X]

/-- At a nonzero index, the Wick power is the monic Hermite polynomial evaluated at
the normalized coordinate and multiplied by the norm of the index to the given order. -/
theorem wickPower_eq_mul_hermite [NormedAddGroup H] (W : H → Ω → ℝ) (n : ℕ)
    {h : H} (hh : h ≠ 0) (ω : Ω) :
    wickPower W n h ω = ‖h‖ ^ n * Polynomial.aeval (W h ω / ‖h‖) (Polynomial.hermite n) := by
  have hscale : ‖h‖ * (W h ω / ‖h‖) = W h ω :=
    mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hh)
  rw [wickPower_eq_eval_hermiteHeat, ← hscale, eval_hermiteHeat_sq_mul, hscale]

/-- At the zero index of an isonormal process, the Wick power of order `n`
is almost surely `(0 : ℝ) ^ n`. -/
theorem wickPower_zero_right_ae_eq [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : H → Ω → ℝ}
    (hW : IsIsonormal W P) (n : ℕ) :
    wickPower W n 0 =ᵐ[P] fun _ ↦ (0 : ℝ) ^ n := by
  have hZero : W 0 =ᵐ[P] fun _ ↦ 0 := hW.ae_zero
  have hPoly : hermiteHeat n (‖(0 : H)‖ ^ 2) = Polynomial.X ^ n := by
    rw [norm_zero, zero_pow two_ne_zero, hermiteHeat_zero_right]
  filter_upwards [hZero] with ω hω
  rw [wickPower_eq_eval_hermiteHeat, hPoly, Polynomial.eval_pow, Polynomial.eval_X, hω]

end TauCeti.IsIsonormal
