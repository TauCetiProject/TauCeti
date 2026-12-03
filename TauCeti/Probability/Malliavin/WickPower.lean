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

At nonzero norm, `IsIsonormal.wickPower` evaluates the variance-parameterized Hermite
polynomial `hermiteHeat` at a coordinate of the process.
`IsIsonormal.wickPower_eq_mul_hermite` gives the rescaled Hermite formula at every index.
`IsIsonormal.wickPower_zero` and `IsIsonormal.wickPower_one` give the first two orders,
and `IsIsonormal.wickPower_of_norm_eq_zero` gives the pointwise value at zero norm.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti.IsIsonormal

variable {Ω H : Type*}

/-- The order-`n` Wick power of `W h`, with variance parameter `‖h‖ ^ 2`,
in the monic probabilists’ normalization and with value `0 ^ n` at zero norm.
Nualart’s homogeneous Hermite form (Exercise 1.1.1) is this Wick power divided by `n!`. -/
def wickPower [Norm H] (W : H → Ω → ℝ) (n : ℕ) (h : H) (ω : Ω) : ℝ :=
  if ‖h‖ = 0 then 0 ^ n else (hermiteHeat n (‖h‖ ^ 2)).eval (W h ω)

/-- At nonzero norm the Wick power evaluates the variance-parameterized Hermite polynomial. -/
theorem wickPower_eq_eval_hermiteHeat [Norm H] (W : H → Ω → ℝ) (n : ℕ) {h : H}
    (hh : ‖h‖ ≠ 0) (ω : Ω) :
    wickPower W n h ω = (hermiteHeat n (‖h‖ ^ 2)).eval (W h ω) :=
  ite_eq_right hh

/-- At zero norm the Wick power is pointwise the constant `0 ^ n`. -/
theorem wickPower_of_norm_eq_zero [Norm H] (W : H → Ω → ℝ) (n : ℕ) {h : H}
    (hh : ‖h‖ = 0) : wickPower W n h = fun _ ↦ (0 : ℝ) ^ n := by
  funext ω
  exact ite_eq_left hh

/-- At order zero the Wick power is the constant function one. -/
@[simp]
theorem wickPower_zero [Norm H] (W : H → Ω → ℝ) (h : H) : wickPower W 0 h = 1 := by
  by_cases hh : ‖h‖ = 0
  · rw [wickPower_of_norm_eq_zero W 0 hh, pow_zero]
    rfl
  · funext ω
    simp only [wickPower_eq_eval_hermiteHeat W 0 hh, hermiteHeat_zero, Polynomial.eval_one,
      Pi.one_apply]

/-- At order one and nonzero norm the Wick power is the original process coordinate. -/
@[simp]
theorem wickPower_one [Norm H] (W : H → Ω → ℝ) {h : H} (hh : ‖h‖ ≠ 0) : wickPower W 1 h = W h := by
  funext ω
  simp only [wickPower_eq_eval_hermiteHeat W 1 hh, hermiteHeat_one, Polynomial.eval_X]

/-- The Wick power is the monic Hermite polynomial evaluated at the normalized
coordinate and multiplied by the norm of the index to the given order. At zero norm
this product still gives the pointwise convention `0 ^ n`. -/
theorem wickPower_eq_mul_hermite [Norm H] (W : H → Ω → ℝ) (n : ℕ) (h : H) (ω : Ω) :
    wickPower W n h ω = ‖h‖ ^ n * Polynomial.aeval (W h ω / ‖h‖) (Polynomial.hermite n) := by
  by_cases hh : ‖h‖ = 0
  · rw [wickPower_of_norm_eq_zero W n hh, hh]
    cases n with
    | zero => simp
    | succ n => simp only [zero_pow (Nat.succ_ne_zero n), zero_mul]
  · have hscale : ‖h‖ * (W h ω / ‖h‖) = W h ω := mul_div_cancel₀ _ hh
    rw [wickPower_eq_eval_hermiteHeat W n hh, ← hscale, eval_hermiteHeat_sq_mul, hscale]

end TauCeti.IsIsonormal
