/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.IteratedDerivatives
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.LaplaceForm

/-!
# Complementary error function cases of `U`

On the real line, Weber's function at the parameters `n + ½` is given by the complementary error
function `erfc` (DLMF 12.7.5, 12.7.6):

* `U(½, x) = √(π/2) e^{x²/4} erfc(x/√2)`;
* `U(n + ½, x) = √(π/2) (−1)ⁿ/n! · e^{−x²/4} (d/dx)ⁿ (e^{x²/2} erfc(x/√2))` for `n : ℕ`.

The first is the case `n = 0` of `U(n + ½, z) = e^{z²/4} Hh_n(z)` together with
`Hh₀(x) = √(π/2) erfc(x/√2)`. The second follows from the first and the iterated derivative
formula DLMF 12.8.9 at `a = ½`, where `(1)_n = n!`; the complex iterated derivative of the entire
function `e^{z²/4} U(½, z)` at a real point is the real iterated derivative of its restriction.

## Main results

* `TauCeti.parabolicCylinderU_one_half_ofReal`: DLMF 12.7.5;
* `TauCeti.parabolicCylinderU_natCast_add_one_half_ofReal`: DLMF 12.7.6.

## References

* NIST Digital Library of Mathematical Functions, §12.7(ii), <https://dlmf.nist.gov/12.7.ii>.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions
  of Mathematical Physics*, 3rd ed., Springer, 1966, §8.1.2, p. 326.
* N. N. Lebedev, *Special Functions and Their Applications*, Prentice-Hall, 1965, §10.5,
  equations (10.5.3) and (10.5.4), p. 290.
-/

public section

open Complex
open scoped Nat Real

namespace TauCeti

/-- **DLMF 12.7.5**: `U(½, x) = √(π/2) e^{x²/4} erfc(x/√2)` for real `x`. -/
theorem parabolicCylinderU_one_half_ofReal (x : ℝ) :
    parabolicCylinderU (1 / 2) x =
      ((√(π / 2) * Real.exp (x ^ 2 / 4) * TauCeti.Real.erfc (x / √2) : ℝ) : ℂ) := by
  have h := parabolicCylinderU_nat_add_one_half 0 x
  rw [Nat.cast_zero, zero_add, repeatedGaussianIntegral_zero_ofReal_eq_erfc] at h
  rw [h]
  push_cast
  ring

/-- **DLMF 12.7.6**: for `n : ℕ` and real `x`,
`U(n + ½, x) = √(π/2) (−1)ⁿ/n! · e^{−x²/4} (d/dx)ⁿ (e^{x²/2} erfc(x/√2))`. -/
theorem parabolicCylinderU_natCast_add_one_half_ofReal (n : ℕ) (x : ℝ) :
    parabolicCylinderU (n + 1 / 2) x =
      ((√(π / 2) * (-1) ^ n / n ! * Real.exp (-x ^ 2 / 4) *
        iteratedDeriv n (fun y => Real.exp (y ^ 2 / 2) * TauCeti.Real.erfc (y / √2)) x : ℝ) :
        ℂ) := by
  -- The entire function `e^{z²/4} U(½, z)` restricts on `ℝ` to `√(π/2) e^{x²/2} erfc(x/√2)`.
  have hres (y : ℝ) : exp ((y : ℂ) ^ 2 / 4) * parabolicCylinderU (1 / 2) y =
      ((√(π / 2) * (Real.exp (y ^ 2 / 2) * TauCeti.Real.erfc (y / √2)) : ℝ) : ℂ) := by
    rw [parabolicCylinderU_one_half_ofReal]
    push_cast
    -- Split `e^{y²/2}` into the two factors `e^{y²/4}` that appear on the left, so `ring` closes.
    rw [show (y : ℂ) ^ 2 / 2 = y ^ 2 / 4 + y ^ 2 / 4 by ring, exp_add]
    ring
  have hdiff : Differentiable ℂ fun w => exp (w ^ 2 / 4) * parabolicCylinderU (1 / 2) w := by
    have := differentiable_parabolicCylinderU (1 / 2)
    fun_prop
  have h := hdiff.differentiableOn.iteratedDeriv_ofReal isOpen_univ isOpen_univ
    (Set.mapsTo_univ _ _) (fun y _ => hres y) n (Set.mem_univ x)
  rw [iteratedDeriv_exp_mul_parabolicCylinderU, iteratedDeriv_const_mul_field,
    add_halves (1 : ℂ), ascPochhammer_eval_one, add_comm] at h
  -- Divide `h` by `(−1)ⁿ n! e^{x²/4}`.
  have hx : exp (-(x : ℂ) ^ 2 / 4) * exp ((x : ℂ) ^ 2 / 4) = 1 := by
    rw [← exp_add, neg_div, neg_add_cancel, exp_zero]
  have hs : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, pow_mul']; simp
  have hn : (n ! : ℂ)⁻¹ * n ! = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  calc parabolicCylinderU (n + 1 / 2) x
      = ((-1 : ℂ) ^ n) ^ 2 * ((n ! : ℂ)⁻¹ * n !) *
          (exp (-(x : ℂ) ^ 2 / 4) * exp ((x : ℂ) ^ 2 / 4)) * parabolicCylinderU (n + 1 / 2) x := by
        rw [hs, hn, hx, one_mul, one_mul, one_mul]
    _ = (-1) ^ n / n ! * exp (-(x : ℂ) ^ 2 / 4) *
          ((-1) ^ n * n ! * exp ((x : ℂ) ^ 2 / 4) * parabolicCylinderU (n + 1 / 2) x) := by
        ring
    _ = _ := by
        rw [h]
        push_cast
        ring

end TauCeti
