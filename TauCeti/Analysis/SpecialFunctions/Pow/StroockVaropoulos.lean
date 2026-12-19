/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# The two-point Stroock–Varopoulos inequality

For `0 ≤ a, b` and `q ≥ 1`,
`4 (q - 1) / q² · (b ^ (q / 2) - a ^ (q / 2))² ≤ (b ^ (q - 1) - a ^ (q - 1)) (b - a)`.

This is the pointwise inequality behind the Stroock–Varopoulos inequality
`E(g, g ^ (q - 1)) ≥ 4 (q - 1) / q² · E(g ^ (q / 2))` for the Dirichlet form `E` of a Markov
chain and a nonnegative function `g`, which compares the energy that appears when an `L^q` norm is
differentiated along a Markov semigroup with the energy of `g ^ (q / 2)`. It is the step of Gross's
theorem that passes from a logarithmic Sobolev inequality to hypercontractivity.

The proof writes `b ^ (q / 2) - a ^ (q / 2)` as the integral of `(q / 2) s ^ (q / 2 - 1)` over
`[a, b]` and applies the Cauchy–Schwarz inequality
`TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq` to `s ↦ s ^ (q / 2 - 1)`, whose
square `s ^ (q - 2)` integrates to `(b ^ (q - 1) - a ^ (q - 1)) / (q - 1)`.

## Main declarations

* `Real.mul_sq_rpow_div_two_sub_rpow_div_two_le`: the inequality above.

## References

* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 8,
  Section 4.
* N. Th. Varopoulos, *Hardy–Littlewood theory for semigroups*, Journal of Functional Analysis
  63 (1985), 240–260.
-/

public section

open MeasureTheory intervalIntegral

namespace Real

/-- The main case `1 < q`, `a < b` of `Real.mul_sq_rpow_div_two_sub_rpow_div_two_le`. -/
private theorem mul_sq_rpow_div_two_sub_rpow_div_two_le_of_lt {a b q : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hq : 1 < q) :
    4 * (q - 1) / q ^ 2 * (b ^ (q / 2) - a ^ (q / 2)) ^ 2 ≤
      (b ^ (q - 1) - a ^ (q - 1)) * (b - a) := by
  set D := b ^ (q / 2) - a ^ (q / 2)
  set B := b ^ (q - 1) - a ^ (q - 1)
  have hr : -1 < q / 2 - 1 := by linarith
  have hr' : -1 < q - 2 := by linarith
  -- On `(a, b]` the square of `s ^ (q / 2 - 1)` is `s ^ (q - 2)`.
  have hsq : Set.EqOn (fun s : ℝ => s ^ (q - 2)) (fun s => (s ^ (q / 2 - 1)) ^ 2)
      (Set.Ioc a b) := by
    intro s hs
    dsimp only
    rw [← rpow_mul_natCast (ha.trans hs.1.le)]
    congr 1
    push_cast
    ring
  -- Cauchy–Schwarz for `s ↦ s ^ (q / 2 - 1)` on `(a, b]`: `(D / (q / 2))² ≤ (b - a) B / (q - 1)`.
  have hcs := TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq (μ := volume)
    (fun s : ℝ => s ^ (q / 2 - 1)) (Set.Ioc a b) measure_Ioc_lt_top.ne
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1
      (intervalIntegrable_rpow' hr')).congr_fun hsq measurableSet_Ioc)
  rw [← setIntegral_congr_fun measurableSet_Ioc hsq, ← integral_of_le hab.le,
    ← integral_of_le hab.le, integral_rpow (Or.inl hr), integral_rpow (Or.inl hr'),
    Real.volume_real_Ioc_of_le hab.le, sub_add_cancel, show q - 2 + 1 = q - 1 by ring] at hcs
  calc 4 * (q - 1) / q ^ 2 * D ^ 2 = (q - 1) * (D / (q / 2)) ^ 2 := by
        field_simp
        ring
    _ ≤ (q - 1) * ((b - a) * (B / (q - 1))) := by gcongr
    _ = B * (b - a) := by field_simp

/-- **The two-point Stroock–Varopoulos inequality.** For `0 ≤ a, b` and `1 ≤ q`,
`4 (q - 1) / q² · (b ^ (q / 2) - a ^ (q / 2))² ≤ (b ^ (q - 1) - a ^ (q - 1)) (b - a)`. -/
theorem mul_sq_rpow_div_two_sub_rpow_div_two_le {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : 1 ≤ q) :
    4 * (q - 1) / q ^ 2 * (b ^ (q / 2) - a ^ (q / 2)) ^ 2 ≤
      (b ^ (q - 1) - a ^ (q - 1)) * (b - a) := by
  wlog hab : a ≤ b generalizing a b
  · have h := this hb ha (le_of_not_ge hab)
    calc 4 * (q - 1) / q ^ 2 * (b ^ (q / 2) - a ^ (q / 2)) ^ 2
        = 4 * (q - 1) / q ^ 2 * (a ^ (q / 2) - b ^ (q / 2)) ^ 2 := by ring
      _ ≤ (a ^ (q - 1) - b ^ (q - 1)) * (a - b) := h
      _ = (b ^ (q - 1) - a ^ (q - 1)) * (b - a) := by ring
  rcases hq.eq_or_lt with rfl | hq
  · simp
  rcases hab.eq_or_lt with rfl | hab
  · simp
  exact mul_sq_rpow_div_two_sub_rpow_div_two_le_of_lt ha hab hq

end Real
