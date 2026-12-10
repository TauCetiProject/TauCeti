/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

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
`[a, b]` and applies the Cauchy–Schwarz inequality, in the form that the integral of
`((q / 2) (b - a) s ^ (q / 2 - 1) - (b ^ (q / 2) - a ^ (q / 2)))²` is nonnegative.

## Main declarations

* `Real.mul_sq_rpow_div_two_sub_rpow_div_two_le`: the inequality above.

## References

* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 8,
  Section 4.
* N. Th. Varopoulos, *Hardy–Littlewood theory for semigroups*, Journal of Functional Analysis
  63 (1985), 240–260.
-/

public section

open intervalIntegral

namespace Real

/-- The main case `1 < q`, `a < b` of `Real.mul_sq_rpow_div_two_sub_rpow_div_two_le`. -/
private theorem mul_sq_rpow_div_two_sub_rpow_div_two_le_of_lt {a b q : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hq : 1 < q) :
    4 * (q - 1) / q ^ 2 * (b ^ (q / 2) - a ^ (q / 2)) ^ 2 ≤
      (b ^ (q - 1) - a ^ (q - 1)) * (b - a) := by
  set D := b ^ (q / 2) - a ^ (q / 2)
  set c := q / 2 * (b - a)
  have hr : -1 < q / 2 - 1 := by linarith
  have hr' : -1 < q - 2 := by linarith
  -- The integrals of the two powers that appear.
  have hI₁ : ∫ s in a..b, s ^ (q / 2 - 1) = D / (q / 2) := by
    rw [integral_rpow (Or.inl hr), sub_add_cancel]
  have hI₂ : ∫ s in a..b, s ^ (q - 2) = (b ^ (q - 1) - a ^ (q - 1)) / (q - 1) := by
    rw [integral_rpow (Or.inl hr'), show q - 2 + 1 = q - 1 by ring]
  -- On `[a, b]` the square `(c s ^ (q / 2 - 1) - D)²` expands into powers of `s`.
  have hexp : Set.EqOn (fun s : ℝ => (c * s ^ (q / 2 - 1) - D) ^ 2)
      (fun s => c ^ 2 * s ^ (q - 2) - 2 * c * D * s ^ (q / 2 - 1) + D ^ 2) (Set.uIcc a b) := by
    intro s hs
    have hs₀ : 0 ≤ s := ha.trans (Set.uIcc_of_le hab.le ▸ hs).1
    have hsq : s ^ (q - 2) = (s ^ (q / 2 - 1)) ^ 2 := by
      rw [← rpow_mul_natCast hs₀]
      congr 1
      push_cast
      ring
    simp only [hsq]
    ring
  have hint : ∫ s in a..b, (c * s ^ (q / 2 - 1) - D) ^ 2 =
      c ^ 2 * ((b ^ (q - 1) - a ^ (q - 1)) / (q - 1)) - 2 * c * D * (D / (q / 2)) +
        D ^ 2 * (b - a) := by
    have h₁ := (intervalIntegrable_rpow' (a := a) (b := b) hr').const_mul (c ^ 2)
    have h₂ := (intervalIntegrable_rpow' (a := a) (b := b) hr).const_mul (2 * c * D)
    rw [integral_congr hexp, integral_add (h₁.sub h₂) intervalIntegrable_const, integral_sub h₁ h₂,
      integral_const_mul, integral_const_mul, hI₁, hI₂, integral_const, smul_eq_mul,
      mul_comm (b - a)]
  have hnonneg : 0 ≤ ∫ s in a..b, (c * s ^ (q / 2 - 1) - D) ^ 2 :=
    integral_nonneg hab.le fun s _ => sq_nonneg _
  have hq₁ : 0 < 4 * (q - 1) := by linarith
  have hba : 0 < b - a := sub_pos.2 hab
  -- The integral equals `(b - a) (q² / (4 (q - 1)) · B (b - a) - D²)`, with
  -- `B = b ^ (q - 1) - a ^ (q - 1)`, so the bracket is nonnegative.
  have h : c ^ 2 * ((b ^ (q - 1) - a ^ (q - 1)) / (q - 1)) - 2 * c * D * (D / (q / 2)) +
      D ^ 2 * (b - a) = (b - a) * (q ^ 2 * ((b ^ (q - 1) - a ^ (q - 1)) * (b - a)) /
        (4 * (q - 1)) - D ^ 2) := by
    simp only [c]
    field_simp
    ring
  rw [hint, h] at hnonneg
  have key := (mul_nonneg_iff_of_pos_left hba).1 hnonneg
  rw [sub_nonneg, le_div_iff₀ hq₁] at key
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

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
