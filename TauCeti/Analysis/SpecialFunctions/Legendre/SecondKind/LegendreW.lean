/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import TauCeti.Analysis.SpecialFunctions.Legendre.SecondKind.Basic
public import TauCeti.RingTheory.Polynomial.ShiftedLegendre.SecondKindW.Basic
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import TauCeti.Analysis.SpecialFunctions.Legendre.GeneratingFunction
import TauCeti.Analysis.SpecialFunctions.Legendre.SecondKind.Nat
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues

/-!
# The Legendre function `Q_{n+1}` in terms of the polynomial `Wₙ`

For `n : ℕ` the Legendre function of the second kind `Qₙ` on `(1, ∞)` (`Complex.legendreQ`,
Heine's integral) satisfies `Q_{n+1}(x) = P_{n+1}(x) Q₀(x) - Wₙ(x)`, where
`Q₀(x) = ½ log((x + 1)/(x - 1))` and `Wₙ` is the polynomial of degree `n` of DLMF 14.7.3
(`TauCeti.legendreW`, defined over any field in
`TauCeti.RingTheory.Polynomial.ShiftedLegendre.SecondKindW.Basic`).
This is the analogue on `(1, ∞)` of DLMF 14.7.2 for the Ferrers function.

The proof: `Wₙ` satisfies Bonnet's recurrence `(n + 3) W_{n+2} = (2n + 5) x W_{n+1} - (n + 2) Wₙ`
with `W₀ = 1`, `W₁ = 3x/2` (`TauCeti.legendreW_succ_succ`); so does `P_{n+1} Q₀ - Q_{n+1}`, by
the recurrences of `Pₙ` and `Qₙ` and the value `Q₁ = x Q₀ - 1`.

## Main results

* `Complex.legendreQ_nat_add_one_eq_legP_mul_legendreQ_zero_sub_legendreW`:
  `Q_{n+1}(x) = P_{n+1}(x) Q₀(x) - Wₙ(x)` for `x > 1`.

## References

* NIST Digital Library of Mathematical Functions, 14.7.2–14.7.3, <https://dlmf.nist.gov/14.7>.
* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., 1927, §15·31, p. 317.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover, 1972, (7.9.1)–(7.9.3), p. 185.
-/

public section

open Polynomial

namespace Complex

/-- **The second kind of integer degree** (the analogue on `(1, ∞)` of DLMF 14.7.2).
For `x > 1`,
`Q_{n+1}(x) = P_{n+1}(x) Q₀(x) - Wₙ(x)`. -/
theorem legendreQ_nat_add_one_eq_legP_mul_legendreQ_zero_sub_legendreW (n : ℕ) {x : ℝ}
    (hx : 1 < x) :
    legendreQ ((n + 1 : ℕ) : ℂ) x =
      ((shiftedLegendre (n + 1)).map (Int.castRingHom ℂ)).eval ((1 - (x : ℂ)) / 2) *
        legendreQ 0 x - TauCeti.legendreW n (x : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [zero_add, Nat.cast_one, legendreQ_one hx, legP_one, TauCeti.legendreW_zero]
  | one =>
    have h := add_two_mul_legendreQ_nat_add_two 0 hx
    have hP := TauCeti.legP_succ_succ 0 (x : ℂ)
    simp only [zero_add, Nat.cast_zero, Nat.cast_one, legendreQ_one hx] at h
    simp only [zero_add, Nat.cast_zero, legP_zero, legP_one] at hP
    rw [one_add_one_eq_two, TauCeti.legendreW_one]
    linear_combination h / 2 - legendreQ 0 x * hP / 2
  | more n h₀ h₁ =>
    have h := add_two_mul_legendreQ_nat_add_two (n + 1) hx
    have hP := TauCeti.legP_succ_succ (n + 1) (x : ℂ)
    have hW := TauCeti.legendreW_succ_succ n (x : ℂ)
    have hn : (n : ℂ) + 3 ≠ 0 := by norm_cast
    refine mul_left_cancel₀ hn ?_
    have hdeg : (n : ℂ) + 2 + 1 = n + 1 + 2 := by ring
    push_cast at h hP h₀ h₁ ⊢
    rw [hdeg]
    linear_combination h + (2 * (n : ℂ) + 5) * x * h₁ - ((n : ℂ) + 2) * h₀ -
      legendreQ 0 x * hP + hW

end Complex
