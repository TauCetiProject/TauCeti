/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.ClippedSum

/-!
# Clipped Mangoldt sums twisted by Jacobi symbols

For coefficients `κ`, the Mangoldt sum twisted by the Jacobi symbol `(n/q)` with weight
`min(1, x/n)` is `TauCeti.clippedSum S (fun n ↦ Λ(n) κ(n) (n/q)) x`. Its slope in `x` is
`TauCeti.clippedSlope` of the same coefficients. Since `x` times the slope is the clipped sum
with the coefficients at `n ≤ x` set to zero, a mean-square estimate over moduli `q` that is
uniform in coefficients of norm at most one also controls the mean square of the slope
(`TauCeti.sum_norm_clippedSlope_vonMangoldt_jacobiSym_sq_le`).

The use of the clipped sum and its slope in quadratic twist selection is from L. Alpöge's Lean
formalization of the Riemann hypothesis for Dirichlet L-functions
(<https://github.com/leanprover-community/riemann-hypothesis>).
-/

public section

open scoped ArithmeticFunction.vonMangoldt

namespace TauCeti

/-- A second-moment bound over moduli `q ∈ P` for clipped Jacobi-twisted Mangoldt sums, uniform
over coefficients of norm at most one, also bounds the second moment of their slopes at the same
nonzero scale. -/
theorem sum_norm_clippedSlope_vonMangoldt_jacobiSym_sq_le {P S : Finset ℕ} {x B : ℝ}
    (hx : x ≠ 0)
    (h : ∀ κ : ℕ → ℂ, (∀ n ∈ S, ‖κ n‖ ≤ 1) →
      ∑ q ∈ P, ‖clippedSum S (fun n ↦ (Λ n : ℂ) * κ n * jacobiSym n q) x‖ ^ 2 ≤ B)
    {κ : ℕ → ℂ} (hκ : ∀ n ∈ S, ‖κ n‖ ≤ 1) :
    ∑ q ∈ P, ‖clippedSlope S (fun n ↦ (Λ n : ℂ) * κ n * jacobiSym n q) x‖ ^ 2 ≤ B / x ^ 2 := by
  classical
  have hmasked := h (fun n ↦ if x < (n : ℝ) then κ n else 0) fun n hn ↦ by
    by_cases hn' : x < (n : ℝ) <;> simp [hn', hκ n hn]
  have hmask (q : ℕ) :
      (fun n : ℕ ↦ (Λ n : ℂ) * (if x < (n : ℝ) then κ n else 0) * jacobiSym n q) =
        fun n : ℕ ↦ if x < (n : ℝ) then (Λ n : ℂ) * κ n * jacobiSym n q else 0 := by
    ext n
    split_ifs <;> simp
  rw [le_div_iff₀ (sq_pos_of_ne_zero hx), mul_comm, Finset.mul_sum]
  simpa only [hmask, ← smul_clippedSlope_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    using hmasked

end TauCeti
