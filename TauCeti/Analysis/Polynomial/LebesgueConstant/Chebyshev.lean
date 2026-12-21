/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Polynomial.LebesgueConstant
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Roots
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.LagrangeBasis
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.HalfAngle
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Sign
import TauCeti.NumberTheory.Harmonic.Bounds

/-!
# The Lebesgue function of the Chebyshev points at the endpoint `1`, and a lower bound

Let `ℓᵢ`, `i < n`, be the Lagrange basis polynomials of the `n` Chebyshev points
`chebyshevRoot n i = cos θᵢ`, `θᵢ = (2 i + 1) π / (2 n)`. At the endpoint `1`,
`ℓᵢ(1) = (-1) ^ i cot (θᵢ / 2) / n` (`TauCeti.eval_basis_range_chebyshevRoot_one`). So the Lebesgue
function of these points takes at `1` the value `(1 / n) ∑_{i < n} cot ((2 i + 1) π / (4 n))`
(`TauCeti.lebesgueFunction_chebyshevRoot_one`).

The point `1` is not a node, so the formula for the Lagrange basis of the Chebyshev points away
from the nodes (`TauCeti.eval_basis_range_chebyshevRoot`) and `T n (1) = 1` give
`ℓᵢ(1) = (-1) ^ i sin θᵢ / (n (1 - cos θᵢ))`; here `1` is not a node since `T n` vanishes at the
nodes. The half-angle formula
`cot (θ / 2) = sin θ / (1 - cos θ)` (`Real.cot_half`) completes the computation, and
`0 < θᵢ / 2 < π / 2` makes the cotangent positive.

This value is at least `(2/π) log n`, so the Lebesgue constant of the Chebyshev points on
`[-1, 1]` is at least `(2/π) log n`
(`TauCeti.two_div_pi_mul_log_le_lebesgueConstant_chebyshevRoot`).
With `uᵢ = (2 i + 1) π / (4 n) ∈ (0, π/2)`, the bound `cot u ≥ 1/u - u/2`
(`Real.inv_sub_div_two_le_cot`) gives `λ(1) ≥ (4/π) ∑_{i < n} 1/(2 i + 1) - π/8`, and
`log (2 n + 1) ≤ 2 ∑_{i < n} 1/(2 i + 1)` (`TauCeti.log_add_mul_sub_log_le_mul_sum_range_inv`)
turns this into `λ(1) ≥ (2/π) log n + (2/π) log 2 - π/8`, where `(2/π) log 2 > π/8` because
`π² < 16 log 2`.

## Main statements

* `TauCeti.eval_basis_range_chebyshevRoot_one`: for `i < n`,
  `ℓᵢ(1) = (-1) ^ i cot ((2 i + 1) π / (4 n)) / n`.
* `TauCeti.lebesgueFunction_chebyshevRoot_one`: the Lebesgue function of the `n` Chebyshev points
  at `1` is `(∑_{i < n} cot ((2 i + 1) π / (4 n))) / n`.
* `TauCeti.two_div_pi_mul_log_le_lebesgueFunction_chebyshevRoot_one`: that value is at least
  `(2/π) log n`.
* `TauCeti.two_div_pi_mul_log_le_lebesgueConstant_chebyshevRoot`: the Lebesgue constant of the `n`
  Chebyshev points on `[-1, 1]` is at least `(2/π) log n`.

## References

* Qiyu Sun, *Elementary Approximation Theory*, lecture notes, version of August 17, 2011,
  available from the author's page at the University of Central Florida; page numbers are the
  printed ones. The statement is on p. 47, where the nodes are listed in the opposite order
  (eq. (3.7.8), p. 46).
-/

public section

namespace TauCeti

open Finset Polynomial Polynomial.Chebyshev Real

/-- At the endpoint `1`, the Lagrange basis polynomial `ℓᵢ` of the `n` Chebyshev points
`chebyshevRoot n j`, `j < n`, takes the value `(-1) ^ i cot ((2 i + 1) π / (4 n)) / n`. -/
theorem eval_basis_range_chebyshevRoot_one {n i : ℕ} (hi : i < n) :
    (Lagrange.basis (range n) (chebyshevRoot n) i).eval 1 =
      (-1) ^ i * cot ((2 * i + 1) * π / (4 * n)) / n := by
  -- `1` is not a node: the nodes are zeros of `T n`, and `T n (1) = 1`.
  have hne : (1 : ℝ) ≠ chebyshevRoot n i := fun h ↦ by
    have h0 := eval_T_real_chebyshevRoot (n := n) (by omega) i
    rw [← h, T_eval_one] at h0
    exact one_ne_zero h0
  have hhalf : (2 * i + 1) * π / (4 * n) = (2 * i + 1) * π / (2 * n) / 2 := by ring
  rw [eval_basis_range_chebyshevRoot hi hne, T_eval_one, hhalf, cot_half, ← chebyshevRoot_def,
    mul_one, div_mul_eq_div_div_swap, mul_div_assoc]

/-- **The Lebesgue function of the Chebyshev points at `1`.** The Lebesgue function of the `n`
Chebyshev points `chebyshevRoot n i`, `i < n`, takes at `1` the value
`(∑_{i < n} cot ((2 i + 1) π / (4 n))) / n`. For `n = 0` both sides are `0`. -/
theorem lebesgueFunction_chebyshevRoot_one (n : ℕ) :
    lebesgueFunction (range n) (chebyshevRoot n) 1 =
      (∑ i ∈ range n, cot ((2 * i + 1) * π / (4 * n))) / n := by
  rw [lebesgueFunction_def, sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi := mem_range.mp hi
  obtain ⟨hpos, hlt⟩ := two_mul_add_one_mul_pi_div_four_mul_mem_Ioo hi
  have hcot := (cot_pos_iff_of_mem_Ioo ⟨hpos, by linarith [pi_pos]⟩).mpr hlt
  rw [eval_basis_range_chebyshevRoot_one hi, abs_div, abs_mul, abs_neg_one_pow, one_mul,
    Nat.abs_cast, abs_of_pos hcot]

/-- The Lebesgue function of the `n` Chebyshev points `chebyshevRoot n i`, `i < n`, is at least
`(2/π) log n` at `1`. For `n = 0` both sides are `0`. -/
theorem two_div_pi_mul_log_le_lebesgueFunction_chebyshevRoot_one (n : ℕ) :
    2 / π * log n ≤ lebesgueFunction (range n) (chebyshevRoot n) 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [lebesgueFunction_empty]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  -- `S = ∑_{i < n} 1/(2 i + 1)` is at least `log (2 n + 1) / 2 ≥ (log 2 + log n) / 2`.
  set S := ∑ i ∈ range n, ((2 * i + 1 : ℝ))⁻¹ with hS
  have hlog : log 2 + log n ≤ 2 * S := by
    have h := log_add_mul_sub_log_le_mul_sum_range_inv one_pos zero_le_two n
    simp only [log_one, sub_zero] at h
    rw [← log_mul two_ne_zero hn'.ne', hS]
    calc log (2 * n) ≤ log (1 + n * 2) := log_le_log (by positivity) (by linarith)
      _ ≤ 2 * ∑ i ∈ range n, ((1 : ℝ) + i * 2)⁻¹ := h
      _ = 2 * ∑ i ∈ range n, ((2 * i + 1 : ℝ))⁻¹ := by simp only [add_comm, mul_comm]
  -- Termwise, `cot uᵢ ≥ 1/uᵢ - uᵢ/2 = (4 n/π)/(2 i + 1) - (2 i + 1) π/(8 n)`.
  have hcot : ∀ i ∈ range n, 4 * n / π * ((2 * i + 1 : ℝ))⁻¹ - (2 * i + 1) * π / (8 * n) ≤
      cot ((2 * i + 1) * π / (4 * n)) := fun i hi ↦ by
    obtain ⟨h0, h1⟩ := two_mul_add_one_mul_pi_div_four_mul_mem_Ioo (mem_range.mp hi)
    refine le_of_eq_of_le ?_ (inv_sub_div_two_le_cot h0 h1.le)
    field_simp
    ring
  -- The first `n` odd numbers add up to `n²` (`Finset.sum_range_add_two_mul` with `D = 0`).
  have hodd : ∑ i ∈ range n, (2 * i + 1 : ℝ) = n ^ 2 := by
    have h := sum_range_add_two_mul 0 n
    simp only [zero_add] at h
    exact_mod_cast h.trans (sq n).symm
  have hsum : ∑ i ∈ range n, (4 * n / π * ((2 * i + 1 : ℝ))⁻¹ - (2 * i + 1) * π / (8 * n)) =
      4 * n / π * S - π * n / 8 := by
    rw [sum_sub_distrib, ← mul_sum, ← sum_div, ← sum_mul, hodd, ← hS]
    field_simp
  -- `π² < 16 log 2` absorbs the constant `π/8`.
  have key : 2 * log n + π ^ 2 / 8 ≤ 4 * S := by
    nlinarith [pi_lt_d2, pi_pos, log_two_gt_d9]
  rw [lebesgueFunction_chebyshevRoot_one, le_div_iff₀ hn']
  calc 2 / π * log n * n = 2 * log n * n / π := by ring
    _ ≤ (4 * S - π ^ 2 / 8) * n / π := by gcongr; linarith
    _ = 4 * n / π * S - π * n / 8 := by field_simp
    _ ≤ ∑ i ∈ range n, cot ((2 * i + 1) * π / (4 * n)) := hsum ▸ sum_le_sum hcot

/-- **The Lebesgue constant of the Chebyshev points grows at least logarithmically.** On
`[-1, 1]`, the Lebesgue constant of the `n` Chebyshev points `chebyshevRoot n i`, `i < n`, is at
least `(2/π) log n`. -/
theorem two_div_pi_mul_log_le_lebesgueConstant_chebyshevRoot (n : ℕ) :
    2 / π * log n ≤ lebesgueConstant (-1) 1 (range n) (chebyshevRoot n) :=
  (two_div_pi_mul_log_le_lebesgueFunction_chebyshevRoot_one n).trans
    (lebesgueFunction_le_lebesgueConstant ⟨by norm_num, le_rfl⟩)

end TauCeti
