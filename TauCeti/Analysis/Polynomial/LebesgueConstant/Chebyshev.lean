/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.LebesgueConstant
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Roots
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.LagrangeBasis
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.HalfAngle
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Sign

/-!
# The Lebesgue function of the Chebyshev points at the endpoint `1`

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

## Main statements

* `TauCeti.eval_basis_range_chebyshevRoot_one`: for `i < n`,
  `ℓᵢ(1) = (-1) ^ i cot ((2 i + 1) π / (4 n)) / n`.
* `TauCeti.lebesgueFunction_chebyshevRoot_one`: the Lebesgue function of the `n` Chebyshev points
  at `1` is `(∑_{i < n} cot ((2 i + 1) π / (4 n))) / n`.

## References

* Qiyu Sun, *Elementary Approximation Theory*, lecture notes, version of August 17, 2011,
  available from the author's page at the University of Central Florida; page numbers are the
  printed ones. The statement is on p. 47, where the nodes are listed in the opposite order
  (eq. (3.7.8), p. 46).
-/

public section

namespace TauCeti

open Finset Polynomial Polynomial.Chebyshev Real

/-- For `i < n`, the angle `(2 i + 1) π / (4 n)`, half the angle of the Chebyshev point
`chebyshevRoot n i`, lies in `(0, π / 2)`. -/
private theorem two_mul_add_one_mul_pi_div_four_mul_mem_Ioo {n i : ℕ} (hi : i < n) :
    (2 * i + 1) * π / (4 * n) ∈ Set.Ioo 0 (π / 2) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hin : (2 * i + 1 : ℝ) < 2 * n := by exact_mod_cast (by omega : 2 * i + 1 < 2 * n)
  refine ⟨div_pos (by positivity) (by linarith), ?_⟩
  rw [div_lt_div_iff₀ (by linarith) two_pos]
  nlinarith [pi_pos]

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
  rw [eval_basis_range_chebyshevRoot hi hne, T_eval_one, hhalf, cot_half,
    ← chebyshevRoot_def, mul_one, mul_comm (n : ℝ), ← div_div, mul_div_assoc]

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

end TauCeti
