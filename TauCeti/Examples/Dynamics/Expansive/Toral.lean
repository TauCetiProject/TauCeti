/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Expansive.Toral

/-!
# Worked example: `!![2, 0; 0, 2]` is positively expansive but not injective

The toral endomorphism of `!![2, 0; 0, 2]` has both eigenvalues `2`, so it is positively expansive
(`TauCeti.isPositivelyExpansive_toralEndomorphism`), although it is not injective: it sends
`([1/2], 0)` and `0` to `0`. Positive expansiveness does not need injectivity.
-/

public section

open Matrix Polynomial

namespace TauCeti.ToralExpansiveExamples

/-- Every complex root of the characteristic polynomial of `!![2, 0; 0, 2]` is `2`. -/
theorem eq_two_of_mem_aroots {z : ℂ}
    (hz : z ∈ ((!![(2 : ℤ), 0; 0, 2]).map ((↑) : ℤ → ℝ)).charpoly.aroots ℂ) : z = 2 := by
  have hA : (!![(2 : ℤ), 0; 0, 2]).map ((↑) : ℤ → ℝ) = diagonal ![2, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hA, charpoly_diagonal, mem_aroots] at hz
  have h := hz.2
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_sub,
    aeval_X, aeval_C, mul_self_eq_zero, sub_eq_zero] at h
  simpa using h

/-- **Check.** The toral endomorphism of `!![2, 0; 0, 2]` is positively expansive. -/
example : ∃ δ > 0, IsPositivelyExpansive (toralEndomorphism !![(2 : ℤ), 0; 0, 2]) δ :=
  isPositivelyExpansive_toralEndomorphism _ fun z hz ↦ by
    rw [eq_two_of_mem_aroots hz]
    norm_num

/-- **Check.** The toral endomorphism of `!![2, 0; 0, 2]` is not injective: it sends `([1/2], 0)`
and `0` to `0`. -/
example : ¬ Function.Injective (toralEndomorphism !![(2 : ℤ), 0; 0, 2]) := by
  intro h
  have hx : toralEndomorphism !![(2 : ℤ), 0; 0, 2] ![((1 / 2 : ℝ) : UnitAddCircle), 0] =
      toralEndomorphism !![(2 : ℤ), 0; 0, 2] 0 := by
    ext k
    fin_cases k <;> norm_num [Fin.sum_univ_two, ← AddCircle.coe_zsmul]
  -- `[1/2] = 0` would give an integer `n` with `n = 1/2`, so `2 * n = 1`.
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 (congr_fun (h hx) 0)
  have h2 : 2 * n = 1 := by
    rw [zsmul_one] at hn
    exact_mod_cast show (2 * n : ℝ) = 1 by rw [hn]; norm_num
  omega

end TauCeti.ToralExpansiveExamples
