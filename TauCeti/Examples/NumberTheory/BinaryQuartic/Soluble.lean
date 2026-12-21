/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuartic.Soluble
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Examples of soluble and insoluble binary quartics

The negative definite form `-x⁴ - y⁴` is not soluble over `ℝ`, while `x⁴ + y⁴` is soluble over
every field. The form `x³y + y⁴` vanishes at `(1, 0)`, so it is soluble over `ℚ` and hence over `ℝ`
and every `ℚ_p`. Over `𝔽₃` the singular form `2(x² + y²)²` takes only the nonsquare value `2` at
nonzero vectors, so it is not soluble.
-/

public section

open TauCeti TauCeti.BinaryQuartic

namespace TauCeti.Examples.NumberTheory.BinaryQuartic

/-- `-x⁴ - y⁴` is negative definite, hence not soluble over `ℝ`. -/
example : ¬ IsSoluble (![-1, 0, 0, 0, -1] : TauCeti.BinaryQuartic ℝ) := by
  rw [not_isSoluble_iff_forall_eval_neg]
  intro x y hxy
  have h : 0 < x ^ 4 + y ^ 4 := by
    rcases hxy with hx | hy
    · have := pow_pos (sq_pos_of_ne_zero hx) 2
      positivity
    · have := pow_pos (sq_pos_of_ne_zero hy) 2
      positivity
  simp only [eval_def]
  norm_num
  linarith

/-- `x⁴ + y⁴` has leading coefficient `1`, so it is soluble over every field. -/
example {K : Type*} [Field K] : IsSoluble (![1, 0, 0, 0, 1] : TauCeti.BinaryQuartic K) :=
  .of_isSquare_coeff_zero (by simp)

/-- `x³y + y⁴` vanishes at `(1, 0)`, so it is soluble over `ℚ`. -/
theorem isSoluble_cube_mul_add_pow_four :
    IsSoluble (![0, 1, 0, 0, 1] : TauCeti.BinaryQuartic ℚ) :=
  .of_eval_eq_zero (x := 1) (y := 0) (.inl one_ne_zero) (by simp [eval_def])

/-- `x³y + y⁴` is everywhere locally soluble. -/
example : IsEverywhereLocallySoluble (![0, 1, 0, 0, 1] : TauCeti.BinaryQuartic ℚ) :=
  isSoluble_cube_mul_add_pow_four.isEverywhereLocallySoluble

/-- `x³y + y⁴` is soluble over `ℝ` and over every `ℚ_p`. -/
example : IsSoluble (Rat.castHom ℝ ∘ (![0, 1, 0, 0, 1] : TauCeti.BinaryQuartic ℚ)) ∧
    ∀ (p : ℕ) [Fact p.Prime],
      IsSoluble (Rat.castHom ℚ_[p] ∘ (![0, 1, 0, 0, 1] : TauCeti.BinaryQuartic ℚ)) :=
  isEverywhereLocallySoluble_rat_iff.1 isSoluble_cube_mul_add_pow_four.isEverywhereLocallySoluble

/-- Over `𝔽₃` the form `2(x² + y²)² = 2x⁴ + x²y² + 2y⁴` only takes the nonsquare value `2` at
nonzero vectors, so it is not soluble. Its discriminant vanishes. -/
example : ¬ IsSoluble (![2, 0, 1, 0, 2] : TauCeti.BinaryQuartic (ZMod 3)) := by
  simp only [isSoluble_iff, eval_def]
  decide

end TauCeti.Examples.NumberTheory.BinaryQuartic
