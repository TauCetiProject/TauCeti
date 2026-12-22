/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuartic.LocallySoluble
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Positivity

/-!
# Checks for soluble binary quartic forms

* `-x⁴ - y⁴` is negative definite, hence not `ℝ`-soluble, while the positive definite
  `x⁴ + y⁴` is, and indeed `x⁴ + y⁴` is soluble over every field.
* `x³ y + y⁴` vanishes at `(1, 0)`, so it is `ℚ`-soluble and everywhere locally soluble.
* `(x² + y²)(x² + 2 y²) = x⁴ + 3 x² y² + 2 y⁴` has no zero in `ℙ¹(ℚ)`, but its leading
  coefficient is the square `1`, so it is `ℚ`-soluble all the same.
* Over `𝔽₃` the form `2 (x² + y²)² = 2 x⁴ + x² y² + 2 y⁴`, of discriminant zero, takes only
  the non-square value `2` away from the origin, so it is not `𝔽₃`-soluble.
-/

public section

open TauCeti TauCeti.BinaryQuartic

namespace TauCeti.Examples.NumberTheory.BinaryQuartic

/-- The negative definite form `-x⁴ - y⁴` is not `ℝ`-soluble. -/
example : ¬ IsSoluble (![-1, 0, 0, 0, -1] : TauCeti.BinaryQuartic ℝ) := by
  rw [isSoluble_real_iff]
  rintro ⟨x, y, hxy, h⟩
  have : 0 < x ^ 4 + y ^ 4 := by
    rcases hxy with hx | hy
    · positivity
    · positivity
  simp only [eval_def] at h
  norm_num at h
  linarith

/-- The positive definite form `x⁴ + y⁴` is `ℝ`-soluble. -/
example : IsSoluble (![1, 0, 0, 0, 1] : TauCeti.BinaryQuartic ℝ) :=
  .of_isSquare_coeff_zero (by simp)

/-- More generally, `x⁴ + y⁴` has leading coefficient `1`, so it is soluble over every field. -/
example {K : Type*} [Field K] : IsSoluble (![1, 0, 0, 0, 1] : TauCeti.BinaryQuartic K) :=
  .of_isSquare_coeff_zero (by simp)

/-- `x³ y + y⁴` vanishes at `(1, 0)`, so it is soluble over `ℚ`. -/
theorem isSoluble_xCubedYAddYFourth : IsSoluble (![0, 1, 0, 0, 1] : TauCeti.BinaryQuartic ℚ) :=
  .of_eval_eq_zero (x := 1) (y := 0) (.inl one_ne_zero) (by simp [eval_def])

/-- `x³ y + y⁴` is everywhere locally soluble. -/
example : IsEverywhereLocallySoluble (![0, 1, 0, 0, 1] : TauCeti.BinaryQuartic ℚ) :=
  isSoluble_xCubedYAddYFourth.isEverywhereLocallySoluble

/-- So `x³ y + y⁴` is soluble over `ℝ` and over every `ℚ_p`. -/
example :
    IsSoluble (((↑) : ℚ → ℝ) ∘ (![0, 1, 0, 0, 1] : TauCeti.BinaryQuartic ℚ)) ∧
      ∀ (p : ℕ) [Fact p.Prime],
        IsSoluble (((↑) : ℚ → ℚ_[p]) ∘ (![0, 1, 0, 0, 1] : TauCeti.BinaryQuartic ℚ)) :=
  isEverywhereLocallySoluble_rat_iff.mp isSoluble_xCubedYAddYFourth.isEverywhereLocallySoluble

/-- `(x² + y²)(x² + 2 y²)` has no zero in `ℙ¹(ℚ)`. -/
example (x y : ℚ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    eval (![1, 0, 3, 0, 2] : TauCeti.BinaryQuartic ℚ) x y ≠ 0 := by
  have : 0 < x ^ 4 + y ^ 4 := by
    rcases hxy with hx | hy
    · positivity
    · positivity
  simp only [eval_def]
  norm_num
  nlinarith [sq_nonneg (x * y)]

/-- `(x² + y²)(x² + 2 y²)` is `ℚ`-soluble since its leading coefficient is a square. -/
example : IsSoluble (![1, 0, 3, 0, 2] : TauCeti.BinaryQuartic ℚ) :=
  .of_isSquare_coeff_zero (by simp)

/-- Over `𝔽₃`, the form `2 (x² + y²)²` of discriminant zero is not soluble. -/
example : ¬ IsSoluble (![2, 0, 1, 0, 2] : TauCeti.BinaryQuartic (ZMod 3)) := by
  rw [isSoluble_iff]
  simp only [eval_def]
  decide

end TauCeti.Examples.NumberTheory.BinaryQuartic
