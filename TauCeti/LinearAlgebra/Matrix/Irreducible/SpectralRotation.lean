/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.Matrix.Irreducible.Period
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.LinearAlgebra.Matrix.Irreducible.CyclicClasses

/-!
# Rotation of the spectrum of an irreducible matrix

Let `A` be an irreducible nonnegative real matrix of period `d`. Multiplication by any complex
`d`-th root of unity `ζ` preserves its spectrum with algebraic multiplicities. In particular,
all rotations of the Perron root by multiples of `2π / d` have the same multiplicity.

The diagonal similarity comes from `Matrix.exists_cyclicClasses`: evaluate the character
`AddChar.zmodChar` sending `1` to `ζ` at the negatives of the cyclic labels. On every positive
entry the quotient of the two diagonal factors is then `ζ`. The multiplicity statement uses
`Matrix.charpoly_smul_eq_scaleRoots` and `Polynomial.rootMultiplicity_scaleRoots`.

## References

* M. Boyle, *Notes on the Perron–Frobenius theory of nonnegative matrices*, Proposition 3.6, p. 4.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Theorem 2.2.1 (iii), pp. 30–31.
-/

public section

namespace Matrix.IsIrreducible

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

/-- An irreducible matrix of period `d` is diagonally similar over `ℂ` to its multiple by any
`d`-th root of unity, with all diagonal factors of modulus one. -/
theorem exists_diagonal_conj_eq_smul_of_pow_period_eq_one (hA : A.IsIrreducible) {i : n}
    {ζ : ℂ} (hζ : ζ ^ A.period i = 1) :
    ∃ D : n → ℂ, (∀ j, ‖D j‖ = 1) ∧
      diagonal D * (A.map (↑) : Matrix n n ℂ) * diagonal D⁻¹ = ζ • (A.map (↑) : Matrix n n ℂ) := by
  have : NeZero (A.period i) := NeZero.of_pos (period_mem_Icc hA i).1
  obtain ⟨c, -, hc, -⟩ := exists_cyclicClasses hA i
  let χ := AddChar.zmodChar _ hζ
  have hχ : χ 1 = ζ := by simpa [χ] using AddChar.zmodChar_apply' hζ 1
  refine ⟨fun j ↦ χ (-c j), fun j ↦ χ.norm_apply _, ?_⟩
  ext j k
  simp only [mul_diagonal, diagonal_mul, Pi.inv_apply, Matrix.smul_apply, smul_eq_mul, map_apply]
  rcases (hA.nonneg j k).eq_or_lt with h | h
  · simp [← h]
  · rw [mul_right_comm, ← div_eq_mul_inv, ← χ.map_sub_eq_div]
    simp [hc j k h, hχ]

/-- **Diagonal similarity under rotation** by `2π / d` for an irreducible matrix of period `d`. -/
theorem exists_diagonal_conj_eq_exp_smul (hA : A.IsIrreducible) (i : n) :
    ∃ D : n → ℂ, (∀ j, ‖D j‖ = 1) ∧
      diagonal D * (A.map (↑) : Matrix n n ℂ) * diagonal D⁻¹ =
        Complex.exp (2 * Real.pi * Complex.I / A.period i) • (A.map (↑) : Matrix n n ℂ) :=
  hA.exists_diagonal_conj_eq_smul_of_pow_period_eq_one
    (Complex.isPrimitiveRoot_exp _ (Nat.ne_of_gt (period_mem_Icc hA i).1)).pow_eq_one

/-- Multiplication by a `d`-th root of unity preserves the algebraic multiplicity of every
complex eigenvalue of an irreducible matrix of period `d`. -/
theorem rootMultiplicity_charpoly_mul_of_pow_period_eq_one (hA : A.IsIrreducible) {i : n}
    {ζ : ℂ} (hζ : ζ ^ A.period i = 1) (μ : ℂ) :
    (A.map (↑) : Matrix n n ℂ).charpoly.rootMultiplicity (ζ * μ) =
      (A.map (↑) : Matrix n n ℂ).charpoly.rootMultiplicity μ := by
  obtain ⟨D, hD, hconj⟩ := hA.exists_diagonal_conj_eq_smul_of_pow_period_eq_one hζ
  have hinv : diagonal D⁻¹ * diagonal D = 1 := by
    rw [diagonal_mul_diagonal, diagonal_eq_one]
    funext j
    simp only [Pi.inv_apply, Pi.one_apply]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mp (by simp [hD]))
  have hchar : (ζ • (A.map (↑) : Matrix n n ℂ)).charpoly =
      (A.map (↑) : Matrix n n ℂ).charpoly := by
    rw [← hconj, charpoly_mul_comm, ← mul_assoc, hinv, one_mul]
  have hu := IsUnit.of_pow_eq_one hζ (Nat.ne_of_gt (period_mem_Icc hA i).1)
  conv_lhs => rw [← hchar, charpoly_smul_eq_scaleRoots]
  exact Polynomial.rootMultiplicity_scaleRoots _ hu.isRegular.left

/-- **Rotation of the spectrum with multiplicities.** The complex characteristic polynomial
of an irreducible matrix of period `d` has equal root multiplicities at `μ` and `exp (2πi/d) μ`. -/
theorem rootMultiplicity_charpoly_exp_mul (hA : A.IsIrreducible) (i : n) (μ : ℂ) :
    (A.map (↑) : Matrix n n ℂ).charpoly.rootMultiplicity
        (Complex.exp (2 * Real.pi * Complex.I / A.period i) * μ) =
      (A.map (↑) : Matrix n n ℂ).charpoly.rootMultiplicity μ :=
  hA.rootMultiplicity_charpoly_mul_of_pow_period_eq_one
    (Complex.isPrimitiveRoot_exp _ (Nat.ne_of_gt (period_mem_Icc hA i).1)).pow_eq_one μ

end Matrix.IsIrreducible
