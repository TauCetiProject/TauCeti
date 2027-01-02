/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.NilpotentExponential.Word.Generators
public import TauCeti.Analysis.Polynomial.GeometricBound

/-!
# Uniform bounds on the coefficients of words

If the generators have norm at most `M`, the coefficient of order `i` of
a product of `n` exponential paths has norm at most `(n * M)^i`. The file
`PowerFactors.lean` uses this estimate when it rescales the generators.
-/

public section

open Polynomial

open Subgroup IsNilpotent TauCeti

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [Algebra ℚ R]

/-- The coefficients of the exponential are bounded by the powers of
the norm of the generator. -/
theorem Polynomial.geometricCoeffBound_expPath (h1 : ‖(1 : R)‖ ≤ 1) (x : R) :
    GeometricCoeffBound (expPath x) ‖x‖ := by
  apply geometricCoeffBound_iff.mpr
  intro i
  by_cases hx : IsNilpotent x
  · have hp : ‖x ^ i‖ ≤ ‖x‖ ^ i := by
      cases i with
      | zero => simpa only [pow_zero] using h1
      | succ i => exact norm_pow_le' x i.succ_pos
    have hf : (1 : ℝ) ≤ i.factorial := by exact_mod_cast Nat.factorial_pos i
    rw [coeff_expPath_eq_smul ℝ hx, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hf)).trans hp
  · simp [expPath_eq_zero_of_not_isNilpotent hx]

namespace TauCeti.ExpWord

variable {A : Submodule ℝ R}

/-- For a bounded set of generators the norm bound at order `i` grows
at most as the `i`-th power of the length. -/
theorem WordBound.geometricCoeffBound (h1 : ‖(1 : R)‖ ≤ 1)
    {l : List A} {M : ℝ} (hl : WordBound l M) : GeometricCoeffBound (word l) (l.length * M) := by
  induction l with
  | nil => simpa using geometricCoeffBound_one_zero h1
  | cons x l ih =>
    have he : ((x :: l).length : ℝ) * M = M + l.length * M := by
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    rw [he, word_cons]
    obtain ⟨hx, hl⟩ := wordBound_cons_iff.mp hl
    exact ((geometricCoeffBound_expPath h1 x.val).mono hx).mul (ih hl)

end TauCeti.ExpWord
