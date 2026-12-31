/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.Algebra.MvPolynomial.Motzkin
import TauCeti.Algebra.MvPolynomial.SumsOfSquares.Artin.Basic
import TauCeti.Algebra.Ring.Semireal
import TauCeti.Algebra.Ring.SumsOfSquares
import TauCeti.NumberTheory.Multiquadratic.Prime.Radicands
import TauCeti.RingTheory.Localization.IsSumSq

/-!
# Checks for Artin's theorem on nonnegative polynomials

Small cases of `TauCeti.MvPolynomial.isSumSq_algebraMap_fractionRing_iff`: constants and the
Motzkin polynomial, which is a sum of squares of rational functions but not of polynomials. Over
every ordered field, a variable and the quotient `(X i - 1) / (X i + 1)` are not sums of squares of
rational functions, by `IsSumSq.eval_nonneg_of_algebraMap`.

The equivalence can fail over an ordered field that is not real closed. In `ℚ(√2)`, ordered as a
subfield of `ℝ`, the constant `√2` is positive, and it is not a sum of squares of rational functions
in any set of variables, because the other embedding of `ℚ(√2)` in `ℝ` sends it to `-√2`.
-/

open MvPolynomial TauCeti.MvPolynomial

namespace TauCeti.Examples.Artin

section OrderedField

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A variable is not a sum of squares of rational functions: it is negative at `-1`. -/
example {σ : Type*} (i : σ) :
    ¬ IsSumSq (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) (X i)) :=
  fun h ↦ absurd (h.eval_nonneg_of_algebraMap fun _ ↦ -1) (by simp)

/-- `(X i - 1) / (X i + 1)` is not a sum of squares of rational functions: it is negative at `0`. -/
example {σ : Type*} (i : σ) : ¬ IsSumSq
    (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) (X i - 1) /
      algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) (X i + 1)) := by
  rw [isSumSq_div_iff_isSumSq_mul, ← map_mul]
  exact fun h ↦ absurd (h.eval_nonneg_of_algebraMap 0) (by simp)

variable [IsRealClosed R]

/-- A constant is a sum of squares of rational functions exactly when it is nonnegative. -/
example {σ : Type*} (c : R) :
    IsSumSq (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) (C c)) ↔ 0 ≤ c := by
  simp [isSumSq_algebraMap_fractionRing_iff]

end OrderedField

/-- Over `ℝ`, the Motzkin polynomial is a sum of squares of rational functions and not of
polynomials. -/
example : IsSumSq (algebraMap (MvPolynomial (Fin 2) ℝ) (FractionRing (MvPolynomial (Fin 2) ℝ))
    (motzkin ℝ)) ∧ ¬ IsSumSq (motzkin ℝ) := by
  refine ⟨isSumSq_algebraMap_fractionRing_iff.2 fun x ↦ ?_, not_isSumSq_motzkin⟩
  rw [← dehomogenize_motzkinForm, eval_dehomogenize]
  exact eval_motzkinForm_nonneg _

open _root_.IntermediateField in
/-- In `ℚ(√2) ⊆ ℝ` the constant `√2` is positive, and it is not a sum of squares of rational
functions over `ℚ(√2)`. -/
example {σ : Type*} : 0 < AdjoinSimple.gen ℚ √2 ∧
    ¬ IsSumSq (algebraMap (MvPolynomial σ ℚ⟮√2⟯) (FractionRing (MvPolynomial σ ℚ⟮√2⟯))
      (C (AdjoinSimple.gen ℚ √2))) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  refine ⟨by rwa [← Subtype.coe_lt_coe, AdjoinSimple.coe_gen], fun h ↦ ?_⟩
  -- The embedding `φ` of `ℚ(√2)` in `ℝ` with `φ √2 = -√2`.
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) := by
    simpa using Multiquadratic.irreducible_X_sq_sub_C_natCast_of_prime Nat.prime_two
  have hmin : Polynomial.X ^ 2 - Polynomial.C (2 : ℚ) = minpoly ℚ √2 :=
    minpoly.eq_of_irreducible_of_monic hirr (by simp) (Polynomial.monic_X_pow_sub_C _ two_ne_zero)
  have hint : IsIntegral ℚ √2 := minpoly.ne_zero_iff.1 (hmin ▸ hirr.ne_zero)
  let y : {x // x ∈ (minpoly ℚ √2).aroots ℝ} :=
    ⟨-√2, by rw [← hmin]; exact Polynomial.mem_aroots.2 ⟨hirr.ne_zero, by simp⟩⟩
  let φ : ℚ⟮√2⟯ →ₐ[ℚ] ℝ := (algHomAdjoinIntegralEquiv ℚ hint).symm y
  have hφ : φ (AdjoinSimple.gen ℚ √2) = -√2 := algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint y
  -- Applying `φ` to the coefficients, `m ^ 2 * √2` becomes a sum of squares `m' ^ 2 * (-√2)`.
  obtain ⟨m, hm, hs⟩ := (IsFractionRing.isSumSq_algebraMap_iff _).1 h
  have hm' : map (φ : ℚ⟮√2⟯ →+* ℝ) m ≠ 0 :=
    (map_ne_zero_iff _ (map_injective _ φ.injective)).2 hm
  have hs' := hs.map (map (σ := σ) (φ : ℚ⟮√2⟯ →+* ℝ))
  rw [map_mul, map_pow, map_C, RingHom.coe_coe, hφ] at hs'
  have h0 := eval_nonneg_of_isSumSq_sq_mul hm' hs' 0
  rw [eval_C] at h0
  linarith

end TauCeti.Examples.Artin
