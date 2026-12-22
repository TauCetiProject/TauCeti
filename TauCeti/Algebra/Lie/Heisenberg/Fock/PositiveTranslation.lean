/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.PositiveExponential
public import TauCeti.RingTheory.Derivation.MapCoeffs

/-!
# Oscillator translation of the full positive factor

The inverse variable is `X = z⁻¹`, so differentiation in `z` is `-X²` times differentiation
in `X`. Coefficientwise oscillator translation satisfies this identity on every Fock state.
A separate generator multiplication identity records the boundary from a zero creation mode.
-/

public section

namespace TauCeti.HeisenbergFockSpace

open Polynomial _root_.SymmetricAlgebra

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- Oscillator translation of the full positive factor equals its inverse-variable derivative. -/
theorem positiveExponential_translation (B : LinearMap.BilinForm R H) (h : H)
    (p : HeisenbergFockSpace R H) :
    translation.mapCoeffsToPolynomial (positiveExponential B h p) -
        positiveExponential B h (translation p) =
      -X ^ 2 * derivative (positiveExponential B h p) := by
  let D := (translation (R := R) (H := H)).mapCoeffsToPolynomial
  have hgen (v : ℕ →₀ H) :
      D (positiveExponential B h (ι R (ℕ →₀ H) v)) =
        positiveExponential B h (translation (ι R (ℕ →₀ H) v)) -
          X ^ 2 * derivative (positiveExponential B h (ι R (ℕ →₀ H) v)) := by
    induction v using Finsupp.induction_linear with
    | zero => simp [D]
    | add v w hv hw =>
      simp only [map_add, hv, hw]
      ring
    | single j v =>
      simp only [D, positiveExponential_ι_single, map_sub, Derivation.leibniz,
        Derivation.mapCoeffsToPolynomial_C,
        translation_ι_single, Derivation.map_algebraMap, Derivation.leibniz_pow,
          Derivation.mapCoeffsToPolynomial_X,
        smul_zero, map_smul, derivative_C,
        derivative_mul,
        derivative_X_pow, zero_mul, zero_sub]
      simp only [Algebra.smul_def, map_add, map_natCast, map_one, map_mul, Nat.add_sub_cancel]
      simp only [pow_succ, map_zero, Nat.cast_add, Nat.cast_one]
      ring
  have hp : D (positiveExponential B h p) = positiveExponential B h (translation p) -
      X ^ 2 * derivative (positiveExponential B h p) := by
    induction p using SymmetricAlgebra.induction with
    | algebraMap r => simp [D]
    | ι v => exact hgen v
    | add p q hp hq =>
      simp only [map_add, hp, hq]
      ring
    | mul p q hp hq =>
      simp only [map_mul, Derivation.leibniz, map_add, hp, hq, derivative_mul]
      simp only [smul_eq_mul, map_mul]
      ring
  -- Use the local name D for the canonical polynomial coefficient derivation.
  change D (positiveExponential B h p) - positiveExponential B h (translation p) = _
  rw [hp]
  ring

/-- A zero creation generator contributes the boundary pairing times the inverse variable. -/
theorem positiveExponential_zero_creation_boundary (B : LinearMap.BilinForm R H)
    (h v : H) (p : HeisenbergFockSpace R H) :
    C (ι R (ℕ →₀ H) (Finsupp.single 0 v)) * positiveExponential B h p -
        positiveExponential B h (ι R (ℕ →₀ H) (Finsupp.single 0 v) * p) =
      C (algebraMap R (HeisenbergFockSpace R H) (B h v)) * X * positiveExponential B h p := by
  rw [map_mul, positiveExponential_ι_single]
  simp only [zero_add, pow_one]
  ring

/-- Coefficient translation and zero creation multiplication give the inverse-variable derivative
with the boundary pairing times the inverse variable. -/
theorem positiveExponential_translation_zero_creation (B : LinearMap.BilinForm R H)
    (h v : H) (p : HeisenbergFockSpace R H) :
    translation.mapCoeffsToPolynomial (positiveExponential B h p) +
        C (ι R (ℕ →₀ H) (Finsupp.single 0 v)) * positiveExponential B h p -
        positiveExponential B h (translation p + ι R (ℕ →₀ H) (Finsupp.single 0 v) * p) =
      -X ^ 2 * derivative (positiveExponential B h p) +
        C (algebraMap R (HeisenbergFockSpace R H) (B h v)) * X * positiveExponential B h p := by
  rw [map_add]
  linear_combination positiveExponential_translation B h p +
    positiveExponential_zero_creation_boundary B h v p

/-- Every inverse-variable coefficient satisfies translation, including the two lower boundaries. -/
theorem positiveExponential_translation_coeff (B : LinearMap.BilinForm R H)
    (h : H) (p : HeisenbergFockSpace R H) (n : ℕ) :
    translation ((positiveExponential B h p).coeff n) -
        (positiveExponential B h (translation p)).coeff n =
      if 2 ≤ n then -((positiveExponential B h p).coeff (n - 1) *
        ((n - 1 : ℕ) : HeisenbergFockSpace R H)) else 0 := by
  have hn := congrArg (fun f : Polynomial (HeisenbergFockSpace R H) ↦ f.coeff n)
    (positiveExponential_translation B h p)
  have he : -X ^ 2 * derivative (positiveExponential B h p) =
      -(X ^ 2 * derivative (positiveExponential B h p)) := by ring
  rw [coeff_sub, Derivation.coeff_mapCoeffsToPolynomial, he, coeff_neg, coeff_X_pow_mul'] at hn
  by_cases h2 : 2 ≤ n
  · simp only [ite_eq_left h2, coeff_derivative] at hn
    have hi : n - 2 + 1 = n - 1 := by omega
    simpa only [ite_eq_left h2, ← Nat.cast_add_one, hi] using hn
  · simpa only [ite_eq_right h2, neg_zero] using hn

end TauCeti.HeisenbergFockSpace
