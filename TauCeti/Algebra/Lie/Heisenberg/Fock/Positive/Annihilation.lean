/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Positive.Basic
public import TauCeti.RingTheory.Derivation.MapCoeffs

/-!
# Strictly positive modes and the polynomial annihilation factor

Strictly positive modes commute with the annihilation factor written as a polynomial
in the inverse variable. This factor therefore contributes no term to the oscillator
field's positive-mode commutator.
-/

public section

namespace TauCeti.HeisenbergFockSpace

open Polynomial _root_.SymmetricAlgebra

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- Every positive mode commutes with the entire positive exponential polynomial on all states. -/
theorem annihilation_positiveExponential (B : LinearMap.BilinForm R H) (n : ℕ) (u h : H)
    (p : HeisenbergFockSpace R H) :
    (annihilation B n u).mapCoeffsToPolynomial (positiveExponential B h p) =
      positiveExponential B h (annihilation B n u p) := by
  let D := (annihilation B n u).mapCoeffsToPolynomial
  have hgen (v : ℕ →₀ H) : D (positiveExponential B h (ι R (ℕ →₀ H) v)) =
      positiveExponential B h (annihilation B n u (ι R (ℕ →₀ H) v)) := by
    induction v using Finsupp.induction_linear with
    | zero => simp [D]
    | add v w hv hw => simp only [map_add, hv, hw]
    | single j v =>
      simp only [D, positiveExponential_ι_single, map_sub, Derivation.leibniz,
        Derivation.mapCoeffsToPolynomial_C,
        annihilation_ι_single, Derivation.map_algebraMap, Derivation.leibniz_pow,
        Derivation.mapCoeffsToPolynomial_X, smul_zero]
      split_ifs <;> simp
  -- Use the local name D for the canonical polynomial coefficient derivation.
  change D (positiveExponential B h p) = _
  induction p using SymmetricAlgebra.induction with
  | algebraMap r => simp [D]
  | ι v => exact hgen v
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul p q hp hq =>
    simp only [map_mul, Derivation.leibniz, map_add, hp, hq, smul_eq_mul]

end TauCeti.HeisenbergFockSpace
