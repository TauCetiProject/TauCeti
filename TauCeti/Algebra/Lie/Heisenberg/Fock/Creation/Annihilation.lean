/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Creation.Basic
public import TauCeti.Algebra.Algebra.NatCast
public import TauCeti.RingTheory.PowerSeries.Exp.Subst

/-!
# Strictly positive modes and the creation exponential
-/

public section

namespace TauCeti.HeisenbergFockSpace

open Polynomial _root_.SymmetricAlgebra

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

variable [Algebra ℚ R]

private theorem annihilation_creationExponent (B : LinearMap.BilinForm R H)
    (n : ℕ) (u h : H) :
    (annihilation B n u).mapCoeffsPowerSeries (creationExponent h) =
      PowerSeries.monomial (n + 1) (algebraMap R (HeisenbergFockSpace R H) (B u h)) := by
  ext k
  rw [Derivation.coeff_mapCoeffsPowerSeries, coeff_creationExponent,
    PowerSeries.coeff_monomial]
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
    rw [(annihilation B n u).map_smul, annihilation_ι_single]
    by_cases hk : k = n
    · subst k
      simp only [↓reduceIte]
      rw [one_div, Nat.cast_add, Nat.cast_one, Algebra.smul_def, ← map_mul]
      change algebraMap R (HeisenbergFockSpace R H)
        (algebraMap ℚ R ((n : ℚ) + 1)⁻¹ • (((n : R) + 1) * B u h)) = _
      apply congrArg (algebraMap R (HeisenbergFockSpace R H))
      exact TauCeti.algebraMap_inv_natCast_add_one_smul_natCast_add_one_mul
        (A := R) n (by positivity : (n : ℚ) + 1 ≠ 0) (B u h)
    · simp [hk]

/-- The complete creation exponential has the scalar correction for each strictly positive mode. -/
theorem annihilation_creationExponential (B : LinearMap.BilinForm R H)
    (n : ℕ) (u h : H) :
    (annihilation B n u).mapCoeffsPowerSeries (creationExponential h) =
      PowerSeries.monomial (n + 1) (algebraMap R (HeisenbergFockSpace R H) (B u h)) *
        creationExponential h := by
  rw [creationExponential_def, Derivation.mapCoeffsPowerSeries_subst_exp
    (annihilation B n u) (constantCoeff_creationExponent h), annihilation_creationExponent]

end TauCeti.HeisenbergFockSpace
