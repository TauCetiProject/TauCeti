/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Creation.Basic
public import TauCeti.RingTheory.PowerSeries.Exp.Subst

/-!
# Addition and multiplication of full creation exponentials

The creation factor respects addition of arbitrary Heisenberg vectors. All identities
are equalities of genuine power series over the full symmetric algebra, with no rank
restriction or truncation.
-/

public section

namespace TauCeti.HeisenbergFockSpace

variable {R H : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup H] [Module R H]

/-- The full creation exponential takes vector addition to power-series multiplication. -/
theorem creationExponential_add (h k : H) :
    creationExponential (R := R) (h + k) = creationExponential h * creationExponential k := by
  simp only [creationExponential_def]
  rw [creationExponent_add]
  exact PowerSeries.subst_exp_add (hasSubst_creationExponent h)
    (hasSubst_creationExponent k)

/-- The creation exponential of the zero vector is the identity series. -/
@[simp]
theorem creationExponential_zero : creationExponential (R := R) (0 : H) = 1 := by
  have hz : creationExponent (R := R) (0 : H) = 0 := by
    ext j
    simp
  simp [creationExponential_def, hz, PowerSeries.subst_zero_eq_C_constantCoeff]

/-- Opposite Heisenberg vectors give mutually inverse creation series. -/
@[simp]
theorem creationExponential_mul_neg (h : H) :
    creationExponential (R := R) h * creationExponential (-h) = 1 := by
  rw [← creationExponential_add, add_neg_cancel, creationExponential_zero]

/-- Repeating a vector corresponds to a natural power of the full creation factor. -/
theorem creationExponential_nsmul (n : ℕ) (h : H) :
    creationExponential (R := R) (n • h) = creationExponential h ^ n := by
  have he : creationExponent (R := R) (n • h) = n • creationExponent h := by
    ext j
    simp only [coeff_creationExponent, map_nsmul]
    split_ifs <;> simp [← Finsupp.smul_single, map_nsmul, smul_comm]
  simp only [creationExponential_def]
  rw [he]
  exact TauCeti.subst_exp_nsmul (hasSubst_creationExponent h) n

end TauCeti.HeisenbergFockSpace
