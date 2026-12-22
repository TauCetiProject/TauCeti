/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.NatCast

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Creation.Basic
public import TauCeti.RingTheory.PowerSeries.Exp.Subst

/-!
# Formal differentiation of the full creation exponential

The canonical chain rule for substituted exponentials differentiates the entire creation
series over an arbitrary rational algebra. Differentiating its exponent removes the
mode denominator and gives every negative-mode creation generator, in all degrees.
-/

public section

namespace TauCeti.HeisenbergFockSpace

open PowerSeries _root_.SymmetricAlgebra

variable {R H : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup H] [Module R H]

/-- The full creation exponential satisfies the canonical formal exponential chain rule. -/
theorem derivative_creationExponential (h : H) :
    derivative (creationExponential (R := R) h) =
      derivative (creationExponent h) * creationExponential h := by
  unfold creationExponential
  exact derivative_subst_exp (hasSubst_creationExponent h)

/-- Every coefficient of the differentiated exponent is the corresponding creation generator. -/
@[simp]
theorem coeff_derivative_creationExponent (h : H) (n : ℕ) :
    coeff n (derivative (creationExponent (R := R) h)) =
      ι R (ℕ →₀ H) (Finsupp.single n h) := by
  rw [coeff_derivative, coeff_creationExponent, ite_eq_right (Nat.succ_ne_zero n)]
  simp only [Nat.add_sub_cancel]
  have hs : ((n + 1 : ℕ) : R) * algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) = 1 := by
    simpa only [one_div] using TauCeti.natCast_mul_algebraMap_inv
      (K := ℚ) (A := R) (m := n + 1) (by positivity)
  simp only [← Nat.cast_add_one]
  rw [mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul R, smul_smul, hs, one_smul]

end TauCeti.HeisenbergFockSpace
