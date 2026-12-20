/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.SkewMonoidAlgebra.Adjoint
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Support

/-!
# Support degrees under the formal adjoint on skew Laurent operators

For a skew Laurent operator `P` over a commutative semiring with a `ℤ`-action, the formal
adjoint negates all exponents, exchanging the least and greatest exponents up to sign and
preserving the support width `SkewMonoidAlgebra.degWidth`.
-/

public noncomputable section

open Multiplicative

namespace SkewMonoidAlgebra

variable {R : Type*} [CommSemiring R] [MulSemiringAction (Multiplicative ℤ) R]

local notation "D" => SkewMonoidAlgebra R (Multiplicative ℤ)

/-- The formal adjoint negates the greatest exponent to give the least exponent. -/
@[simp]
theorem laurentInfDegree_adjoint_unop (P : D) :
    (adjoint R P).unop.laurentInfDegree = -P.laurentSupDegree := by
  by_cases hP : P = 0
  · simp [hP]
  have hP' : (adjoint R P).unop ≠ 0 := by simpa using hP
  rw [laurentInfDegree_eq_iff hP']
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [coeff_adjoint_unop, ← ofAdd_neg, neg_neg]
    exact fun h ↦ coeff_laurentSupDegree_ne_zero hP
      (by simpa [inv_smul_smul] using congrArg ((ofAdd (-P.laurentSupDegree))⁻¹ • ·) h)
  · rw [coeff_adjoint_unop, ← ofAdd_neg,
      coeff_eq_zero_of_lt_laurentInfDegree_or_laurentSupDegree_lt (Or.inr (by omega)), smul_zero]

/-- The formal adjoint negates the least exponent to give the greatest exponent. -/
@[simp]
theorem laurentSupDegree_adjoint_unop (P : D) :
    (adjoint R P).unop.laurentSupDegree = -P.laurentInfDegree := by
  by_cases hP : P = 0
  · simp [hP]
  have hP' : (adjoint R P).unop ≠ 0 := by simpa using hP
  rw [laurentSupDegree_eq_iff hP']
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [coeff_adjoint_unop, ← ofAdd_neg, neg_neg]
    exact fun h ↦ coeff_laurentInfDegree_ne_zero hP
      (by simpa [inv_smul_smul] using congrArg ((ofAdd (-P.laurentInfDegree))⁻¹ • ·) h)
  · rw [coeff_adjoint_unop, ← ofAdd_neg,
      coeff_eq_zero_of_lt_laurentInfDegree_or_laurentSupDegree_lt (Or.inl (by omega)), smul_zero]

/-- The formal adjoint preserves the support width of a skew Laurent operator. -/
@[simp]
theorem degWidth_adjoint_unop (P : D) :
    (adjoint R P).unop.degWidth = P.degWidth := by
  rw [degWidth_eq_toNat_sub, degWidth_eq_toNat_sub, laurentSupDegree_adjoint_unop,
    laurentInfDegree_adjoint_unop, neg_sub_neg]

end SkewMonoidAlgebra
