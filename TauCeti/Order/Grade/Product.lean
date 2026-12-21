/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.KroneckerSum
public import TauCeti.Order.Grade
public import TauCeti.Order.Grade.Operator

/-!
# Operators on products of graded orders

In a product of partial orders, moving along a cover in one coordinate while fixing the other
gives a cover in the product. Thus Kronecker sums over a semiring preserve the raising and
lowering conditions. For naturally graded partial orders and coefficients in a commutative
ring, `TauCeti.gradeOp_prod` expresses the grading operator at the sum of the ranks as the
Kronecker sum of the grading operators. Together these facts give the order and grading
properties used in `TauCeti.Order.Peck.Product`.

## References

* R. A. Proctor, *Representations of sl(2, ℂ) on posets and the Sperner property*, SIAM J.
  Algebraic Discrete Methods 3 (1982), 275–280, for the raising and lowering operators in
  Proctor's criterion.
-/

public section

variable {K α β : Type*}

namespace Module.End

variable [Semiring K] [DecidableEq α] [DecidableEq β]
  {U : Module.End K (α → K)} {V : Module.End K (β → K)}

variable [PartialOrder α] [PartialOrder β]

/-- The Kronecker sum of order-raising operators raises the product order. -/
theorem IsOrderRaising.kroneckerSum (hU : U.IsOrderRaising) (hV : V.IsOrderRaising) :
    (U.kroneckerSum V).IsOrderRaising := by
  apply isOrderRaising_iff.mpr
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  rcases or_of_kroneckerSum_single_apply_ne_zero h with ⟨rfl, h₁⟩ | ⟨rfl, h₂⟩
  · exact Prod.mk_covBy_mk_iff_left.mpr (hU.covBy h₁)
  · exact Prod.mk_covBy_mk_iff_right.mpr (hV.covBy h₂)

/-- The Kronecker sum of order-lowering operators lowers the product order. -/
theorem IsOrderLowering.kroneckerSum (hU : U.IsOrderLowering) (hV : V.IsOrderLowering) :
    (U.kroneckerSum V).IsOrderLowering := by
  apply isOrderLowering_iff.mpr
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  rcases or_of_kroneckerSum_single_apply_ne_zero h with ⟨rfl, h₁⟩ | ⟨rfl, h₂⟩
  · exact Prod.mk_covBy_mk_iff_left.mpr (hU.covBy h₁)
  · exact Prod.mk_covBy_mk_iff_right.mpr (hV.covBy h₂)

end Module.End

namespace TauCeti

variable [PartialOrder α] [PartialOrder β]

/-- At the sum of the ranks the product grading operator is the Kronecker sum of the two
grading operators. -/
theorem gradeOp_prod [CommRing K] [GradeOrder ℕ α] [GradeOrder ℕ β] (r s : ℕ) :
    gradeOp K (α × β) (r + s) = (gradeOp K α r).kroneckerSum (gradeOp K β s) := by
  ext f p
  simp only [gradeOp_apply, Prod.grade_eq_add, Nat.cast_add, Module.End.kroneckerSum_apply]
  ring

end TauCeti
