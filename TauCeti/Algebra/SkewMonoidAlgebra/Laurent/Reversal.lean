/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.SkewMonoidAlgebra.Lift

/-!
# Reversal of skew Laurent operators

Inverting the generator of the coefficient action identifies the two skew Laurent operator
semirings by negating all exponents. The coefficient formula lets one reflect the Newton polygon
of an operator under reversal.

The construction uses Mathlib's `SkewMonoidAlgebra.domCongrAlg` for the inversion equivalence
of the exponent group.
-/

public noncomputable section

open Multiplicative

namespace SkewMonoidAlgebra

variable (R : Type*) [Semiring R] [action : MulSemiringAction (Multiplicative ℤ) R]

local notation "D" => SkewMonoidAlgebra R (Multiplicative ℤ)
local notation "reverseAction" =>
  MulSemiringAction.compHom R (invMonoidHom (α := Multiplicative ℤ))
-- Use the multiplication from the pulled-back action on the same operator carrier.
local notation "reverseMul" =>
  @NonUnitalNonAssocSemiring.toMul D
    (@NonAssocSemiring.toNonUnitalNonAssocSemiring D
      (@Semiring.toNonAssocSemiring D (@instSemiring R (Multiplicative ℤ) _ _ reverseAction)))

/-- Reindex a skew Laurent operator by exponent negation, with the coefficient action pulled back
along inversion. In terms of the two shift generators, this sends `a Φ^j` to `a Ψ^(-j)`. -/
def laurentReverse : @RingEquiv D D _ reverseMul _ _ :=
  @AlgEquiv.toRingEquiv ℕ D D _ _ _ reverseMul _ _
    (@domCongrAlg ℕ (Multiplicative ℤ) (Multiplicative ℤ) R _ _ _ _ _ action reverseAction
    (MulEquiv.inv _) fun j a ↦ by
      rw [MulEquiv.inv_apply]
      exact (congrArg (fun k : Multiplicative ℤ ↦ k • a) (inv_inv j)).symm)

/-- The coefficient of the reversed operator at an exponent is the original coefficient at the
opposite exponent. -/
@[simp]
theorem coeff_laurentReverse (p : D) (j : Multiplicative ℤ) :
    (laurentReverse R p).coeff j = p.coeff j⁻¹ := (rfl)

/-- Reversal negates the exponent of a monomial and keeps its coefficient. -/
@[simp]
theorem laurentReverse_single (j : Multiplicative ℤ) (a : R) :
    laurentReverse R (single j a) = single j⁻¹ a := by
  ext i
  simp [Finsupp.single_apply, ← inv_eq_iff_eq_inv]

/-- The inverse correspondence negates the exponent of a monomial in the reversed ring. -/
@[simp]
theorem laurentReverse_symm_single (j : Multiplicative ℤ) (a : R) :
    (@RingEquiv.symm D D _ reverseMul _ _ (laurentReverse R)) (single j a) = single j⁻¹ a := by
  exact (@RingEquiv.symm_apply_eq D D _ reverseMul _ _ (laurentReverse R) _ _).mpr (by simp)

end SkewMonoidAlgebra
