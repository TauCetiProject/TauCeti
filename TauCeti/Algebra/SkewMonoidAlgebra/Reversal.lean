/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.SkewMonoidAlgebra.Lift

/-!
# Inversion of the exponent group of a skew monoid algebra

Mathlib's `SkewMonoidAlgebra.domCongrAlg` reindexes by inversion when the exponent group
is commutative and the target coefficient action is pulled back along inversion.
-/

public noncomputable section

namespace SkewMonoidAlgebra

variable {G : Type*} [CommGroup G] (R : Type*) [Semiring R] [action : MulSemiringAction G R]

local notation "D" => SkewMonoidAlgebra R G
local notation "reverseAction" => MulSemiringAction.compHom R (invMonoidHom (α := G))
-- Use the multiplication from the pulled-back action on the same operator carrier.
local notation "reverseMul" =>
  @NonUnitalNonAssocSemiring.toMul D
    (@NonAssocSemiring.toNonUnitalNonAssocSemiring D
      (@Semiring.toNonAssocSemiring D (@instSemiring R G _ _ reverseAction)))

/-- Invert the exponents and pull back the coefficient action along inversion.
This sends `single j a` to `single j⁻¹ a`. -/
def invReverse : @RingEquiv D D _ reverseMul _ _ :=
  @AlgEquiv.toRingEquiv ℕ D D _ _ _ reverseMul _ _
    (@domCongrAlg ℕ G G R _ _ _ _ _ action reverseAction (MulEquiv.inv G)
      fun j a ↦ by
        rw [MulEquiv.inv_apply]
        exact (congrArg (fun k : G ↦ k • a) (inv_inv j)).symm)

/-- The coefficient of the reversed operator at an exponent is the original coefficient at the
inverse exponent. -/
@[simp]
theorem coeff_invReverse (p : D) (j : G) :
    (invReverse R p).coeff j = p.coeff j⁻¹ := (rfl)

/-- The inverse correspondence also inverts the exponent used to read a coefficient. -/
@[simp]
theorem coeff_invReverse_symm (p : D) (j : G) :
    ((@RingEquiv.symm D D _ reverseMul _ _ (invReverse R)) p).coeff j = p.coeff j⁻¹ := (rfl)

/-- Reversal inverts the exponent of a monomial and keeps its coefficient. -/
@[simp]
theorem invReverse_single (j : G) (a : R) :
    invReverse R (single j a) = single j⁻¹ a := by
  simp only [invReverse, AlgEquiv.coe_toRingEquiv, domCongr_single, MulEquiv.inv_apply]

/-- The inverse correspondence inverts the exponent of a monomial in the reversed ring. -/
@[simp]
theorem invReverse_symm_single (j : G) (a : R) :
    (@RingEquiv.symm D D _ reverseMul _ _ (invReverse R)) (single j a) = single j⁻¹ a := by
  exact (@RingEquiv.symm_apply_eq D D _ reverseMul _ _ (invReverse R) _ _).mpr (by simp)

end SkewMonoidAlgebra
