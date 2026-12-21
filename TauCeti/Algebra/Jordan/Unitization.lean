/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Unitization.NonAssoc
public import Mathlib.Algebra.Jordan.Basic
import TauCeti.Algebra.Group.Action.Basic

/-!
# Adjoining a unit to a Jordan algebra

The Jordan identity survives adjoining a unit. Expanding the two components leaves
only the Jordan identity in the original algebra.
-/

public section

namespace Unitization

/-- The unitization of a commutative Jordan algebra is a commutative Jordan algebra. -/
instance instIsCommJordan {R A : Type*} [CommSemiring R] [NonUnitalNonAssocCommSemiring A]
    [Module R A] [SMulCommClass R A A] [IsCommJordan A] : IsCommJordan (Unitization R A) where
  lmul_comm_rmul_rmul x y := by
    have := IsScalarTower.of_commMagma R A
    apply Unitization.ext
    · simp only [fst_mul, mul_assoc]
    · simp only [snd_mul, fst_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        IsCommJordan.lmul_comm_rmul_rmul, mul_comm y.snd x.snd,
        mul_comm (x.snd * y.snd) x.snd]
      module

end Unitization
