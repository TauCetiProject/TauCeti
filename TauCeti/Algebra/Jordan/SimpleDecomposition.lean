/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Jordan.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.Algebra.Jordan.Ideal
public import TauCeti.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.CharP.Invertible
import TauCeti.Algebra.Jordan.Euclidean
import TauCeti.Algebra.Order.Ring.Ordering.Semireal

/-!
# Decomposition of a Euclidean Jordan algebra into minimal nonzero ideals

`TauCeti.Jordan.simpleDecomposition` gives the internal direct sum over **all**
minimal nonzero ideals of a finite-dimensional formally real Jordan algebra over
a real closed field. The index set is finite and is empty for the zero algebra.

Independence and finiteness follow from the absence of nonzero elements of
square zero. For spanning, the trace form is positive definite and makes
all left multiplications self-adjoint. No unit is required.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Proposition III.4.4
  (the decomposition over the reals).
-/

public section

namespace TauCeti.Jordan

variable (K : Type*) [Field K] [IsRealClosed K] {J : Type*}
  [NonUnitalNonAssocCommSemiring J] [Module K J] [SMulCommClass K J J]
  [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J]

/-- A finite-dimensional formally real Jordan algebra over a real closed field
is the internal direct sum of its finitely many minimal nonzero ideals. -/
theorem simpleDecomposition [DecidableEq (minimalNonzeroIdeals K J)] :
    (minimalNonzeroIdeals K J).Finite ∧
      DirectSum.IsInternal (fun I : minimalNonzeroIdeals K J ↦ I.val) := by
  -- Finite generation and trace positivity use additive inverses from K.
  let : NonUnitalNonAssocCommRing J :=
    { ‹NonUnitalNonAssocCommSemiring J›,
      Module.addCommMonoidToAddCommGroup K (M := J) with }
  refine ⟨finite_minimalNonzeroIdeals K IsFormallyReal.eq_zero_of_mul_self_eq_zero, ?_⟩
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((sSupIndep_iff _).mp
      (sSupIndep_minimalNonzeroIdeals K IsFormallyReal.eq_zero_of_mul_self_eq_zero)) ?_
  -- Trace positivity uses an order on K compatible with its existing addition and multiplication.
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := K)
  -- Trace associativity uses the scalar tower, which leaves the addition on J unchanged.
  let : IsScalarTower K J J := IsScalarTower.of_commMagma K J
  rw [← sSup_eq_iSup']
  exact LinearMap.BilinForm.sSup_minimalNonzeroIdeals_eq_top (traceForm K)
    (posDef_traceForm K).anisotropic (traceForm_assoc K)

end TauCeti.Jordan
