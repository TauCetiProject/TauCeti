/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Slice coordinates for pairs

For a continuous linear endomorphism `A`, a displacement `x` and a base point `t`
give the pair `u = t + A x`, `v = u - x`. Taking `A` to be half the identity
recovers the two endpoints from their difference and midpoint.
-/

public section

namespace ContinuousLinearMap

variable {R E : Type*} [Semiring R] [AddCommGroup E] [Module R E]
  [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- The continuous linear change of variables from displacement and base point
to the ordered pair with that displacement. -/
def prodSliceCoords (A : E →L[R] E) : (E × E) ≃L[R] (E × E) :=
  ((ContinuousLinearEquiv.refl R E).skewProd (.refl R E) A).trans
    ((ContinuousLinearEquiv.prodComm R E E).trans
      ((ContinuousLinearEquiv.refl R E).skewProd (.neg R) (.id R E)))

@[simp] theorem prodSliceCoords_apply (A : E →L[R] E) (p : E × E) :
    A.prodSliceCoords p = (p.2 + A p.1, p.2 + A p.1 - p.1) := by
  simp [prodSliceCoords, sub_eq_add_neg, add_comm]

@[simp] theorem prodSliceCoords_symm_apply (A : E →L[R] E) (p : E × E) :
    A.prodSliceCoords.symm p = (p.1 - p.2, p.1 - A (p.1 - p.2)) := by
  simp [prodSliceCoords]

end ContinuousLinearMap
