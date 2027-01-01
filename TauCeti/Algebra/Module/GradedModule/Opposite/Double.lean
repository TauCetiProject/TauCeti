/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import TauCeti.Algebra.Module.GradedModule.Opposite

/-!
# Internal degrees under the double opposite

The canonical algebra equivalence to the double opposite preserves each piece
of the original grading. The result uses only multiplication and a module structure.
-/

public section

namespace TauCeti.InternalGrading

open MulOpposite

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The canonical double-opposite map preserves and reflects every internal degree. -/
theorem doubleOp_mem [Mul M] (G : InternalGrading R M ℤ) ⦃j : ℤ⦄ ⦃a : M⦄ :
    AlgEquiv.opOp R M a ∈ G.opposite.opposite.piece j ↔ a ∈ G.piece j := by
  simp only [mem_opposite_piece_iff, AlgEquiv.opOp_apply, unop_op]

end TauCeti.InternalGrading
