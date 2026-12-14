/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.Opposite.Basic
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

import Mathlib.LinearAlgebra.BilinearMap

/-!
# Indecomposability of opposite duals

Dualizing a finitely generated projective module reverses the multiplication on its endomorphism
ring, so it preserves and reflects indecomposability.
-/

public section

namespace TauCeti

/-- The opposite dual of a finitely generated projective left module is an indecomposable right
module exactly when the original module is indecomposable. -/
theorem isIndecomposableModule_opDual_iff {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.Projective R M] :
    IsIndecomposableModule Rᵐᵒᵖ (Module.Dual R M) ↔ IsIndecomposableModule R M := by
  let d : (Module.End R M)ᵐᵒᵖ →+* Module.End Rᵐᵒᵖ (Module.Dual R M) :=
    { toFun f := f.unop.lcomp Rᵐᵒᵖ R
      map_one' := LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ rfl
      map_mul' _ _ := LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ rfl
      map_zero' := by ext φ x; simp
      map_add' _ _ := by ext φ x; simp }
  let e := RingEquiv.ofBijective d
    ((opDual_lcomp_bijective R M).comp MulOpposite.unop_bijective)
  apply e.isIndecomposableModule_iff
  rw [← not_subsingleton_iff_nontrivial, ← not_subsingleton_iff_nontrivial]
  exact not_congr ⟨fun _ ↦ (opDualEval_bijective R M).injective.subsingleton, fun _ ↦ inferInstance⟩

end TauCeti
