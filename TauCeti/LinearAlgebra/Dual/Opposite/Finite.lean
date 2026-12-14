/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Opposite
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import TauCeti.LinearAlgebra.Dual.Opposite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Finiteness of the dual over the opposite division ring

For a left vector space over a division ring, the dual is naturally a right
vector space. Its finite dimension detects finite dimension of the original
space, even before a bidual isomorphism is available.
-/

public section

namespace TauCeti

/-- A vector space over a division ring is finite-dimensional exactly when its
dual is finite-dimensional over the opposite ring. -/
theorem finite_oppositeDual_iff (A P : Type*) [DivisionRing A] [AddCommGroup P]
    [Module A P] : Module.Finite Aᵐᵒᵖ (Module.Dual A P) ↔ Module.Finite A P := by
  -- Separation by linear forms gives injectivity before we know that the module is finite.
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  apply Module.Finite.of_injective (opDualEval A P)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact (Module.forall_dual_apply_eq_zero_iff A x).mp fun φ ↦ by
    simpa using LinearMap.congr_fun hx φ

end TauCeti
