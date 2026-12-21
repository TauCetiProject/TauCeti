/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.GroupTheory.Index

/-!
# Finite index of a submodule inclusion

The range of the additive inclusion is the underlying additive subgroup of the submodule.
-/

public section

namespace Submodule

/-- A finite-index submodule inclusion has finite-index additive range. -/
instance {R A : Type*} [Ring R] [AddCommGroup A]
    [Module R A] (p : Submodule R A) [p.toAddSubgroup.FiniteIndex] :
    p.subtype.toAddMonoidHom.range.FiniteIndex := by
  rw [← LinearMap.range_toAddSubgroup, Submodule.range_subtype]
  infer_instance

end Submodule
