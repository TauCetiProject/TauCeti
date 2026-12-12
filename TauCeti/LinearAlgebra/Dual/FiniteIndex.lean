/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Restriction of integer duals to finite-index submodules

Every element has a multiple in a finite-index submodule, so an integer-valued linear functional
is determined by its restriction to that submodule.
-/

public section

namespace Submodule

/-- Restricting integer-valued linear functionals to a finite-index submodule is injective. -/
theorem dualRestrict_injective_of_finiteIndex {N : Type*} [AddCommGroup N]
    (P : Submodule ℤ N) [P.toAddSubgroup.FiniteIndex] : Function.Injective P.dualRestrict := by
  intro φ ψ h
  ext n
  apply nsmul_right_injective (M := ℤ) (n := P.toAddSubgroup.index) AddSubgroup.index_ne_zero
  have heq := LinearMap.congr_fun h ⟨_, P.toAddSubgroup.nsmul_index_mem n⟩
  simpa only [dualRestrict_apply, map_nsmul] using heq

end Submodule
