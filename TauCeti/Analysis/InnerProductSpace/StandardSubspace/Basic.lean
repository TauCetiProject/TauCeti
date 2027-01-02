/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.InnerProductSpace.StandardSubspace

/-!
# Symplectic complements of standard subspaces

The simplifier moves `toClosedSubmodule` through `symplComp`, so that lemmas about
closed real subspaces apply directly to the resulting expression.
-/

namespace StandardSubspace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (S : StandardSubspace H) [CompleteSpace H]

/-- Taking the symplectic complement commutes with passing to the underlying closed subspace. -/
@[simp]
public theorem toClosedSubmodule_symplComp :
    S.symplComp.toClosedSubmodule = S.toClosedSubmodule.symplComp := rfl

end StandardSubspace
