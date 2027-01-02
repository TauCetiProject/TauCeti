/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.EigenPart.Basic
public import TauCeti.Algebra.Group.Units.Conjugation

/-!
# Sums of eigenspaces of conjugation

Conjugation by a unit and by its inverse preserve the sum of the eigenspaces
for any set of eigenvalues.
-/

public section

namespace Units

open Module.End

variable {K E : Type*} [Field K] [Ring E] [Algebra K E]

/-- Conjugation by a unit and its inverse preserve each sum of its eigenspaces. -/
theorem mem_conjStabilizer_eigenPart (s : Eˣ) (p : K → Prop) :
    s ∈ ((conjLinear K s).eigenPart ⊤ p).conjStabilizer :=
  Submodule.mem_conjStabilizer_iff.mpr
    ⟨(conjLinear K s).mem_invtSubmodule_iff_forall_mem_of_mem.mp
      (eigenPart_mem_invtSubmodule (fun _ _ ↦ Submodule.mem_top) p),
      (conjLinear K s⁻¹).mem_invtSubmodule_iff_forall_mem_of_mem.mp
        (((Commute.inv_right_self s).map (conjLinear K)).eigenPart_mem_invtSubmodule
          (invtSubmodule.top_mem _) p)⟩

end Units
