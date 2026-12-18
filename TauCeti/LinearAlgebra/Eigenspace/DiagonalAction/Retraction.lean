/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.DiagonalAction.Basic
import Mathlib.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Equivariant retractions for split actions

The semisimple action gives an invariant complement to the invariant subspace.
Projection along that complement commutes with the action. This supplies the
projection in the transverse return argument.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10, pp. 386–387.
-/

public section

namespace LinearMap.DiagonalAction

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
  {F : Module.End ℝ V} {D : Submodule ℝ V} (C : DiagonalAction F ι)

include C in
/-- Every invariant subspace of a split action admits an equivariant retraction. -/
theorem exists_equivariant_retraction (hd : ∀ x ∈ D, F x ∈ D) :
    ∃ π : V →ₗ[ℝ] D, π.comp D.subtype = LinearMap.id ∧
      ∀ x, (π (F x) : V) = F (π x) := by
  have hs := TauCeti.isSemisimple_of_iSup_eigenspace_eq_top C.iSup_eigenspace_eq_top
  obtain ⟨q, hq, h⟩ := Module.End.isSemisimple_iff.mp hs D hd
  refine ⟨D.projectionOnto q h, LinearMap.ext (Submodule.projectionOnto_apply_left h), ?_⟩
  intro x
  have hm : x - D.projection q h x ∈ q := Submodule.sub_projection_mem h x
  have he := Submodule.projection_apply_of_mem_right h (Submodule.mem_comap.mp (hq hm))
  rw [map_sub, map_sub,
    Submodule.projection_apply_of_mem_left h (hd _ (Submodule.projection_apply_mem h x)),
    sub_eq_zero] at he
  exact he

end LinearMap.DiagonalAction
