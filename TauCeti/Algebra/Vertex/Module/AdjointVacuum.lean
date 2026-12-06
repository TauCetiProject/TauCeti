/-
Copyright (c) 2026 Leonardo Rastelli, Fedor K. Popov and jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.Hom
public import TauCeti.Algebra.Vertex.Module.Restrict

/-!
# Vacuum generation of the adjoint weak module

Every state is its own creation mode applied to the vacuum. Consequently a morphism
from the adjoint weak module is determined by its vacuum value, and a stable submodule
of the adjoint action containing the vacuum is the whole state space.

The stable-submodule proof adapts `VOA.LogTensor.generates_adjoint_vacuum` from
`VOA/Modules/LogTensorUnit.lean` in Leonardo Rastelli and Fedor K. Popov's Lean_VOA, at
faedf8eb9e3fe275d3ac09e645aac694e496e965. That lemma supplies the generation step for its
logarithmic tensor unit. The evaluation results are consequences of the source creation law
`VOA.PreVertexAlgebra.smul_vacuum_neg_one` in `VOA/Core/VertexAlgebra.lean` and the
morphism/adjoint definitions in `VOA/Modules/WeakModule.lean`.

Only creation and mode preservation are used here; no logarithmic intertwining operator,
grading or finite-dimensional hypothesis is needed. The native adjoint construction
requires `HasUniqueDiv` on the state space.
-/

public section

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [HasUniqueDiv V] [AddCommGroup M] [Module R M]
  {A : TauCeti.FormalVertexAxioms R V} {B : A.WeakModule M}

open scoped VertexOperator

namespace Hom

/-- A morphism from the adjoint module reconstructs every value from its vacuum value. -/
theorem apply_eq_ncoeff_neg_one_field_apply_apply_vacuum (f : Hom A.adjointWeakModule B) (a : V) :
    f a = ((B.field a)[[-1]]) (f A.vacuum) := by
  simpa only [FormalVertexAxioms.adjointWeakModule_field,
    FormalVertexAxioms.ncoeff_neg_one_field_apply_vacuum] using
      f.map_ncoeff_field_apply a (-1) A.vacuum

/-- Evaluation on the vacuum is injective for morphisms out of the adjoint module. -/
theorem vacuum_eval_injective :
    Function.Injective (fun f : Hom A.adjointWeakModule B ↦ f A.vacuum) := by
  intro f g h
  apply Hom.ext
  intro a
  have hv : f A.vacuum = g A.vacuum := h
  rw [apply_eq_ncoeff_neg_one_field_apply_apply_vacuum f a,
    apply_eq_ncoeff_neg_one_field_apply_apply_vacuum g a, hv]

end Hom

end TauCeti.FormalVertexAxioms.WeakModule

namespace Submodule

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [HasUniqueDiv V] {A : TauCeti.FormalVertexAxioms R V}

open scoped VertexOperator

/-- A stable submodule of the adjoint action containing the vacuum contains every state. -/
theorem eq_top_of_adjoint_vacuum_mem (p : Submodule R V)
    (hp : A.adjointWeakModule.IsStable p) (hv : A.vacuum ∈ p) : p = ⊤ := by
  apply top_unique
  intro a _
  have h := (A.adjointWeakModule.isStable_iff p).1 hp a (-1) A.vacuum hv
  simpa only [TauCeti.FormalVertexAxioms.adjointWeakModule_field,
    TauCeti.FormalVertexAxioms.ncoeff_neg_one_field_apply_vacuum] using h

end Submodule
