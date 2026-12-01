/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.FieldTheory.IntermediateField.Basic
public import TauCeti.Topology.Algebra.UniformRing

/-!
# Completions of normed fields

The coercion of a normed field `L` into its completion preserves the norm
(`UniformSpace.Completion.norm_coe`), so an element of `L` of norm greater than `1` still has norm
greater than `1` in the completion. Hence the completion of a nontrivially normed field is a
nontrivially normed field.

For an intermediate field `E` of a normed extension `L/K`, `E.completionEmbedding` identifies
its uniform completion isometrically with the closure of its image in `Completion L`.
This applies to cyclotomic towers and algebraic fixed fields inside a completed algebraic closure.
Equivariance for completed automorphisms is developed in
`TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Completion`.
-/

public section

namespace UniformSpace.Completion

/-- The completion of a nontrivially normed field is a nontrivially normed field. -/
noncomputable instance instNontriviallyNormedField {L : Type*} [NontriviallyNormedField L]
    [CompletableTopField L] : NontriviallyNormedField (Completion L) where
  non_trivial := by
    obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := L)
    exact ⟨x, by rwa [norm_coe]⟩

end UniformSpace.Completion

open UniformSpace

namespace IntermediateField

variable {K L : Type*} [NormedField K] [NormedField L] [NormedAlgebra K L]

/-- The isometric algebra embedding of the completion of an intermediate field into the
completion of its ambient field. -/
noncomputable def completionEmbedding (E : IntermediateField K L) :
    Completion E →ₐ[K] Completion L :=
  Completion.mapAlgHom E.val (by fun_prop)

/-- The embedding of completions extends the intermediate-field inclusion. -/
@[simp]
theorem completionEmbedding_coe (E : IntermediateField K L) (x : E) :
    E.completionEmbedding (x : Completion E) = ((x : L) : Completion L) :=
  Completion.mapAlgHom_coe E.val (by fun_prop) x

/-- The completion embedding is the completion map of the field inclusion. -/
theorem coe_completionEmbedding (E : IntermediateField K L) :
    ⇑E.completionEmbedding = Completion.map E.val :=
  Completion.coe_mapAlgHom E.val _

/-- The inclusion of the completed intermediate field preserves distances. -/
theorem isometry_completionEmbedding (E : IntermediateField K L) :
    Isometry E.completionEmbedding := by
  rw [coe_completionEmbedding]
  exact isometry_subtypeVal.completion_map

/-- The completed intermediate field has image equal to the closure of its algebraic image. -/
theorem range_completionEmbedding (E : IntermediateField K L) :
    Set.range E.completionEmbedding =
      closure (Set.range fun x : E ↦ ((x : L) : Completion L)) := by
  have h := E.isometry_completionEmbedding.isClosedEmbedding.closure_image_eq
    (Set.range ((↑) : E → Completion E))
  rw [Completion.denseRange_coe.closure_range, Set.image_univ, ← Set.range_comp] at h
  simpa only [Function.comp_def, completionEmbedding_coe] using h.symm

end IntermediateField
