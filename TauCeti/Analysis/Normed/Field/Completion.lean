/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.FieldTheory.IntermediateField.Basic
public import TauCeti.Topology.Algebra.UniformRing
public import TauCeti.Topology.Algebra.Nonarchimedean.Completion.Basic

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

variable {K L : Type*} [Field K] [NormedField L] [Algebra K L]

-- Scalar multiplication is multiplication by the scalar image, so no norm on K is needed.
local instance {A : Type*} [NormedField A] [Algebra K A] :
    UniformContinuousConstSMul K A :=
  uniformContinuousConstSMul_of_continuousConstSMul K A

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

/-- The completion embedding preserves the norm. -/
@[simp]
theorem norm_completionEmbedding (E : IntermediateField K L) (x : Completion E) :
    ‖E.completionEmbedding x‖ = ‖x‖ :=
  E.isometry_completionEmbedding.norm_map_of_map_zero (map_zero _) x

/-- The intermediate-field completion embedding is continuous. -/
@[fun_prop, continuity]
theorem continuous_completionEmbedding (E : IntermediateField K L) :
    Continuous E.completionEmbedding :=
  E.isometry_completionEmbedding.continuous

/-- The completed intermediate field has image equal to the closure of its algebraic image. -/
theorem range_completionEmbedding (E : IntermediateField K L) :
    Set.range E.completionEmbedding =
      closure (Set.range fun x : E ↦ ((x : L) : Completion L)) := by
  have h := E.toSubalgebra.toSubring.range_mapRingHom_subtype
  rw [Completion.coe_topologicalClosure_map_coeRingHom, Set.image_eq_range] at h
  have hval : (E.val : E →+* L) = E.toSubalgebra.toSubring.subtype :=
    RingHom.ext fun x ↦ by
      rw [AlgHom.coe_toRingHom, IntermediateField.coe_val, Subring.subtype_apply]
  have heq : (E.completionEmbedding : Completion E →+* Completion L) =
      Completion.mapRingHom E.toSubalgebra.toSubring.subtype (by fun_prop) := by
    simpa only [completionEmbedding, hval] using
      Completion.toRingHom_mapAlgHom E.val (by fun_prop)
  rw [← AlgHom.coe_toRingHom, heq]
  exact h

end IntermediateField
