/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Completion

import TauCeti.Topology.Algebra.Nonarchimedean.Completion.Basic
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic

/-!
# Completions of intermediate fields

For an intermediate field `E` of a normed extension `L/K`, `E.completionEmbedding` identifies
its uniform completion isometrically with the closure of its image in `Completion L`.
This lets one use either the intrinsic completion or the concrete closed subfield, for example
for cyclotomic towers and algebraic fixed fields inside a completed algebraic closure.

For an algebraic extension of a complete ultrametric field, the embedding commutes with
completed automorphisms that preserve `E`.
-/

public section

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

/-- The inclusion of the completed intermediate field preserves distances. -/
theorem isometry_completionEmbedding (E : IntermediateField K L) :
    Isometry E.completionEmbedding := by
  have h : ⇑E.completionEmbedding = Completion.map E.val :=
    Completion.coe_mapAlgHom E.val _
  rw [h]
  exact isometry_subtypeVal.completion_map

/-- The completion embedding is the unique continuous map extending the field inclusion. -/
theorem eq_completionEmbedding_of_continuous (E : IntermediateField K L)
    {f : Completion E → Completion L} (hf : Continuous f)
    (h : ∀ x : E, f x = ((x : L) : Completion L)) : f = E.completionEmbedding :=
  Completion.ext hf E.isometry_completionEmbedding.continuous fun x ↦ by
    rw [h, completionEmbedding_coe]

/-- The completed intermediate field has image equal to the closure of its algebraic image. -/
theorem range_completionEmbedding (E : IntermediateField K L) :
    Set.range E.completionEmbedding =
      closure (Set.range fun x : E ↦ ((x : L) : Completion L)) := by
  have h := E.toSubalgebra.toSubring.range_mapRingHom_subtype
  rw [Completion.coe_topologicalClosure_map_coeRingHom, Set.image_eq_range] at h
  have he : E.completionEmbedding.toRingHom =
      Completion.mapRingHom E.toSubalgebra.toSubring.subtype (by fun_prop) :=
    Completion.toRingHom_mapAlgHom E.val _
  rw [← he] at h
  exact h

/-- Completing a restricted automorphism commutes with the intermediate-field embedding. -/
@[simp]
theorem completionEmbedding_restrictNormal_completion [IsUltrametricDist K] [CompleteSpace K]
    [Algebra.IsAlgebraic K L] (E : IntermediateField K L) [Normal K E]
    (σ : L ≃ₐ[K] L) (x : Completion E) :
    E.completionEmbedding ((σ.restrictNormal E).completion x) =
      σ.completion (E.completionEmbedding x) := by
  have h : ⇑E.completionEmbedding = Completion.map E.val :=
    Completion.coe_mapAlgHom E.val _
  simp only [h, AlgEquiv.completion_apply]
  have hE : Isometry E.val := isometry_subtypeVal
  calc
    _ = Completion.map (E.val ∘ σ.restrictNormal E) x :=
      congrFun (Completion.map_comp hE.uniformContinuous
        (σ.restrictNormal E).toAlgHom.isometry.uniformContinuous) x
    _ = Completion.map (σ ∘ E.val) x := by
      congr 1
      exact funext fun y ↦ AlgEquiv.restrictNormal_apply E σ y
    _ = _ := (congrFun (Completion.map_comp σ.toAlgHom.isometry.uniformContinuous
      hE.uniformContinuous) x).symm

end IntermediateField
