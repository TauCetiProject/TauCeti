/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Range
public import TauCeti.Analysis.CStarAlgebra.Module.Complemented.Basic
import TauCeti.Analysis.CStarAlgebra.Module.Unitary

/-!
# Ranges of adjointable isometries are orthogonally complemented

A closed submodule of a Hilbert C⋆-module need not be orthogonally complemented, but the range of an
adjointable isometry `V` (`V* ∘ V = id`) is
(`TauCeti.AdjointableMap.isOrthogonallyComplemented_rangeSubmodule_of_adjoint_comp_self_eq_id`),
with orthogonal projection `V ∘ V*`
(`TauCeti.AdjointableMap.starProjection_rangeSubmodule_of_adjoint_comp_self_eq_id`).

An adjointable map agreeing with an orthogonal projection is a star projection
(`TauCeti.CStarSubmodule.IsOrthogonallyComplemented.isStarProjection_of_forall_apply_eq`).

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 3.
-/

public section

namespace TauCeti.CStarSubmodule.IsOrthogonallyComplemented

variable {B E : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E]

/-- An adjointable map acting as the orthogonal projection is a star projection. -/
theorem isStarProjection_of_forall_apply_eq {P : AdjointableMap B E E}
    {M : CStarSubmodule B E} (hM : M.IsOrthogonallyComplemented)
    (h : ∀ x, P x = hM.starProjection x) : IsStarProjection P := by
  apply AdjointableMap.isStarProjection_iff_forall_inner.mpr
  intro x y
  rw [h, h, ← sub_eq_zero, ← CStarModule.inner_sub_right]
  exact CStarSubmodule.inner_right_of_mem_orthogonal (hM.starProjection_apply_mem x)
    (hM.sub_starProjection_mem_orthogonal y)

end TauCeti.CStarSubmodule.IsOrthogonallyComplemented

namespace TauCeti.AdjointableMap

variable {B E F : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul B F] [CStarModule B F]
  {V : AdjointableMap B E F}

/-- For an adjointable isometry `V`, the map `V ∘ V*` is a self-adjoint idempotent with the range of
`V`. -/
private theorem selfAdjoint_idempotent_self_comp_adjoint (hV : V.adjoint.comp V = .id B E) :
    LinearMap.IsAdjointPair (CStarModule.innerₛₗ (A := B) (E := F)).flip
        (CStarModule.innerₛₗ (A := B) (E := F)).flip (V.comp V.adjoint) (V.comp V.adjoint) ∧
      (∀ x, V.comp V.adjoint (V.comp V.adjoint x) = V.comp V.adjoint x) ∧
      Set.range (V.comp V.adjoint) = (V.rangeSubmodule : Set F) := by
  have hP := isStarProjection_self_comp_adjoint_of_adjoint_comp_self_eq_id hV
  refine ⟨?_, fun x ↦ ?_, ?_⟩
  · have h := (V.comp V.adjoint).isAdjointPair
    rwa [← star_eq_adjoint (V.comp V.adjoint), hP.isSelfAdjoint.star_eq] at h
  · simpa [mul_def] using DFunLike.congr_fun hP.isIdempotentElem.eq x
  · rw [range_self_comp_adjoint_of_adjoint_comp_self_eq_id hV, coe_rangeSubmodule]

/-- The range of an adjointable isometry `V` (`V* ∘ V = id`) is orthogonally complemented, with
orthogonal projection `V ∘ V*`
(`TauCeti.AdjointableMap.starProjection_rangeSubmodule_of_adjoint_comp_self_eq_id`). -/
theorem isOrthogonallyComplemented_rangeSubmodule_of_adjoint_comp_self_eq_id
    (hV : V.adjoint.comp V = .id B E) : V.rangeSubmodule.IsOrthogonallyComplemented :=
  CStarSubmodule.isOrthogonallyComplemented_iff_exists_selfAdjoint_idempotent.mpr
    ⟨_, selfAdjoint_idempotent_self_comp_adjoint hV⟩

/-- The orthogonal projection onto the range of an adjointable isometry `V` is `V ∘ V*`. -/
theorem starProjection_rangeSubmodule_of_adjoint_comp_self_eq_id [StarOrderedRing B]
    (hV : V.adjoint.comp V = .id B E) (x : F) :
    (isOrthogonallyComplemented_rangeSubmodule_of_adjoint_comp_self_eq_id hV).starProjection x =
      V (V.adjoint x) := by
  obtain ⟨hadj, hidem, hrange⟩ := selfAdjoint_idempotent_self_comp_adjoint hV
  rw [← (isOrthogonallyComplemented_rangeSubmodule_of_adjoint_comp_self_eq_id
    hV).eq_starProjection_of_isAdjointPair_idempotent hadj hidem hrange, comp_apply]

end TauCeti.AdjointableMap
