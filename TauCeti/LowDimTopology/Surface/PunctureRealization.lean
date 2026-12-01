/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Surface.PuncturePermutation
public import TauCeti.Topology.Homotopy.Isotopy.Interior

/-!
# Every permutation of the punctures of a surface is realized

The punctures of a punctured surface `S` are interior points of a compact connected surface with
boundary, so every permutation of them is the end of an ambient isotopy
(`TauCeti.exists_ambientIsotopy_final_eq_perm_of_subset_interior`). The final homeomorphism of an
ambient isotopy preserves the orientation, so every permutation of the punctures comes from an
orientation-preserving mapping class, and the pure mapping classes have index exactly the
factorial of the number of punctures.

## Main results

* `TauCeti.PuncturedSurface.orientationPreservingPuncturePerm_surjective`: the puncture
  permutation of the orientation-preserving mapping classes is onto.
* `TauCeti.PuncturedSurface.index_pureOrientationPreservingMappingClasses`: the pure
  orientation-preserving mapping classes have index `n!` for `n` punctures.
-/

public section

open Set
open scoped Manifold

namespace TauCeti

namespace PuncturedSurface

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 2) X]
  (S : PuncturedSurface X)

/-- **Every permutation of the punctures is realized by an orientation-preserving mapping
class.** Every permutation of `S.punctures` is the puncture permutation of some
orientation-preserving mapping class of `S`. -/
theorem orientationPreservingPuncturePerm_surjective :
    Function.Surjective S.orientationPreservingPuncturePerm := by
  have := S.compactSpace
  have : ConnectedSpace X := (isCompactConnectedSurface_iff.mp S.isCompactConnectedSurface).2.2.2
  intro σ
  obtain ⟨Φ, -, -, -, hΦ, -⟩ := exists_ambientIsotopy_final_eq_perm_of_subset_interior
    (E := EuclideanSpace ℝ (Fin 2)) (I := 𝓡∂ 2)
    (by rw [← Module.finrank_eq_rank]; norm_num) S.punctures.finite_toSet
    S.punctures_subset_interior σ
  have hmem : Φ.finalHomeomorph ∈ homeomorphPreservingSet (S.punctures : Set X) := by
    rw [mem_homeomorphPreservingSet]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [AmbientIsotopy.finalHomeomorph_apply, hΦ ⟨p, hp⟩]
      exact (σ ⟨p, hp⟩).property
    · intro hx
      refine ⟨σ.symm ⟨x, hx⟩, (σ.symm ⟨x, hx⟩).property, ?_⟩
      rw [AmbientIsotopy.finalHomeomorph_apply, hΦ, Equiv.apply_symm_apply]
  let e : homeomorphPreservingSet (S.punctures : Set X) := ⟨Φ.finalHomeomorph, hmem⟩
  have he : QuotientGroup.mk e ∈ S.orientationPreservingMappingClasses :=
    (S.mk_mem_orientationPreservingMappingClasses_iff e).2 (S.orientation_comap_finalHomeomorph Φ)
  refine ⟨S.restrictOrientationPreservingMappingClassEquiv ⟨QuotientGroup.mk e, he⟩, ?_⟩
  rw [orientationPreservingPuncturePerm_restrict_mk]
  ext p
  rw [coe_markedSetPerm_apply, ← hΦ p]
  exact AmbientIsotopy.finalHomeomorph_apply Φ p

/-- **The pure mapping classes have index `n!`.** The pure orientation-preserving mapping classes
of a surface with `n` punctures form a subgroup of index `n!` of the orientation-preserving
mapping classes. -/
theorem index_pureOrientationPreservingMappingClasses :
    S.pureOrientationPreservingMappingClasses.index = S.numPunctures.factorial := by
  rw [pureOrientationPreservingMappingClasses_eq_ker, Subgroup.index_ker,
    MonoidHom.range_eq_top_of_surjective _ S.orientationPreservingPuncturePerm_surjective]
  simp [numPunctures_def, Nat.card_perm]

end PuncturedSurface

end TauCeti
