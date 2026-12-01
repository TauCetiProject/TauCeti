/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Surface.PuncturePermutation
public import TauCeti.Topology.Homotopy.Isotopy.PunctureRealization
public import TauCeti.Topology.Homotopy.Isotopy.Extend
public import TauCeti.Geometry.Manifold.IsManifold.Interior.Connected
public import TauCeti.Geometry.Manifold.Boundary.Interior

/-!
# Every permutation of the punctures of a surface is realized

Let `M` be a preconnected Hausdorff charted space modelled with corners on a finite-dimensional
real space of dimension greater than one, for instance a compact connected surface with boundary.
Its interior is a preconnected manifold without boundary
(`ModelWithCorners.isPreconnected_interior_of_finiteDimensional`,
`ModelWithCorners.instChartedSpaceInterior`), so every permutation of a finite set of interior
points is realized there by a compactly supported ambient isotopy
(`TauCeti.exists_ambientIsotopy_final_eq_perm`), which extends by the identity to `M`
(`Topology.IsOpenEmbedding.exists_ambientIsotopy_extend`). This is
`TauCeti.exists_ambientIsotopy_final_eq_perm_of_subset_interior`.

For a punctured surface `S`, the end of an ambient isotopy preserves the orientation, so every
permutation of the punctures comes from an orientation-preserving mapping class
(`TauCeti.PuncturedSurface.orientationPreservingPuncturePerm_surjective`), and the pure mapping
classes have index exactly the factorial of the number of punctures
(`TauCeti.PuncturedSurface.index_pureOrientationPreservingMappingClasses`).

## Main results

* `TauCeti.exists_ambientIsotopy_final_eq_perm_of_subset_interior`: every permutation of a finite
  set of interior points of a connected manifold with corners is the end of an ambient isotopy.
* `TauCeti.PuncturedSurface.orientationPreservingPuncturePerm_surjective`: the puncture
  permutation of the orientation-preserving mapping classes is onto.
* `TauCeti.PuncturedSurface.index_pureOrientationPreservingMappingClasses`: the pure
  orientation-preserving mapping classes have index `n!` for `n` punctures.
-/

public section

open Set
open scoped Manifold

namespace TauCeti

/-- **Realizing a permutation of finitely many interior points.** In a preconnected Hausdorff
charted space modelled with corners on a finite-dimensional real space of dimension greater than
one, every permutation of a finite set `P` of interior points is the restriction to `P` of the
final map of an ambient isotopy which is the identity outside a compact subset of the
interior. -/
theorem exists_ambientIsotopy_final_eq_perm_of_subset_interior {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    [PreconnectedSpace M] (hdim : 1 < Module.rank ℝ E) {P : Set M} (hP : P.Finite)
    (hPI : P ⊆ I.interior M) (σ : Equiv.Perm P) :
    ∃ Ψ : AmbientIsotopy M, ∃ K : Set M, IsCompact K ∧ K ⊆ I.interior M ∧
      (∀ p : P, Ψ.final p = σ p) ∧ ∀ t x, x ∉ K → Ψ.toContinuousMap (t, x) = x := by
  have : PreconnectedSpace (I.interior M) :=
    Subtype.preconnectedSpace I.isPreconnected_interior_of_finiteDimensional
  let Q : Set (I.interior M) := Subtype.val ⁻¹' P
  have hQ : Q.Finite := hP.preimage Subtype.val_injective.injOn
  let e : Q ≃ P :=
    { toFun q := ⟨q.val.val, q.property⟩
      invFun p := ⟨⟨p.val, hPI p.property⟩, p.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  obtain ⟨Φ, K, hK, hΦ, hfix⟩ :=
    exists_ambientIsotopy_final_eq_perm (E := E) hdim hQ (e.symm.permCongr σ)
  have hJ : Topology.IsOpenEmbedding (Subtype.val : I.interior M → M) :=
    (I.isOpen_interior_of_finiteDimensional M).isOpenEmbedding_subtypeVal
  have hKM : IsCompact (Subtype.val '' K) := hK.image continuous_subtypeVal
  obtain ⟨Ψ, hΨ, hΨfix⟩ := hJ.exists_ambientIsotopy_extend hKM.isClosed
    (image_subset_range _ _) Φ fun t x hx ↦ hfix t x fun hxK ↦ hx ⟨x, hxK, rfl⟩
  refine ⟨Ψ, Subtype.val '' K, hKM, image_subset_iff.2 fun x _ ↦ x.property, fun p ↦ ?_,
    hΨfix⟩
  have h := hΨ 1 ⟨p.val, hPI p.property⟩
  have h' := hΦ (e.symm p)
  rw [AmbientIsotopy.final_apply, h, ← AmbientIsotopy.final_apply]
  exact congrArg Subtype.val h'

namespace PuncturedSurface

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 2) X]
  (S : PuncturedSurface X)

/-- **Every permutation of the punctures is realized by an orientation-preserving mapping
class.** The punctures are interior points of the compact connected surface, so every permutation
of them is the end of an ambient isotopy, whose final homeomorphism preserves the orientation. -/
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
    MonoidHom.range_eq_top_of_surjective _ S.orientationPreservingPuncturePerm_surjective,
    Subgroup.card_top, Nat.card_perm, numPunctures_def, Nat.card_eq_fintype_card,
    Fintype.card_coe]

end PuncturedSurface

end TauCeti
