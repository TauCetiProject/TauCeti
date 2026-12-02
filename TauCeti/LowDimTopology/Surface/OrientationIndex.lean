/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Surface.OrientationMappingClass
public import TauCeti.GroupTheory.Index.Two

/-!
# Orientation-preserving mapping classes have index at most two

The interior of the compact surface `Σ` underlying a punctured surface `S = Σ ∖ P` is a connected
surface without boundary, so it has exactly the two orientations `±o`. A self-homeomorphism of
`Σ` therefore either preserves the orientation `o` of `S` or reverses it
(`TauCeti.PuncturedSurface.orientation_comap_eq_or_eq_neg`), and the composite of two reversing
homeomorphisms preserves it. Hence the orientation-preserving homeomorphisms have index dividing
two among all self-homeomorphisms of `Σ`, and the same holds for the orientation-preserving
classes `Mod_{g,n}` among the mapping classes of `Σ` marked at `P`, and among the ambient mapping
classes `Mod^±(S)` of the punctured surface. Ambient isotopies preserve the orientation, so the
orientation-preserving homeomorphisms contain `Homeo₀(Σ)`.

## Main results

* `TauCeti.PuncturedSurface.connectedSpace_interior`: the interior of `Σ` is connected.
* `TauCeti.PuncturedSurface.orientation_comap_eq_or_eq_neg`: a homeomorphism of `Σ` preserves or
  reverses the orientation.
* `TauCeti.PuncturedSurface.ambientIsotopicToIdSubgroup_le_orientationPreservingHomeomorphisms`:
  `Homeo₀(Σ)` preserves the orientation.
* `TauCeti.PuncturedSurface.index_orientationPreservingHomeomorphisms_dvd_two`,
  `TauCeti.PuncturedSurface.index_orientationPreservingMappingClasses_dvd_two` and
  `TauCeti.PuncturedSurface.index_orientationPreservingCarrierMappingClasses_dvd_two`: the
  orientation-preserving homeomorphisms, marked mapping classes and ambient mapping classes of the
  punctured surface have index dividing two, and
  `TauCeti.PuncturedSurface.index_orientationPreservingCarrierMappingClasses_le_two`: `Mod_{g,n}`
  has index at most two in `Mod^±(S)`.
-/

public section

open Set Topology
open scoped Manifold

namespace TauCeti.PuncturedSurface

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 2) X]
  (S : PuncturedSurface X)

include S in
/-- **The interior of the compact surface is connected.** It is dense, hence nonempty, and
preconnected because the surface is connected. -/
theorem connectedSpace_interior : ConnectedSpace ((𝓡∂ 2).interior X) := by
  have := S.connectedSpace
  exact isConnected_iff_connectedSpace.1
    ⟨((𝓡∂ 2).dense_interior_of_finiteDimensional (M := X)).nonempty,
      (𝓡∂ 2).isPreconnected_interior_of_finiteDimensional⟩

/-- **A homeomorphism preserves or reverses the orientation.** -/
theorem orientation_comap_eq_or_eq_neg (e : X ≃ₜ X) :
    S.orientation.comap (e.restrictInterior (𝓡∂ 2)).isOpenEmbedding = S.orientation ∨
      S.orientation.comap (e.restrictInterior (𝓡∂ 2)).isOpenEmbedding = -S.orientation :=
  have := S.connectedSpace_interior
  HomologicalOrientation.eq_or_eq_neg (finrank_euclideanSpace_fin) _ _

/-- Pulling the orientation back along a composite is pulling back in turn. -/
theorem orientation_comap_mul (a b : X ≃ₜ X) :
    S.orientation.comap ((a * b).restrictInterior (𝓡∂ 2)).isOpenEmbedding =
      (S.orientation.comap (a.restrictInterior (𝓡∂ 2)).isOpenEmbedding).comap
        (b.restrictInterior (𝓡∂ 2)).isOpenEmbedding :=
  (S.orientation.comap_comap_of_comp_eq _ _ _ (funext fun x ↦ Subtype.ext (by
    simp only [Function.comp_apply, Homeomorph.coe_restrictInterior_apply]
    rfl))).symm

/-- A homeomorphism not in the orientation-preserving subgroup reverses the orientation. -/
theorem orientation_comap_eq_neg_of_notMem {e : X ≃ₜ X}
    (he : e ∉ S.orientationPreservingHomeomorphisms) :
    S.orientation.comap (e.restrictInterior (𝓡∂ 2)).isOpenEmbedding = -S.orientation :=
  (S.orientation_comap_eq_or_eq_neg e).resolve_left
    fun h ↦ he ((S.mem_orientationPreservingHomeomorphisms_iff e).2 h)

/-- **The composite of two orientation-reversing homeomorphisms preserves the orientation.** -/
theorem mul_mem_orientationPreservingHomeomorphisms {a b : X ≃ₜ X}
    (ha : a ∉ S.orientationPreservingHomeomorphisms)
    (hb : b ∉ S.orientationPreservingHomeomorphisms) :
    a * b ∈ S.orientationPreservingHomeomorphisms := by
  rw [mem_orientationPreservingHomeomorphisms_iff, orientation_comap_mul,
    S.orientation_comap_eq_neg_of_notMem ha, HomologicalOrientation.comap_neg,
    S.orientation_comap_eq_neg_of_notMem hb, neg_neg]

/-- **`Homeo₀(Σ)` preserves the orientation**: the final map of an ambient isotopy preserves the
orientation of the surface. -/
theorem ambientIsotopicToIdSubgroup_le_orientationPreservingHomeomorphisms :
    ambientIsotopicToIdSubgroup X ≤ S.orientationPreservingHomeomorphisms := by
  intro e he
  obtain ⟨Φ, rfl⟩ := mem_ambientIsotopicToIdSubgroup.1 he
  exact (S.mem_orientationPreservingHomeomorphisms_iff _).2 (S.orientation_comap_finalHomeomorph Φ)

/-- **The orientation-preserving homeomorphisms have index dividing two.** -/
theorem index_orientationPreservingHomeomorphisms_dvd_two :
    S.orientationPreservingHomeomorphisms.index ∣ 2 :=
  Subgroup.index_dvd_two_of_mul_mem fun _ _ ↦ S.mul_mem_orientationPreservingHomeomorphisms

/-- **The product of two orientation-reversing marked mapping classes preserves the
orientation.** -/
theorem mul_mem_orientationPreservingMappingClasses
    {a b : homeomorphPreservingSet (S.punctures : Set X) ⧸
      ambientIsotopicToIdRelSubgroup (S.punctures : Set X)}
    (ha : a ∉ S.orientationPreservingMappingClasses)
    (hb : b ∉ S.orientationPreservingMappingClasses) :
    a * b ∈ S.orientationPreservingMappingClasses := by
  induction a using QuotientGroup.induction_on with | H a => ?_
  induction b using QuotientGroup.induction_on with | H b => ?_
  simp only [mk_mem_orientationPreservingMappingClasses_iff,
    ← mem_orientationPreservingHomeomorphisms_iff] at ha hb
  rw [← QuotientGroup.mk_mul, mk_mem_orientationPreservingMappingClasses_iff,
    ← mem_orientationPreservingHomeomorphisms_iff]
  exact S.mul_mem_orientationPreservingHomeomorphisms ha hb

/-- **The orientation-preserving marked mapping classes have index dividing two.** -/
theorem index_orientationPreservingMappingClasses_dvd_two :
    S.orientationPreservingMappingClasses.index ∣ 2 :=
  Subgroup.index_dvd_two_of_mul_mem fun _ _ ↦ S.mul_mem_orientationPreservingMappingClasses

/-- **The orientation-preserving ambient mapping classes of the punctured surface have index
dividing two**: `Mod_{g,n}` has index at most two in `Mod^±(S)`. -/
theorem index_orientationPreservingCarrierMappingClasses_dvd_two :
    S.orientationPreservingCarrierMappingClasses.index ∣ 2 := by
  refine Subgroup.index_dvd_two_of_mul_mem fun a b ha hb ↦ ?_
  obtain ⟨a, rfl⟩ := S.restrictMappingClassEquiv.surjective a
  obtain ⟨b, rfl⟩ := S.restrictMappingClassEquiv.surjective b
  rw [restrictMappingClassEquiv_mem_orientationPreservingCarrierMappingClasses_iff] at ha hb
  rw [← map_mul, restrictMappingClassEquiv_mem_orientationPreservingCarrierMappingClasses_iff]
  exact S.mul_mem_orientationPreservingMappingClasses ha hb

/-- `Mod_{g,n}` has index at most two in `Mod^±(S)`. -/
theorem index_orientationPreservingCarrierMappingClasses_le_two :
    S.orientationPreservingCarrierMappingClasses.index ≤ 2 :=
  Nat.le_of_dvd two_pos S.index_orientationPreservingCarrierMappingClasses_dvd_two

end TauCeti.PuncturedSurface
