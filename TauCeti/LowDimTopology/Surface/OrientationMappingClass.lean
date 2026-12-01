/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Surface.Basic
public import TauCeti.Topology.Homotopy.Isotopy.FinitePunctures
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.Relative
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Subdomain
public import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
import TauCeti.Geometry.Manifold.Boundary.PunctureBasis

/-!
# Orientation-preserving mapping classes of punctured surfaces

For a punctured surface `S = Σ ∖ P`, this file defines the subgroup of self-homeomorphisms of the
compact surface `Σ` that preserve its orientation, and the orientation-preserving subgroup of the
mapping class group of `Σ` marked at the punctures. A homeomorphism preserves orientation when it
fixes the fundamental class of `Σ` relative to its boundary. Ambient isotopies act trivially on
this relative homology, so orientation preservation is well defined on marked mapping classes.

## Main declarations

* `TauCeti.PuncturedSurface.fundamentalClassRel`: the fundamental class `[Σ, ∂Σ]` of the
  compact surface relative to its boundary.
* `TauCeti.PuncturedSurface.orientationPreservingHomeomorphisms`: the stabilizer of `[Σ, ∂Σ]` under
  the action of self-homeomorphisms on homology relative to the boundary.
* `TauCeti.PuncturedSurface.mem_orientationPreservingHomeomorphisms_iff_boundaryRelHomologyMap`,
  `TauCeti.PuncturedSurface.mem_orientationPreservingHomeomorphisms_iff`: a homeomorphism is
  orientation preserving exactly when it fixes `[Σ, ∂Σ]`, or equivalently when its restriction to
  the interior preserves the orientation.
* `TauCeti.PuncturedSurface.orientationPreservingMappingClasses`: the orientation-preserving
  subgroup of the marked mapping class group.
* `TauCeti.PuncturedSurface.restrictCarrier`: the restriction of a homeomorphism preserving the
  punctures to the punctured surface.
* `TauCeti.PuncturedSurface.restrictMappingClassEquiv`: the corresponding equivalence on ambient
  mapping classes.
* `TauCeti.PuncturedSurface.restrictOrientationPreservingMappingClassEquiv`: its restriction to
  the orientation-preserving subgroups.
* `TauCeti.PuncturedSurface.mk_mem_orientationPreservingMappingClasses_iff` and
  `TauCeti.PuncturedSurface.mk_mem_orientationPreservingMappingClasses_iff_carrier`: a marked
  mapping class is orientation preserving exactly when a representative preserves the orientation
  of the interior of `Σ`, or equivalently that of the punctured surface itself.
* `TauCeti.PuncturedSurface.hasConnectedPunctureBasis`: the punctures have connected punctured
  neighbourhoods, so marked homeomorphisms correspond to homeomorphisms of the punctured surface.
-/

public section

open CategoryTheory Set Topology
open scoped Manifold

namespace TauCeti.PuncturedSurface

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 2) X]
  (S : PuncturedSurface X)

/-- The relative fundamental class of the compact surface, with respect to its boundary. -/
noncomputable def fundamentalClassRel :
    localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      (range (Subtype.val : (𝓡∂ 2).interior X → X)) 2 :=
  have := S.compactSpace
  S.orientation.fundamentalClassRel
    (by simp) ((𝓡∂ 2).isOpen_interior_of_finiteDimensional X).isOpenEmbedding_subtypeVal
    ((𝓡∂ 2).range_subtypeVal_interior (M := X))
    (isCollared_subtypeVal_boundary_of_compactSpace (n := 1) (M := X))

/-- The relative fundamental class of the compact surface is the relative fundamental class of its
orientation, for the interior and the collared boundary. -/
theorem fundamentalClassRel_def [CompactSpace X] :
    S.fundamentalClassRel =
      S.orientation.fundamentalClassRel
        (by simp) ((𝓡∂ 2).isOpen_interior_of_finiteDimensional X).isOpenEmbedding_subtypeVal
        ((𝓡∂ 2).range_subtypeVal_interior (M := X))
        (isCollared_subtypeVal_boundary_of_compactSpace (n := 1) (M := X)) :=
  (rfl)

/-- Fixing the relative fundamental class is equivalent to preserving the interior orientation. -/
theorem boundaryRelHomologyMap_fundamentalClassRel_eq_iff (e : X ≃ₜ X) :
    e.boundaryRelHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (𝓡∂ 2) 2 S.fundamentalClassRel =
        S.fundamentalClassRel ↔
      S.orientation.comap (e.restrictInterior (𝓡∂ 2) (𝓡∂ 2)).isOpenEmbedding =
        S.orientation := by
  have := S.compactSpace
  rw [fundamentalClassRel_def, Homeomorph.boundaryRelHomologyMap_def]
  exact S.orientation.localHomologyMap_fundamentalClassRel_eq_iff _ _ _ _ e _
    (fun x ↦ (e.coe_restrictInterior_apply (𝓡∂ 2) (𝓡∂ 2) x).symm) _

/-- An ambient isotopy of the compact surface preserves its interior orientation. -/
theorem orientation_comap_finalHomeomorph (Φ : AmbientIsotopy X) :
    S.orientation.comap (Φ.finalHomeomorph.restrictInterior (𝓡∂ 2) (𝓡∂ 2)).isOpenEmbedding =
      S.orientation := by
  apply (S.boundaryRelHomologyMap_fundamentalClassRel_eq_iff _).mp
  rw [Φ.boundaryRelHomologyMap_finalHomeomorph, ModuleCat.id_apply]

/-- Self-homeomorphisms preserving the orientation of the compact surface: the stabilizer of the
relative fundamental class under the action on homology relative to the boundary. -/
noncomputable def orientationPreservingHomeomorphisms : Subgroup (X ≃ₜ X) :=
  letI := MulAction.ofEndHom
    (Homeomorph.boundaryRelHomologyEndHom (ModuleCat.of ℤ (ULift.{0} ℤ)) (𝓡∂ 2) (M := X) 2)
  MulAction.stabilizer (X ≃ₜ X) S.fundamentalClassRel

/-- A self-homeomorphism belongs to the orientation-preserving subgroup exactly when it fixes the
relative fundamental class. -/
theorem mem_orientationPreservingHomeomorphisms_iff_boundaryRelHomologyMap (e : X ≃ₜ X) :
    e ∈ S.orientationPreservingHomeomorphisms ↔
      e.boundaryRelHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (𝓡∂ 2) 2 S.fundamentalClassRel =
        S.fundamentalClassRel := by
  let := MulAction.ofEndHom
    (Homeomorph.boundaryRelHomologyEndHom (ModuleCat.of ℤ (ULift.{0} ℤ)) (𝓡∂ 2) (M := X) 2)
  rw [orientationPreservingHomeomorphisms, MulAction.mem_stabilizer_iff, MulAction.compHom_smul_def,
    Function.End.smul_def, Homeomorph.boundaryRelHomologyEndHom_apply]

/-- A self-homeomorphism belongs to the orientation-preserving subgroup exactly when its
restriction preserves the interior orientation. -/
theorem mem_orientationPreservingHomeomorphisms_iff (e : X ≃ₜ X) :
    e ∈ S.orientationPreservingHomeomorphisms ↔
      S.orientation.comap (e.restrictInterior (𝓡∂ 2) (𝓡∂ 2)).isOpenEmbedding =
        S.orientation :=
  (S.mem_orientationPreservingHomeomorphisms_iff_boundaryRelHomologyMap e).trans
    (S.boundaryRelHomologyMap_fundamentalClassRel_eq_iff e)

/-- The orientation-preserving subgroup of the marked ambient mapping class group. -/
noncomputable def orientationPreservingMappingClasses :
    Subgroup (homeomorphPreservingSet (S.punctures : Set X) ⧸
      ambientIsotopicToIdRelSubgroup (S.punctures : Set X)) :=
  (S.orientationPreservingHomeomorphisms.comap (homeomorphPreservingSet _).subtype).map
    (QuotientGroup.mk' _)

/-- Interior punctures of a compact surface have a basis of compact neighbourhoods whose
punctured versions are connected. -/
theorem hasConnectedPunctureBasis : HasConnectedPunctureBasis (S.punctures : Set X) :=
  hasConnectedPunctureBasis_of_subset_interior
    (by rw [← Module.finrank_eq_rank]; norm_num) S.punctures_subset_interior

/-- Restrict a homeomorphism preserving the punctures to the punctured surface: the restriction
`restrictComplHomeomorph` to the complement of the punctures, which is the carrier. -/
def restrictCarrier :
    homeomorphPreservingSet (S.punctures : Set X) →* (S.carrier ≃ₜ S.carrier) :=
  restrictComplHomeomorph (S.punctures : Set X)

@[simp]
theorem coe_restrictCarrier_apply (e : homeomorphPreservingSet (S.punctures : Set X))
    (x : S.carrier) : (S.restrictCarrier e x : X) = e.val x :=
  coe_restrictComplHomeomorph_apply e x

/-- Restriction to the punctured carrier is the native complement restriction. -/
theorem restrictCarrier_def (e : homeomorphPreservingSet (S.punctures : Set X)) :
    S.restrictCarrier e = restrictComplHomeomorph (S.punctures : Set X) e := by
  unfold restrictCarrier
  rfl

/-- Restriction identifies marked compact-surface and punctured-surface ambient mapping classes. -/
noncomputable def restrictMappingClassEquiv :
    (homeomorphPreservingSet (S.punctures : Set X) ⧸
      ambientIsotopicToIdRelSubgroup (S.punctures : Set X)) ≃*
      AmbientMappingClassGroup S.carrier :=
  have := S.compactSpace
  restrictComplAmbientMappingClassEquiv S.punctures.finite_toSet S.hasConnectedPunctureBasis

/-- Restriction of mapping classes is the native finite-puncture restriction equivalence. -/
theorem restrictMappingClassEquiv_apply
    (a : homeomorphPreservingSet (S.punctures : Set X) ⧸
      ambientIsotopicToIdRelSubgroup (S.punctures : Set X)) :
    letI := S.compactSpace
    S.restrictMappingClassEquiv a =
      restrictComplAmbientMappingClassEquiv S.punctures.finite_toSet
        S.hasConnectedPunctureBasis a := by
  unfold restrictMappingClassEquiv
  rfl

@[simp]
theorem restrictMappingClassEquiv_mk (e : homeomorphPreservingSet (S.punctures : Set X)) :
    S.restrictMappingClassEquiv (QuotientGroup.mk e) = QuotientGroup.mk (S.restrictCarrier e) := by
  have := S.compactSpace
  rw [S.restrictMappingClassEquiv_apply, S.restrictCarrier_def e]
  exact restrictComplAmbientMappingClassEquiv_mk
    S.punctures.finite_toSet S.hasConnectedPunctureBasis e

/-- A marked homeomorphism preserves the compact surface's interior orientation exactly when its
restriction preserves the orientation of the punctured carrier. -/
theorem carrierOrientation_comap_eq_iff
    (e : homeomorphPreservingSet (S.punctures : Set X)) :
    S.carrierOrientation.comap
        ((S.restrictCarrier e).restrictInterior (𝓡∂ 2) (𝓡∂ 2)).isOpenEmbedding =
        S.carrierOrientation ↔
    S.orientation.comap (e.val.restrictInterior (𝓡∂ 2) (𝓡∂ 2)).isOpenEmbedding = S.orientation := by
  let I := 𝓡∂ 2
  let j := I.interiorOpensInclusion S.carrier
  let hj := I.isOpenEmbedding_interiorOpensInclusion S.carrier
  have hd : DenseRange j := by
    rw [DenseRange, I.range_interiorOpensInclusion, coe_carrier]
    exact (S.hasConnectedPunctureBasis.dense_compl S.punctures.finite_toSet).preimage
      ((I.isOpen_interior_of_finiteDimensional X).isOpenEmbedding_subtypeVal).isOpenMap
  let g := (S.restrictCarrier e).restrictInterior I I
  let f := e.val.restrictInterior I I
  have hcomp : j ∘ g = f ∘ j := by
    funext x
    apply Subtype.ext
    simp only [j, f, g, Function.comp_apply, I.coe_interiorOpensInclusion,
      Homeomorph.coe_restrictInterior_apply, coe_restrictCarrier_apply]
  have hrestrict : S.carrierOrientation = S.orientation.comap hj := by
    rw [carrierOrientation_def, HomologicalOrientation.restrictOpens_def]
  rw [hrestrict, HomologicalOrientation.comap_comap,
    S.orientation.comap_congr (hj.comp g.isOpenEmbedding) (f.isOpenEmbedding.comp hj) hcomp,
    ← HomologicalOrientation.comap_comap]
  exact (HomologicalOrientation.comap_injective_of_denseRange hj hd).eq_iff

/-- A marked mapping class preserves orientation exactly when its representative preserves
the interior orientation. -/
theorem mk_mem_orientationPreservingMappingClasses_iff
    (e : homeomorphPreservingSet (S.punctures : Set X)) :
    QuotientGroup.mk e ∈ S.orientationPreservingMappingClasses ↔
      S.orientation.comap (e.val.restrictInterior (𝓡∂ 2) (𝓡∂ 2)).isOpenEmbedding =
        S.orientation := by
  have := S.compactSpace
  have hker :
      (QuotientGroup.mk' (ambientIsotopicToIdRelSubgroup (S.punctures : Set X))).ker ≤
        S.orientationPreservingHomeomorphisms.comap (homeomorphPreservingSet _).subtype := by
    rw [QuotientGroup.ker_mk']
    intro f hf
    obtain ⟨Φ, hΦ, -⟩ := (mem_ambientIsotopicToIdRelSubgroup_iff
      S.punctures.finite_toSet S.hasConnectedPunctureBasis f).mp hf
    rw [Subgroup.mem_comap, Subgroup.subtype_apply, ← hΦ,
      mem_orientationPreservingHomeomorphisms_iff]
    exact S.orientation_comap_finalHomeomorph Φ
  have h := SetLike.ext_iff.mp (Subgroup.comap_map_eq_self hker) e
  exact h.trans (S.mem_orientationPreservingHomeomorphisms_iff e.val)

/-- Membership in the orientation-preserving mapping class subgroup is detected on the
punctured surface itself. -/
theorem mk_mem_orientationPreservingMappingClasses_iff_carrier
    (e : homeomorphPreservingSet (S.punctures : Set X)) :
    QuotientGroup.mk e ∈ S.orientationPreservingMappingClasses ↔
      S.carrierOrientation.comap
          ((S.restrictCarrier e).restrictInterior (𝓡∂ 2) (𝓡∂ 2)).isOpenEmbedding =
        S.carrierOrientation :=
  (S.mk_mem_orientationPreservingMappingClasses_iff e).trans
    (S.carrierOrientation_comap_eq_iff e).symm

/-- Orientation-preserving ambient mapping classes on the punctured carrier. -/
noncomputable def orientationPreservingCarrierMappingClasses :
    Subgroup (AmbientMappingClassGroup S.carrier) :=
  S.orientationPreservingMappingClasses.map S.restrictMappingClassEquiv.toMonoidHom

/-- The orientation-preserving marked-to-punctured mapping-class equivalence. -/
noncomputable def restrictOrientationPreservingMappingClassEquiv :
    S.orientationPreservingMappingClasses ≃* S.orientationPreservingCarrierMappingClasses :=
  S.restrictMappingClassEquiv.subgroupMap S.orientationPreservingMappingClasses

/-- The oriented restriction has the same underlying map as ambient restriction. -/
@[simp]
theorem coe_restrictOrientationPreservingMappingClassEquiv_apply
    (a : S.orientationPreservingMappingClasses) :
    (S.restrictOrientationPreservingMappingClassEquiv a : AmbientMappingClassGroup S.carrier) =
      S.restrictMappingClassEquiv a :=
  MulEquiv.coe_subgroupMap_apply _ _ _

/-- An ambient restriction belongs to the oriented carrier subgroup iff its compact class
is orientation-preserving. -/
@[simp]
theorem restrictMappingClassEquiv_mem_orientationPreservingCarrierMappingClasses_iff
    (a : homeomorphPreservingSet (S.punctures : Set X) ⧸
      ambientIsotopicToIdRelSubgroup (S.punctures : Set X)) :
    S.restrictMappingClassEquiv a ∈ S.orientationPreservingCarrierMappingClasses ↔
      a ∈ S.orientationPreservingMappingClasses :=
  Subgroup.mem_map_iff_mem S.restrictMappingClassEquiv.injective

/-- Orientation preservation can be read directly from the action on the punctured interior. -/
theorem mk_mem_orientationPreservingCarrierMappingClasses_iff
    (f : S.carrier ≃ₜ S.carrier) :
    QuotientGroup.mk f ∈ S.orientationPreservingCarrierMappingClasses ↔
      S.carrierOrientation.comap (f.restrictInterior (𝓡∂ 2) (𝓡∂ 2)).isOpenEmbedding =
        S.carrierOrientation := by
  have := S.compactSpace
  let e :=
    (restrictComplHomeomorphEquiv S.punctures.finite_toSet S.hasConnectedPunctureBasis).symm f
  have he' : restrictComplHomeomorph (S.punctures : Set X) e = f := by
    rw [← restrictComplHomeomorphEquiv_apply S.punctures.finite_toSet S.hasConnectedPunctureBasis]
    exact MulEquiv.apply_symm_apply _ f
  have he : S.restrictCarrier e = f :=
    (S.restrictCarrier_def e).trans he'
  rw [← he, ← S.restrictMappingClassEquiv_mk e]
  exact (S.restrictMappingClassEquiv_mem_orientationPreservingCarrierMappingClasses_iff _).trans
    (S.mk_mem_orientationPreservingMappingClasses_iff_carrier e)

end TauCeti.PuncturedSurface
