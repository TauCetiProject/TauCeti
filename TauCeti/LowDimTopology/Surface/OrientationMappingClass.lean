/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Surface.Basic
public import TauCeti.Topology.Homotopy.Isotopy.FinitePunctures
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.RelativeFundamentalClass
import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
import TauCeti.Geometry.Manifold.Connected

/-!
# Orientation and mapping classes of marked surfaces

The relative fundamental class of the compact surface detects its interior orientation.
The induced map on relative homology is invariant under an ambient isotopy because the
isotopy preserves the boundary at every time.
-/

public section

open CategoryTheory Filter Set Topology
open scoped Manifold

namespace TauCeti.PuncturedSurface

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 2) X]

private noncomputable abbrev interiorSet : Set X := (𝓡∂ 2).interior X

omit [T2Space X] in
private theorem interior_mem_iff (e : X ≃ₜ X) (x : X) :
    x ∈ interiorSet ↔ e x ∈ interiorSet :=
  e.toOpenPartialHomeomorph.isInteriorPoint_iff (𝓡∂ 2) (𝓡∂ 2) rfl (Set.mem_univ x)

/-- A self-homeomorphism of the compact surface restricts to its interior. -/
def interiorHomeomorph (e : X ≃ₜ X) :
    (𝓡∂ 2).interior X ≃ₜ (𝓡∂ 2).interior X :=
  e.subtype (interior_mem_iff e)

omit [T2Space X] in
/-- The restriction to the interior has the same value in the ambient space. -/
@[simp]
theorem coe_interiorHomeomorph_apply (e : X ≃ₜ X) (x : (𝓡∂ 2).interior X) :
    (interiorHomeomorph e x : X) = e x := (rfl)

private abbrev coefficients : ModuleCat ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

omit [T2Space X] in
private theorem preimage_interior_subset (e : X ≃ₜ X) :
    e ⁻¹' range (Subtype.val : (𝓡∂ 2).interior X → X) ⊆
      range (Subtype.val : (𝓡∂ 2).interior X → X) := by
  simp only [Subtype.range_coe]
  exact fun x hx => (interior_mem_iff e x).mpr hx

/-- The endomorphism of homology relative to the boundary induced by a self-homeomorphism. -/
noncomputable def relativeHomologyMap (e : X ≃ₜ X) :
    localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      (range (Subtype.val : (𝓡∂ 2).interior X → X)) 2 ⟶
      localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      (range (Subtype.val : (𝓡∂ 2).interior X → X)) 2 :=
  localHomologyMap coefficients (e : C(X, X)) (preimage_interior_subset e) 2

variable (S : PuncturedSurface X)

/-- The relative fundamental class of the compact surface, with respect to its boundary. -/
noncomputable def relativeFundamentalClass :
    localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      (range (Subtype.val : (𝓡∂ 2).interior X → X)) 2 := by
  let := (isCompactConnectedSurface_iff.mp S.isCompactConnectedSurface).2.2.1
  exact S.orientation.fundamentalClassRel
    (by simp) ((𝓡∂ 2).isOpen_interior_of_finiteDimensional X).isOpenEmbedding_subtypeVal
    ((𝓡∂ 2).range_subtypeVal_interior (M := X))
    (isCollared_subtypeVal_boundary_of_compactSpace (n := 1) (M := X))

/-- Fixing the relative fundamental class is equivalent to preserving the interior orientation. -/
theorem relativeHomologyMap_relativeFundamentalClass_eq_iff (e : X ≃ₜ X) :
    relativeHomologyMap e S.relativeFundamentalClass = S.relativeFundamentalClass ↔
      S.orientation.comap (interiorHomeomorph e).isOpenEmbedding = S.orientation := by
  let := (isCompactConnectedSurface_iff.mp S.isCompactConnectedSurface).2.2.1
  rw [relativeFundamentalClass, relativeHomologyMap]
  exact S.orientation.localHomologyMap_fundamentalClassRel_eq_iff
    (by simp) ((𝓡∂ 2).isOpen_interior_of_finiteDimensional X).isOpenEmbedding_subtypeVal
    ((𝓡∂ 2).range_subtypeVal_interior (M := X))
    (isCollared_subtypeVal_boundary_of_compactSpace (n := 1) (M := X))
    e (interiorHomeomorph e) (fun x => (coe_interiorHomeomorph_apply e x).symm) _

omit [T2Space X] in
private theorem ambientIsotopy_relativeHomologyMap_eq_id (Φ : AmbientIsotopy X) :
    relativeHomologyMap Φ.finalHomeomorph = 𝟙 _ := by
  let H : (ContinuousMap.id X).Homotopy (Φ.finalHomeomorph : C(X, X)) :=
    { toContinuousMap := Φ.toContinuousMap
      map_zero_left := Φ.map_zero_left
      map_one_left := fun x => ((Φ.finalHomeomorph_apply x).trans (Φ.final_apply x)).symm }
  rw [relativeHomologyMap]
  have h (t : unitInterval) (x : X) (hx : x ∉ range (Subtype.val : (𝓡∂ 2).interior X → X)) :
      H (t, x) ∉ range (Subtype.val : (𝓡∂ 2).interior X → X) := by
    simp only [Subtype.range_coe] at hx ⊢
    -- The relative homotopy is built from the continuous map of the ambient isotopy.
    change Φ.toContinuousMap (t, x) ∉ interiorSet
    simpa only [AmbientIsotopy.homeomorph_apply] using
      mt (interior_mem_iff (Φ.homeomorph t) x).mpr hx
  exact (localHomologyMap_eq_of_homotopy coefficients H h subset_rfl _ 2).symm.trans
    (localHomologyMap_eq_id coefficients rfl _ 2)

/-- An ambient isotopy of the compact surface preserves its interior orientation. -/
theorem orientation_comap_finalHomeomorph (Φ : AmbientIsotopy X) :
    S.orientation.comap (interiorHomeomorph Φ.finalHomeomorph).isOpenEmbedding = S.orientation := by
  apply (S.relativeHomologyMap_relativeFundamentalClass_eq_iff _).mp
  rw [ambientIsotopy_relativeHomologyMap_eq_id, ModuleCat.id_apply]


omit [T2Space X] in
/-- The identity homeomorphism acts as the identity on relative homology. -/
@[simp]
theorem relativeHomologyMap_one : relativeHomologyMap (1 : X ≃ₜ X) = 𝟙 _ := by
  rw [relativeHomologyMap]
  exact localHomologyMap_eq_id coefficients (ContinuousMap.ext fun _ => rfl) _ 2

omit [T2Space X] in
/-- The endomorphisms on relative homology respect composition of homeomorphisms. -/
theorem relativeHomologyMap_mul (e f : X ≃ₜ X) :
    relativeHomologyMap (e * f) = relativeHomologyMap f ≫ relativeHomologyMap e := by
  simp only [relativeHomologyMap, localHomologyMap_comp]
  congr 1

/-- Self-homeomorphisms preserving the orientation of the compact surface. -/
noncomputable def orientationPreservingHomeomorphisms : Subgroup (X ≃ₜ X) where
  carrier := { e | relativeHomologyMap e S.relativeFundamentalClass =
    S.relativeFundamentalClass }
  one_mem' := by simp only [mem_ofPred_eq, relativeHomologyMap_one, ModuleCat.id_apply]
  mul_mem' {e f} he hf := by
    simp only [mem_ofPred_eq, relativeHomologyMap_mul, ConcreteCategory.comp_apply] at he hf ⊢
    rw [hf, he]
  inv_mem' {e} he := by
    have h := congrArg (relativeHomologyMap e⁻¹) he
    simpa only [mem_ofPred_eq, ← ConcreteCategory.comp_apply, ← relativeHomologyMap_mul,
      inv_mul_cancel, relativeHomologyMap_one, ModuleCat.id_apply] using h.symm

/-- A self-homeomorphism belongs to the orientation-preserving subgroup exactly when its
restriction preserves the interior orientation. -/
theorem mem_orientationPreservingHomeomorphisms_iff (e : X ≃ₜ X) :
    e ∈ S.orientationPreservingHomeomorphisms ↔
      S.orientation.comap (interiorHomeomorph e).isOpenEmbedding = S.orientation :=
  S.relativeHomologyMap_relativeFundamentalClass_eq_iff e

/-- The orientation-preserving subgroup of the marked ambient mapping class group. -/
noncomputable def orientationPreservingMappingClasses :
    Subgroup (homeomorphPreservingSet (S.punctures : Set X) ⧸
      ambientIsotopicToIdRelSubgroup (S.punctures : Set X)) :=
  (S.orientationPreservingHomeomorphisms.comap (homeomorphPreservingSet _).subtype).map
    (QuotientGroup.mk' _)

/-- Interior punctures of a compact surface have a basis of compact neighbourhoods whose
punctured versions are connected. -/
theorem hasConnectedPunctureBasis : HasConnectedPunctureBasis (S.punctures : Set X) := by
  rw [hasConnectedPunctureBasis_iff]
  let := (isCompactConnectedSurface_iff.mp S.isCompactConnectedSurface).2.2.1
  intro p hp
  apply Filter.hasBasis_self.mpr
  intro U hU
  obtain ⟨K, hK, hclosed, hKU⟩ := exists_mem_nhds_isClosed_subset hU
  let z : (𝓡∂ 2).interior X := ⟨p, S.punctures_subset_interior hp⟩
  let i : (𝓡∂ 2).interior X → X := Subtype.val
  have hi := ((𝓡∂ 2).isOpen_interior_of_finiteDimensional X).isOpenEmbedding_subtypeVal
  have hdim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank]
    norm_num
  obtain ⟨V, hV, hVK, hconn⟩ := exists_mem_nhds_subset_isConnected_sdiff_singleton hdim z
    (hi.continuous.continuousAt.preimage_mem_nhds hK : i ⁻¹' K ∈ 𝓝 z)
  have himage : i '' V ∈ 𝓝 p := hi.map_nhds_eq z ▸ image_mem_map hV
  have hsub : closure (i '' V) ⊆ K :=
    hclosed.closure_subset_iff.mpr (image_subset_iff.mpr hVK)
  refine ⟨closure (i '' V), mem_of_superset himage subset_closure,
    ⟨hclosed.isCompact.of_isClosed_subset isClosed_closure hsub, ?_⟩, hsub.trans hKU⟩
  have hdel : i '' V \ {p} = i '' (V \ {z}) := by
    rw [Set.image_sdiff hi.injective, image_singleton]
  have hpre : IsConnected (i '' V \ {p}) := by
    rw [hdel]
    exact hconn.image i hi.continuous.continuousOn
  apply hpre.subset_closure (sdiff_subset_sdiff_left subset_closure)
  have hCl : closure (i '' V) ⊆ closure (i '' V \ {p}) ∪ {p} := by
    simpa only [closure_union, closure_singleton] using
      closure_mono (subset_sdiff_union (i '' V) {p})
  exact fun y hy => (hCl hy.1).resolve_right hy.2

/-- The action of a marked homeomorphism on the punctured carrier. -/
noncomputable def carrierHomeomorph (e : homeomorphPreservingSet (S.punctures : Set X)) :
    S.carrier ≃ₜ S.carrier :=
  restrictComplHomeomorph (S.punctures : Set X) e

/-- The restriction to the punctured carrier has the same value in the compact surface. -/
@[simp]
theorem coe_carrierHomeomorph_apply
    (e : homeomorphPreservingSet (S.punctures : Set X)) (x : S.carrier) :
    (S.carrierHomeomorph e x : X) = e.val x := by
  rw [carrierHomeomorph]
  exact coe_restrictComplHomeomorph_apply e x

/-- A marked homeomorphism preserves the compact surface's interior orientation exactly when its
restriction preserves the orientation of the punctured carrier. -/
theorem carrierOrientation_comap_eq_iff
    (e : homeomorphPreservingSet (S.punctures : Set X)) :
    S.carrierOrientation.comap (interiorHomeomorph (S.carrierHomeomorph e)).isOpenEmbedding =
      S.carrierOrientation ↔
    S.orientation.comap (interiorHomeomorph e.val).isOpenEmbedding = S.orientation := by
  let I := 𝓡∂ 2
  let j := I.interiorOpensInclusion S.carrier
  let hj := I.isOpenEmbedding_interiorOpensInclusion S.carrier
  have hd : DenseRange j := by
    rw [DenseRange, I.range_interiorOpensInclusion, coe_carrier]
    exact (S.hasConnectedPunctureBasis.dense_compl S.punctures.finite_toSet).preimage
      ((I.isOpen_interior_of_finiteDimensional X).isOpenEmbedding_subtypeVal).isOpenMap
  let g := interiorHomeomorph (S.carrierHomeomorph e)
  let f := interiorHomeomorph e.val
  have hcomp : j ∘ g = f ∘ j := by
    funext x
    apply Subtype.ext
    simp only [j, f, g, Function.comp_apply, I.coe_interiorOpensInclusion,
      coe_interiorHomeomorph_apply, coe_carrierHomeomorph_apply]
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
      S.orientation.comap (interiorHomeomorph e.val).isOpenEmbedding = S.orientation := by
  let := (isCompactConnectedSurface_iff.mp S.isCompactConnectedSurface).2.2.1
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
      S.carrierOrientation.comap (interiorHomeomorph (S.carrierHomeomorph e)).isOpenEmbedding =
        S.carrierOrientation :=
  (S.mk_mem_orientationPreservingMappingClasses_iff e).trans
    (S.carrierOrientation_comap_eq_iff e).symm

end TauCeti.PuncturedSurface
