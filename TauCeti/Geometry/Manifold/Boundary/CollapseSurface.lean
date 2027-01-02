/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.LocallyPlanar
import TauCeti.Analysis.Complex.UnitDisc.Cylinder
import TauCeti.Geometry.Manifold.Boundary.Charts
import TauCeti.Geometry.Manifold.Boundary.Collar.Deformation
import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
import TauCeti.Geometry.Manifold.Instances.PunctureFilling
import TauCeti.Geometry.Manifold.OneManifold
import TauCeti.Topology.Constructions.Basic

/-!
# Collapsing the boundary circles of a compact surface

The positive-depth collar of each boundary circle gives a punctured disc in the interior.
The `PunctureFilling` of these discs adds one point for each boundary circle.
Compactness follows by removing the shallow part of the collar from the original surface.

* `TauCeti.exists_isLocallyPlanar_isOpenEmbedding_interior`: the interior of a compact surface
  embeds openly in a compact Hausdorff locally planar space with finite complement.
-/

public section

open Filter Function Metric Set Topology
open scoped Manifold

namespace TauCeti

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

private theorem exists_isOpenEmbedding_component {B : Type*} [TopologicalSpace B] [T2Space B]
    [CompactSpace B] [LocallyConnectedSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B]
    (i : ConnectedComponents B) :
    ∃ g : Circle → B, IsOpenEmbedding g ∧ range g = ConnectedComponents.mk ⁻¹' {i} := by
  obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe i
  obtain ⟨e⟩ := isJordanCurve_iff.1
    (isJordanCurve_connectedComponent_of_chartedSpace b isClosed_connectedComponent.isCompact)
  have hOpen : IsOpen (range (jordanParam e)) :=
    (range_jordanParam e).symm ▸ isOpen_connectedComponent
  exact ⟨jordanParam e, ⟨⟨isInducing_jordanParam e, jordanParam_injective e⟩, hOpen⟩,
    (range_jordanParam e).trans connectedComponents_preimage_singleton.symm⟩

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

local notation "B" => ModelWithCorners.boundary (I := 𝓡∂ 2) X
local notation "E" => ModelWithCorners.interior (I := 𝓡∂ 2) X

section Collar

variable {c : (𝓡∂ 2).boundary X × Ico (0 : ℝ) 1 → X}
  (g : ConnectedComponents ((𝓡∂ 2).boundary X) → Circle → (𝓡∂ 2).boundary X)

private noncomputable def endCoords (i : ConnectedComponents B) (w : 𝔻*) : B × Ico (0 : ℝ) 1 :=
  let p := Complex.UnitDisc.puncturedPolar w
  (g i p.1, inclusion Ioo_subset_Ico_self p.2)

private theorem endCoords_depth (i : ConnectedComponents B) (w : 𝔻*) :
    ((endCoords g i w).2 : ℝ) = ‖(w : ℂ)‖ :=
  Complex.UnitDisc.puncturedPolar_apply_snd w

private theorem collarDepth_pos_of_mem_interior (hc : IsCollar (Subtype.val : B → X) c)
    (q : B × Ico (0 : ℝ) 1) (hq : c q ∈ E) :
    0 < (q.2 : ℝ) :=
  lt_of_le_of_ne q.2.property.1 ((hc.apply_mem_interior_iff q).1 hq).symm

private noncomputable def endChart (hc : IsCollar (Subtype.val : B → X) c)
    (i : ConnectedComponents B) : 𝔻* → E :=
  Set.codRestrict (c ∘ endCoords g i) E fun w ↦
    (hc.apply_mem_interior_iff _).2 (Complex.UnitDisc.puncturedPolar w).2.property.1.ne'

private theorem isOpenEmbedding_endChart (hc : IsCollar (Subtype.val : B → X) c)
    (hg : ∀ i, IsOpenEmbedding (g i))
    (i : ConnectedComponents B) : IsOpenEmbedding (endChart g hc i) := by
  have hdepth : IsOpenEmbedding (inclusion (Ioo_subset_Ico_self : Ioo (0 : ℝ) 1 ⊆ Ico 0 1)) :=
    .inclusion Ioo_subset_Ico_self (isOpen_Ioo.preimage continuous_subtypeVal)
  exact (hc.isOpenEmbedding.comp (((hg i).prodMap hdepth).comp
    Complex.UnitDisc.puncturedPolar.isOpenEmbedding)).codRestrict E _

private theorem t2Space_endFilling [T2Space X] [CompactSpace B]
    (hc : IsCollar (Subtype.val : B → X) c) (hg : ∀ i, IsOpenEmbedding (g i))
    (hgr : ∀ i, range (g i) = ConnectedComponents.mk ⁻¹' {i}) :
    T2Space (PunctureFilling (endChart g hc)) := by
  have hφ := isOpenEmbedding_endChart g hc hg
  refine PunctureFilling.t2Space (fun i ↦ (hφ i).continuous) (fun i ↦ (hφ i).isOpenMap)
    (fun i x ↦ ?_) fun i j hij ↦ ?_
  · -- A sufficiently shallow closed collar misses any fixed point of the interior.
    have hx : (x : X) ∉ range (Subtype.val : B → X) := by
      rw [Subtype.range_coe, ← mem_compl_iff, (𝓡∂ 2).compl_boundary]
      exact x.property
    obtain ⟨t, ht, hxt⟩ := hc.exists_notMem_collarPart hx
    let s := min t 1 / 2
    have ht' : 0 < min t 1 := lt_min ht zero_lt_one
    have hs : s < min t 1 := half_lt_self ht'
    have hsub : c '' {q | (q.2 : ℝ) ≤ s} ⊆ collarPart c t := by
      rintro _ ⟨q, hq, rfl⟩
      exact mem_collarPart_iff.2 ⟨q, hq.trans_lt (hs.trans_le (min_le_left _ _)), rfl⟩
    let K : Set E := Subtype.val ⁻¹' (c '' {q | (q.2 : ℝ) ≤ s})
    have hxK : x ∉ K := fun h ↦ hxt (hsub h)
    have hK : IsClosed K :=
      (hc.isCompact_image_le (hs.trans_le (min_le_right _ _))).isClosed.preimage
        continuous_subtypeVal
    refine disjoint_of_disjoint_of_mem disjoint_compl_left (hK.isOpen_compl.mem_nhds hxK) ?_
    rw [mem_map]
    refine mem_of_superset (preimage_mem_comap (ball_mem_nhds (0 : ℂ) (half_pos ht'))) fun w hw ↦ ?_
    exact ⟨endCoords g i w, (endCoords_depth g i w).trans_le (mem_ball_zero_iff.1 hw).le, rfl⟩
  · refine disjoint_of_disjoint_of_mem (Set.disjoint_left.2 ?_) range_mem_map range_mem_map
    rintro _ ⟨w, rfl⟩ ⟨v, hv⟩
    have h :
        g j (Complex.UnitDisc.puncturedPolar v).1 = g i (Complex.UnitDisc.puncturedPolar w).1 :=
      congrArg Prod.fst (hc.isOpenEmbedding.injective (congrArg Subtype.val hv))
    have hindex (k : ConnectedComponents B) (z : Circle) : ConnectedComponents.mk (g k z) = k := by
      have hz : g k z ∈ ConnectedComponents.mk ⁻¹' {k} := hgr k ▸ mem_range_self z
      exact mem_singleton_iff.1 hz
    rw [← hindex i (Complex.UnitDisc.puncturedPolar w).1,
      ← hindex j (Complex.UnitDisc.puncturedPolar v).1, h] at hij
    exact hij rfl

private theorem compactSpace_endFilling [CompactSpace X] [Finite (ConnectedComponents B)]
    (hc : IsCollar (Subtype.val : B → X) c) (hg : ∀ i, IsOpenEmbedding (g i))
    (hgr : ∀ i, range (g i) = ConnectedComponents.mk ⁻¹' {i}) :
    CompactSpace (PunctureFilling (endChart g hc)) := by
  have hφ := isOpenEmbedding_endChart g hc hg
  refine PunctureFilling.compactSpace (r := 1 / 2) (by norm_num) ?_
  have hιf : range (Subtype.val : E → X) = (range (Subtype.val : B → X))ᶜ := by
    simp only [Subtype.range_coe, (𝓡∂ 2).compl_boundary]
  have hcore : IsCompact (Subtype.val ⁻¹' (collarPart c (1 / 2))ᶜ : Set E) :=
    hc.isCompact_preimage_compl_collarPart IsInducing.subtypeVal hιf one_half_pos
  refine hcore.of_isClosed_subset (isOpen_iUnion fun i ↦
    (hφ i).isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl ?_
  intro x hx hcx
  obtain ⟨⟨b, t⟩, ht, hctx⟩ := mem_collarPart_iff.1 hcx
  let i := ConnectedComponents.mk b
  obtain ⟨z, hz⟩ : b ∈ range (g i) := (hgr i).symm ▸ mem_singleton i
  have ht0 := collarDepth_pos_of_mem_interior hc (b, t) (hctx ▸ x.property)
  let p : Circle × Ioo (0 : ℝ) 1 := (z, ⟨t, ht0, t.property.2⟩)
  let w := Complex.UnitDisc.puncturedPolar.symm p
  have hw : Complex.UnitDisc.puncturedPolar w = p :=
    Complex.UnitDisc.puncturedPolar.apply_symm_apply p
  have hcoord : endCoords g i w = (b, t) := by
    simp only [endCoords, hw, p, hz]
  have hnorm : ‖(w : ℂ)‖ < 1 / 2 := by
    rw [← endCoords_depth g i w, hcoord]
    exact ht
  exact hx (mem_iUnion.2 ⟨i, w, hnorm, Subtype.ext ((congrArg c hcoord).trans hctx)⟩)

end Collar

variable [T2Space X] [CompactSpace X]

/-- The interior of a compact Hausdorff surface, possibly with boundary, embeds openly in a
compact Hausdorff surface without boundary. Its image has finite complement. -/
theorem exists_isLocallyPlanar_isOpenEmbedding_interior :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (i : (𝓡∂ 2).interior X → Y), IsLocallyPlanar Y ∧ IsOpenEmbedding i ∧ (range i)ᶜ.Finite := by
  have : LocallyConnectedSpace B :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) B
  obtain ⟨c, hc⟩ := isCollared_iff.1
    (isCollared_subtypeVal_boundary_of_compactSpace (M := X) (n := 1))
  choose g hg hgr using fun i : ConnectedComponents B ↦ exists_isOpenEmbedding_component i
  let φ := endChart g hc
  have hφ := isOpenEmbedding_endChart g hc hg
  obtain ⟨_⟩ := isLocallyPlanar_iff_nonempty_chartedSpace.1
    (isLocallyPlanar_of_chartedSpace (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) E)
  let := PunctureFilling.chartedSpace hφ
  refine ⟨PunctureFilling φ, inferInstance, t2Space_endFilling g hc hg hgr,
    compactSpace_endFilling g hc hg hgr, PunctureFilling.incl φ,
    isLocallyPlanar_of_chartedSpace Complex.finrank_real_complex _,
    PunctureFilling.isOpenEmbedding_incl fun i ↦ (hφ i).continuous, ?_⟩
  rw [PunctureFilling.compl_range_incl]
  exact finite_range _

end TauCeti
