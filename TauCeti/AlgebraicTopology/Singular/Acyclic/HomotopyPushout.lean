/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GraphOfSpaces.Segment.Basic
public import TauCeti.AlgebraicTopology.Singular.Acyclic.Map
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.GraphOfSpaces.Segment.OpenCover
import TauCeti.AlgebraicTopology.Singular.Acyclic.FundamentalGroup
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Pushout
import TauCeti.Topology.Category.TopCat.Pullback

/-!
# Homotopy pushouts of acyclic maps

The homotopy pushout of a span `A ← C → B` is its double mapping cylinder `D`. This file proves that
if `C → B` is an acyclic map, one whose homotopy fibres are acyclic spaces, then so is the inclusion
`A → D`. If `A` and `C` are path-connected, this inclusion is a weak homotopy equivalence exactly
when `C → A` kills the kernel of `C → B` on fundamental groups.

Both statements reduce to open covers, as `D` is covered by its lower part, which deforms to `A`,
and its upper part, which deforms to `B`, and their intersection deforms to `C`
(`TauCeti.AlgebraicTopology.GraphOfSpaces.Segment.OpenCover`).

For an open cover `W = U ∪ V` such that `U ∩ V → V` is acyclic, we show that `U → W` is acyclic. The
homotopy fibre of `U → W` over `w` is weakly equivalent to the preimage of `U` in the path space `E`
of paths which end at `w`. By base change along the fibration `E → W`, the inclusion of the preimage
of `U ∩ V` into that of `V` is acyclic, so it is a homology isomorphism. By Mayer–Vietoris the
inclusion of the preimage of `U` into the contractible space `E` is one as well.

For the second statement, the theorem of Seifert and van Kampen shows that `A → D` is injective on
fundamental groups under the kernel condition, and an acyclic map with this property is a weak
homotopy equivalence.

## Main results

* `ContinuousMap.isAcyclicMap_subtypeVal_of_isAcyclicMap_inclusion`: if `U` and `V` are an open
  cover of `W` and `U ∩ V → V` is acyclic, then so is `U → W`.
* `ContinuousMap.IsAcyclicMap.segmentInl`: acyclic maps are stable under homotopy pushout.
* `ContinuousMap.IsAcyclicMap.isWeakHomotopyEquivalence_segmentInl_iff`: when the inclusion into the
  homotopy pushout is a weak homotopy equivalence.

## References

* J.-C. Hausmann and D. Husemoller, *Acyclic maps*, Enseign. Math. (2) 25 (1979), 53–75.
-/

public section

open CategoryTheory Set TauCeti TauCeti.GraphOfSpaces

universe u

namespace ContinuousMap

/-! ### Cobase change along an open cover -/

section OpenCover

variable {W : Type u} [TopologicalSpace W] {U V : Set W}

/-- **Acyclic maps are stable under cobase change along an open cover.** If `U` and `V` are an
open cover of `W` and the inclusion `U ∩ V → V` is acyclic, then so is the inclusion `U → W`. -/
theorem isAcyclicMap_subtypeVal_of_isAcyclicMap_inclusion (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ)
    (h : (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V)).IsAcyclicMap) :
    (ContinuousMap.subtypeVal U).IsAcyclicMap := by
  refine isAcyclicMap_iff.2 fun w ↦ ?_
  -- Pull everything back along the fibration `p : E → W` of paths ending at `w`.
  let p : TopCat.of (MappingPathFiber (.id W) w) ⟶ TopCat.of W :=
    TopCat.ofHom (MappingPathFiber.proj (.id W) w)
  have hp : TauCeti.TopCat.serreFibrations p :=
    (MappingPathFiber.isHurewiczFibration_proj.{0} (.id W) w).mem_serreFibrations
  -- By base change, the inclusion `p⁻¹(U ∩ V) → p⁻¹(V)` is acyclic.
  have hE : (ContinuousMap.inclusion
      (inter_subset_right : p ⁻¹' U ∩ p ⁻¹' V ⊆ p ⁻¹' V)).IsAcyclicMap :=
    .of_isHomotopyCartesian ((CommSq.isHomotopyCartesian_iff _).1
      (((IsPullback.id_horiz p).restrictPreimage
        (inter_subset_right : U ∩ V ⊆ V)).flip.isHomotopyCartesian_of_bot
          (TauCeti.TopCat.mem_serreFibrations_restrictPreimage hp V))) h
  -- By Mayer–Vietoris, `p⁻¹(U) → E` is a homology isomorphism, and `E` is contractible.
  have hEU : IsAcyclicSpace (p ⁻¹' U) :=
    (ContinuousMap.isAcyclicSpace_iff_of_isIso_singularHomologyMap _
      (isIso_singularHomologyFunctor_map_subtypeVal _ (hU.preimage p.hom.continuous)
        (hV.preimage p.hom.continuous) (by rw [← preimage_union, hUV, preimage_univ])
        hE.isIso_singularHomologyMap)).2 inferInstance
  -- So this map is acyclic. Its homotopy fibre over the constant path is that of `U → W` over `w`.
  have hac : (ContinuousMap.subtypeVal (p ⁻¹' U)).IsAcyclicMap :=
    (isAcyclicMap_iff_isAcyclicSpace _).2 hEU
  have hw := (TauCeti.isHomotopyCartesian_iff_forall_mappingPathFiber _).1
    ((CommSq.isHomotopyCartesian_iff _).1
      ((p.isPullback_restrictPreimage U).flip.isHomotopyCartesian_of_bot hp))
    (MappingPathFiber.ofFiber (.id W) w ⟨w, rfl⟩)
  have hw' := hw.isAcyclicSpace_iff.1 (hac.isAcyclicSpace _)
  have e : p.hom (MappingPathFiber.ofFiber (.id W) w ⟨w, rfl⟩) = w :=
    DFunLike.congr_fun (MappingPathFiber.proj_comp_ofFiber (.id W) w) ⟨w, rfl⟩
  rwa [e] at hw'

end OpenCover

/-! ### Double mapping cylinders -/

section Segment

variable {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  {g : C(C, B)}

/-- If `g` is acyclic, then so is the inclusion of the part of the double mapping cylinder between
the heights `1/3` and `2/3` into the part above height `1/3`. -/
private theorem isAcyclicMap_inclusion_upperHeights (hg : g.IsAcyclicMap) (f : C(C, A)) :
    (ContinuousMap.inclusion (inter_subset_right : segmentHeight f g ⁻¹' lowerHeights ∩
      segmentHeight f g ⁻¹' upperHeights ⊆ _)).IsAcyclicMap :=
  (isWeakHomotopyEquivalence_segmentMid_codRestrict rfl
    segmentMid_mem_lowerHeights_inter_upperHeights).isAcyclicMap.precomp_iff.1
    ((homotopic_inclusion_comp_segmentMid_right f g).isAcyclicMap_iff.2
      ((isWeakHomotopyEquivalence_segmentInr_codRestrict rfl
        segmentInr_mem_upperHeights).isAcyclicMap.comp hg))

/-- If `g` is acyclic, then so is the inclusion of the part below height `2/3` into the double
mapping cylinder. -/
private theorem isAcyclicMap_subtypeVal_lowerHeights (hg : g.IsAcyclicMap) (f : C(C, A)) :
    (ContinuousMap.subtypeVal (segmentHeight f g ⁻¹' lowerHeights)).IsAcyclicMap :=
  isAcyclicMap_subtypeVal_of_isAcyclicMap_inclusion
    (isOpen_lowerHeights.preimage (by fun_prop)) (isOpen_upperHeights.preimage (by fun_prop))
    (segmentHeight_preimage_lowerHeights_union_upperHeights f g)
    (isAcyclicMap_inclusion_upperHeights hg f)

/-- **Homotopy pushouts of acyclic maps are acyclic.** For a span `A ← C → B` whose map `g : C → B`
is acyclic, the inclusion of `A` into the double mapping cylinder is acyclic. -/
theorem IsAcyclicMap.segmentInl (hg : g.IsAcyclicMap) (f : C(C, A)) :
    (GraphOfSpaces.segmentInl f g).IsAcyclicMap := by
  rw [← subtypeVal_comp_codRestrict (GraphOfSpaces.segmentInl f g) _ segmentInl_mem_lowerHeights]
  exact (isAcyclicMap_subtypeVal_lowerHeights hg f).comp
    (isWeakHomotopyEquivalence_segmentInl_codRestrict rfl _).isAcyclicMap

variable (f : C(C, A)) (g) in
/-- If `f` kills the kernel of `g` on fundamental groups, then the inclusion of the part of the
double mapping cylinder between the heights `1/3` and `2/3` into the lower part kills the kernel of
its inclusion into the upper part, at the points of the slice at height `1/2`. -/
private theorem ker_map_inclusion_upperHeights_le_ker_map_inclusion_lowerHeights {c : C}
    (h : (FundamentalGroup.map g c).ker ≤ (FundamentalGroup.map f c).ker) :
    (FundamentalGroup.map (.inclusion inter_subset_right)
        ((segmentMid f g).codRestrict _ segmentMid_mem_lowerHeights_inter_upperHeights c)).ker ≤
      (FundamentalGroup.map (.inclusion inter_subset_left)
        ((segmentMid f g).codRestrict _ segmentMid_mem_lowerHeights_inter_upperHeights c)).ker := by
  have hA := isWeakHomotopyEquivalence_segmentInl_codRestrict (f := f) (g := g) rfl
    segmentInl_mem_lowerHeights
  have hB := isWeakHomotopyEquivalence_segmentInr_codRestrict (f := f) (g := g) rfl
    segmentInr_mem_upperHeights
  have hC := isWeakHomotopyEquivalence_segmentMid_codRestrict (f := f) (g := g)
    (U := segmentHeight f g ⁻¹' lowerHeights ∩ segmentHeight f g ⁻¹' upperHeights) rfl
    segmentMid_mem_lowerHeights_inter_upperHeights
  -- The three parts deform to `A`, `B` and `C`, and the inclusions correspond to `f` and `g`.
  refine (Subgroup.comap_le_comap_of_surjective
    (hC.fundamentalGroup_map_bijective c).surjective).1 ?_
  simp only [MonoidHom.comap_ker, ← FundamentalGroup.map_comp]
  rwa [(homotopic_inclusion_comp_segmentMid_right f g).ker_fundamentalGroupMap,
    (homotopic_inclusion_comp_segmentMid_left f g).ker_fundamentalGroupMap,
    FundamentalGroup.ker_map_comp_of_injective (hB.fundamentalGroup_map_bijective _).injective,
    FundamentalGroup.ker_map_comp_of_injective (hA.fundamentalGroup_map_bijective _).injective]

/-- **Homotopy pushouts of acyclic maps and weak homotopy equivalences.** Let `A ← C → B` be a span
of path-connected spaces whose map `g : C → B` is acyclic. Then the inclusion of `A` into the double
mapping cylinder is a weak homotopy equivalence exactly when `f : C → A` kills the kernel of `g` on
fundamental groups. -/
theorem IsAcyclicMap.isWeakHomotopyEquivalence_segmentInl_iff [PathConnectedSpace A]
    [PathConnectedSpace C] (hg : g.IsAcyclicMap) (f : C(C, A)) (c : C) :
    (GraphOfSpaces.segmentInl f g).IsWeakHomotopyEquivalence ↔
      (FundamentalGroup.map g c).ker ≤ (FundamentalGroup.map f c).ker := by
  constructor
  · intro h
    rw [← FundamentalGroup.ker_map_comp_of_injective
        (h.fundamentalGroup_map_bijective (f c)).injective,
      (homotopic_segmentInl_comp_segmentInr_comp f g).ker_fundamentalGroupMap]
    exact FundamentalGroup.ker_map_le_ker_map_comp _ g c
  · intro h
    have hA := isWeakHomotopyEquivalence_segmentInl_codRestrict (f := f) (g := g) rfl
      segmentInl_mem_lowerHeights
    have hB := isWeakHomotopyEquivalence_segmentInr_codRestrict (f := f) (g := g) rfl
      segmentInr_mem_upperHeights
    have hC := isWeakHomotopyEquivalence_segmentMid_codRestrict (f := f) (g := g) rfl
      segmentMid_mem_lowerHeights_inter_upperHeights
    have pA := hA.isAcyclicMap.pathConnectedSpace_iff.1 ‹PathConnectedSpace A›
    have pB := hB.isAcyclicMap.pathConnectedSpace_iff.1
      (hg.pathConnectedSpace_iff.1 ‹PathConnectedSpace C›)
    have pC := hC.isAcyclicMap.pathConnectedSpace_iff.1 ‹PathConnectedSpace C›
    have hi := isAcyclicMap_inclusion_upperHeights hg f
    have hj := isAcyclicMap_subtypeVal_lowerHeights hg f
    have hker := ker_map_inclusion_upperHeights_le_ker_map_inclusion_lowerHeights g f h
    generalize (segmentMid f g).codRestrict _
      segmentMid_mem_lowerHeights_inter_upperHeights c = z at hker
    have hinj := vanKampen_map_left_injective
      (by rw [(isOpen_lowerHeights.preimage (by fun_prop)).interior_eq,
        (isOpen_upperHeights.preimage (by fun_prop)).interior_eq,
        segmentHeight_preimage_lowerHeights_union_upperHeights])
      (isPathConnected_iff_pathConnectedSpace.2 pA) (isPathConnected_iff_pathConnectedSpace.2 pB)
      (isPathConnected_iff_pathConnectedSpace.2 pC) z.property.1 z.property.2
      (hi.surjective_fundamentalGroupMap z) hker
    rw [← subtypeVal_comp_codRestrict (GraphOfSpaces.segmentInl f g) _ segmentInl_mem_lowerHeights]
    exact ((hj.isWeakHomotopyEquivalence_iff_injective _).2 hinj).comp hA

end Segment

end ContinuousMap
