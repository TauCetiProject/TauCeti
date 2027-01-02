/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType
import TauCeti.Geometry.Manifold.Boundary.CollapseSurface
import TauCeti.Geometry.Manifold.Boundary.Collar.Interior.Basic
import TauCeti.Topology.Triangulable.Puncture
import TauCeti.Topology.Triangulable.Surface

/-!
# Finite CW type of compact surfaces and their interior punctures

The interior of a compact Hausdorff surface embeds in the compact surface obtained by collapsing
its boundary circles. Deleting the collapsed boundary points and the images of the marked points
from that surface gives a finite CW model for the punctured interior, by triangulation and the
finite-puncture theorem. The punctured surface and its interior are homotopy equivalent because
the boundary is still compact.

* `Set.Finite.finiteCWType_compl_of_subset_interior_surface`: deleting finitely many interior
  points from a compact Hausdorff surface leaves a space of finite CW type.
* `TauCeti.FiniteCWType.of_compactSurface`: a compact Hausdorff surface has finite CW type.
-/

public section

open Set Topology
open scoped Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [T2Space X] [CompactSpace X]

/-- Deleting finitely many interior points from a compact Hausdorff surface, possibly with
boundary, leaves a space of finite CW type. -/
theorem Set.Finite.finiteCWType_compl_of_subset_interior_surface {S : Set X} (hS : S.Finite)
    (hI : S ⊆ (𝓡∂ 2).interior X) : TauCeti.FiniteCWType ↥Sᶜ := by
  obtain ⟨Y, _, _, _, i, hY, hi, hfin⟩ :=
    TauCeti.exists_isLocallyPlanar_isOpenEmbedding_interior (X := X)
  let U : TopologicalSpace.Opens X := ⟨Sᶜ, hS.isClosed.isOpen_compl⟩
  let A : Set Y := (range i)ᶜ ∪ range (i ∘ inclusion hI)
  have : Finite S := hS.to_subtype
  have hA : A.Finite := hfin.union (finite_range _)
  have htri : TauCeti.IsTriangulable.{0} Y := hY.isTriangulable
  have : TauCeti.FiniteCWType ↥Aᶜ := hA.finiteCWType_compl_of_isTriangulable htri
  let j := i ∘ (𝓡∂ 2).interiorOpensInclusion U
  have hj : IsOpenEmbedding j := hi.comp ((𝓡∂ 2).isOpenEmbedding_interiorOpensInclusion U)
  have hU : (U : Set X) = Sᶜ := by simp only [U, TopologicalSpace.Opens.coe_mk]
  have hmark : i '' (Subtype.val ⁻¹' S) = range (i ∘ inclusion hI) := by
    simp only [range_comp, range_inclusion]
    refine congrArg (Set.image i) (Set.ext fun x ↦ ?_)
    exact (mem_preimage (a := x)).trans
      (mem_ofPred (p := fun y ↦ (y : X) ∈ S) (a := x)).symm
  have hrange : range j = Aᶜ := by
    calc
      range j = i '' (Subtype.val ⁻¹' S)ᶜ := by
        simp only [j, range_comp, (𝓡∂ 2).range_interiorOpensInclusion, hU, preimage_compl]
      _ = range i \ range (i ∘ inclusion hI) := by
        rw [image_compl_eq_range_sdiff_image hi.injective, hmark]
      _ = Aᶜ := by simp only [A, sdiff_eq, compl_union, compl_compl]
  have : TauCeti.FiniteCWType ((𝓡∂ 2).interior U) :=
    (hj.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)).finiteCWType
  have hK : IsCompact ((𝓡∂ 2).boundary U) := by
    rw [ModelWithCorners.boundary_open]
    refine IsInducing.subtypeVal.isCompact_preimage'
      ((𝓡∂ 2).isClosed_boundary_of_finiteDimensional X).isCompact ?_
    rw [Subtype.range_coe]
    intro x hx hxS
    rw [← (𝓡∂ 2).compl_interior] at hx
    exact hx (hI hxS)
  exact ((Homeomorph.setCongr hU.symm).toHomotopyEquiv.trans
    (TauCeti.interiorHomotopyEquiv hK).symm).finiteCWType

/-- Every compact Hausdorff surface, possibly with boundary, has finite CW type. -/
theorem TauCeti.FiniteCWType.of_compactSurface (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [T2Space X] [CompactSpace X] :
    TauCeti.FiniteCWType X := by
  have := (finite_empty (α := X)).finiteCWType_compl_of_subset_interior_surface (empty_subset _)
  exact ((Homeomorph.Set.univ X).symm.trans
    (Homeomorph.setCongr (compl_empty (α := X)).symm)).finiteCWType
