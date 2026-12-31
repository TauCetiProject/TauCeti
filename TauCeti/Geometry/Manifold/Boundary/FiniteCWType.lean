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

* `Set.Finite.finiteCWType_compl_of_subset_interior`: deleting finitely many interior points from
  a compact Hausdorff surface leaves a space of finite CW type.
* `TauCeti.FiniteCWType.of_compactSurface`: a compact Hausdorff surface has finite CW type.
-/

public section

open Set Topology
open scoped Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [T2Space X] [CompactSpace X]

/-- Deleting finitely many interior points from a compact Hausdorff surface, possibly with
boundary, leaves a space of finite CW type. -/
theorem Set.Finite.finiteCWType_compl_of_subset_interior {S : Set X} (hS : S.Finite)
    (hI : S ⊆ (𝓡∂ 2).interior X) : TauCeti.FiniteCWType ↥Sᶜ := by
  obtain ⟨Y, _, _, _, i, hY, hi, hfin⟩ :=
    TauCeti.exists_compactLocallyPlanar_interiorEmbedding (X := X)
  let U : TopologicalSpace.Opens X := ⟨Sᶜ, hS.isClosed.isOpen_compl⟩
  let A : Set Y := (range i)ᶜ ∪ range (i ∘ inclusion hI)
  have : Finite S := hS.to_subtype
  have hA : A.Finite := hfin.union (finite_range _)
  have htri : TauCeti.IsTriangulable.{0} Y := hY.isTriangulable
  have : TauCeti.FiniteCWType ↥Aᶜ := hA.finiteCWType_compl_of_isTriangulable htri
  let j := i ∘ (𝓡∂ 2).interiorOpensInclusion U
  have hj : IsOpenEmbedding j := hi.comp ((𝓡∂ 2).isOpenEmbedding_interiorOpensInclusion U)
  have hrange : range j = Aᶜ := by
    change range (i ∘ _) = ((range i)ᶜ ∪ range (i ∘ inclusion hI))ᶜ
    rw [range_comp, (𝓡∂ 2).range_interiorOpensInclusion, show (U : Set X) = Sᶜ from rfl,
      preimage_compl, image_compl_eq_range_sdiff_image hi.injective, range_comp, range_inclusion,
      compl_union, compl_compl]
    rfl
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
  change TauCeti.FiniteCWType U
  exact (TauCeti.interiorHomotopyEquiv hK).symm.finiteCWType

/-- Every compact Hausdorff surface, possibly with boundary, has finite CW type. -/
theorem TauCeti.FiniteCWType.of_compactSurface (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [T2Space X] [CompactSpace X] :
    TauCeti.FiniteCWType X := by
  have := (finite_empty (α := X)).finiteCWType_compl_of_subset_interior (empty_subset _)
  exact ((Homeomorph.Set.univ X).symm.trans
    (Homeomorph.setCongr (compl_empty (α := X)).symm)).finiteCWType
