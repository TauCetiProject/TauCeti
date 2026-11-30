/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.PresentationComplex
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Homotopic
public import TauCeti.AlgebraicTopology.Homotopy.KillHomotopyGroups
public import TauCeti.Topology.CWComplex.Abstract.TwoCellAttachment
public import TauCeti.Topology.CWComplex.Classical.DeltaGenerated
public import TauCeti.Topology.Homotopy.Extension.Basic

import Mathlib.GroupTheory.Presentation
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
import TauCeti.Topology.Homotopy.Extension.CWComplex

/-!
# The cellular classifying space of a presented group

For a group presentation `⟨S | R⟩`, the cellular classifying space
`TauCeti.cellularClassifyingSpace R` is obtained from the presentation complex
`TauCeti.PresentationComplex R` by attaching cells of dimension at least `3` to kill all of its
higher homotopy groups: it is `TauCeti.killHomotopyGroups 2` of the presentation complex, based at
its vertex. The presentation complex is Hausdorff, since it is built from a wedge of circles by
attaching disks (`TauCeti.TwoCellAttachment.instT2Space`), and path connected. So the cellular
classifying space is a Hausdorff, path-connected `K(PresentedGroup R, 1)`
(`TauCeti.isEilenbergMacLaneSpaceOne_cellularClassifyingSpace`). Its fundamental group is
identified with the presented group (`TauCeti.cellularClassifyingSpaceFundamentalGroupMulEquiv`)
by the inclusion of the presentation complex: the generator `s` corresponds to the loop around
the `s`-th circle of the presentation complex.

Every group `G` has the tautological presentation, whose generators are the elements of `G` and
whose relators are the kernel of the evaluation map `FreeGroup G →* G`, so every group has a
cellular classifying space (`TauCeti.isEilenbergMacLaneSpaceOne_cellularClassifyingSpace_ker`),
with no finiteness, countability or presentation hypothesis. This is the cellular counterpart of
Milnor's classifying space `TauCeti.classifyingSpace G`; the existence theorem also recording local
path-connectedness and semilocal simple connectivity,
`TauCeti.exists_isEilenbergMacLaneSpaceOne_cellularClassifyingSpace`, is stated in
`TauCeti.AlgebraicTopology.ClassifyingSpace.Comparison`, where the second is transported from
Milnor's model.

Maps out of this model have the expected universal property: every homomorphism from its
fundamental group to the fundamental group of a space with vanishing higher homotopy groups is
induced by a pointed map (`TauCeti.exists_mapOfEq_cellularClassifyingSpace`). The map is first
constructed on the presentation complex and then extended across the cells that kill the higher
homotopy groups.

The cellular classifying space is a CW complex
(`TauCeti.instCWComplexCellularClassifyingSpace`): the presentation complex is one
(`TauCeti.PresentationComplex.instCWComplex`), with no cells of dimension above `2`, and the cells
killing the higher homotopy groups have dimension at least `3`. In particular it has CW type, so
the theory of classical CW complexes, such as Whitehead's theorem, applies to it, and, as a
Hausdorff CW complex, it is delta-generated and hence locally path-connected
(`TauCeti.instDeltaGeneratedSpaceOfCWComplexUniv`). Its only `0`-cell is the base point
(`TauCeti.skeletonLT_one_cellularClassifyingSpace`), making it well-pointed
(`TauCeti.hasHomotopyExtensionProperty_cellularClassifyingSpaceBasepoint`), and as a path-connected
Hausdorff CW complex (`TauCeti.instPathConnectedSpaceCellularClassifyingSpace`), pointed maps
realizing a homomorphism of fundamental groups are unique up to homotopy relative to the base point
(`TauCeti.homotopicRel_of_mapOfEq_eq_of_cwComplex`). If the presentation complex is already
aspherical, as it is for a presentation of a free group without relators, the cells killing the
higher homotopy groups change nothing up to homotopy: by Whitehead's theorem the inclusion of the
presentation complex is a homotopy equivalence
(`TauCeti.PresentationComplex.homotopyEquivCellularClassifyingSpace`).

## Main definitions

* `TauCeti.cellularClassifyingSpace R`: the presentation complex of `⟨S | R⟩` with its higher
  homotopy groups killed.
* `TauCeti.cellularClassifyingSpaceBasepoint R`: its base point, the vertex of the presentation
  complex.
* `TauCeti.cellularClassifyingSpaceFundamentalGroupMulEquiv R`: the isomorphism of its
  fundamental group with `PresentedGroup R`.
* `TauCeti.PresentationComplex.homotopyEquivCellularClassifyingSpace`: for an aspherical
  presentation complex, its inclusion into the cellular classifying space, as a homotopy
  equivalence.

## Main results

* `TauCeti.isEilenbergMacLaneSpaceOne_cellularClassifyingSpace`: the cellular classifying space
  of `⟨S | R⟩` is a `K(PresentedGroup R, 1)`.
* `TauCeti.isEilenbergMacLaneSpaceOne_cellularClassifyingSpace_ker`: the cellular classifying space
  of the tautological presentation `(FreeGroup.lift id).ker` is a `K(G, 1)`.
* `TauCeti.exists_mapOfEq_cellularClassifyingSpace`: every homomorphism from the fundamental group
  of the cellular classifying space to that of a space with vanishing higher homotopy groups is
  induced by a pointed map.
* `TauCeti.instCWComplexCellularClassifyingSpace`: the cellular classifying space is a CW complex,
  with a single `0`-cell at its base point (`TauCeti.skeletonLT_one_cellularClassifyingSpace`),
  making it well-pointed (`TauCeti.hasHomotopyExtensionProperty_cellularClassifyingSpaceBasepoint`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 1.B, the construction of a `K(G, 1)` from the presentation complex of `G` in the proof
  of Theorem 1B.8, Proposition 1B.9 for maps into a `K(G, 1)`, and Example 4.16.
-/

public section

noncomputable section

namespace TauCeti

open scoped Topology Topology.Homotopy ContinuousMap

universe u

variable {S : Type u} (R : Set (FreeGroup S))

/-- The **cellular classifying space** of the presentation `⟨S | R⟩`: the presentation complex
`TauCeti.PresentationComplex R` with cells of dimension at least `3` attached to kill all of its
higher homotopy groups at its vertex. It is a `K(PresentedGroup R, 1)`
(`TauCeti.isEilenbergMacLaneSpaceOne_cellularClassifyingSpace`).

It is an abbreviation, so the API of `TauCeti.killHomotopyGroups` applies to it directly: it is
Hausdorff and path connected, contains the presentation complex as a closed subspace, and is a
relative CW complex over it. -/
abbrev cellularClassifyingSpace : TopCat.{u} :=
  killHomotopyGroups 2 (TopCat.of (PresentationComplex R)) (PresentationComplex.basepoint R)

/-- The base point of the cellular classifying space, the vertex of the presentation complex. -/
abbrev cellularClassifyingSpaceBasepoint : cellularClassifyingSpace R :=
  killHomotopyGroupsIncl 2 (TopCat.of (PresentationComplex R)) (PresentationComplex.basepoint R)
    (PresentationComplex.basepoint R)

/-- **The fundamental group of the cellular classifying space is the presented group.** The
inclusion of the presentation complex induces an isomorphism on fundamental groups, and the
fundamental group of the presentation complex is `PresentedGroup R`
(`TauCeti.PresentationComplex.fundamentalGroupMulEquiv`). -/
def cellularClassifyingSpaceFundamentalGroupMulEquiv :
    FundamentalGroup (cellularClassifyingSpace R) (cellularClassifyingSpaceBasepoint R) ≃*
      PresentedGroup R :=
  (killHomotopyGroupsFundamentalGroupMulEquiv 2 _ _ one_lt_two).symm.trans
    (PresentationComplex.fundamentalGroupMulEquiv R)

/-- The inverse of `cellularClassifyingSpaceFundamentalGroupMulEquiv R` is induced by the
inclusion of the presentation complex: it sends `g` to the image of
`PresentationComplex.fundamentalGroupHom R g`, so the generator `s` goes to the loop around the
`s`-th circle. -/
@[simp]
theorem cellularClassifyingSpaceFundamentalGroupMulEquiv_symm_apply (g : PresentedGroup R) :
    (cellularClassifyingSpaceFundamentalGroupMulEquiv R).symm g =
      FundamentalGroup.map
        (killHomotopyGroupsIncl 2 (TopCat.of (PresentationComplex R))
          (PresentationComplex.basepoint R)).hom _
        (PresentationComplex.fundamentalGroupHom R g) := by
  rw [cellularClassifyingSpaceFundamentalGroupMulEquiv, MulEquiv.symm_trans_apply,
    MulEquiv.symm_symm, PresentationComplex.fundamentalGroupMulEquiv_symm_apply,
    killHomotopyGroupsFundamentalGroupMulEquiv_apply, FundamentalGroup.mapOfEq_rfl]

/-- `cellularClassifyingSpaceFundamentalGroupMulEquiv R` sends the image of a loop of the
presentation complex under its inclusion to the class of that loop in the presented group. -/
@[simp]
theorem cellularClassifyingSpaceFundamentalGroupMulEquiv_map_killHomotopyGroupsIncl
    (x : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R)) :
    cellularClassifyingSpaceFundamentalGroupMulEquiv R
      (FundamentalGroup.map
        (killHomotopyGroupsIncl 2 (TopCat.of (PresentationComplex R))
          (PresentationComplex.basepoint R)).hom _ x) =
      PresentationComplex.fundamentalGroupMulEquiv R x := by
  rw [← MulEquiv.eq_symm_apply, cellularClassifyingSpaceFundamentalGroupMulEquiv_symm_apply,
    ← PresentationComplex.fundamentalGroupMulEquiv_symm_apply, MulEquiv.symm_apply_apply]

/-- **The cellular classifying space of `⟨S | R⟩` is a `K(PresentedGroup R, 1)`**: it is path
connected, its higher homotopy groups vanish, and its fundamental group is the presented group. -/
theorem isEilenbergMacLaneSpaceOne_cellularClassifyingSpace :
    IsEilenbergMacLaneSpaceOne (PresentedGroup R) (cellularClassifyingSpace R)
      (cellularClassifyingSpaceBasepoint R) :=
  (isEilenbergMacLaneSpaceOne_killHomotopyGroups _ _).of_mulEquiv
    (PresentationComplex.fundamentalGroupMulEquiv R)

/-- The cellular classifying space is path connected. -/
instance instPathConnectedSpaceCellularClassifyingSpace :
    PathConnectedSpace (cellularClassifyingSpace R) :=
  (isEilenbergMacLaneSpaceOne_cellularClassifyingSpace R).isAspherical.pathConnectedSpace

/-- **Homomorphisms out of the fundamental group of a cellular classifying space are induced by
pointed maps.** If the homotopy groups of `(Z, z)` vanish in dimensions at least two, every
homomorphism from the fundamental group of `cellularClassifyingSpace R` to `π₁(Z, z)` is induced
by a continuous map taking the base point to `z`.

The result is stated directly for fundamental groups, without choosing an identification of
`π₁(Z, z)` with another group. -/
theorem exists_mapOfEq_cellularClassifyingSpace {Z : Type u} [TopologicalSpace Z] {z : Z}
    (hZ : ∀ k, 2 ≤ k → Subsingleton (π_ k Z z))
    (fπ : FundamentalGroup (cellularClassifyingSpace R) (cellularClassifyingSpaceBasepoint R) →*
      FundamentalGroup Z z) :
    ∃ (f : C(cellularClassifyingSpace R, Z))
      (hf : f (cellularClassifyingSpaceBasepoint R) = z),
      FundamentalGroup.mapOfEq f hf = fπ := by
  let e := cellularClassifyingSpaceFundamentalGroupMulEquiv R
  obtain ⟨f₀, hf₀, hf₀π⟩ := PresentationComplex.exists_mapOfEq_comp_fundamentalGroupHom
    (fπ.comp e.symm.toMonoidHom)
  subst z
  obtain ⟨f, hf, hfπ⟩ := exists_mapOfEq_comp_killHomotopyGroupsFundamentalGroupMulEquiv
    (x := PresentationComplex.basepoint R) one_lt_two (TopCat.ofHom f₀) hZ
  refine ⟨f.hom, hf, MonoidHom.ext fun g ↦ ?_⟩
  obtain ⟨g, rfl⟩ := e.symm.surjective g
  rw [cellularClassifyingSpaceFundamentalGroupMulEquiv_symm_apply]
  have h₁ := DFunLike.congr_fun hfπ (PresentationComplex.fundamentalGroupHom R g)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at h₁
  rw [killHomotopyGroupsFundamentalGroupMulEquiv_apply,
    FundamentalGroup.mapOfEq_rfl] at h₁
  exact h₁.trans <| by
    simpa [e, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, FundamentalGroup.mapOfEq_rfl] using
      DFunLike.congr_fun hf₀π g

/-! ### The CW structure -/

section CWComplex

open Set Topology
open Topology.RelCWComplex (map skeletonLT)

/-- **The cellular classifying space is a CW complex.** Its cells are those of the presentation
complex, one `0`-cell, one `1`-cell for each generator and one `2`-cell for each relator, together
with the cells of dimension at least `3` attached to kill the higher homotopy groups
(`TauCeti.killHomotopyGroupsCWComplexCellEquiv`). -/
instance instCWComplexCellularClassifyingSpace :
    CWComplex (univ : Set (cellularClassifyingSpace R)) :=
  killHomotopyGroupsCWComplex 2 _ _ fun _ ↦ PresentationComplex.isEmpty_cell R

/-- The cellular classifying space has a single `0`-cell, that of the presentation complex: the
tower attaches no cells of dimension `0`. -/
instance : Unique (RelCWComplex.cell (univ : Set (cellularClassifyingSpace R)) 0) :=
  have := isEmpty_killHomotopyGroupsRelativeCWComplex_attachCells_ι 2
    (TopCat.of (PresentationComplex R)) (PresentationComplex.basepoint R) (Nat.zero_le 2)
  ((killHomotopyGroupsCWComplexCellEquiv 2 _ _ _ 0).trans (Equiv.sumEmpty _ _)).unique

/-- The `0`-cell of the cellular classifying space is its base point. -/
@[simp]
theorem map_zero_cellularClassifyingSpace
    (i : RelCWComplex.cell (univ : Set (cellularClassifyingSpace R)) 0) (y : Fin 0 → ℝ) :
    map (C := (univ : Set (cellularClassifyingSpace R))) 0 i y =
      cellularClassifyingSpaceBasepoint R := by
  rw [Subsingleton.elim i ((killHomotopyGroupsCWComplexCellEquiv 2 _ _ _ 0).symm (.inl default)),
    coe_map_killHomotopyGroupsCWComplexCellEquiv_symm_inl, Function.comp_apply,
    PresentationComplex.map_zero]

/-- The `0`-skeleton of the cellular classifying space is its base point. -/
theorem skeletonLT_one_cellularClassifyingSpace :
    (skeletonLT (univ : Set (cellularClassifyingSpace R)) 1 : Set (cellularClassifyingSpace R)) =
      {cellularClassifyingSpaceBasepoint R} := by
  simp [skeletonLT_one_eq_insert]

/-- **The cellular classifying space is well-pointed.** Its base point lies in a Hausdorff CW
complex, so it has the homotopy extension property. -/
theorem hasHomotopyExtensionProperty_cellularClassifyingSpaceBasepoint :
    HasHomotopyExtensionProperty
      ({cellularClassifyingSpaceBasepoint R} : Set (cellularClassifyingSpace R)) :=
  hasHomotopyExtensionProperty_singleton_of_cwComplex (cellularClassifyingSpaceBasepoint R)

variable {R}

/-- **An aspherical presentation complex is already a classifying space.** If the presentation
complex of `⟨S | R⟩` is aspherical, its inclusion into the cellular classifying space is a
homotopy equivalence (`TauCeti.PresentationComplex.homotopyEquivCellularClassifyingSpace_toFun`):
the cells of dimension at least `3` attached to kill the higher homotopy groups change nothing up
to homotopy. -/
def PresentationComplex.homotopyEquivCellularClassifyingSpace
    (h : IsAspherical (PresentationComplex R) (PresentationComplex.basepoint R)) :
    PresentationComplex R ≃ₕ cellularClassifyingSpace R :=
  have : PathConnectedSpace (PresentationComplex R) := h.pathConnectedSpace
  (isWeakHomotopyEquivalence_killHomotopyGroupsIncl 2 (TopCat.of (PresentationComplex R)) _
    fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact h.subsingleton_homotopyGroup m).homotopyEquiv

/-- The homotopy equivalence `TauCeti.PresentationComplex.homotopyEquivCellularClassifyingSpace` is
the inclusion of the presentation complex. -/
@[simp]
theorem PresentationComplex.homotopyEquivCellularClassifyingSpace_toFun
    (h : IsAspherical (PresentationComplex R) (PresentationComplex.basepoint R)) :
    (homotopyEquivCellularClassifyingSpace h).toFun =
      (killHomotopyGroupsIncl 2 (TopCat.of (PresentationComplex R))
        (PresentationComplex.basepoint R)).hom :=
  ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquiv_toFun _

end CWComplex

/-- **Every group has a cellular classifying space**: taking the tautological presentation on the
elements of `G`, with relators the kernel `(FreeGroup.lift id).ker` of `FreeGroup G →* G`, gives a
cellular classifying space that is a `K(G, 1)`. For the stronger existence statement also recording
local path-connectedness and semilocal simple connectivity via Milnor's model, see
`TauCeti.exists_isEilenbergMacLaneSpaceOne_cellularClassifyingSpace`. -/
theorem isEilenbergMacLaneSpaceOne_cellularClassifyingSpace_ker (G : Type u) [Group G] :
    IsEilenbergMacLaneSpaceOne G
      (cellularClassifyingSpace ((FreeGroup.lift (id : G → G)).ker : Set (FreeGroup G)))
      (cellularClassifyingSpaceBasepoint _) := by
  let φ : FreeGroup G →* G := FreeGroup.lift id
  have hφ : Function.Surjective φ := fun g ↦ ⟨FreeGroup.of g, FreeGroup.lift_apply_of⟩
  let P := Group.Presentation.ofFreeGroupHom φ hφ φ.ker (Subgroup.normalClosure_eq_self _).symm
  -- `Group.Presentation.ofFreeGroupHom` sets `rel := φ.ker` definitionally.
  have hR : P.rel = (φ.ker : Set (FreeGroup G)) := rfl
  exact hR ▸ (isEilenbergMacLaneSpaceOne_cellularClassifyingSpace P.rel).of_mulEquiv
    P.presentedGroupEquiv

end TauCeti
