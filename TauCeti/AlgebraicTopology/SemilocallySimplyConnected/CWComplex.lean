/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Basic
public import TauCeti.Topology.CWComplex.Classical.RadialNeighborhood
import TauCeti.Topology.Homotopy.Path

/-!
# CW complexes are semilocally simply connected

A point `x` of a CW complex `X` lies in an open cell `e` of some dimension `n`, which is open in
the `n`-skeleton. A radial neighbourhood of the `n`-skeleton retracts onto it, by a retraction
homotopic in `X` to the inclusion (`Topology.RelCWComplex.Subcomplex.radialNeighborhoodRetraction`),
so the preimage `U` of `e` is an open neighbourhood of `x` whose inclusion in `X` factors up to
homotopy through the contractible space `e`. Loops in `U` are therefore nullhomotopic in `X`
(`TauCeti.instSemilocallySimplyConnectedSpaceOfCWComplexUniv`).

CW complexes are also locally path-connected
(`TauCeti.Topology.CWComplex.Classical.DeltaGenerated`), so every path-connected CW complex has a
universal cover.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 1.3 and
  Proposition A.4 (CW complexes are locally contractible).
-/

public section

open Metric Set Topology Topology.RelCWComplex

namespace TauCeti

/-- **CW complexes are semilocally simply connected.** -/
instance instSemilocallySimplyConnectedSpaceOfCWComplexUniv {X : Type*} [TopologicalSpace X]
    [T2Space X] [CWComplex (univ : Set X)] : SemilocallySimplyConnectedSpace X where
  semilocallySimplyConnectedAt x := by
    obtain ⟨n, j, hx⟩ : ∃ n, ∃ j : cell (univ : Set X) n, x ∈ openCell n j := by
      simpa using (CWComplex.iUnion_openCell_eq_complex (C := (univ : Set X))).ge (mem_univ x)
    let A := skeletonLT (univ : Set X) ((n + 1 : ℕ) : ℕ∞)
    let V : Set A := Subtype.val ⁻¹' openCell n j
    have hV : IsOpen V := isOpen_preimage_val_openCell n subset_rfl j
    have hxA : x ∈ A := (openCell_subset_closedCell n j).trans (closedCell_subset_skeletonLT n j) hx
    let U : Set X := Subtype.val '' (A.radialNeighborhoodRetraction ⁻¹' V)
    have hU : IsOpen U := (A.isOpen_radialNeighborhood isOpen_univ).isOpenMap_subtypeVal _
      (hV.preimage A.radialNeighborhoodRetraction.continuous)
    have hxU : x ∈ U := by
      refine ⟨Set.inclusion A.subset_radialNeighborhood ⟨x, hxA⟩, ?_, rfl⟩
      rw [mem_preimage, Subcomplex.radialNeighborhoodRetraction_inclusion]
      exact hx
    -- `U` lies in the radial neighbourhood of `A`, and the retraction maps it into the cell.
    let i : C(U, A.radialNeighborhood) :=
      ⟨fun u ↦ ⟨u, by obtain ⟨z, -, hz⟩ := u.property; exact hz ▸ z.property⟩, by fun_prop⟩
    have hi (u : U) : A.radialNeighborhoodRetraction (i u) ∈ V := by
      obtain ⟨_, z, hz, rfl⟩ := u
      exact hz
    let r : C(U, openCell n j) :=
      ⟨fun u ↦ ⟨A.radialNeighborhoodRetraction (i u), hi u⟩, by fun_prop⟩
    -- The open cell is contractible, and the retraction is homotopic in `X` to the inclusion.
    have : ContractibleSpace (ball (0 : Fin n → ℝ) 1) :=
      Convex.contractibleSpace (convex_ball _ _) (nonempty_ball.2 one_pos)
    have : ContractibleSpace (openCell n j) := (openCellHomeomorph n j).symm.contractibleSpace
    have hr : ((ContinuousMap.subtypeVal (openCell n j)).comp r).Nullhomotopic :=
      ((id_nullhomotopic _).comp_left r).comp_right (ContinuousMap.subtypeVal (openCell n j))
    -- The deformation, restricted along `i` and read in `X`, starts at `u ↦ u` and ends at
    -- `u ↦ A.radialNeighborhoodRetraction (i u)`: these are the two maps below by definition.
    have hj : (ContinuousMap.subtypeVal U).Homotopic
        ((ContinuousMap.subtypeVal (openCell n j)).comp r) :=
      (ContinuousMap.Homotopic.refl (ContinuousMap.subtypeVal A.radialNeighborhood)).comp
        ((ContinuousMap.HomotopicRel.homotopic ⟨A.radialNeighborhoodDeformation⟩).comp (.refl i))
    exact semilocallySimplyConnectedAt_def.2 ⟨U, hU.mem_nhds hxU, fun γ hγ ↦
      Path.Homotopic.refl_of_forall_mem_of_nullhomotopic
        (hr.imp fun _ h ↦ hj.trans h) γ (range_subset_iff.1 hγ)⟩

end TauCeti
