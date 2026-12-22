/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import TauCeti.Topology.FilledHull
public import TauCeti.Topology.JordanCurve.Basic
import TauCeti.Analysis.Complex.Conformal.Jordan.Complement
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.FilledHull
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import TauCeti.Topology.OpenPartialHomeomorph.SimplyConnected

/-!
# Disk filling in a chart

Let `B` be an open simply connected subset of a Hausdorff space `M` lying in the source of an
open partial homeomorphism `φ : M → ℂ`, such as a chart of a surface, and let `C ⊆ B` be a Jordan
curve, for instance the trace of a continuous injective periodic map
(`Homeomorph.isJordanCurve_range` with `AddCircle.homeomorphCircle`). Then `C` bounds a compact
disk `D ⊆ B`: `D` is compact, its frontier is `C`, and `D` is homeomorphic to the closed unit
disk (`TauCeti.exists_disk_of_simpleClosedCurve`). The disk is the preimage under `φ` of the
filled hull of the planar Jordan curve `φ '' C`.

The map `φ` carries `B` onto an open simply connected planar set `Ω`, and `C` onto a Jordan curve
in `Ω`. An open simply connected planar set contains the filled hull of each of its subsets
(`IsSimplyConnected.filledHull_subset`), so the filled hull of `φ '' C` lies in `Ω`. By
Carathéodory's theorem for the inside of a Jordan curve
(`TauCeti.IsJordanCurve.exists_homeomorph_closedBall_filledHull`) this filled hull is a closed
disk with frontier `φ '' C`, and pulling it back by `φ` gives `D`. No regularity of `C` is used.

## Main results

* `TauCeti.exists_disk_of_simpleClosedCurve`: a Jordan curve in an open simply connected subset
  of the source of a planar chart bounds a compact disk there.
* `TauCeti.exists_disk_of_simpleClosedCurve_of_image_eq_sphere`: a Jordan curve read in the chart
  as a circle bounds the pullback of the corresponding closed disk.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176, 2018,
  “Some Plane Geometry”, pp. 263–270, https://doi.org/10.1007/978-3-319-91755-9_9.
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer, 1992, Theorem 2.6.
-/

public section

open Metric Set

namespace TauCeti

/-- An open partial homeomorphism pulls back the frontier of a closed set inside its target
when the pullback is closed in the ambient space. -/
private theorem frontier_symm_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : OpenPartialHomeomorph X Y) {K : Set Y} (hK : K ⊆ φ.target) (hKc : IsClosed K)
    (hDc : IsClosed (φ.symm '' K)) :
    frontier (φ.symm '' K) = φ.symm '' frontier K := by
  have hD := φ.symm_image_eq_source_inter_preimage hK
  have hDs : φ.symm '' K ⊆ φ.source := by rw [hD]; exact inter_subset_left
  have hfront : frontier (φ.symm '' K) ⊆ φ.source :=
    frontier_subset_closure.trans (hDc.closure_eq.le.trans hDs)
  have hfrontK : frontier K ⊆ φ.target :=
    frontier_subset_closure.trans (hKc.closure_eq.le.trans hK)
  calc
    frontier (φ.symm '' K) = frontier (φ.symm '' K) ∩ φ.source :=
      (inter_eq_left.mpr hfront).symm
    _ = frontier (φ ⁻¹' K) ∩ φ.source := by
      rw [hD, inter_comm φ.source, frontier_inter_open_inter φ.open_source]
    _ = φ.source ∩ φ ⁻¹' frontier K := by
      rw [inter_comm, ← φ.preimage_frontier]
    _ = φ.symm '' frontier K := (φ.symm_image_eq_source_inter_preimage hfrontK).symm

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- **Disk filling in a chart.** Let `B` be an open simply connected subset of a Hausdorff space
lying in the source of an open partial homeomorphism `φ` to `ℂ`, and let `C ⊆ B` be a Jordan
curve. Then `C` bounds a compact disk `D ⊆ B`: `D` is homeomorphic to the closed unit disk and
its frontier is `C`. The disk is the pullback by `φ` of the filled hull of the planar Jordan curve
`φ '' C`. -/
theorem exists_disk_of_simpleClosedCurve {B : Set M} (hB : IsOpen B) [SimplyConnectedSpace B]
    (φ : OpenPartialHomeomorph M ℂ) (hBφ : B ⊆ φ.source) {C : Set M} (hC : IsJordanCurve C)
    (hCB : C ⊆ B) :
    ∃ D : Set M, IsCompact D ∧ D ⊆ B ∧ frontier D = C ∧
      Nonempty (D ≃ₜ closedBall (0 : ℂ) 1) ∧ D = φ.symm '' filledHull (φ '' C) := by
  have hCs : C ⊆ φ.source := hCB.trans hBφ
  have hJ : IsJordanCurve (φ '' C) := hC.image (φ.continuousOn.mono hCs) (φ.injOn.mono hCs)
  have hΩ : IsOpen (φ '' B) := φ.isOpen_image_of_subset_source hB hBφ
  have hΩs : IsSimplyConnected (φ '' B) :=
    φ.toPartialHomeomorph.isSimplyConnected_image hBφ ‹SimplyConnectedSpace B›
  have hKΩ : filledHull (φ '' C) ⊆ φ '' B :=
    (filledHull_mono (image_mono hCB)).trans (hΩs.filledHull_subset hΩ)
  have hKt : filledHull (φ '' C) ⊆ φ.target :=
    hKΩ.trans ((image_mono hBφ).trans φ.image_source_eq_target.le)
  obtain ⟨p, hp⟩ := hJ.nonempty_filledHull_sdiff
  obtain ⟨-, -, -, -, -, -, e, -⟩ := hJ.exists_homeomorph_closedBall_filledHull hp
  have hKc : IsCompact (filledHull (φ '' C)) := by
    have := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
    exact isCompact_iff_compactSpace.mpr e.compactSpace
  have hDc : IsCompact (φ.symm '' filledHull (φ '' C)) :=
    hKc.image_of_continuousOn (φ.continuousOn_symm.mono hKt)
  refine ⟨φ.symm '' filledHull (φ '' C), hDc, ?_, ?_,
    ⟨(φ.symm.homeomorphOfImageSubsetSource hKt rfl).symm.trans e.symm⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨b, hb, rfl⟩ := hKΩ hz
    exact (φ.left_inv (hBφ hb)).symm ▸ hb
  · rw [frontier_symm_image φ hKt hKc.isClosed hDc.isClosed, hJ.frontier_filledHull]
    exact φ.toPartialEquiv.symm_image_image_of_subset_source hCs

/-- **A circle in a chart bounds the corresponding disk.** If `φ` carries a Jordan curve `C ⊆ B`
onto the circle `sphere a r`, the disk bounded by `C` in `B` is the pullback by `φ` of the closed
disk `closedBall a r`. -/
theorem exists_disk_of_simpleClosedCurve_of_image_eq_sphere {B : Set M} (hB : IsOpen B)
    [SimplyConnectedSpace B] (φ : OpenPartialHomeomorph M ℂ) (hBφ : B ⊆ φ.source) {C : Set M}
    (hC : IsJordanCurve C) (hCB : C ⊆ B) {a : ℂ} {r : ℝ} (hCr : φ '' C = sphere a r) :
    ∃ D : Set M, IsCompact D ∧ D ⊆ B ∧ frontier D = C ∧
      Nonempty (D ≃ₜ closedBall (0 : ℂ) 1) ∧ D = φ.symm '' closedBall a r := by
  have hr : 0 ≤ r := NormedSpace.sphere_nonempty.1 (hCr ▸ hC.nonempty.image φ)
  simpa only [hCr, filledHull_sphere a hr] using
    exists_disk_of_simpleClosedCurve hB φ hBφ hC hCB

end TauCeti
