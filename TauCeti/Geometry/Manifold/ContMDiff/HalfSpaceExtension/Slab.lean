/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley.Slab
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# One-sided time extension on manifolds

In each spatial chart, the Seeley slab extension of a time-dependent function is the
extension of its coordinate representation. This gives joint regularity across time zero
on open subsets of boundaryless manifolds.
-/

public section

open Set
open scoped Manifold ContDiff Topology

namespace TauCeti.HalfSpaceExtension

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M]
  {n : ℕ∞} [IsManifold I n M]
  {T : ℝ} {U : Set M}

/-- Joint regularity of time extension for functions on an open part of a manifold. -/
theorem contMDiffOn_seeleySlabExtension (hT : 0 < T) (hU : IsOpen U) {f : ℝ × M → F}
    (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, F) n f (Icc 0 T ×ˢ U)) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, F) n
      (fun z : ℝ × M ↦ seeleySlabExtension T (fun s ↦ f (s, z.2)) z.1) (Iic T ×ˢ U) := by
  refine contMDiffOn_of_locally_contMDiffOn fun z _ ↦ ?_
  let e := extChartAt I z.2
  let W := interior e.target ∩ e.symm ⁻¹' U
  have hW : IsOpen W :=
    ((continuousOn_extChartAt_symm z.2).mono interior_subset).isOpen_inter_preimage
    isOpen_interior hU
  have hback : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ).prod I) n
      (fun p : ℝ × E ↦ (p.1, e.symm p.2)) (Icc 0 T ×ˢ W) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((contMDiffOn_extChartAt_symm z.2).comp contDiff_snd.contMDiff.contMDiffOn
        fun _ hp ↦ interior_subset (s := e.target) hp.2.1)
  have hc := contMDiffOn_iff_contDiffOn.mp (hf.comp hback fun p hp ↦ ⟨hp.1, hp.2.2⟩)
  have he := contMDiffOn_iff_contDiffOn.mpr (contDiffOn_seeleySlabExtension hW hT hc)
  let D := e.source ∩ e ⁻¹' interior e.target
  have hD : IsOpen D := isOpen_extChartAt_preimage' z.2 isOpen_interior
  let S := univ (α := ℝ) ×ˢ D
  refine ⟨S, isOpen_univ.prod hD, ⟨mem_univ _, mem_extChartAt_source _,
    I.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint⟩, ?_⟩
  have hfwd : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, ℝ × E) n
      (fun p : ℝ × M ↦ (p.1, e p.2)) ((Iic T ×ˢ U) ∩ S) :=
    contMDiff_fst.contMDiffOn.prodMk_space
      ((contMDiffOn_extChartAt (x := z.2) (I := I)).comp contMDiff_snd.contMDiffOn
        fun p hp ↦ extChartAt_source (I := I) z.2 ▸ hp.2.2.1)
  have hs : ∀ p ∈ (Iic T ×ˢ U) ∩ S, p.2 ∈ e.source := fun _ hp ↦ hp.2.2.1
  refine (he.comp hfwd fun p hp ↦ ⟨hp.1.1, hp.2.2.2, ?_⟩).congr ?_
  · simpa only [mem_preimage, e.left_inv (hs p hp)] using hp.1.2
  · intro p hp
    simp only [Function.comp_apply, e.left_inv (hs p hp)]

end TauCeti.HalfSpaceExtension
