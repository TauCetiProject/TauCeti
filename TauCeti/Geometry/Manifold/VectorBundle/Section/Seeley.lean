/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley.Slab

/-!
# One-sided time extension of sections

Apply `seeleySlabExtension` to a curve in the module of all sections. Its coordinates in
each fixed trivialization are the same extension of the input coordinates. Thus the
construction gives a single jointly smooth section family across the initial time, without
choosing a norm on the space of sections or a partition of unity on the base.
-/

public section

open Bundle Set Filter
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
  have hD : IsOpen D := (continuousOn_extChartAt z.2).isOpen_inter_preimage
    (isOpen_extChartAt_source z.2) isOpen_interior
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

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle n F V I]

/-- Jointly `Cⁿ` time-dependent sections over an open set extend across time zero by
applying the linear Seeley operator directly to the curve of sections. Regularity of the
input at both time endpoints is only required within the slab. -/
theorem contMDiffOn_seeleySlabExtension_section (hT : 0 < T) (hU : IsOpen U)
    {σ : ℝ → (x : M) → V x}
    (hσ : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, F)) n
      (fun z : ℝ × M ↦ TotalSpace.mk' F z.2 (σ z.1 z.2)) (Icc 0 T ×ˢ U)) :
    ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, F)) n
      (fun z : ℝ × M ↦ TotalSpace.mk' F z.2 (seeleySlabExtension T σ z.1 z.2))
      (Iic T ×ˢ U) := by
  refine contMDiffOn_of_locally_contMDiffOn fun z _ ↦ ?_
  let e := trivializationAt F V z.2
  have hc := (e.contMDiffOn_iff (s := Icc 0 T ×ˢ (U ∩ e.baseSet))
    (fun p hp ↦ e.mem_source.mpr hp.2.2)).mp
    (hσ.mono (prod_mono_right (inter_subset_left (s := U) (t := e.baseSet))))
  have he := contMDiffOn_seeleySlabExtension hT (hU.inter e.open_baseSet) hc.2
  refine ⟨univ ×ˢ e.baseSet, isOpen_univ.prod e.open_baseSet,
    ⟨mem_univ _, FiberBundle.mem_baseSet_trivializationAt F V z.2⟩, ?_⟩
  refine (e.contMDiffOn_iff (s := (Iic T ×ˢ U) ∩ (univ ×ˢ e.baseSet))
    (fun p hp ↦ e.mem_source.mpr hp.2.2)).mpr
    ⟨contMDiff_snd.contMDiffOn, ?_⟩
  refine (he.mono (t := (Iic T ×ˢ U) ∩ (univ ×ˢ e.baseSet))
    (fun p hp ↦ ⟨hp.1.1, hp.1.2, hp.2.2⟩)).congr fun p hp ↦ ?_
  -- Reading a section in this frame at a fixed point is a linear map on all sections.
  let L : ((x : M) → V x) →ₗ[ℝ] F := (e.linearMapAt ℝ p.2).comp (LinearMap.proj p.2)
  have hL (s : (x : M) → V x) : L s = (e (TotalSpace.mk' F p.2 (s p.2))).2 := by
    simp [L, hp.2.2]
  rw [← hL]
  exact seeleySlabExtension_map_eq L hT (fun s _ ↦ hL (σ s)) hp.1.1

end TauCeti.HalfSpaceExtension
