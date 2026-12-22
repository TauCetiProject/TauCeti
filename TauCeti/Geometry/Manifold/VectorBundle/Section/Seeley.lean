/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.ContMDiff.Seeley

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
  exact L.map_seeleySlabExtension hT (fun s _ ↦ hL (σ s)) hp.1.1

end TauCeti.HalfSpaceExtension
