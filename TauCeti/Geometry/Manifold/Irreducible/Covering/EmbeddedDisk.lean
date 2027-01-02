/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.InvarianceOfDomain
public import TauCeti.AlgebraicTopology.Disk

/-!
# Ambient interior and frontier of an embedded three-disk

Invariance of domain identifies the ambient interior with the open unit ball.
The ambient frontier is the exact standard disk boundary, and the image is
the closure of its interior.
-/

public section

universe u

section

open Set Topology Metric
open scoped Manifold

namespace Topology

variable {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Interior points of a disk embedded in a boundaryless three-manifold are exactly its
open unit-ball points. -/
theorem IsEmbedding.topCatDisk_mem_interior_iff
    {g : (TopCat.disk 3 : TopCat.{u}) → N} (hg : IsEmbedding g)
    (x : (TopCat.disk 3 : TopCat.{u})) :
    g x ∈ interior (range g) ↔ ‖x.down.val‖ < 1 := by
  let e : range g ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    hg.toHomeomorph.symm.trans Homeomorph.ulift
  have h := e.dist_apply_lt_iff_mem_interior
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) one_ne_zero rfl (hg.toHomeomorph x)
  have he : e (hg.toHomeomorph x) = x.down := by
    change Homeomorph.ulift (hg.toHomeomorph.symm (hg.toHomeomorph x)) = x.down
    rw [hg.toHomeomorph.symm_apply_apply]
    rfl
  rw [he] at h
  simpa only [IsEmbedding.toHomeomorph_apply_coe, dist_zero_right] using h.symm

/-- Boundary points of an embedded standard disk are its unit-sphere points. -/
theorem IsEmbedding.topCatDisk_mem_frontier_iff
    {g : (TopCat.disk 3 : TopCat.{u}) → N} (hg : IsEmbedding g)
    (x : (TopCat.disk 3 : TopCat.{u})) :
    g x ∈ frontier (range g) ↔ ‖x.down.val‖ = 1 := by
  let e : range g ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    hg.toHomeomorph.symm.trans Homeomorph.ulift
  have h := e.dist_apply_eq_iff_mem_frontier
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) one_ne_zero rfl (hg.toHomeomorph x)
  have he : e (hg.toHomeomorph x) = x.down := by
    change Homeomorph.ulift (hg.toHomeomorph.symm (hg.toHomeomorph x)) = x.down
    rw [hg.toHomeomorph.symm_apply_apply]
    rfl
  rw [he] at h
  simpa only [IsEmbedding.toHomeomorph_apply_coe, dist_zero_right] using h.symm

/-- The ambient frontier of a closed embedded disk is precisely its supplied standard boundary. -/
theorem IsClosedEmbedding.frontier_range_topCatDisk
    {g : (TopCat.disk 3 : TopCat.{u}) → N} (hg : IsClosedEmbedding g) :
    frontier (range g) = range (g ∘ (TopCat.diskBoundaryInclusion 3).hom) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := hg.isClosed_range.closure_subset (frontier_subset_closure hy)
    have hx := (hg.isEmbedding.topCatDisk_mem_frontier_iff x).mp hy
    let s : (TopCat.sphere 2 : TopCat.{u}) :=
      ULift.up ⟨x.down.val, mem_sphere_zero_iff_norm.mpr hx⟩
    refine ⟨s, ?_⟩
    apply congrArg g
    exact ULift.ext (Subtype.ext rfl)
  · rintro ⟨s, rfl⟩
    apply (hg.isEmbedding.topCatDisk_mem_frontier_iff _).mpr
    exact TauCeti.TopCat.norm_diskBoundaryInclusion s

/-- Invariance of domain makes the restriction of an embedded disk to its open ball open. -/
theorem IsEmbedding.isOpenEmbedding_topCatDisk_openBall
    {g : (TopCat.disk 3 : TopCat.{u}) → N} (hg : IsEmbedding g) :
    IsOpenEmbedding (fun x : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      g (ULift.up ⟨x.val, ball_subset_closedBall x.property⟩)) := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3))
      (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (Homeomorph.unitBall : EuclideanSpace ℝ (Fin 3) ≃ₜ
      ball (0 : EuclideanSpace ℝ (Fin 3)) 1).chartedSpace
  let inclusion : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun x => ⟨x.val, ball_subset_closedBall x.property⟩
  let diskHomeomorph : (TopCat.disk 3 : TopCat.{u}) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := Homeomorph.ulift
  have hinc : Continuous inclusion := continuous_subtypeVal.subtype_mk _
  have hc : Continuous (g ∘ diskHomeomorph.symm ∘ inclusion) :=
    hg.continuous.comp (diskHomeomorph.symm.continuous.comp hinc)
  have hi : Function.Injective (g ∘ diskHomeomorph.symm ∘ inclusion) := by
    intro a b hab
    have hab' : inclusion a = inclusion b :=
      diskHomeomorph.symm.injective (hg.injective hab)
    apply Subtype.ext
    exact congrArg (fun z : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 => z.val) hab'
  change IsOpenEmbedding (g ∘ diskHomeomorph.symm ∘ inclusion)
  exact hc.isOpenEmbedding_of_injective (E := EuclideanSpace ℝ (Fin 3))
    (F := EuclideanSpace ℝ (Fin 3)) hi rfl

/-- The open-ball restriction has exactly the ambient interior as its image. -/
theorem IsEmbedding.range_topCatDisk_openBall
    {g : (TopCat.disk 3 : TopCat.{u}) → N} (hg : IsEmbedding g) :
    range (fun x : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      g (ULift.up ⟨x.val, ball_subset_closedBall x.property⟩)) = interior (range g) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    apply (hg.topCatDisk_mem_interior_iff _).mpr
    exact mem_ball_zero_iff.mp x.property
  · intro hy
    obtain ⟨x, rfl⟩ := interior_subset hy
    have hx := (hg.topCatDisk_mem_interior_iff x).mp hy
    refine ⟨⟨x.down.val, mem_ball_zero_iff.mpr hx⟩, ?_⟩
    apply congrArg g
    exact ULift.ext (Subtype.ext rfl)

end Topology

end

section

open Set Topology Metric

private theorem closedBall_dense_openBall :
    closure {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      x.val ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1} = univ := by
  let S : Set (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    {x | x.val ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1}
  have hi : Subtype.val '' S = ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, ball_subset_closedBall hx⟩, hx, rfl⟩
  change closure S = univ
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, hi,
    closure_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero]
  ext x
  simp only [mem_preimage, mem_univ, iff_true]
  exact x.property

/-- The image of an embedded standard disk is the closure of its ambient interior. -/
theorem Topology.IsClosedEmbedding.closure_interior_range_topCatDisk
    {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {g : (TopCat.disk 3 : TopCat.{u}) → N} (hg : IsClosedEmbedding g) :
    closure (interior (range g)) = range g := by
  apply (closure_minimal interior_subset hg.isClosed_range).antisymm
  let d : (TopCat.disk 3 : TopCat.{u}) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := Homeomorph.ulift
  let e := g ∘ d.symm
  have hc : Continuous e := hg.continuous.comp d.symm.continuous
  let S : Set (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    {x | x.val ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1}
  have hsub : e '' S ⊆ interior (range g) := by
    rintro y ⟨x, hx, rfl⟩
    apply (hg.isEmbedding.topCatDisk_mem_interior_iff _).mpr
    exact mem_ball_zero_iff.mp hx
  rintro y ⟨x, rfl⟩
  have hx : d x ∈ closure S := by
    rw [show closure S = univ from closedBall_dense_openBall]
    exact mem_univ _
  have hy : g x ∈ e '' closure S := ⟨d x, hx, by simp [e]⟩
  exact closure_mono hsub (image_closure_subset_closure_image hc hy)

end
