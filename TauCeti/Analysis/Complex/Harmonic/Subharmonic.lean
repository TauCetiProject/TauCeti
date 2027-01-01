/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.Complex.Conformal.Laplacian
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic

/-!
# Subharmonic functions under holomorphic changes of variable

A continuous subharmonic function of one complex variable, read in a new holomorphic coordinate,
is again subharmonic. This is what makes subharmonicity, like harmonicity, a notion on Riemann
surfaces: there the coordinate changes are the transition maps between charts, homeomorphisms
between open subsets of `ℂ` with holomorphic inverses.

The proof goes through the comparison principle. A continuous function is subharmonic exactly
when it lies below its harmonic majorants on small spheres
(`TauCeti.subharmonicOn_of_frequently_forall_le` and `TauCeti.SubharmonicOn.le_of_le_sphere`).
If `T` is a change of coordinates and `k` is harmonic on a ball `B` with `u ∘ T ≤ k` on its
boundary sphere, then `k ∘ T⁻¹` is harmonic on the bounded open set `T '' B`, because harmonic
functions pull back to harmonic functions under holomorphic maps
(`InnerProductSpace.HarmonicAt.comp_analyticAt`), and `u ≤ k ∘ T⁻¹` on its frontier
`T '' ∂B`. The comparison principle on `T '' B` (`TauCeti.SubharmonicOn.le_of_le_frontier`)
gives `u ∘ T ≤ k` on `B`.

## Main results

* `TauCeti.SubharmonicOn.comp_openPartialHomeomorph`: if `u` is subharmonic on the open set `U`
  and `T` is an open partial homeomorphism of `ℂ` with holomorphic inverse, then `u ∘ T` is
  subharmonic on `T.source ∩ T ⁻¹' U`.

## References

* L. V. Ahlfors, *Complex Analysis*, third edition, Chapter 6, Section 3.2 (subharmonic functions
  defined by the comparison principle).
-/

public section

open InnerProductSpace Metric Set Filter Topology

namespace TauCeti

/-- **Subharmonicity is invariant under holomorphic changes of variable.** If `u` is subharmonic on
the open set `U` and `T` is an open partial homeomorphism of `ℂ` whose inverse is holomorphic on
`T.target`, then `u ∘ T` is subharmonic on `T.source ∩ T ⁻¹' U`. -/
theorem SubharmonicOn.comp_openPartialHomeomorph {u : ℂ → ℝ} {U : Set ℂ}
    (hu : SubharmonicOn u U) (hU : IsOpen U) (T : OpenPartialHomeomorph ℂ ℂ)
    (hT : AnalyticOnNhd ℂ T.symm T.target) : SubharmonicOn (u ∘ T) (T.source ∩ T ⁻¹' U) := by
  have hV : IsOpen (T.source ∩ T ⁻¹' U) := T.isOpen_inter_preimage hU
  refine subharmonicOn_of_frequently_forall_le
    (hu.continuousOn.comp (T.continuousOn.mono inter_subset_left) fun _ hx ↦ hx.2) hV
    fun x hx ↦ ?_
  obtain ⟨ε, hε, hεV⟩ := nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hx)
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr k hk hkc hle
  have hrV : closedBall x r ⊆ T.source ∩ T ⁻¹' U :=
    (closedBall_subset_closedBall hr.2.le).trans hεV
  have hrT : closedBall x r ⊆ T.source := hrV.trans inter_subset_left
  -- The image `W` of the open ball is a bounded open set whose closure lies in the image of the
  -- closed ball, and whose frontier lies in the image of the sphere.
  set W := T '' ball x r
  have hWo : IsOpen W :=
    T.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hrT)
  have hK : IsCompact (T '' closedBall x r) :=
    (isCompact_closedBall x r).image_of_continuousOn (T.continuousOn.mono hrT)
  have hWK : closure W ⊆ T '' closedBall x r :=
    closure_minimal (image_mono ball_subset_closedBall) hK.isClosed
  have hKU : T '' closedBall x r ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hrV hz).2
  have hfr : ∀ y ∈ frontier W, ∃ z ∈ sphere x r, T z = y := by
    intro y hy
    rw [hWo.frontier_eq] at hy
    obtain ⟨z, hz, rfl⟩ := hWK hy.1
    refine ⟨z, ?_, rfl⟩
    rw [← closedBall_sdiff_ball]
    exact ⟨hz, fun hzb ↦ hy.2 (mem_image_of_mem T hzb)⟩
  -- The harmonic function `k` read in the original coordinate.
  have hg : HarmonicOnNhd (k ∘ T.symm) W := by
    rintro _ ⟨z, hz, rfl⟩
    have hzT := hrT (ball_subset_closedBall hz)
    refine HarmonicAt.comp_analyticAt ?_ (hT _ (T.map_source hzT))
    rw [T.left_inv hzT]
    exact hk z hz
  have hgc : ContinuousOn (k ∘ T.symm) (closure W) := by
    refine hkc.comp (T.continuousOn_symm.mono fun y hy ↦ ?_) fun y hy ↦ ?_ <;>
      obtain ⟨z, hz, rfl⟩ := hWK hy
    · exact T.map_source (hrT hz)
    · rwa [T.left_inv (hrT hz)]
  have hcomp := (hu.mono ((image_mono ball_subset_closedBall).trans hKU)).le_of_le_frontier hWo
    (hK.isBounded.subset (image_mono ball_subset_closedBall)) (hu.continuousOn.mono (hWK.trans hKU))
    hg hgc fun y hy ↦ by
      obtain ⟨z, hz, rfl⟩ := hfr y hy
      simpa [T.left_inv (hrT (sphere_subset_closedBall hz))] using hle z hz
  have hxT : x ∈ T.source := hrT (mem_closedBall_self hr.1.le)
  simpa [T.left_inv hxT] using
    hcomp (T x) (subset_closure (mem_image_of_mem T (mem_ball_self hr.1)))

end TauCeti
