/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.Conformal.Laplacian
import TauCeti.Analysis.InnerProductSpace.Harmonic.RemovableSingularity
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
import TauCeti.Topology.OpenPartialHomeomorph.Basic

/-!
# Subharmonic functions composed with holomorphic maps

A continuous subharmonic function of one complex variable composed with a holomorphic map is again
subharmonic. In particular subharmonicity, like harmonicity, is invariant under holomorphic changes
of variable, which makes it a notion on Riemann surfaces: there the coordinate changes are the
transition maps between charts.

Near a point where the derivative of the map does not vanish, the map is a change of coordinates
`T` with holomorphic inverse, by the inverse function theorem, and the proof goes through the
comparison principle. A continuous function is subharmonic exactly when it lies below its harmonic
majorants on small spheres (`TauCeti.subharmonicOn_of_frequently_forall_le` and
`TauCeti.SubharmonicOn.le_of_le_sphere`). If `k` is harmonic on a ball `B` with `u ∘ T ≤ k` on its
boundary sphere, then `k ∘ T⁻¹` is harmonic on the bounded open set `T '' B`, because harmonic
functions pull back to harmonic functions under holomorphic maps
(`InnerProductSpace.HarmonicAt.comp_analyticAt`), and `u ≤ k ∘ T⁻¹` on its frontier
`T '' ∂B`. The comparison principle on `T '' B` (`TauCeti.SubharmonicOn.le_of_le_frontier`)
gives `u ∘ T ≤ k` on `B`.

The zeros of the derivative of a holomorphic map that is not locally constant are isolated, and an
isolated point is removable for continuous subharmonic functions in the plane
(`TauCeti.SubharmonicOn.of_sdiff_singleton`).

## Main results

* `TauCeti.SubharmonicOn.comp_analyticOnNhd`: if `u` is subharmonic on the open set `U` and `m` is
  holomorphic on a neighbourhood of `V` and maps `V` to `U`, then `u ∘ m` is subharmonic on `V`.

## References

* L. V. Ahlfors, *Complex Analysis*, third edition, Chapter 6, Section 3.2 (subharmonic functions
  defined by the comparison principle).
-/

public section

open InnerProductSpace Metric Set Filter Topology

namespace TauCeti

/-- The case of a change of variables: if `u` is subharmonic on the open set `U` and `T` is an open
partial homeomorphism of `ℂ` whose inverse is holomorphic on `T.target`, then `u ∘ T` is
subharmonic on `T.source ∩ T ⁻¹' U`. -/
private theorem SubharmonicOn.comp_openPartialHomeomorph {u : ℂ → ℝ} {U : Set ℂ}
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
  -- closed ball, and whose frontier is the image of the sphere.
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
  have hfr : frontier W = T '' sphere x r := by
    have hcl : closure (ball x r) ⊆ T.source := by rwa [closure_ball x hr.1.ne']
    rw [T.frontier_image_of_closure_subset hcl
      (hWK.trans (image_subset_iff.2 fun z hz ↦ T.map_source (hrT hz))), frontier_ball x hr.1.ne']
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
      obtain ⟨z, hz, rfl⟩ := hfr ▸ hy
      simpa [T.left_inv (hrT (sphere_subset_closedBall hz))] using hle z hz
  have hxT : x ∈ T.source := hrT (mem_closedBall_self hr.1.le)
  simpa [T.left_inv hxT] using
    hcomp (T x) (subset_closure (mem_image_of_mem T (mem_ball_self hr.1)))

/-- **Subharmonic functions pull back under holomorphic maps.** If `u` is subharmonic on the open
set `U`, and `m` is holomorphic on a neighbourhood of `V` and maps `V` to `U`, then `u ∘ m` is
subharmonic on `V`. The map `m` may have critical points, and may be constant. -/
theorem SubharmonicOn.comp_analyticOnNhd {u : ℂ → ℝ} {m : ℂ → ℂ} {U V : Set ℂ}
    (hu : SubharmonicOn u U) (hU : IsOpen U) (hm : AnalyticOnNhd ℂ m V) (hmV : MapsTo m V U) :
    SubharmonicOn (u ∘ m) V := by
  -- It suffices to work on the open set `W ⊇ V` where `m` is holomorphic with values in `U`.
  set W := {z | AnalyticAt ℂ m z} ∩ m ⁻¹' U
  have hmW : ContinuousOn m {z | AnalyticAt ℂ m z} := fun z hz ↦ hz.continuousAt.continuousWithinAt
  have hW : IsOpen W := hmW.isOpen_inter_preimage (isOpen_analyticAt ℂ m) hU
  suffices h : SubharmonicOn (u ∘ m) W from h.mono fun z hz ↦ ⟨hm z hz, hmV hz⟩
  refine subharmonicOn_of_locally_subharmonicOn fun z hz ↦ ?_
  rcases hz.1.deriv.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · -- If the derivative vanishes near `z`, then `m` is constant on a ball about `z`.
    obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 (inter_mem (hW.mem_nhds hz) h0)
    have hconst : EqOn (u ∘ m) (fun _ ↦ u (m z)) (ball z r) := fun y hy ↦ congrArg u <|
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z r).isPreconnected
        (fun x hx ↦ (hrW hx).1.1.differentiableAt.differentiableWithinAt) (fun x hx ↦ (hrW hx).2)
        hy (mem_ball_self hr)
    exact ⟨ball z r, isOpen_ball, mem_ball_self hr,
      (((harmonicOnNhd_const _).subharmonicOn.congr isOpen_ball hconst).mono inter_subset_right)⟩
  · -- Otherwise `z` is the only possible critical point of `m` in a ball about `z`.
    obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1
      (inter_mem (hW.mem_nhds hz) (eventually_nhdsWithin_iff.1 h0))
    refine ⟨ball z r, isOpen_ball, mem_ball_self hr, SubharmonicOn.mono ?_ inter_subset_right⟩
    refine SubharmonicOn.of_sdiff_singleton (a := z) Complex.finrank_real_complex.ge isOpen_ball
      (subharmonicOn_of_locally_subharmonicOn fun y hy ↦ ?_)
      ((hu.continuousOn.continuousAt (hU.mem_nhds hz.2)).comp
        hz.1.continuousAt).continuousWithinAt
    -- Away from `z`, the map `m` is locally a change of variables.
    have hy' := hrW hy.1
    obtain ⟨T, hT, hyT, -, -, hTs⟩ := hy'.1.1.exists_openPartialHomeomorph
      (hy'.1.1.hasStrictDerivAt.hasStrictFDerivAt_equiv (hy'.2 hy.2)).hasFDerivAt.fderiv univ_mem
    refine ⟨T.source, T.open_source, hyT, ?_⟩
    rw [← hT]
    exact (hu.comp_openPartialHomeomorph hU T hTs).mono fun w hw ↦
      ⟨hw.2, by simpa only [hT] using (hrW hw.1.1).1.2⟩

end TauCeti
