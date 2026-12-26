/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Harmonic.Pullback

/-!
# Invariance of subharmonicity under a holomorphic change of variables

Let `u` be subharmonic on a set `V ⊆ ℂ`, and let `m` be holomorphic and injective on an open set
`U ⊆ ℂ` with `m '' U ⊆ V`. Then `u ∘ m` is subharmonic on `U`
(`TauCeti.SubharmonicOn.comp_analyticOnNhd_of_injOn`).

The proof reads subharmonicity through the comparison characterization
`TauCeti.subharmonicOn_iff_continuousOn_and_forall_le_of_le_sphere`: when a ball has its closed
ball inside the domain of the injective holomorphic map `m`, `m` maps the ball to a bounded open
set and the boundary sphere to the frontier of its image, and harmonic majorants pull back along
the inverse map `Function.invFunOn m U`, which is holomorphic on `m '' U` by
`DifferentiableOn.invFunOn`.

The comparison characterization itself, and the local constancy of subharmonic functions at a
local maximum, belong to the general theory in
`TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic` and
`TauCeti.Analysis.InnerProductSpace.Harmonic.MinimumPrinciple`.

## Main declarations

* `TauCeti.SubharmonicOn.comp_analyticOnNhd_of_injOn`: subharmonicity on `ℂ` is preserved by
  composition with an injective holomorphic map.

## References

* L. C. Evans, *Partial Differential Equations*, Section 2.2.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 2.8.
-/

public section

noncomputable section

open InnerProductSpace Metric Set Filter Topology

open scoped Real

namespace TauCeti

/-! ### Invariance under a holomorphic change of variables -/

/-- The geometry of the image of a coordinate ball under an injective holomorphic map: the image is
open and bounded, its frontier and closure are the images of the frontier and closure of the ball,
it lies in the target set, and the inverse `Function.invFunOn m U` maps it and its closure back to
the ball and the closed ball. Also records that the ball lies in `U` and that the closure of the
ball is the closed ball. -/
private theorem image_ball_properties {m : ℂ → ℂ} {U V : Set ℂ}
    (hm : AnalyticOnNhd ℂ m U) (hmaps : MapsTo m U V) (hinj : InjOn m U)
    {x : ℂ} {r : ℝ} (hr : 0 < r) (hrU : closedBall x r ⊆ U) :
    ball x r ⊆ U ∧ closure (ball x r) = closedBall x r ∧
      IsOpen (m '' ball x r) ∧ Bornology.IsBounded (m '' ball x r) ∧
      frontier (m '' ball x r) = m '' sphere x r ∧
      m '' closure (ball x r) = closure (m '' ball x r) ∧
      closure (m '' ball x r) ⊆ V ∧
      Function.invFunOn m U '' (m '' ball x r) = ball x r ∧
      MapsTo (Function.invFunOn m U) (closure (m '' ball x r)) (closedBall x r) := by
  have hBU : ball x r ⊆ U := Metric.ball_subset_closedBall.trans hrU
  have hclB : closure (ball x r) = closedBall x r := closure_ball x hr.ne'
  have hm_diff : DifferentiableOn ℂ m (ball x r) := hm.differentiableOn.mono hBU
  have hm_inj : InjOn m (ball x r) := hinj.mono hBU
  have hm_cont_cl : ContinuousOn m (closure (ball x r)) := by
    rw [hclB]
    exact hm.continuousOn.mono hrU
  have hΩ_open : IsOpen (m '' ball x r) :=
    isOpen_image_of_differentiableOn_of_injOn isOpen_ball hm_diff hm_inj
  have hΩ_frontier : frontier (m '' ball x r) = m '' sphere x r := by
    have h := (image_frontier_eq_frontier_image isOpen_ball Metric.isBounded_ball hm_diff hm_inj
      hm_cont_cl (fun _ _ => rfl)).symm
    rwa [frontier_ball x hr.ne'] at h
  have hΩ_bounded : Bornology.IsBounded (m '' ball x r) := by
    have hcomp : IsCompact (m '' closedBall x r) :=
      (isCompact_closedBall x r).image_of_continuousOn (hm.continuousOn.mono hrU)
    exact hcomp.isBounded.subset (image_mono ball_subset_closedBall)
  have hclΩ : m '' closure (ball x r) = closure (m '' ball x r) :=
    image_closure_eq_closure_image Metric.isBounded_ball hm_cont_cl (fun _ _ => rfl)
  have hΩ_cl_subV : closure (m '' ball x r) ⊆ V := by
    rw [← hclΩ, hclB]
    exact (hmaps.mono_left hrU).image_subset
  have hψ_image : Function.invFunOn m U '' (m '' ball x r) = ball x r :=
    hinj.leftInvOn_invFunOn.image_image' hBU
  have hψ_maps_cl : MapsTo (Function.invFunOn m U) (closure (m '' ball x r))
      (closedBall x r) := by
    rw [← hclΩ, hclB]
    exact (hinj.leftInvOn_invFunOn.mono hrU).mapsTo (surjOn_image m (closedBall x r))
  exact ⟨hBU, hclB, hΩ_open, hΩ_bounded, hΩ_frontier, hclΩ, hΩ_cl_subV, hψ_image,
    hψ_maps_cl⟩

/-- **Invariance of subharmonicity under an injective holomorphic change of variables.** Let `U`
be open, let `m` be holomorphic and injective on `U` with `m '' U ⊆ V`, and let `u` be subharmonic
on `V`. Then `u ∘ m` is subharmonic on `U`. No inverse of `m` needs to be supplied: the inverse
`Function.invFunOn m U` is holomorphic on `m '' U` automatically. -/
theorem SubharmonicOn.comp_analyticOnNhd_of_injOn {u : ℂ → ℝ} {m : ℂ → ℂ} {U V : Set ℂ}
    (hU : IsOpen U) (hu : SubharmonicOn u V)
    (hm : AnalyticOnNhd ℂ m U) (hinj : InjOn m U) (hmaps : MapsTo m U V) :
    SubharmonicOn (u ∘ m) U := by
  have hcont : ContinuousOn (u ∘ m) U := hu.continuousOn.comp hm.continuousOn hmaps
  rw [subharmonicOn_iff_continuousOn_and_forall_le_of_le_sphere hU]
  refine ⟨hcont, fun x _ r hr hrU h hh hhc hle => ?_⟩
  obtain ⟨hBU, hclB, hΩ_open, hΩ_bounded, hΩ_frontier, hclΩ, hΩ_cl_subV, hψ_image,
    hψ_maps_cl⟩ := image_ball_properties hm hmaps hinj hr hrU
  have hΩ_subV : m '' ball x r ⊆ V := (hmaps.mono_left hBU).image_subset
  have hΩ_subU : m '' ball x r ⊆ m '' U := image_mono hBU
  have hΩ_cl_subU : closure (m '' ball x r) ⊆ m '' U := by
    rw [← hclΩ, hclB]
    exact image_mono hrU
  have hψ_ana : AnalyticOnNhd ℂ (Function.invFunOn m U) (m '' U) :=
    (show DifferentiableOn ℂ (Function.invFunOn m U) (m '' U) from
      DifferentiableOn.invFunOn hm.differentiableOn hU hinj).analyticOnNhd
      (isOpen_image_of_differentiableOn_of_injOn hU hm.differentiableOn hinj)
  have hψ_cont_cl : ContinuousOn (Function.invFunOn m U) (closure (m '' ball x r)) :=
    hψ_ana.continuousOn.mono hΩ_cl_subU
  -- Pull the harmonic majorant back along the inverse map.
  have hH_harm : InnerProductSpace.HarmonicOnNhd (h ∘ Function.invFunOn m U)
      (m '' ball x r) := by
    have h' := InnerProductSpace.HarmonicOnNhd.comp_analyticOnNhd (f := h)
      (m := Function.invFunOn m U) (U := m '' ball x r)
      (by rw [hψ_image]; exact hh) (hψ_ana.mono hΩ_subU)
    simpa only [Function.comp_def] using h'
  have hH_cont_cl : ContinuousOn (h ∘ Function.invFunOn m U)
      (closure (m '' ball x r)) :=
    hhc.comp hψ_cont_cl hψ_maps_cl
  -- Compare `u` with the pulled-back majorant on the image ball.
  have hle_frontier :
      ∀ w ∈ frontier (m '' ball x r), u w ≤ (h ∘ Function.invFunOn m U) w := by
    intro w hw
    rw [hΩ_frontier] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    have hz_cl : z ∈ closedBall x r := sphere_subset_closedBall hz
    calc u (m z) ≤ h z := hle z hz
      _ = (h ∘ Function.invFunOn m U) (m z) := by
        rw [Function.comp_apply,
          show Function.invFunOn m U (m z) = z from hinj.leftInvOn_invFunOn (hrU hz_cl)]
  have hle_closure :
      ∀ w ∈ closure (m '' ball x r), u w ≤ (h ∘ Function.invFunOn m U) w :=
    (hu.mono hΩ_subV).le_of_le_frontier hΩ_open hΩ_bounded
      (hu.continuousOn.mono hΩ_cl_subV) hH_harm hH_cont_cl hle_frontier
  -- Pull the comparison back to the closed ball.
  intro y hy
  have hmy : m y ∈ closure (m '' ball x r) := by
    rw [← hclΩ]
    exact ⟨y, by rwa [hclB], rfl⟩
  have hbound := hle_closure (m y) hmy
  simpa only [Function.comp_apply,
    show Function.invFunOn m U (m y) = y from hinj.leftInvOn_invFunOn (hrU hy)] using hbound

end TauCeti
