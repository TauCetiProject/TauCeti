/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator

import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Analysis.Calculus.DifferentialForm.CylinderHomotopy.FirstJet
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# The first jet of the homotopy operator over a stationary point

Let `S : M × [0, 1] → N` be a `C²` map between `C²` manifolds, stationary over a point `x₀`:
`S (x₀, t) = y₀` for all `t`. Let `η` be a continuous form on `N` vanishing at `y₀`. The homotopy
operator `h` of the cylinder (`TauCeti.homotopyOperator`) already gives a form `h (S^* η)` that
vanishes at `x₀` (`TauCeti.homotopyOperator_mpullback_apply_eq_zero`). This file shows that its
first jet vanishes there too: its chart expression at `x₀` has zero derivative at the chart point
of `x₀`, within the range of the model
(`TauCeti.hasFDerivWithinAt_inChartAt_homotopyOperator_mpullback_of_forall_eq`).

In the chart at `x₀` on a small convex neighbourhood `s` of the chart point, and the chart at `y₀`
on `N`, `h (S^* η)` is the flat cylinder homotopy operator of the pullback of the chart expression
of `η` along `T = φ_{y₀} ∘ S ∘ (φ_{x₀}⁻¹ × id)`, a `C²` map on `s × [0, 1]` stationary over the
chart point of `x₀`. The flat statement is
`TauCeti.hasFDerivWithinAt_cylinderHomotopy_pullback_of_forall_eq`. The neighbourhood `s` is chosen,
by compactness of `[0, 1]`, so that the whole track of every point over `s` stays in the chart
at `y₀`.

Moser's argument uses this: the time-one map of the Moser flow of a primitive with zero first jet
at a point has the identity as its differential there.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, §§6–7 (homotopy primitives and Moser's relative theorem).
-/

public section

noncomputable section

open Set Filter Metric
open scoped Manifold Topology

namespace TauCeti

variable {E H M E' H' N F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- A convex neighbourhood of the chart point of `x₀`, within the range of the model and inside
the chart target, with unique derivatives, which the inverse chart maps into a given
neighbourhood `O` of `x₀`. -/
private theorem exists_convex_uniqueDiffOn_mapsTo_extChartAt_symm (x₀ : M) {O : Set M}
    (hO : O ∈ 𝓝 x₀) :
    ∃ s : Set E, s ⊆ (extChartAt I x₀).target ∧ UniqueDiffOn ℝ s ∧ Convex ℝ s ∧
      s ∈ 𝓝[range I] extChartAt I x₀ x₀ ∧ extChartAt I x₀ x₀ ∈ s ∧
      MapsTo (extChartAt I x₀).symm s O := by
  obtain ⟨s₀, hs₀t, -, hs₀c, hs₀n, hz₀, hcl⟩ :=
    exists_convex_uniqueDiffOn_mem_nhdsWithin_extChartAt (I := I) x₀
  obtain ⟨r, hr, hrO⟩ :=
    Metric.mem_nhdsWithin_iff.1 ((map_extChartAt_symm_nhdsWithin_range (I := I) x₀).le hO)
  have hc : Convex ℝ (s₀ ∩ ball (extChartAt I x₀ x₀) r) := hs₀c.inter (convex_ball _ r)
  obtain ⟨z, hz, hzr⟩ := Metric.mem_closure_iff.1 hcl r hr
  refine ⟨s₀ ∩ ball _ r, inter_subset_left.trans hs₀t, uniqueDiffOn_convex hc ⟨z, ?_⟩, hc,
    inter_mem hs₀n (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)), ⟨hz₀, mem_ball_self hr⟩,
    fun y hy ↦ hrO ⟨hy.2, extChartAt_target_subset_range x₀ (hs₀t hy.1)⟩⟩
  rw [interior_inter, isOpen_ball.interior_eq]
  exact ⟨hz, by rwa [mem_ball, dist_comm]⟩

/-- The chart expression `φ_{y₀} ∘ S ∘ (φ_{x₀}⁻¹ × id)` of a `C^n` map `S : M × [0, 1] → N`, on the
flat cylinder over a subset of the chart target at `x₀` whose points have their tracks in the
chart at `y₀`, is `C^n`. -/
private theorem contDiffOn_extChartAt_comp_cylinderChart {n : WithTop ℕ∞} [IsManifold I n M]
    [IsManifold I' n N] {S : M × Icc (0 : ℝ) 1 → N} (hS : ContMDiff (I.prod (𝓡∂ 1)) I' n S)
    {x₀ : M} {y₀ : N} {s : Set E} (hs : s ⊆ (extChartAt I x₀).target)
    (hsS : ∀ p ∈ s ×ˢ Icc (0 : ℝ) 1, S (cylinderChart I x₀ p) ∈ (chartAt H' y₀).source) :
    ContDiffOn ℝ n (extChartAt I' y₀ ∘ S ∘ cylinderChart I x₀) (s ×ˢ Icc 0 1) :=
  contMDiffOn_iff_contDiffOn.1 <| (contMDiffOn_extChartAt (x := y₀)).comp
    (hS.comp_contMDiffOn (contMDiffOn_cylinderChart x₀ hs)) fun p hp ↦ hsS p hp

/-- On the flat cylinder over a subset of the chart target at `x₀` whose points have their tracks
in the chart at `y₀`, the pullback of `S^* η` is the pullback of the chart expression of `η` at
`y₀` along the chart expression `T = φ_{y₀} ∘ S ∘ (φ_{x₀}⁻¹ × id)` of `S`. -/
private theorem mpullbackWithin_cylinderChart_mpullback_eq [IsManifold I 1 M] [IsManifold I' 1 N]
    {S : M × Icc (0 : ℝ) 1 → N} (hS : ContMDiff (I.prod (𝓡∂ 1)) I' 1 S) {x₀ : M} {y₀ : N}
    {s : Set E} (hs : s ⊆ (extChartAt I x₀).target) (hsu : UniqueDiffOn ℝ s)
    (hsS : ∀ p ∈ s ×ˢ Icc (0 : ℝ) 1, S (cylinderChart I x₀ p) ∈ (chartAt H' y₀).source)
    (η : RoughForm I' N F (k + 1)) {p : E × ℝ} (hp : p ∈ s ×ˢ Icc (0 : ℝ) 1) :
    mpullbackWithin 𝓘(ℝ, E × ℝ) (I.prod (𝓡∂ 1)) (cylinderChart I x₀) (s ×ˢ Icc 0 1)
      (mpullback (I.prod (𝓡∂ 1)) I' S η) p =
      (η.inChartAt y₀ ((extChartAt I' y₀ ∘ S ∘ cylinderChart I x₀) p)).compContinuousLinearMap
        (fderivWithin ℝ (extChartAt I' y₀ ∘ S ∘ cylinderChart I x₀) (s ×ˢ Icc 0 1) p) := by
  have hsS' (q : E × ℝ) (hq : q ∈ s ×ˢ Icc (0 : ℝ) 1) :
      S (cylinderChart I x₀ q) ∈ (extChartAt I' y₀).source := by
    rw [extChartAt_source]; exact hsS q hq
  have hu : UniqueDiffWithinAt ℝ (s ×ˢ Icc (0 : ℝ) 1) p := hsu.prod uniqueDiffOn_Icc_zero_one _ hp
  have hT : MapsTo (extChartAt I' y₀ ∘ S ∘ cylinderChart I x₀) (s ×ˢ Icc 0 1) (range I') :=
    fun q hq ↦ extChartAt_target_subset_range y₀ ((extChartAt I' y₀).map_source (hsS' q hq))
  have hcomp : EqOn (S ∘ cylinderChart I x₀)
      ((extChartAt I' y₀).symm ∘ (extChartAt I' y₀ ∘ S ∘ cylinderChart I x₀)) (s ×ˢ Icc 0 1) :=
    fun q hq ↦ ((extChartAt I' y₀).left_inv (hsS' q hq)).symm
  have hTd := (contDiffOn_extChartAt_comp_cylinderChart (n := 1) hS hs hsS).differentiableOn
    one_ne_zero p hp
  rw [← mpullbackWithin_univ, ← mpullbackWithin_comp_at
    ((contMDiffOn_cylinderChart (n := 1) x₀ hs p hp).mdifferentiableWithinAt one_ne_zero)
    ((hS.contMDiffAt.mdifferentiableAt one_ne_zero).mdifferentiableWithinAt) (mapsTo_univ _ _)
    hu.uniqueMDiffWithinAt, mpullbackWithin_congr hcomp hp,
    mpullbackWithin_comp_apply_of_hasFDerivWithinAt hTd.hasFDerivWithinAt
      (mdifferentiableWithinAt_extChartAt_symm ((extChartAt I' y₀).map_source (hsS' p hp))) hT hu
      η]
  congr 1
  ext v
  exact (mpullbackWithin_apply _ _ η _ v).trans (RoughForm.inChartAt_apply η y₀ _ v).symm

/-- **The homotopy primitive has zero first jet over a stationary point.** Let
`S : M × [0, 1] → N` be a `C²` map between `C²` manifolds with `S (x₀, t) = y₀` for every `t`, and
let `η` be a continuous form on `N` with `η y₀ = 0`. Then the chart expression at `x₀` of the
homotopy operator of `S^* η` has zero derivative at the chart point of `x₀`, within the range of
the model. -/
theorem hasFDerivWithinAt_inChartAt_homotopyOperator_mpullback_of_forall_eq
    [IsManifold I 2 M] [IsManifold I' 2 N] {S : M × Icc (0 : ℝ) 1 → N}
    (hS : ContMDiff (I.prod (𝓡∂ 1)) I' 2 S) {x₀ : M} {y₀ : N} (hx₀ : ∀ t, S (x₀, t) = y₀)
    {η : RoughForm I' N F (k + 1)} (hη : IsSmoothForm I' 0 η) (hη₀ : η y₀ = 0) :
    HasFDerivWithinAt ((homotopyOperator (mpullback (I.prod (𝓡∂ 1)) I' S η)).inChartAt x₀)
      (0 : E →L[ℝ] E [⋀^Fin k]→L[ℝ] F) (range I) (extChartAt I x₀ x₀) := by
  -- By compactness of `[0, 1]`, the tracks of the points near `x₀` stay in the chart at `y₀`.
  have hO : {x : M | ∀ t, S (x, t) ∈ (chartAt H' y₀).source} ∈ 𝓝 x₀ :=
    (isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun x t ↦ S (x, t) ∈ (chartAt H' y₀).source) fun t _ ↦
        hS.continuous.continuousAt.preimage_mem_nhds <| (chartAt H' y₀).open_source.mem_nhds <| by
          rw [hx₀]; exact mem_chart_source H' y₀).mono fun x hx t ↦ hx t (mem_univ t)
  obtain ⟨s, hst, hsu, hsc, hsn, hz₀, hsO⟩ :=
    exists_convex_uniqueDiffOn_mapsTo_extChartAt_symm (I := I) x₀ hO
  have hsS (p : E × ℝ) (hp : p ∈ s ×ˢ Icc (0 : ℝ) 1) :
      S (cylinderChart I x₀ p) ∈ (chartAt H' y₀).source := by
    rw [cylinderChart_apply]; exact hsO hp.1 _
  have hflat := hasFDerivWithinAt_cylinderHomotopy_pullback_of_forall_eq
    (contDiffOn_extChartAt_comp_cylinderChart hS hst hsS) hsc
    (hsu.prod uniqueDiffOn_Icc_zero_one) hz₀ (w₀ := extChartAt I' y₀ y₀)
    (fun t _ ↦ by simp [hx₀])
    (hη.contDiffWithinAt_inChartAt_self y₀).continuousWithinAt
    (fun p hp ↦ extChartAt_target_subset_range y₀
      ((extChartAt I' y₀).map_source (by rw [extChartAt_source]; exact hsS p hp)))
    (by rw [RoughForm.inChartAt_extChartAt_self]; exact hη₀)
  refine (hflat.congr' (fun y hy ↦ ?_) hz₀).mono_of_mem_nhdsWithin hsn
  rw [inChartAt_homotopyOperator x₀ hst hsu _ hy]
  exact cylinderHomotopy_congr fun t ht ↦
    mpullbackWithin_cylinderChart_mpullback_eq (hS.of_le one_le_two) hst hsu hsS η ⟨hy, ht⟩

end TauCeti
