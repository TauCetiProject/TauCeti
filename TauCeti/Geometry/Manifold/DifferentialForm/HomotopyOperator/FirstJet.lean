/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator

import TauCeti.Analysis.Calculus.DifferentialForm.CylinderHomotopy.FirstJet

/-!
# The first jet of the homotopy operator over a stationary point

Let `S : M × [0, 1] → N` be a `C²` map between `C²` manifolds, stationary over a point `x₀`:
`S (x₀, t) = y₀` for all `t`. Let `η` be a form on `N` vanishing at `y₀` and continuous there. The
homotopy operator `h` of the cylinder (`TauCeti.homotopyOperator`) applied to the pullback `S^* η`
already vanishes at `x₀` (`TauCeti.homotopyOperator_mpullback_apply_eq_zero`). This file shows that
its first jet vanishes there too: its chart expression at `x₀` has zero derivative at the chart
point of `x₀`, within the range of the model
(`TauCeti.hasFDerivWithinAt_inChartAt_homotopyOperator_mpullback_of_forall_eq`).

In the chart at `x₀` on a small convex neighbourhood `s` of the chart point, and the chart at `y₀`
on `N`, `h (S^* η)` is the flat cylinder homotopy operator of the pullback of the chart expression
of `η` along `T = φ_{y₀} ∘ S ∘ (φ_{x₀}⁻¹ × id)`
(`TauCeti.mpullbackWithin_cylinderChart_mpullback_eq`), a `C²` map on `s × [0, 1]` stationary over
the chart point of `x₀`. The flat statement is
`TauCeti.hasFDerivWithinAt_cylinderHomotopy_pullback_of_forall_eq`. The neighbourhood `s` is chosen,
by compactness of `[0, 1]`, so that the whole track of every point over `s` stays in the chart
at `y₀` (`TauCeti.exists_convex_uniqueDiffOn_mem_nhdsWithin_extChartAt`).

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

/-- **The homotopy operator applied to a pullback has zero first jet over a stationary point.**
Let `S : M × [0, 1] → N` be a `C²` map between `C²` manifolds with `S (x₀, t) = y₀` for every `t`,
and let `η` be a form on `N` with `η y₀ = 0` whose chart expression at `y₀` is continuous at the
chart point within the range of the model. Then the chart expression at `x₀` of the homotopy
operator of `S^* η` has zero derivative at the chart point of `x₀`, within the range of the
model. -/
theorem hasFDerivWithinAt_inChartAt_homotopyOperator_mpullback_of_forall_eq
    [IsManifold I 2 M] [IsManifold I' 2 N] {S : M × Icc (0 : ℝ) 1 → N}
    (hS : ContMDiff (I.prod (𝓡∂ 1)) I' 2 S) {x₀ : M} {y₀ : N} (hx₀ : ∀ t, S (x₀, t) = y₀)
    {η : RoughForm I' N F (k + 1)}
    (hη : ContinuousWithinAt (η.inChartAt y₀) (range I') (extChartAt I' y₀ y₀))
    (hη₀ : η y₀ = 0) :
    HasFDerivWithinAt ((homotopyOperator (mpullback (I.prod (𝓡∂ 1)) I' S η)).inChartAt x₀)
      (0 : E →L[ℝ] E [⋀^Fin k]→L[ℝ] F) (range I) (extChartAt I x₀ x₀) := by
  -- By compactness of `[0, 1]`, the tracks of the points near `x₀` stay in the chart at `y₀`.
  have hO : {x : M | ∀ t, S (x, t) ∈ (chartAt H' y₀).source} ∈ 𝓝 x₀ :=
    (isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun x t ↦ S (x, t) ∈ (chartAt H' y₀).source) fun t _ ↦
        hS.continuous.continuousAt.preimage_mem_nhds <| (chartAt H' y₀).open_source.mem_nhds <| by
          rw [hx₀]; exact mem_chart_source H' y₀).mono fun x hx t ↦ hx t (mem_univ t)
  obtain ⟨s, hst, hsu, hsc, hsn, hz₀, -, hsO⟩ :=
    exists_convex_uniqueDiffOn_mem_nhdsWithin_extChartAt (I := I) hO
  -- In charts, `S` is `T = φ_{y₀} ∘ S ∘ (φ_{x₀}⁻¹ × id)` on the flat cylinder over `s`.
  set T := extChartAt I' y₀ ∘ S ∘ cylinderChart I x₀
  have hsS (p : E × ℝ) (hp : p ∈ s ×ˢ Icc (0 : ℝ) 1) :
      S (cylinderChart I x₀ p) ∈ (extChartAt I' y₀).source := by
    rw [cylinderChart_apply, extChartAt_source]; exact hsO hp.1 _
  have hT : ContDiffOn ℝ 2 T (s ×ˢ Icc 0 1) :=
    (hS.comp_contMDiffOn (contMDiffOn_cylinderChart x₀ hst)).contDiffOn_extChartAt_comp hsS
  have hTt : MapsTo T (s ×ˢ Icc 0 1) (extChartAt I' y₀).target :=
    fun p hp ↦ (extChartAt I' y₀).map_source (hsS p hp)
  have hflat := hasFDerivWithinAt_cylinderHomotopy_pullback_of_forall_eq hT hsc
    (hsu.prod uniqueDiffOn_Icc_zero_one) hz₀ (w₀ := extChartAt I' y₀ y₀)
    (fun t _ ↦ by simp [T, hx₀]) hη (hTt.mono_right (extChartAt_target_subset_range y₀))
    (by rw [RoughForm.inChartAt_extChartAt_self]; exact hη₀)
  refine (hflat.congr' (fun y hy ↦ ?_) hz₀).mono_of_mem_nhdsWithin hsn
  rw [inChartAt_homotopyOperator x₀ hst hsu _ hy]
  exact cylinderHomotopy_congr fun t ht ↦ mpullbackWithin_cylinderChart_mpullback_eq hst hsu hTt
    (fun p hp ↦ ((extChartAt I' y₀).left_inv (hsS p hp)).symm) ⟨hy, ht⟩
    ((hS.of_le one_le_two).contMDiffAt.mdifferentiableAt one_ne_zero)
    (hT.differentiableOn (by norm_num) _ ⟨hy, ht⟩).hasFDerivWithinAt η

end TauCeti
