/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.PostcompOn
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic
public import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Maps into the unit sphere and the closed unit ball, read in the ambient space

A `C^m` map into the unit sphere `Sⁿ ⊆ E`, or into the closed unit ball `Dⁿ ⊆ E` with its
structure of manifold with boundary, is determined by its composite with the inclusion into `E`.
This file shows that the weak Whitney topology sees nothing beyond that composite: when the source
model is locally compact, composition with the inclusion is a topological embedding into the
`E`-valued `C^m` maps (`ContMDiffMap.isEmbedding_coeSphereMap_comp`,
`ContMDiffMap.isEmbedding_subtypeValClosedBall_comp`). So the continuity of a family of sphere- or
ball-valued maps can be checked on the vector-valued maps, where the linear structure and the
locality of the topology are available. These are the analogues for the sphere and the closed ball
of `ContMDiffMap.isEmbedding_subtypeValIcc_comp` for the closed interval.

Both follow from `ContMDiffMap.isInducing_comp_of_eqOn_comp_extChartAt`. The preferred chart of the
sphere at `y` is the restriction of stereographic projection from `-y`, which is analytic on the
open set `{z | ⟪-y, z⟫ ≠ 1}` of `E`
(`TauCeti.exists_contDiffOn_and_eqOn_comp_coe_extChartAt_sphere`); the preferred charts of the
closed ball are restrictions of an inversion of `E`, analytic away from its centre
(`TauCeti.exists_contDiffOn_and_eqOn_comp_coe_extChartAt_closedBall`).

## Main declarations

* `ContMDiffMap.isEmbedding_coeSphereMap_comp`: sphere-valued maps embed in `E`-valued maps.
* `ContMDiffMap.isEmbedding_subtypeValClosedBall_comp`: closed-ball-valued maps embed in
  `E`-valued maps.
-/

public section

open Set Metric Topology Function EuclideanGeometry
open scoped Manifold ContDiff InnerProductSpace TauCeti.ManifoldWeakWhitney

namespace ContMDiffMap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [LocallyCompactSpace E']
  {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] {m : ℕ∞ω} [IsManifold I m M]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

section Sphere

variable [Fact (Module.finrank ℝ E = n + 1)]

/-- **Sphere-valued maps embed in `E`-valued maps.** For a locally compact source model,
composition with the inclusion of the unit sphere into `E` is a topological embedding of the weak
Whitney space of sphere-valued `C^m` maps into that of `E`-valued `C^m` maps. -/
theorem isEmbedding_coeSphereMap_comp :
    IsEmbedding fun f : C^m⟮I, M; 𝓡 n, sphere (0 : E) 1⟯ ↦ TauCeti.coeSphereMap.comp f := by
  refine ⟨isInducing_comp_of_eqOn_comp_extChartAt _ fun y ↦ ?_, fun f g hfg ↦ ext fun z ↦
    Subtype.val_injective (by simpa using congrArg (· z) hfg)⟩
  obtain ⟨κ, W, hW, hκ, hpre, heq⟩ :=
    TauCeti.exists_contDiffOn_and_eqOn_comp_coe_extChartAt_sphere (n := n) y
  have hc : ⇑(TauCeti.coeSphereMap (m := m) (n := n) (E := E)) = (↑) :=
    funext TauCeti.coeSphereMap_apply
  exact ⟨κ, W, hW, hκ.of_le le_top, hc ▸ hpre, hc ▸ heq⟩

end Sphere

section ClosedBall

variable [NeZero n] [Fact (Module.finrank ℝ E = n)]

/-- **Closed-ball-valued maps embed in `E`-valued maps.** For a locally compact source model,
composition with the inclusion of the closed unit ball into `E` is a topological embedding of the
weak Whitney space of `C^m` maps into the ball, a manifold with boundary, into that of `E`-valued
`C^m` maps. -/
theorem isEmbedding_subtypeValClosedBall_comp :
    IsEmbedding fun f : C^m⟮I, M; 𝓡∂ n, closedBall (0 : E) 1⟯ ↦ subtypeValClosedBall.comp f := by
  refine ⟨isInducing_comp_of_eqOn_comp_extChartAt _ fun y ↦ ?_, fun f g hfg ↦ ext fun z ↦
    Subtype.val_injective (by simpa using congrArg (· z) hfg)⟩
  obtain ⟨κ, W, hW, hκ, hpre, heq⟩ :=
    TauCeti.exists_contDiffOn_and_eqOn_comp_coe_extChartAt_closedBall (n := n) y
  have hc : ⇑(subtypeValClosedBall (m := m) (n := n) (E := E)) = (↑) :=
    funext subtypeValClosedBall_apply
  exact ⟨κ, W, hW, hκ.of_le le_top, hc ▸ hpre, hc ▸ heq⟩

end ClosedBall

end ContMDiffMap
