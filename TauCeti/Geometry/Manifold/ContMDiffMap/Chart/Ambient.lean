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
locality of the topology are available.

Both follow from `ContMDiffMap.isInducing_comp_of_extChartAt_eq_comp`. The preferred chart of the
sphere at `y` is the restriction of stereographic projection from `-y`, which is analytic on the
open set `{z | ⟪-y, z⟫ ≠ 1}` of `E`; the preferred charts of the closed ball are restrictions of an
inversion of `E`, analytic away from its centre.

## Main declarations

* `TauCeti.exists_contDiffOn_comp_coe_eq_extChartAt_sphere`,
  `TauCeti.exists_contDiffOn_comp_coe_eq_extChartAt_closedBall`: the preferred charts of the sphere
  and of the closed ball are restrictions of maps of `E` analytic on open sets.
* `ContMDiffMap.subtypeValClosedBall`: the inclusion of the closed unit ball into `E`, as a `C^m`
  map.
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

/-- The preferred chart of the unit sphere at `y`, stereographic projection from `-y`, is the
restriction of a map of `E` which is analytic on an open set whose trace on the sphere is the chart
source. -/
theorem _root_.TauCeti.exists_contDiffOn_comp_coe_eq_extChartAt_sphere (y : sphere (0 : E) 1) :
    ∃ κ : E → EuclideanSpace ℝ (Fin n), ∃ W : Set E, IsOpen W ∧ ContDiffOn ℝ ω κ W ∧
      ((↑) : sphere (0 : E) 1 → E) ⁻¹' W = (extChartAt (𝓡 n) y).source ∧
      EqOn (κ ∘ (↑)) (extChartAt (𝓡 n) y) (extChartAt (𝓡 n) y).source := by
  set v : E := ((-y : sphere (0 : E) 1) : E)
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere (-y))).repr
  refine ⟨fun z ↦ U (stereoToFun v z), {z | innerSL ℝ v z ≠ 1},
    isOpen_ne_fun (innerSL ℝ v).continuous continuous_const,
    U.contDiff.comp_contDiffOn contDiffOn_stereoToFun, ?_, fun x _ ↦ ?_⟩
  · ext x
    simp only [mem_preimage, mem_ofPred_eq, innerSL_apply_apply, TauCeti.extChartAt_sphere,
      stereographic'_source, mem_compl_iff, mem_singleton_iff, ne_eq, sphere_ext_iff, v,
      real_inner_comm]
  · simp only [Function.comp_apply, TauCeti.extChartAt_sphere,
      OpenPartialHomeomorph.coe_toPartialEquiv, stereographic', OpenPartialHomeomorph.trans_apply,
      stereographic_apply, Homeomorph.toOpenPartialHomeomorph_apply,
      LinearIsometryEquiv.coe_toHomeomorph, stereoToFun_apply, innerSL_apply_apply, U, v]

/-- **Sphere-valued maps embed in `E`-valued maps.** For a locally compact source model,
composition with the inclusion of the unit sphere into `E` is a topological embedding of the weak
Whitney space of sphere-valued `C^m` maps into that of `E`-valued `C^m` maps. -/
theorem isEmbedding_coeSphereMap_comp :
    IsEmbedding fun f : C^m⟮I, M; 𝓡 n, sphere (0 : E) 1⟯ ↦ TauCeti.coeSphereMap.comp f := by
  refine ⟨isInducing_comp_of_extChartAt_eq_comp _ fun y ↦ ?_, fun f g hfg ↦ ext fun z ↦
    Subtype.val_injective (by simpa using congrArg (· z) hfg)⟩
  obtain ⟨κ, W, hW, hκ, hpre, heq⟩ :=
    TauCeti.exists_contDiffOn_comp_coe_eq_extChartAt_sphere (n := n) y
  have hc : ⇑(TauCeti.coeSphereMap (m := m) (n := n) (E := E)) = (↑) :=
    funext TauCeti.coeSphereMap_apply
  exact ⟨κ, W, hW, hκ.of_le le_top, hc ▸ hpre, hc ▸ heq⟩

end Sphere

section ClosedBall

variable [NeZero n] [Fact (Module.finrank ℝ E = n)]

/-- The inclusion of the closed unit ball into `E`, as a `C^m` map on the ball with its structure of
manifold with boundary. -/
def subtypeValClosedBall : C^m⟮𝓡∂ n, closedBall (0 : E) 1; 𝓘(ℝ, E), E⟯ :=
  ⟨Subtype.val, TauCeti.contMDiff_subtypeVal_closedBall⟩

/-- The inclusion of the closed unit ball is the coercion. -/
@[simp]
theorem subtypeValClosedBall_apply (x : closedBall (0 : E) 1) :
    subtypeValClosedBall (m := m) (n := n) x = (x : E) :=
  (rfl)

/-- The preferred chart of the closed unit ball at `y`, an inversion of `E` composed with a linear
isometry, is the restriction of a map of `E` which is analytic on an open set whose trace on the
ball is the chart source. -/
theorem _root_.TauCeti.exists_contDiffOn_comp_coe_eq_extChartAt_closedBall
    (y : closedBall (0 : E) 1) :
    ∃ κ : E → EuclideanSpace ℝ (Fin n), ∃ W : Set E, IsOpen W ∧ ContDiffOn ℝ ω κ W ∧
      ((↑) : closedBall (0 : E) 1 → E) ⁻¹' W = (extChartAt (𝓡∂ n) y).source ∧
      EqOn (κ ∘ (↑)) (extChartAt (𝓡∂ n) y) (extChartAt (𝓡∂ n) y).source := by
  obtain ⟨φ, -, hchart⟩ := TauCeti.exists_chartAt_closedBall_eq (n := n) y
  refine ⟨fun z ↦ inversion (-EuclideanSpace.single 0 1) √2 (φ z),
    {z | φ z ≠ -EuclideanSpace.single 0 1}, isOpen_ne_fun φ.continuous continuous_const,
    fun z hz ↦ ((contDiffAt_inversion hz).comp z φ.contDiff.contDiffAt).contDiffWithinAt,
    ?_, fun x hx ↦ ?_⟩
  · ext x
    simp [hchart]
  · rw [extChartAt_source, hchart, TauCeti.closedBallChart_source] at hx
    rw [extChartAt_coe, hchart, Function.comp_apply, Function.comp_apply,
      modelWithCornersEuclideanHalfSpace_apply, TauCeti.closedBallChart_apply_val φ hx]

/-- **Closed-ball-valued maps embed in `E`-valued maps.** For a locally compact source model,
composition with the inclusion of the closed unit ball into `E` is a topological embedding of the
weak Whitney space of `C^m` maps into the ball, a manifold with boundary, into that of `E`-valued
`C^m` maps. -/
theorem isEmbedding_subtypeValClosedBall_comp :
    IsEmbedding fun f : C^m⟮I, M; 𝓡∂ n, closedBall (0 : E) 1⟯ ↦ subtypeValClosedBall.comp f := by
  refine ⟨isInducing_comp_of_extChartAt_eq_comp _ fun y ↦ ?_, fun f g hfg ↦ ext fun z ↦
    Subtype.val_injective (by simpa using congrArg (· z) hfg)⟩
  obtain ⟨κ, W, hW, hκ, hpre, heq⟩ :=
    TauCeti.exists_contDiffOn_comp_coe_eq_extChartAt_closedBall (n := n) y
  exact ⟨κ, W, hW, hκ.of_le le_top, hpre, heq⟩

end ClosedBall

end ContMDiffMap
