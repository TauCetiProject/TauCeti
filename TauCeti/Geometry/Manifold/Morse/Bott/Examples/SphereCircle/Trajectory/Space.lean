/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.SphereCircle.Trajectory.Basic
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Riemannian
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Dynamics.Flow.LevelCrossing
public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Morse.Sphere.Meridian

/-!
# The space of trajectories from `(N, π)` to `(S, π)` is a Klein bottle

Let `E` be a three-dimensional real inner product space with unit sphere `S²`, `u` a unit vector,
`v` a vector orthogonal to `u`, and `ε > 0`. The function `h (p, w) = ⟪p, u⟫ + ε Re w` on
`S² × S¹` (`TauCeti.sphereCircleHeight u ε`) is invariant under `τ (p, w) = (ρ p, conj w)`, with
`ρ` the reflection across `v^⊥`, and induces the Morse–Bott function
`f [t, p, w] = ⟪p, u⟫ + ε Re w` (`TauCeti.sphereCircleTorusHeight`) on the mapping torus `X` of
`τ`. Its critical circles `C = {[t, u, -1]}` and `D = {[t, -u, -1]}`, of Morse indices `2` and `0`,
are joined by a two-dimensional family of negative gradient trajectories. This file identifies
the space `𝓜(C, D)` of these trajectories, up to time translation, with the Klein bottle, although
`X`, `C` and `D` are orientable.

**The metric.** The map `τ` is an isometry of the product of the round metrics
(`TauCeti.sphereCircleIsometry`), so the metric `dt² + g` of the cover `ℝ × S² × S¹` descends to
a smooth metric on `X` for which the covering map `ℝ × S² × S¹ → X` is a local isometry
(`TauCeti.exists_contMDiffRiemannianMetric_isLocalRiemannianIsometry_uncurry_mk`); it is the only
such metric (`TauCeti.SmoothMappingTorus.eq_productMetric`). The results below are stated for any
`C¹` Riemannian metric on `X` with this local isometry property, that is, for this metric.

**The flow.** `X` is compact, so the negative gradient of `f` generates a global flow
(`TauCeti.sphereCircleTorusFlow`). Its trajectories are read off those of `h` on `S² × S¹`: if `γ`
is a negative gradient trajectory of `h` through `y`, the trajectory of `[t, y]` is `σ ↦ [t, γ σ]`
(`TauCeti.sphereCircleTorusFlow_mk`), by uniqueness of integral curves on `X`. In particular the
coordinate `t` stays fixed along every trajectory.

**The connecting set.** The points on trajectories from `C` to `D` form the set
`S = Wᵘ(C) ∩ Wˢ(D)` (`TauCeti.sphereCircleConnectingSet`). A point lies in `S` exactly when it is
`[t, γ 0]` for a trajectory `γ` of `h` from `(u, -1)` to `(-u, -1)`
(`TauCeti.mem_sphereCircleConnectingSet_iff`): the limits of `σ ↦ [t, γ σ]` lie in the closed
fibre over `[t]`, onto which `y ↦ [t, y]` is a closed embedding, and the only points of `C` and `D`
in that fibre are `[t, u, -1]` and `[t, -u, -1]`, since `τ` fixes `(±u, -1)`.

**The Klein bottle.** Along each such trajectory the circle coordinate stays at `w = -1` and the
sphere coordinate runs along a meridian, crossing the equator once, so `f` decreases strictly and
takes the value `-ε` exactly once. The level slice `S ∩ {f = -ε}` is the image of the closed
embedding `TauCeti.sphereCircleSlice j hj : K → X` of the Klein bottle `K`, `[t, z] ↦ [t, j z, -1]`,
for a linear isometry `j : ℂ → u^⊥` with `ρ ∘ j = j ∘ conj`
(`TauCeti.sphereCircleConnectingSet_inter_eq_range_sphereCircleSlice`). Since the quotient of `S` by
time translation is homeomorphic to any level slice (`Flow.orbitQuotientHomeomorphLevelSlice`),
`𝓜(C, D)` is homeomorphic to the Klein bottle
(`TauCeti.sphereCircleTrajectoryHomeomorph`), the trajectory through `[t, j z, -1]` corresponding
to `[t, z]`. This trajectory runs from `[t, u, -1]` to `[t, -u, -1]`
(`TauCeti.tendsto_sphereCircleTorusFlow_sphereCircleSlice_atBot`,
`TauCeti.tendsto_sphereCircleTorusFlow_sphereCircleSlice_atTop`), so under this identification both
endpoint maps `𝓜(C, D) → C` and `𝓜(C, D) → D` are the projection `[t, z] ↦ [t]` of the Klein
bottle to the base circle. The dimension is `2 - 0 + 1 - 1 = 2`, and the space is not orientable,
while `X`, `C` and `D` are. The negative normal plane bundle of `C` is not orientable either
(`TauCeti.isEmpty_vectorBundleOrientation_negativeNormalSpace_sphereCircleCriticalCircle`).

A linear isometry `j` as above exists whenever `v ≠ 0`
(`TauCeti.exists_linearIsometry_reflection_apply_eq_and_inner_eq_zero`), so then `𝓜(C, D)` is a
Klein bottle (`TauCeti.nonempty_sphereCircleTrajectory_homeomorph`). Being homeomorphic to a level
slice, `𝓜(C, D)` is Hausdorff for every `v` (`TauCeti.t2Space_sphereCircleTrajectory`).

The identification here is a homeomorphism. Comparing it with the smooth structure of trajectory
spaces of Morse–Bott pseudo-gradients (`TauCeti.Geometry.Manifold.Morse.Bott.TrajectorySpace`)
needs Morse–Bott charts adapted to the gradient, and identifying the orientation local system of
`𝓜(C, D)` with that of the negative normal bundle of `C` needs the determinant of the trajectory
space; neither is made here.

## Main definitions

* `TauCeti.sphereCircleIsometry v`: the map `τ` as an isometry of `S² × S¹`.
* `TauCeti.sphereCircleTorusFlow huv ε`: the negative gradient flow of `f` on `X`.
* `TauCeti.sphereCircleConnectingSet huv ε`: the points on trajectories from `C` to `D`.
* `TauCeti.sphereCircleTrajectoryHomeomorph`: the homeomorphism from `𝓜(C, D)` to the Klein
  bottle.

## Main results

* `TauCeti.exists_contMDiffRiemannianMetric_isLocalRiemannianIsometry_uncurry_mk`: the metric
  `dt² + g` on `X`.
* `TauCeti.sphereCircleTorusFlow_mk`: the trajectory of `[t, γ 0]` is `σ ↦ [t, γ σ]`.
* `TauCeti.mem_sphereCircleConnectingSet_iff`: the points on trajectories from `C` to `D`.
* `TauCeti.sphereCircleConnectingSet_inter_eq_range_sphereCircleSlice`: their level slice is the
  image of the Klein bottle.
* `TauCeti.sphereCircleTrajectoryHomeomorph_symm_apply`: the trajectory corresponding to a point of
  the Klein bottle.
* `TauCeti.tendsto_sphereCircleTorusFlow_sphereCircleSlice_atBot`,
  `TauCeti.tendsto_sphereCircleTorusFlow_sphereCircleSlice_atTop`: its endpoints.
* `TauCeti.nonempty_sphereCircleTrajectory_homeomorph`: for `v ≠ 0`, `𝓜(C, D)` is homeomorphic
  to the Klein bottle.
* `TauCeti.t2Space_sphereCircleTrajectory`: `𝓜(C, D)` is Hausdorff.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2 (orientations of Morse–Bott trajectory spaces).
-/

public section

noncomputable section

open Bundle Filter Function Metric Module Set Topology
open scoped Manifold ContDiff RealInnerProductSpace TauCeti

namespace TauCeti

open _root_.TauCeti.Manifold

attribute [local instance] finrank_real_complex_fact'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2 + 1)]

/-- A space of dimension `2 + 1` is finite-dimensional, so its unit sphere is compact. -/
local instance instFiniteDimensionalSphereCircleTrajectorySpace : FiniteDimensional ℝ E :=
  .of_fact_finrank_eq_succ 2

/-! ### The reflection as an isometry -/

variable (v : E) in
/-- The diffeomorphism `τ (p, w) = (ρ p, conj w)` of `S² × S¹`
(`TauCeti.sphereCircleReflection v`) as an isometry of the product of the round metrics: both
factors are restrictions of linear isometries. So the metric `dt² + g` of `ℝ × S² × S¹` descends
to the mapping torus of `τ` (`TauCeti.SmoothMappingTorus.productMetric`). -/
def sphereCircleIsometry : Isom ((𝓡 2).prod (𝓡 1)) (sphere (0 : E) 1 × sphere (0 : ℂ) 1) :=
  ((ℝ ∙ v)ᗮ.reflection.unitSphereRiemannianIsometry).prodCongr
    Complex.conjLIE.unitSphereRiemannianIsometry

/-- The underlying diffeomorphism of `TauCeti.sphereCircleIsometry v` is `τ`. -/
@[simp]
theorem toDiffeomorph_sphereCircleIsometry (v : E) :
    (sphereCircleIsometry v).toDiffeomorph = sphereCircleReflection v :=
  Diffeomorph.ext fun x ↦ by
    simp [sphereCircleIsometry, coe_sphereCircleReflection,
      LinearIsometryEquiv.coe_unitSphereDiffeomorph]

/-- **The metric `dt² + g` on the mapping torus of `τ`.** Some smooth Riemannian metric on the
mapping torus makes the quotient map `ℝ × S² × S¹ → X` a local isometry from the product of `dt²`
and the round metrics: the metric `TauCeti.SmoothMappingTorus.productMetric` of the isometry
`TauCeti.sphereCircleIsometry v`. By `TauCeti.SmoothMappingTorus.eq_productMetric` it is the only
such metric. The results below are stated for this metric. -/
theorem exists_contMDiffRiemannianMetric_isLocalRiemannianIsometry_uncurry_mk (v : E) :
    ∃ g : ContMDiffRiemannianMetric (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 1))) ∞
        (ℝ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))
        (fun z : SmoothMappingTorus (sphereCircleReflection v) ↦
          TangentSpace (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 1))) z),
      letI : RiemannianBundle (fun z : SmoothMappingTorus (sphereCircleReflection v) ↦
          TangentSpace (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 1))) z) := ⟨g.toRiemannianMetric⟩
      IsLocalRiemannianIsometry (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 1))) (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 1)))
        (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v))) := by
  rw [← toDiffeomorph_sphereCircleIsometry]
  exact ⟨_, SmoothMappingTorus.isLocalRiemannianIsometry_uncurry_mk (sphereCircleIsometry v)⟩

/-! ### The negative gradient flow on the mapping torus -/

variable {v : E} {u : sphere (0 : E) 1} {ε : ℝ}

variable [RiemannianBundle (fun z : SmoothMappingTorus (sphereCircleReflection v) ↦
    TangentSpace (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 1))) z)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 1))) 1
    (ℝ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))
    (fun z : SmoothMappingTorus (sphereCircleReflection v) ↦
      TangentSpace (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 1))) z)]

variable (v) in
/-- The negative gradient of `f = TauCeti.sphereCircleTorusHeight huv ε` is a `C¹` vector field on
the mapping torus. -/
private theorem contMDiff_neg_mgradient_sphereCircleTorusHeight (huv : ⟪v, (u : E)⟫ = 0) (ε : ℝ) :
    ContMDiff (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 1))) (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 1))).tangent 1
      (fun z ↦ (⟨z, (-mgradient (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 1)))
        (sphereCircleTorusHeight huv ε)) z⟩ :
          TangentBundle (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 1)))
            (SmoothMappingTorus (sphereCircleReflection v)))) :=
  contMDiff_neg_mgradient_one ((contMDiff_sphereCircleTorusHeight huv ε).of_le (by simp))

/-- **The negative gradient flow** of the function `f [t, p, w] = ⟪p, u⟫ + ε Re w` on the mapping
torus of `τ`, for a given Riemannian metric on the mapping torus. It is defined for all times since
the mapping torus is compact. -/
def sphereCircleTorusFlow (huv : ⟪v, (u : E)⟫ = 0) (ε : ℝ) :
    Flow ℝ (SmoothMappingTorus (sphereCircleReflection v)) :=
  globalFlow _ (contMDiff_neg_mgradient_sphereCircleTorusHeight v huv ε)
    (isCompleteVectorField_of_compactSpace
      (contMDiff_neg_mgradient_sphereCircleTorusHeight v huv ε))

/-- The points of the mapping torus on negative gradient trajectories of
`f [t, p, w] = ⟪p, u⟫ + ε Re w` from the critical circle `C = {[t, u, -1]}` to the critical circle
`D = {[t, -u, -1]}`: the intersection `Wᵘ(C) ∩ Wˢ(D)` of the unstable set of `C` and the stable set
of `D` for `TauCeti.sphereCircleTorusFlow`. Its quotient by time translation is the space
`𝓜(C, D)` of unparametrized trajectories from `C` to `D`. -/
def sphereCircleConnectingSet (huv : ⟪v, (u : E)⟫ = 0) (ε : ℝ) :
    Set (SmoothMappingTorus (sphereCircleReflection v)) :=
  (⋃ x ∈ range fun t : ℝ ↦ SmoothMappingTorus.mk (sphereCircleReflection v) t (u, -1),
      (sphereCircleTorusFlow huv ε).unstableSet x) ∩
    ⋃ y ∈ range fun t : ℝ ↦ SmoothMappingTorus.mk (sphereCircleReflection v) t (-u, -1),
      (sphereCircleTorusFlow huv ε).stableSet y

/-- The set of points on trajectories from `C` to `D` is invariant under the flow. -/
theorem isInvariant_sphereCircleConnectingSet (huv : ⟪v, (u : E)⟫ = 0) (ε : ℝ) :
    IsInvariant (sphereCircleTorusFlow huv ε) (sphereCircleConnectingSet huv ε) :=
  Flow.isInvariant_biUnion_unstableSet_inter_biUnion_stableSet _ _ _

variable (hY : IsLocalRiemannianIsometry (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 1)))
  (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 1))) (uncurry (SmoothMappingTorus.mk (sphereCircleReflection v))))
include hY

/-- **Trajectories on the mapping torus are read off `S² × S¹`.** If `γ` is a negative gradient
trajectory of `h (p, w) = ⟪p, u⟫ + ε Re w` on `S² × S¹`, for the product of the round metrics,
then the negative gradient flow of the induced function on the mapping torus moves `[t, γ 0]` along
`σ ↦ [t, γ σ]`. -/
theorem sphereCircleTorusFlow_mk (huv : ⟪v, (u : E)⟫ = 0) (ε : ℝ)
    {γ : ℝ → sphere (0 : E) 1 × sphere (0 : ℂ) 1}
    (hγ : IsMIntegralCurve γ (-mgradient ((𝓡 2).prod (𝓡 1)) (sphereCircleHeight u ε)))
    (t σ : ℝ) :
    sphereCircleTorusFlow huv ε σ (SmoothMappingTorus.mk _ t (γ 0)) =
      SmoothMappingTorus.mk _ t (γ σ) := by
  have h := SmoothMappingTorus.isMIntegralCurve_mk_neg_mgradient_liftOfInvariant
    (sphereCircleHeight_sphereCircleReflection huv ε) hY (contMDiff_sphereCircleHeight u ε) t hγ
  rw [← sphereCircleTorusHeight_eq_liftOfInvariant huv ε] at h
  exact globalFlow_eq_of_isMIntegralCurve _ _ h σ

/-- **The points on trajectories from `C` to `D`.** A point of the mapping torus lies on a negative
gradient trajectory from `C = {[t, u, -1]}` to `D = {[t, -u, -1]}` exactly when it is `[t, γ 0]` for
a negative gradient trajectory `γ` of `h` on `S² × S¹` from `(u, -1)` to `(-u, -1)`. -/
theorem mem_sphereCircleConnectingSet_iff (huv : ⟪v, (u : E)⟫ = 0) (ε : ℝ)
    {x : SmoothMappingTorus (sphereCircleReflection v)} :
    x ∈ sphereCircleConnectingSet huv ε ↔
      ∃ (t : ℝ) (γ : ℝ → sphere (0 : E) 1 × sphere (0 : ℂ) 1),
        IsMIntegralCurve γ (-mgradient ((𝓡 2).prod (𝓡 1)) (sphereCircleHeight u ε)) ∧
        Tendsto γ atBot (𝓝 (u, -1)) ∧ Tendsto γ atTop (𝓝 (-u, -1)) ∧
        SmoothMappingTorus.mk _ t (γ 0) = x := by
  have hcont (t : ℝ) :=
    (SmoothMappingTorus.isClosedEmbedding_mk (sphereCircleReflection v) t).continuous
  constructor
  · rintro ⟨hC, hD⟩
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := mem_iUnion₂.1 hC
    obtain ⟨_, ⟨s', rfl⟩, hs'⟩ := mem_iUnion₂.1 hD
    obtain ⟨⟨t, y⟩, rfl⟩ := SmoothMappingTorus.uncurry_mk_surjective _ x
    -- The trajectory of `[t, y]` is `σ ↦ [t, γ σ]` for the trajectory `γ` of `h` through `y`.
    have hX := contMDiff_neg_mgradient_one (contMDiff_sphereCircleHeight u ε)
    obtain ⟨γ, rfl, hγ⟩ := (isCompleteVectorField_of_compactSpace hX).exists_isMIntegralCurve hX y
    rw [uncurry_apply_pair, Flow.mem_unstableSet] at hs
    rw [uncurry_apply_pair, Flow.mem_stableSet] at hs'
    simp only [sphereCircleTorusFlow_mk hY huv ε hγ] at hs hs'
    -- The points `(±u, -1)` are critical points of `h`, hence fixed by `τ`.
    have hfix {p : sphere (0 : E) 1} (hp : p = u ∨ p = -u) :
        IsFixedPt (sphereCircleReflection v) (p, -1) :=
      isFixedPt_sphereCircleReflection_of_mem_criticalPoints huv one_ne_zero
        ((mem_criticalPoints_sphereCircleHeight_iff u one_ne_zero _).2 ⟨hp, .inr rfl⟩)
    exact ⟨t, γ, hγ, SmoothMappingTorus.tendsto_of_tendsto_mk (hfix (.inl rfl)) hs,
      SmoothMappingTorus.tendsto_of_tendsto_mk (hfix (.inr rfl)) hs', rfl⟩
  · rintro ⟨t, γ, hγ, hbot, htop, rfl⟩
    refine ⟨mem_iUnion₂.2 ⟨_, ⟨t, rfl⟩, ?_⟩, mem_iUnion₂.2 ⟨_, ⟨t, rfl⟩, ?_⟩⟩
    · rw [Flow.mem_unstableSet]
      simp only [sphereCircleTorusFlow_mk hY huv ε hγ]
      exact ((hcont t).tendsto _).comp hbot
    · rw [Flow.mem_stableSet]
      simp only [sphereCircleTorusFlow_mk hY huv ε hγ]
      exact ((hcont t).tendsto _).comp htop

/-! ### The level slice and the Klein bottle -/

section Slice

variable (j : ℂ →ₗᵢ[ℝ] E) (hj : ∀ z, (ℝ ∙ v)ᗮ.reflection (j z) = j (starRingEnd ℂ z))

/-- A point on a trajectory from `C` to `D` is `[t, γ 0]` for a trajectory `γ` of `h` from
`(u, -1)` to `(-u, -1)` along which the circle coordinate stays at `w = -1` and whose sphere
coordinate is not at a pole. -/
private theorem exists_of_mem_sphereCircleConnectingSet (hε : 0 < ε) (huv : ⟪v, (u : E)⟫ = 0)
    {x : SmoothMappingTorus (sphereCircleReflection v)}
    (hx : x ∈ sphereCircleConnectingSet huv ε) :
    ∃ (t : ℝ) (γ : ℝ → sphere (0 : E) 1 × sphere (0 : ℂ) 1),
      IsMIntegralCurve γ (-mgradient ((𝓡 2).prod (𝓡 1)) (sphereCircleHeight u ε)) ∧
      Tendsto γ atBot (𝓝 (u, -1)) ∧ Tendsto γ atTop (𝓝 (-u, -1)) ∧ (∀ σ, (γ σ).2 = -1) ∧
      sphereHeight u (γ 0).1 ∈ Ioo (-1) 1 ∧ SmoothMappingTorus.mk _ t (γ 0) = x := by
  obtain ⟨t, γ, hγ, hbot, htop, rfl⟩ := (mem_sphereCircleConnectingSet_iff hY huv ε).1 hx
  obtain ⟨h₂, h₁⟩ :=
    (hγ.tendsto_atBot_and_tendsto_atTop_neg_mgradient_sphereCircleHeight_iff hε).1 ⟨hbot, htop⟩
  exact ⟨t, γ, hγ, hbot, htop, h₂, h₁, rfl⟩

/-- **The level slice of the trajectories from `C` to `D` is a Klein bottle.** For `ε > 0` and a
linear isometry `j : ℂ → u^⊥` with `ρ ∘ j = j ∘ conj`, the points on trajectories from
`C = {[t, u, -1]}` to `D = {[t, -u, -1]}` at which `f [t, p, w] = ⟪p, u⟫ + ε Re w` takes the value
`-ε` are the points `[t, j z, -1]` of the image of the Klein bottle under
`TauCeti.sphereCircleSlice`. -/
theorem sphereCircleConnectingSet_inter_eq_range_sphereCircleSlice (hε : 0 < ε)
    (huv : ⟪v, (u : E)⟫ = 0) (hju : ∀ z, ⟪j z, (u : E)⟫ = 0) :
    sphereCircleConnectingSet huv ε ∩ {x | sphereCircleTorusHeight huv ε x = -ε} =
      range (sphereCircleSlice j hj) := by
  ext x
  rw [mem_inter_iff, mem_ofPred_eq (p := fun x ↦ sphereCircleTorusHeight huv ε x = -ε)]
  constructor
  · rintro ⟨hx', hx⟩
    -- The circle coordinate stays at `-1`, so the sphere coordinate is on the equator.
    obtain ⟨t, γ, -, -, -, h₂, -, rfl⟩ := exists_of_mem_sphereCircleConnectingSet hY hε huv hx'
    refine (mem_range_sphereCircleSlice_iff j hj hju).2 ⟨t, (γ 0).1, ?_, by rw [← h₂ 0]⟩
    rw [sphereCircleTorusHeight_mk, sphereCircleHeight_apply, h₂ 0] at hx
    rw [sphereHeight_apply]
    simpa using hx
  · rintro ⟨k, rfl⟩
    obtain ⟨⟨t, z⟩, rfl⟩ := SmoothMappingTorus.uncurry_mk_surjective conjCircleDiffeomorph k
    obtain ⟨γ, hγ0, hγ, hbot, htop⟩ :=
      exists_isMIntegralCurve_neg_mgradient_sphereCircleHeight_sphereCircleSlice j hε hju z
    rw [uncurry_apply_pair, sphereCircleSlice_mk, ← hγ0]
    refine ⟨(mem_sphereCircleConnectingSet_iff hY huv ε).2 ⟨t, γ, hγ, hbot, htop, rfl⟩, ?_⟩
    rw [sphereCircleTorusHeight_mk, sphereCircleHeight_apply, hγ0]
    simp [hju z]

/-- Every point of the Klein bottle slice lies on a trajectory from `C` to `D`. -/
theorem sphereCircleSlice_mem_sphereCircleConnectingSet (hε : 0 < ε) (huv : ⟪v, (u : E)⟫ = 0)
    (hju : ∀ z, ⟪j z, (u : E)⟫ = 0) (k : KleinBottle) :
    sphereCircleSlice j hj k ∈ sphereCircleConnectingSet huv ε :=
  (sphereCircleConnectingSet_inter_eq_range_sphereCircleSlice hY j hj hε huv hju ▸
    mem_range_self k).1

/-- Along a trajectory from `C` to `D` the function `f [t, p, w] = ⟪p, u⟫ + ε Re w` strictly
decreases. -/
private theorem strictAnti_sphereCircleTorusHeight_sphereCircleTorusFlow (hε : 0 < ε)
    (huv : ⟪v, (u : E)⟫ = 0) {x : SmoothMappingTorus (sphereCircleReflection v)}
    (hx : x ∈ sphereCircleConnectingSet huv ε) :
    StrictAnti fun σ ↦ sphereCircleTorusHeight huv ε (sphereCircleTorusFlow huv ε σ x) := by
  obtain ⟨t, γ, hγ, -, -, h₂, h₁, rfl⟩ := exists_of_mem_sphereCircleConnectingSet hY hε huv hx
  -- With `w = -1` fixed, `f` is the height of the sphere coordinate minus `ε`.
  have hγ₁ : IsMIntegralCurve (fun s ↦ (γ s).1) (-mgradient (𝓡 2) (sphereHeight u)) :=
    (isMIntegralCurve_neg_mgradient_sphereCircleHeight_iff.1 hγ).1
  have hanti := hγ₁.strictAnti_sphereHeight_comp_of_neg_mgradient_sphereHeight h₁
  intro a b hab
  have h := hanti hab
  simp only [comp_apply, sphereHeight_apply] at h
  simp only [sphereCircleTorusFlow_mk hY huv ε hγ, sphereCircleTorusHeight_mk,
    sphereCircleHeight_apply, h₂]
  linarith

/-- Every trajectory from `C` to `D` meets the level `f = -ε`. -/
private theorem exists_sphereCircleTorusHeight_sphereCircleTorusFlow_eq (hε : 0 < ε)
    (huv : ⟪v, (u : E)⟫ = 0) {x : SmoothMappingTorus (sphereCircleReflection v)}
    (hx : x ∈ sphereCircleConnectingSet huv ε) :
    ∃ σ, sphereCircleTorusHeight huv ε (sphereCircleTorusFlow huv ε σ x) = -ε := by
  obtain ⟨t, γ, hγ, hbot, htop, h₂, -, rfl⟩ :=
    exists_of_mem_sphereCircleConnectingSet hY hε huv hx
  obtain ⟨σ, hσ, -⟩ :=
    hγ.existsUnique_sphereHeight_eq_zero_of_neg_mgradient_sphereCircleHeight hε hbot htop
  refine ⟨σ, ?_⟩
  rw [sphereCircleTorusFlow_mk hY huv ε hγ, sphereCircleTorusHeight_mk, sphereCircleHeight_apply,
    h₂ σ, ← sphereHeight_apply, hσ]
  simp

/-- **The space of trajectories from `(N, π)` to `(S, π)` is a Klein bottle.** For `ε > 0` and a
linear isometry `j : ℂ → u^⊥` with `ρ ∘ j = j ∘ conj`, the quotient `𝓜(C, D)` of the set of points
on negative gradient trajectories of `f [t, p, w] = ⟪p, u⟫ + ε Re w` from `C = {[t, u, -1]}` to
`D = {[t, -u, -1]}` by time translation is homeomorphic to the Klein bottle. The trajectory through
`[t, j z, -1]` corresponds to `[t, z]`
(`TauCeti.sphereCircleTrajectoryHomeomorph_symm_apply`). -/
def sphereCircleTrajectoryHomeomorph (hε : 0 < ε) (huv : ⟪v, (u : E)⟫ = 0)
    (hju : ∀ z, ⟪j z, (u : E)⟫ = 0) :
    Quotient ((sphereCircleTorusFlow huv ε).orbitRelOn (sphereCircleConnectingSet huv ε)) ≃ₜ
      KleinBottle :=
  (Flow.orbitQuotientHomeomorphLevelSlice (c := -ε) (isInvariant_sphereCircleConnectingSet huv ε)
      (contMDiff_sphereCircleTorusHeight huv ε).continuous.continuousOn
      (fun _ hx ↦ strictAnti_sphereCircleTorusHeight_sphereCircleTorusFlow hY hε huv hx)
      (fun _ hx ↦ exists_sphereCircleTorusHeight_sphereCircleTorusFlow_eq hY hε huv hx)).trans
    ((Homeomorph.setCongr
        (sphereCircleConnectingSet_inter_eq_range_sphereCircleSlice hY j hj hε huv hju)).trans
      (isClosedEmbedding_sphereCircleSlice j hj).isEmbedding.toHomeomorph.symm)

/-- The point `k` of the Klein bottle corresponds to the trajectory through its image under the
slice `TauCeti.sphereCircleSlice`. -/
@[simp]
theorem sphereCircleTrajectoryHomeomorph_symm_apply (hε : 0 < ε) (huv : ⟪v, (u : E)⟫ = 0)
    (hju : ∀ z, ⟪j z, (u : E)⟫ = 0) (k : KleinBottle) :
    (sphereCircleTrajectoryHomeomorph hY j hj hε huv hju).symm k =
      Quotient.mk _ ⟨sphereCircleSlice j hj k,
        sphereCircleSlice_mem_sphereCircleConnectingSet hY j hj hε huv hju k⟩ := by
  rw [sphereCircleTrajectoryHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.symm_trans_apply,
    Homeomorph.symm_symm, Flow.orbitQuotientHomeomorphLevelSlice_symm_apply]
  refine congrArg (Quotient.mk _) (Subtype.ext ?_)
  simp [Homeomorph.setCongr, Set.equivOfEq_symm_apply]

/-- **The source of the trajectory through `[t, j z, -1]`** is the point `[t, u, -1]` of `C`. So
the source map `𝓜(C, D) → C` is the projection `[t, z] ↦ [t]` of the Klein bottle. -/
theorem tendsto_sphereCircleTorusFlow_sphereCircleSlice_atBot (hε : 0 < ε)
    (huv : ⟪v, (u : E)⟫ = 0) (hju : ∀ z, ⟪j z, (u : E)⟫ = 0) (t : ℝ) (z : sphere (0 : ℂ) 1) :
    Tendsto (fun σ ↦ sphereCircleTorusFlow huv ε σ (sphereCircleSlice j hj (KleinBottle.mk t z)))
      atBot (𝓝 (SmoothMappingTorus.mk _ t (u, -1))) := by
  obtain ⟨γ, hγ0, hγ, hbot, -⟩ :=
    exists_isMIntegralCurve_neg_mgradient_sphereCircleHeight_sphereCircleSlice j hε hju z
  simp only [sphereCircleSlice_mk, ← hγ0, sphereCircleTorusFlow_mk hY huv ε hγ]
  exact ((SmoothMappingTorus.isClosedEmbedding_mk _ t).continuous.tendsto _).comp hbot

/-- **The target of the trajectory through `[t, j z, -1]`** is the point `[t, -u, -1]` of `D`. So
the target map `𝓜(C, D) → D` is the projection `[t, z] ↦ [t]` of the Klein bottle. -/
theorem tendsto_sphereCircleTorusFlow_sphereCircleSlice_atTop (hε : 0 < ε)
    (huv : ⟪v, (u : E)⟫ = 0) (hju : ∀ z, ⟪j z, (u : E)⟫ = 0) (t : ℝ) (z : sphere (0 : ℂ) 1) :
    Tendsto (fun σ ↦ sphereCircleTorusFlow huv ε σ (sphereCircleSlice j hj (KleinBottle.mk t z)))
      atTop (𝓝 (SmoothMappingTorus.mk _ t (-u, -1))) := by
  obtain ⟨γ, hγ0, hγ, -, htop⟩ :=
    exists_isMIntegralCurve_neg_mgradient_sphereCircleHeight_sphereCircleSlice j hε hju z
  simp only [sphereCircleSlice_mk, ← hγ0, sphereCircleTorusFlow_mk hY huv ε hγ]
  exact ((SmoothMappingTorus.isClosedEmbedding_mk _ t).continuous.tendsto _).comp htop

end Slice

/-- **The space of trajectories from `(N, π)` to `(S, π)` is a Klein bottle.** For `v ≠ 0`,
`⟪v, u⟫ = 0` and `ε > 0`, the quotient `𝓜(C, D)` of the set of points on negative gradient
trajectories of `f [t, p, w] = ⟪p, u⟫ + ε Re w` from `C = {[t, u, -1]}` to `D = {[t, -u, -1]}` by
time translation is homeomorphic to the Klein bottle, a linear isometry `j : ℂ → u^⊥` with
`ρ ∘ j = j ∘ conj` existing as `v ≠ 0`
(`TauCeti.exists_linearIsometry_reflection_apply_eq_and_inner_eq_zero`). -/
theorem nonempty_sphereCircleTrajectory_homeomorph (hv : v ≠ 0) (hε : 0 < ε)
    (huv : ⟪v, (u : E)⟫ = 0) :
    Nonempty (Quotient ((sphereCircleTorusFlow huv ε).orbitRelOn
      (sphereCircleConnectingSet huv ε)) ≃ₜ KleinBottle) :=
  have ⟨j, hj, hju⟩ := exists_linearIsometry_reflection_apply_eq_and_inner_eq_zero
    (Fact.out : finrank ℝ E = 2 + 1).ge hv huv
  ⟨sphereCircleTrajectoryHomeomorph hY j hj hε huv hju⟩

/-- The space `𝓜(C, D)` of trajectories from `(N, π)` to `(S, π)` is Hausdorff, being homeomorphic
to the level slice `{f = -ε}` of the connecting set, a subspace of `X`. -/
theorem t2Space_sphereCircleTrajectory (hε : 0 < ε) (huv : ⟪v, (u : E)⟫ = 0) :
    T2Space (Quotient ((sphereCircleTorusFlow huv ε).orbitRelOn
      (sphereCircleConnectingSet huv ε))) :=
  have e := Flow.orbitQuotientHomeomorphLevelSlice (c := -ε)
    (isInvariant_sphereCircleConnectingSet huv ε)
    (contMDiff_sphereCircleTorusHeight huv ε).continuous.continuousOn
    (fun _ hx ↦ strictAnti_sphereCircleTorusHeight_sphereCircleTorusFlow hY hε huv hx)
    (fun _ hx ↦ exists_sphereCircleTorusHeight_sphereCircleTorusFlow_eq hY hε huv hx)
  e.isEmbedding.t2Space

end TauCeti
