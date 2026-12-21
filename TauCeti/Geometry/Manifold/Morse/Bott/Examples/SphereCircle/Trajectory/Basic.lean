/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.SphereCircle.Basic
public import TauCeti.Geometry.Manifold.Instances.KleinBottle
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Gradient
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Sphere.LinearIsometry
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Prod
import TauCeti.Geometry.Manifold.Morse.Trajectory
import TauCeti.Geometry.Manifold.Morse.Sphere.Meridian

/-!
# The trajectories of `z + ε cos θ` between `(N, π)` and `(S, π)` and a Klein bottle

Let `E` be a three-dimensional real inner product space with unit sphere `S²`, `u` a unit vector
and `v ≠ 0` a vector orthogonal to `u`. On `S² × S¹` consider the function

`h (p, w) = ⟪p, u⟫ + ε Re w`, `ε > 0`

(`TauCeti.sphereCircleHeight u ε`), invariant under `τ (p, w) = (ρ p, conj w)` with `ρ` the
reflection across `v^⊥` (`TauCeti.sphereCircleReflection v`). It induces a Morse–Bott function on
the oriented mapping torus `X` of `τ`, with four critical circles
(`TauCeti.isMorseBottFamily_sphereCircleTorusHeight`). This file describes the negative gradient
trajectories from the circle `C = (N, π)` through `[t, u, -1]`, of Morse index `2`, to the circle
`D = (S, π)` through `[t, -u, -1]`, of Morse index `0`, and shows that they correspond to the
points of a level slice, a Klein bottle, although `X`, `C` and `D` are oriented.

Equip `S²` and `S¹` with their round metrics, both invariant under `τ` and the sphere metric also
under the reflections in all the planes containing `u`, and `S² × S¹` with the product metric. The
function does not depend on `t`, so for the metric `dt² + g` on the cover `ℝ × S² × S¹` of `X` its
gradient has no `∂_t` component, and the trajectories through the fibre over `t` are the curves
`σ ↦ [t, γ σ]` for the gradient trajectories `γ` of `h` on `S² × S¹`. This file works with these
curves `γ`; the descent of the metric and of the gradient field to `X` is the subject of
`TauCeti.Geometry.Manifold.Morse.Bott.Examples.SphereCircle.Trajectory.Space`. The
gradient of `h` for the product metric is the product of the gradients of its two summands
(`TauCeti.mgradient_sphereCircleHeight`), so `γ` is a pair of gradient trajectories of the two
summands.

* **The circle coordinate stays at `θ = π`.** The function `ε Re w` decreases along the circle
  component of `γ`, and `w = -1` is its minimum. So a trajectory leaving `C`, where `w = -1`,
  keeps `w = -1` (`IsMIntegralCurve.eq_neg_one_of_neg_mgradient_mul_sphereHeight_one`).
* **Characterization.** Hence `γ` runs from `(u, -1)` to `(-u, -1)` exactly when `w = -1`
  throughout and the sphere component of `γ` avoids the two poles
  (`IsMIntegralCurve.tendsto_atBot_and_tendsto_atTop_neg_mgradient_sphereCircleHeight_iff`).
* **Meridians.** Such a trajectory crosses the equator `⟪p, u⟫ = 0` exactly once
  (`IsMIntegralCurve.existsUnique_sphereHeight_eq_zero_of_neg_mgradient_sphereCircleHeight`), at a
  point `e`, and runs along the meridian through `e`: at height `c` its sphere component is
  `c u + √(1 - c²) e` (`IsMIntegralCurve.coe_fst_eq_of_neg_mgradient_sphereCircleHeight`). So each
  trajectory from `C` to `D` over `[t]` has a longitude `e`, a point of the equator circle.
* **The seam.** Going once around `X`, the point `[t + 1, e, -1]` is `[t, ρ e, -1]`, and `ρ`
  reflects the equator. Choose a linear isometry `j : ℂ → E` onto the plane `u^⊥` with
  `ρ ∘ j = j ∘ conj` (for `E = ℝ³`, `v` the second and `u` the third coordinate vector,
  `j z = (Re z, Im z, 0)`). Then the level slice `[t, z] ↦ [t, j z, -1]` of the trajectory space is
  a closed embedding of the Klein bottle `(ℝ × S¹) / ((t + 1, z) ∼ (t, conj z))` into `X`
  (`TauCeti.sphereCircleSlice`, `TauCeti.isClosedEmbedding_sphereCircleSlice`), with image the
  points `[t, e, -1]` with `e` on the equator (`TauCeti.mem_range_sphereCircleSlice_iff`).

The main theorem (`TauCeti.existsUnique_mk_eq_sphereCircleSlice`) says that for each trajectory
`γ` from `(u, -1)` to `(-u, -1)` and each `t`, the curve `σ ↦ [t, γ σ]` meets this slice in
exactly one point `k` of the Klein bottle, which lies over `[t]` in the base circle
(`TauCeti.proj_eq_of_mk_eq_sphereCircleSlice`); conversely, through every point of the slice passes
such a curve
(`TauCeti.exists_isMIntegralCurve_neg_mgradient_sphereCircleHeight_sphereCircleSlice`). The curve
`[t, γ]` through `k` starts at the point `[t, u, -1]` of `C` and ends at the point `[t, -u, -1]` of
`D`, both over `[t]`.

This is the correspondence behind the description of the space `𝓜(C, D)` of unparametrized
trajectories as the Klein bottle, of dimension `2 - 0 + 1 - 1 = 2`, with both endpoint maps
`𝓜(C, D) → C` and `𝓜(C, D) → D` its projection to the base circle. That identification, which
also needs the descent of the metric to `X`, so that the curves `[t, γ]` are the trajectories on
`X`, and the uniqueness of integral curves there, so that distinct trajectories meet the slice in
distinct points, is made in
`TauCeti.Geometry.Manifold.Morse.Bott.Examples.SphereCircle.Trajectory.Space`.

The Klein bottle is not orientable, while `X`, `C` and `D` are; its orientation local system is
that of the negative normal plane bundle of `C`, which has monodromy `-1`
(`TauCeti.isEmpty_vectorBundleOrientation_negativeNormalSpace_sphereCircleCriticalCircle`). The
identification of these two local systems through the determinant of the trajectory space is not
made here.

## Main definitions

* `TauCeti.sphereCircleSlice`: the level slice `[t, z] ↦ [t, j z, -1]` of the trajectories from
  `C` to `D`, a map from the Klein bottle to the mapping torus.

## Main results

* `TauCeti.mgradient_sphereCircleHeight`: the gradient of `h` for the product metric.
* `IsMIntegralCurve.tendsto_atBot_and_tendsto_atTop_neg_mgradient_sphereCircleHeight_iff`: the
  trajectories from `(u, -1)` to `(-u, -1)` on `S² × S¹`.
* `IsMIntegralCurve.coe_fst_eq_of_neg_mgradient_sphereCircleHeight`: they run along meridians.
* `TauCeti.isClosedEmbedding_sphereCircleSlice`: the slice is a closed embedding of the Klein
  bottle.
* `TauCeti.mem_range_sphereCircleSlice_iff`: its image is the set of points `[t, e, -1]` with `e`
  on the equator.
* `TauCeti.existsUnique_mk_eq_sphereCircleSlice`: each curve `[t, γ]` from `C` to `D` meets the
  slice exactly once.
* `TauCeti.exists_linearIsometry_reflection_apply_eq_and_inner_eq_zero`: for `v ≠ 0` a linear
  isometry `j` defining the slice exists.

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
local instance instFiniteDimensionalSphereCircleTrajectory : FiniteDimensional ℝ E :=
  .of_fact_finrank_eq_succ 2

/-! ### The gradient for the product metric -/

/-- `ε` times the height `Re w` on the circle is smooth. -/
private theorem contMDiff_mul_sphereHeight_one (ε : ℝ) {m : WithTop ℕ∞} :
    ContMDiff (𝓡 1) 𝓘(ℝ) m ((ε * ·) ∘ sphereHeight (1 : sphere (0 : ℂ) 1)) :=
  (contDiff_const.mul contDiff_id).contMDiff.comp (contMDiff_sphereHeight 1)

/-- **The gradient of `h(p, w) = ⟪p, u⟫ + ε Re w` for the product of the round metrics** is the
product of the gradient of the height `⟪p, u⟫` on the sphere and the gradient of `ε Re w` on the
circle. -/
theorem mgradient_sphereCircleHeight (u : sphere (0 : E) 1) (ε : ℝ) :
    mgradient ((𝓡 2).prod (𝓡 1)) (sphereCircleHeight u ε) =
      prodVectorField (mgradient (𝓡 2) (sphereHeight u))
        (mgradient (𝓡 1) ((ε * ·) ∘ sphereHeight (1 : sphere (0 : ℂ) 1))) := by
  rw [sphereCircleHeight_eq_add]
  exact mgradient_comp_fst_add_comp_snd
    ((contMDiff_sphereHeight (m := 1) u).mdifferentiable one_ne_zero)
    ((contMDiff_mul_sphereHeight_one (m := 1) ε).mdifferentiable one_ne_zero)

variable {u : sphere (0 : E) 1} {ε : ℝ} {γ : ℝ → sphere (0 : E) 1 × sphere (0 : ℂ) 1}

/-- **Gradient trajectories on `S² × S¹`** for the product of the round metrics are the pairs of a
gradient trajectory of the height `⟪p, u⟫` on the sphere and one of `ε Re w` on the circle. -/
theorem isMIntegralCurve_neg_mgradient_sphereCircleHeight_iff :
    IsMIntegralCurve γ (-mgradient ((𝓡 2).prod (𝓡 1)) (sphereCircleHeight u ε)) ↔
      IsMIntegralCurve (fun s ↦ (γ s).1) (-mgradient (𝓡 2) (sphereHeight u)) ∧
        IsMIntegralCurve (fun s ↦ (γ s).2)
          (-mgradient (𝓡 1) ((ε * ·) ∘ sphereHeight (1 : sphere (0 : ℂ) 1))) := by
  rw [mgradient_sphereCircleHeight, ← prodVectorField_neg, isMIntegralCurve_prodVectorField_iff]

/-! ### The circle coordinate -/

/-- **A trajectory on the circle leaving the minimum stays there.** A negative gradient trajectory
of `ε Re w`, for `ε > 0`, which converges to the minimum `-1` as `s → -∞` is constant at `-1`. -/
theorem _root_.IsMIntegralCurve.eq_neg_one_of_neg_mgradient_mul_sphereHeight_one
    {w : ℝ → sphere (0 : ℂ) 1} (hε : 0 < ε)
    (hw : IsMIntegralCurve w (-mgradient (𝓡 1) ((ε * ·) ∘ sphereHeight (1 : sphere (0 : ℂ) 1))))
    (hlim : Tendsto w atBot (𝓝 (-1))) (s : ℝ) : w s = -1 := by
  have hg := contMDiff_mul_sphereHeight_one (m := 1) ε
  -- The function does not increase along `w` and is already minimal at `-∞`.
  have hanti := hw.antitone_comp_neg_mgradient (hg.mdifferentiable one_ne_zero)
  have hle : ε * sphereHeight 1 (w s) ≤ ε * sphereHeight 1 (-1) :=
    ge_of_tendsto ((hg.continuous.tendsto _).comp hlim)
      ((eventually_le_atBot s).mono fun t ht ↦ hanti ht)
  rw [sphereHeight_eq_neg_one_iff.2 rfl] at hle
  exact sphereHeight_eq_neg_one_iff.1
    (le_antisymm (le_of_mul_le_mul_left hle hε) (neg_one_le_sphereHeight 1 _))

/-! ### Trajectories from `(u, -1)` to `(-u, -1)` -/

/-- **The trajectories from `(N, π)` to `(S, π)`.** For `ε > 0`, a negative gradient trajectory `γ`
of `h(p, w) = ⟪p, u⟫ + ε Re w` on `S² × S¹`, for the product of the round metrics, runs from
`(u, -1)` to `(-u, -1)` exactly when its circle coordinate stays at `w = -1` and its sphere
coordinate is not a pole. -/
theorem _root_.IsMIntegralCurve.tendsto_atBot_and_tendsto_atTop_neg_mgradient_sphereCircleHeight_iff
    (hε : 0 < ε)
    (hγ : IsMIntegralCurve γ (-mgradient ((𝓡 2).prod (𝓡 1)) (sphereCircleHeight u ε))) :
    Tendsto γ atBot (𝓝 (u, -1)) ∧ Tendsto γ atTop (𝓝 (-u, -1)) ↔
      (∀ s, (γ s).2 = -1) ∧ sphereHeight u (γ 0).1 ∈ Ioo (-1) 1 := by
  obtain ⟨hγ₁, hγ₂⟩ := isMIntegralCurve_neg_mgradient_sphereCircleHeight_iff.1 hγ
  constructor
  · rintro ⟨hbot, htop⟩
    refine ⟨hγ₂.eq_neg_one_of_neg_mgradient_mul_sphereHeight_one hε
      ((continuous_snd.tendsto _).comp hbot), ?_⟩
    have hbot₁ : Tendsto (fun s ↦ (γ s).1) atBot (𝓝 u) := (continuous_fst.tendsto _).comp hbot
    have htop₁ : Tendsto (fun s ↦ (γ s).1) atTop (𝓝 (-u)) := (continuous_fst.tendsto _).comp htop
    -- Through a pole the sphere coordinate would be constant, with a single limit.
    refine sphereHeight_mem_Ioo_iff.2 ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simp only [hγ₁.apply_eq_of_neg_mgradient_sphereHeight (.inl h), h] at htop₁
      exact ne_neg_of_mem_unit_sphere ℝ u (tendsto_nhds_unique tendsto_const_nhds htop₁)
    · simp only [hγ₁.apply_eq_of_neg_mgradient_sphereHeight (.inr h), h] at hbot₁
      exact ne_neg_of_mem_unit_sphere ℝ u (tendsto_nhds_unique tendsto_const_nhds hbot₁).symm
  · rintro ⟨h₂, h₁⟩
    have hsnd (l : Filter ℝ) : Tendsto (fun s ↦ (γ s).2) l (𝓝 (-1)) := by
      simp only [h₂]
      exact tendsto_const_nhds
    -- The sphere coordinate runs along a meridian from `u` to `-u`.
    have hγ' : IsMIntegralCurve (fun s ↦ (γ s).1) (-mgradient (𝓡 2) (id ∘ sphereHeight u)) := by
      rwa [id_comp]
    have hsymm (w : E) (_ : ⟪w, (u : E)⟫ = 0) :
        IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) (ℝ ∙ w)ᗮ.reflection.unitSphereEquiv :=
      LinearIsometryEquiv.isLocalRiemannianIsometry_unitSphereEquiv _
    have hbot := hγ'.tendsto_atBot_of_neg_mgradient_comp_sphereHeight_of_deriv_pos hsymm
      contDiff_id le_rfl le_rfl h₁ (fun _ _ ↦ by simp) (.inl rfl)
    have htop := hγ'.tendsto_atTop_of_neg_mgradient_comp_sphereHeight_of_deriv_pos hsymm
      contDiff_id le_rfl le_rfl h₁ (fun _ _ ↦ by simp) (.inl rfl)
    simp only [one_pow, neg_one_sq, sub_self, Real.sqrt_zero, zero_div, zero_smul, add_zero,
      one_smul, neg_smul] at hbot htop
    exact ⟨(tendsto_subtype_rng.2 hbot).prodMk_nhds (hsnd _),
      (tendsto_subtype_rng.2 (by rwa [coe_neg_sphere])).prodMk_nhds (hsnd _)⟩

section Crossing

variable (hε : 0 < ε)
  (hγ : IsMIntegralCurve γ (-mgradient ((𝓡 2).prod (𝓡 1)) (sphereCircleHeight u ε)))
  (hbot : Tendsto γ atBot (𝓝 (u, -1))) (htop : Tendsto γ atTop (𝓝 (-u, -1)))
include hε hγ hbot htop

/-- **A trajectory from `(N, π)` to `(S, π)` crosses the equator exactly once.** Its sphere
coordinate has height `⟪p, u⟫ = 0` at exactly one time. -/
theorem
    _root_.IsMIntegralCurve.existsUnique_sphereHeight_eq_zero_of_neg_mgradient_sphereCircleHeight :
    ∃! σ, sphereHeight u (γ σ).1 = 0 := by
  have h₁ := ((hγ.tendsto_atBot_and_tendsto_atTop_neg_mgradient_sphereCircleHeight_iff hε).1
    ⟨hbot, htop⟩).2
  -- The height decreases strictly from `1` to `-1`.
  have hanti := (isMIntegralCurve_neg_mgradient_sphereCircleHeight_iff.1
    hγ).1.strictAnti_sphereHeight_comp_of_neg_mgradient_sphereHeight h₁
  have hcont : Continuous fun s ↦ sphereHeight u (γ s).1 :=
    (continuous_sphereHeight u).comp
      (continuous_fst.comp hγ.continuous)
  -- The height tends to `1` at `-∞` and to `-1` at `+∞`, so it takes the value `0`.
  have hb : Tendsto (fun s ↦ sphereHeight u (γ s).1) atBot (𝓝 1) := by
    have := ((continuous_sphereHeight u).tendsto u).comp
      ((continuous_fst.tendsto _).comp hbot)
    rwa [sphereHeight_eq_one_iff.2 rfl] at this
  have ht : Tendsto (fun s ↦ sphereHeight u (γ s).1) atTop (𝓝 (-1)) := by
    have := ((continuous_sphereHeight u).tendsto (-u)).comp
      ((continuous_fst.tendsto _).comp htop)
    rwa [sphereHeight_eq_neg_one_iff.2 rfl] at this
  obtain ⟨a, ha⟩ := (hb.eventually (lt_mem_nhds zero_lt_one)).exists
  obtain ⟨b, hb'⟩ := (ht.eventually (gt_mem_nhds neg_one_lt_zero)).exists
  obtain ⟨σ, hσ⟩ := intermediate_value_univ b a hcont ⟨hb'.le, ha.le⟩
  exact ⟨σ, hσ, fun τ hτ ↦ hanti.injective (hτ.trans hσ.symm)⟩

omit hε hbot htop in
/-- **A trajectory from `(N, π)` to `(S, π)` runs along a meridian.** If its sphere coordinate
crosses the equator at the point `e = p(σ)`, then at every time its sphere coordinate is the point
`c u + √(1 - c²) e` of the meridian through `e` at the height `c = ⟪p, u⟫`. So the sphere
coordinate runs along the meridian through `e`. -/
theorem _root_.IsMIntegralCurve.coe_fst_eq_of_neg_mgradient_sphereCircleHeight {σ : ℝ}
    (hσ : sphereHeight u (γ σ).1 = 0) (s : ℝ) :
    ((γ s).1 : E) = sphereHeight u (γ s).1 • (u : E) +
      √(1 - sphereHeight u (γ s).1 ^ 2) • ((γ σ).1 : E) := by
  have hγ₁ := (isMIntegralCurve_neg_mgradient_sphereCircleHeight_iff.1 hγ).1
  have hδ : IsMIntegralCurve (fun r ↦ (γ (r + σ)).1) (-mgradient (𝓡 2) (id ∘ sphereHeight u)) := by
    rw [id_comp]
    exact hγ₁.comp_add σ
  have hcrit : (γ (0 + σ)).1 ∉ criticalPoints (𝓡 2) (id ∘ sphereHeight u) := by
    have h : sphereHeight u (γ σ).1 ∈ Ioo (-1) 1 := by
      rw [hσ]
      norm_num
    rw [mem_criticalPoints, id_comp, mvfderiv_sphereHeight_eq_zero_iff, zero_add]
    exact not_or.2 (sphereHeight_mem_Ioo_iff.1 h)
  have h := hδ.coe_eq_of_neg_mgradient_comp_sphereHeight
    (fun _ _ ↦ LinearIsometryEquiv.isLocalRiemannianIsometry_unitSphereEquiv _) contDiff_id hcrit
    (s - σ)
  have hσ' : ⟪((γ σ).1 : E), (u : E)⟫ = 0 := by rwa [sphereHeight_apply] at hσ
  simpa [sub_add_cancel, hσ'] using h

end Crossing

/-! ### The level slice of the trajectory space -/

section Slice

variable {v : E} (j : ℂ →ₗᵢ[ℝ] E)

/-- If a linear isometry `j : ℂ → E` intertwines complex conjugation with the reflection `ρ` across
`v^⊥`, the map `z ↦ (j z, -1)` from the circle to `S² × S¹` intertwines complex conjugation with
`τ = TauCeti.sphereCircleReflection v`. -/
theorem semiconj_sphereCircleReflection
    (hj : ∀ z, (ℝ ∙ v)ᗮ.reflection (j z) = j (starRingEnd ℂ z)) :
    Semiconj (fun z : sphere (0 : ℂ) 1 ↦ (j.unitSphereMap z, (-1 : sphere (0 : ℂ) 1)))
      conjCircleDiffeomorph (sphereCircleReflection v) := fun z ↦ by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp [coe_conjCircleDiffeomorph, hj]
  · simp [Metric.unitSphere.coe_one]

variable (hj : ∀ z, (ℝ ∙ v)ᗮ.reflection (j z) = j (starRingEnd ℂ z))

/-- **The level slice of the trajectories from `(N, π)` to `(S, π)`.** For a linear isometry
`j : ℂ → E` with `ρ ∘ j = j ∘ conj`, the map `[t, z] ↦ [t, j z, -1]` from the Klein bottle
`(ℝ × S¹) / ((t + 1, z) ∼ (t, conj z))` to the mapping torus of `τ`. When `j` maps `ℂ` onto the
plane `u^⊥`, its image is the set of points `[t, e, -1]` with `e` on the equator, the level
`⟪p, u⟫ = 0` of the trajectories from `(N, π)` to `(S, π)`. -/
def sphereCircleSlice : KleinBottle → SmoothMappingTorus (sphereCircleReflection v) :=
  SmoothMappingTorus.map _ _ _ (semiconj_sphereCircleReflection j hj)

/-- The slice sends `[t, z]` to `[t, j z, -1]`. -/
@[simp]
theorem sphereCircleSlice_mk (t : ℝ) (z : sphere (0 : ℂ) 1) :
    sphereCircleSlice j hj (KleinBottle.mk t z) =
      SmoothMappingTorus.mk (sphereCircleReflection v) t (j.unitSphereMap z, -1) :=
  SmoothMappingTorus.map_mk _ _ _ _ t z

/-- The slice lies over the base circle. -/
@[simp]
theorem proj_sphereCircleSlice (k : KleinBottle) :
    SmoothMappingTorus.proj _ (sphereCircleSlice j hj k) = SmoothMappingTorus.proj _ k :=
  SmoothMappingTorus.proj_map _ _ _ _ k

/-- The slice is injective. -/
theorem sphereCircleSlice_injective : Injective (sphereCircleSlice j hj) :=
  SmoothMappingTorus.map_injective _ _ _ _ fun _ _ h ↦
    j.isometry_unitSphereMap.injective (congrArg Prod.fst h)

/-- The slice is continuous. -/
theorem continuous_sphereCircleSlice : Continuous (sphereCircleSlice j hj) :=
  SmoothMappingTorus.continuous_map _ _ _ _ (j.continuous_unitSphereMap.prodMk continuous_const)

/-- **The slice is a closed embedding of the Klein bottle** into the mapping torus of `τ`. -/
theorem isClosedEmbedding_sphereCircleSlice : IsClosedEmbedding (sphereCircleSlice j hj) :=
  -- A continuous injective map from the compact Klein bottle.
  (continuous_sphereCircleSlice j hj).isClosedEmbedding (sphereCircleSlice_injective j hj)

/-! ### Trajectories and the level slice -/

variable {u : sphere (0 : E) 1} {ε : ℝ} {γ : ℝ → sphere (0 : E) 1 × sphere (0 : ℂ) 1}

/-- **The image of the slice.** If the linear isometry `j : ℂ → E` takes values in `u^⊥`, the
image of the slice is the set of points `[t, e, -1]` with `e` on the equator `⟪p, u⟫ = 0`. -/
theorem mem_range_sphereCircleSlice_iff (hju : ∀ z, ⟪j z, (u : E)⟫ = 0)
    {x : SmoothMappingTorus (sphereCircleReflection v)} :
    x ∈ range (sphereCircleSlice j hj) ↔ ∃ (t : ℝ) (e : sphere (0 : E) 1),
      sphereHeight u e = 0 ∧ SmoothMappingTorus.mk (sphereCircleReflection v) t (e, -1) = x := by
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨⟨t, z⟩, rfl⟩ := SmoothMappingTorus.uncurry_mk_surjective conjCircleDiffeomorph k
    refine ⟨t, j.unitSphereMap z, ?_, (sphereCircleSlice_mk j hj t z).symm⟩
    rw [sphereHeight_apply, LinearIsometry.coe_unitSphereMap_apply, hju]
  · rintro ⟨t, e, he, rfl⟩
    rw [sphereHeight_apply] at he
    obtain ⟨z, rfl⟩ := j.exists_unitSphereMap_eq_of_inner_eq_zero Complex.finrank_real_complex
      (ne_zero_of_mem_unit_sphere u) hju he
    exact ⟨KleinBottle.mk t z, sphereCircleSlice_mk j hj t z⟩

/-- **Each trajectory from `(N, π)` to `(S, π)` meets the level slice exactly once.** Let `ε > 0`,
let `v` be orthogonal to `u`, and let the linear isometry `j : ℂ → E` take values in `u^⊥` and
satisfy `ρ ∘ j = j ∘ conj`. Let `γ` be a negative gradient trajectory of
`h(p, w) = ⟪p, u⟫ + ε Re w` on `S² × S¹` for the product of the round metrics, from `(u, -1)` to
`(-u, -1)`, and let `t : ℝ`. Then the curve `σ ↦ [t, γ σ]` in the mapping torus `X`, from the
point `[t, u, -1]` of the critical circle `C = (N, π)` to the point `[t, -u, -1]` of
`D = (S, π)`, meets the level slice `TauCeti.sphereCircleSlice` in exactly one point `k` of the
Klein bottle, which lies over `[t]` (`TauCeti.proj_eq_of_mk_eq_sphereCircleSlice`). Every point of
the slice lies on such a curve
(`TauCeti.exists_isMIntegralCurve_neg_mgradient_sphereCircleHeight_sphereCircleSlice`).

For the metric `dt² + g` on `X`, these curves are the trajectories of the induced function from `C`
to `D` (`TauCeti.sphereCircleTorusFlow_mk`), and the space of unparametrized trajectories from `C`
to `D` is the Klein bottle (`TauCeti.sphereCircleTrajectoryHomeomorph`). -/
theorem existsUnique_mk_eq_sphereCircleSlice (hε : 0 < ε) (huv : ⟪v, (u : E)⟫ = 0)
    (hju : ∀ z, ⟪j z, (u : E)⟫ = 0)
    (hγ : IsMIntegralCurve γ (-mgradient ((𝓡 2).prod (𝓡 1)) (sphereCircleHeight u ε)))
    (hbot : Tendsto γ atBot (𝓝 (u, -1))) (htop : Tendsto γ atTop (𝓝 (-u, -1))) (t : ℝ) :
    ∃! k : KleinBottle, ∃ σ,
      SmoothMappingTorus.mk (sphereCircleReflection v) t (γ σ) = sphereCircleSlice j hj k := by
  have h₂ := ((hγ.tendsto_atBot_and_tendsto_atTop_neg_mgradient_sphereCircleHeight_iff hε).1
    ⟨hbot, htop⟩).1
  obtain ⟨σ₀, hσ₀, huniq⟩ :=
    hγ.existsUnique_sphereHeight_eq_zero_of_neg_mgradient_sphereCircleHeight hε hbot htop
  obtain ⟨k₀, hk₀⟩ := (mem_range_sphereCircleSlice_iff j hj hju).2
    ⟨t, (γ σ₀).1, hσ₀, by rw [← h₂ σ₀]⟩
  refine ⟨k₀, ⟨σ₀, hk₀.symm⟩, fun k ⟨σ, hσ⟩ ↦ ?_⟩
  -- The induced function takes the value `-ε` on the slice, so `σ` is the equator crossing.
  have hF := congrArg (sphereCircleTorusHeight huv ε) hσ
  obtain ⟨⟨s, z'⟩, rfl⟩ := SmoothMappingTorus.uncurry_mk_surjective conjCircleDiffeomorph k
  have hσσ₀ : σ = σ₀ := by
    refine huniq σ ?_
    simp only [uncurry_apply_pair, sphereCircleSlice_mk, sphereCircleTorusHeight_mk,
      sphereCircleHeight_apply, h₂ σ] at hF
    rw [sphereHeight_apply]
    simpa [hju z'] using hF
  exact sphereCircleSlice_injective j hj (hσ.symm.trans (hσσ₀ ▸ hk₀.symm))

/-- **The slice point over `[t, x]` lies over `[t]`.** If the point `[t, x]` of the mapping torus
is the image of the point `k` of the Klein bottle under the slice, then `k` lies over `[t]` in the
base circle `ℝ / ℤ`. -/
theorem proj_eq_of_mk_eq_sphereCircleSlice {t : ℝ} {x : sphere (0 : E) 1 × sphere (0 : ℂ) 1}
    {k : KleinBottle}
    (h : SmoothMappingTorus.mk (sphereCircleReflection v) t x = sphereCircleSlice j hj k) :
    SmoothMappingTorus.proj _ k = t := by
  rw [← proj_sphereCircleSlice j hj, ← h, SmoothMappingTorus.proj_mk]

/-- **Every point of the slice lies on a trajectory from `(N, π)` to `(S, π)`.** For `ε > 0` and a
linear isometry `j : ℂ → E` with values in `u^⊥`, the negative gradient trajectory of
`h(p, w) = ⟪p, u⟫ + ε Re w` through `(j z, -1)`, for the product of the round metrics, runs from
`(u, -1)` to `(-u, -1)`. -/
theorem exists_isMIntegralCurve_neg_mgradient_sphereCircleHeight_sphereCircleSlice
    (hε : 0 < ε) (hju : ∀ z, ⟪j z, (u : E)⟫ = 0) (z : sphere (0 : ℂ) 1) :
    ∃ γ : ℝ → sphere (0 : E) 1 × sphere (0 : ℂ) 1, γ 0 = (j.unitSphereMap z, -1) ∧
      IsMIntegralCurve γ (-mgradient ((𝓡 2).prod (𝓡 1)) (sphereCircleHeight u ε)) ∧
      Tendsto γ atBot (𝓝 (u, -1)) ∧ Tendsto γ atTop (𝓝 (-u, -1)) := by
  have hX := contMDiff_neg_mgradient_one (contMDiff_sphereCircleHeight u ε)
  obtain ⟨γ, hγ0, hγ⟩ := (isCompleteVectorField_of_compactSpace hX).exists_isMIntegralCurve hX
    (j.unitSphereMap z, -1)
  refine ⟨γ, hγ0, hγ, (hγ.tendsto_atBot_and_tendsto_atTop_neg_mgradient_sphereCircleHeight_iff
    hε).2 ⟨fun s ↦ ?_, ?_⟩⟩
  · -- The circle coordinate starts at the critical point `-1` of `ε Re w`, so it stays there.
    have hγ₂ := (isMIntegralCurve_neg_mgradient_sphereCircleHeight_iff.1 hγ).2
    have hcrit :
        (γ 0).2 ∈ criticalPoints (𝓡 1) ((ε * ·) ∘ sphereHeight (1 : sphere (0 : ℂ) 1)) := by
      rw [mem_criticalPoints, mvfderiv_scalar_comp (φ := fun x ↦ ε * x)
        ((contMDiff_sphereHeight (m := 1) 1).mdifferentiableAt one_ne_zero) (by fun_prop),
        (mvfderiv_sphereHeight_eq_zero_iff 1 _).2 (.inr (by rw [hγ0])), smul_zero]
    rw [hγ₂.apply_eq_of_mem_criticalPoints_neg_mgradient (contMDiff_mul_sphereHeight_one ε)
      hcrit s, hγ0]
  · rw [hγ0, sphereHeight_apply]
    simp [hju z]

/-- **A plane isometry for the slice.** If `v ≠ 0` is orthogonal to the unit vector `u`, some
linear isometry `j : ℂ → E` with values in `u^⊥` satisfies `ρ ∘ j = j ∘ conj` for the reflection
`ρ` across `v^⊥`: it sends `1` to a unit vector orthogonal to `u` and `v`, and `i` to `v / ‖v‖`.
So the slice `TauCeti.sphereCircleSlice` of the trajectories from `(N, π)` to `(S, π)` exists
whenever `v ≠ 0`. -/
theorem exists_linearIsometry_reflection_apply_eq_and_inner_eq_zero (hv : v ≠ 0)
    (huv : ⟪v, (u : E)⟫ = 0) :
    ∃ j : ℂ →ₗᵢ[ℝ] E,
      (∀ z, (ℝ ∙ v)ᗮ.reflection (j z) = j (starRingEnd ℂ z)) ∧ ∀ z, ⟪j z, (u : E)⟫ = 0 := by
  -- A nonzero vector `w₀` orthogonal to `u` and `v`, as `E` has dimension three.
  obtain ⟨w₀, hw₀, hw₀0⟩ := exists_ne_zero_mem_orthogonal_pair
    (Fact.out : finrank ℝ E = 2 + 1).ge (u : E) v
  have hw₀u : ⟪(u : E), w₀⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp)) hw₀
  have hw₀v : ⟪v, w₀⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp)) hw₀
  -- The images `w` of `1` and `v'` of `i`.
  set w := ‖w₀‖⁻¹ • w₀
  set v' := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := norm_smul_inv_norm hw₀0
  have hv' : ‖v'‖ = 1 := norm_smul_inv_norm hv
  have hwv' : ⟪w, v'⟫ = 0 := by
    simp [w, v', inner_smul_left, inner_smul_right, real_inner_comm, hw₀v]
  have hwu : ⟪w, (u : E)⟫ = 0 := by rw [real_inner_comm]; simp [w, inner_smul_right, hw₀u]
  have hv'u : ⟪v', (u : E)⟫ = 0 := by simp [v', inner_smul_left, huv]
  -- `ρ` is the reflection across `(j i)^⊥`, as `j i = v'` spans the line `ℝ ∙ v`.
  have hspan : ℝ ∙ v' = ℝ ∙ v := Submodule.span_singleton_smul_eq
    (isUnit_iff_ne_zero.2 (inv_ne_zero (norm_ne_zero_iff.2 hv))) v
  clear_value w v'
  let j : ℂ →ₗᵢ[ℝ] E :=
    { toLinearMap := Complex.reLm.smulRight w + Complex.imLm.smulRight v'
      norm_map' := fun z ↦ by
        -- `‖Re z • w + Im z • v'‖² = (Re z)² + (Im z)²`, since `w` and `v'` are orthonormal.
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        have h := norm_add_sq_eq_norm_sq_add_norm_sq_real
          (x := z.re • w) (y := z.im • v') (by simp [inner_smul_left, inner_smul_right, hwv'])
        simp only [LinearMap.add_apply, LinearMap.smulRight_apply, Complex.reLm_coe,
          Complex.imLm_coe]
        rw [sq, h, norm_smul, norm_smul, hw, hv', Complex.sq_norm, Complex.normSq_apply]
        simp only [Real.norm_eq_abs, mul_one, abs_mul_abs_self] }
  have hjI : j Complex.I = v' := by simp [j]
  refine ⟨j, fun z ↦ ?_, fun z ↦ ?_⟩
  · simpa only [hjI, hspan] using j.reflection_orthogonal_singleton_map_I z
  · simp [j, inner_add_left, inner_smul_left, hwu, hv'u]

end Slice

end TauCeti
