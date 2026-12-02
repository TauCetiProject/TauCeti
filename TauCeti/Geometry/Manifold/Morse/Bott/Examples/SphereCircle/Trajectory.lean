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
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.IntegralCurve.Prod
import TauCeti.Geometry.Manifold.Morse.Sphere.Meridian

/-!
# The trajectories of `z + ε cos θ` between `(N, π)` and `(S, π)` form a Klein bottle

Let `E` be a three-dimensional real inner product space with unit sphere `S²`, `u` a unit vector
and `v ≠ 0` a vector orthogonal to `u`. On `S² × S¹` consider the function

`h (p, w) = ⟪p, u⟫ + ε Re w`, `ε > 0`

(`TauCeti.sphereCircleHeight u ε`), invariant under `τ (p, w) = (ρ p, conj w)` with `ρ` the
reflection across `v^⊥` (`TauCeti.sphereCircleReflection v`). It induces a Morse–Bott function on
the oriented mapping torus `X` of `τ`, with four critical circles
(`TauCeti.isMorseBottFamily_sphereCircleTorusHeight`). This file describes the negative gradient
trajectories from the circle `C = (N, π)` through `[t, u, -1]`, of Morse index `2`, to the circle
`D = (S, π)` through `[t, -u, -1]`, of Morse index `0`, and shows that they form a Klein bottle,
although `X`, `C` and `D` are oriented.

Equip `S²` and `S¹` with their round metrics, both invariant under `τ` and the sphere metric also
under the reflections in all the planes containing `u`, and `S² × S¹` with the product metric. The
function does not depend on `t`, so for the metric `dt² + g` on the cover `ℝ × S² × S¹` of `X` its
gradient has no `∂_t` component, and the trajectories through the fibre over `t` are the curves
`σ ↦ [t, γ σ]` for the gradient trajectories `γ` of `h` on `S² × S¹`. This file works with these
curves `γ`; the descent of the metric and of the gradient field to `X` is not constructed here. The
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
  `c u + √(1 - c²) e` (`IsMIntegralCurve.coe_fst_eq_of_neg_mgradient_sphereCircleHeight`). So the
  trajectories from `C` to `D` over `[t]` are parametrized by their longitude `e`, a point of the
  equator circle.
* **The seam.** Going once around `X`, the point `[t + 1, e, -1]` is `[t, ρ e, -1]`, and `ρ`
  reflects the equator. Choose a linear isometry `j : ℂ → E` onto the plane `u^⊥` with
  `ρ ∘ j = j ∘ conj` (for `E = ℝ³`, `v` the second and `u` the third coordinate vector,
  `j z = (Re z, Im z, 0)`). Then the level slice `[t, z] ↦ [t, j z, -1]` of the trajectory space is
  a closed embedding of the Klein bottle `(ℝ × S¹) / ((t + 1, z) ∼ (t, conj z))` into `X`
  (`TauCeti.sphereCircleSlice`, `TauCeti.isClosedEmbedding_sphereCircleSlice`).

The main theorem (`TauCeti.existsUnique_mk_eq_sphereCircleSlice`) says that each trajectory
`[t, γ]` from `C` to `D` meets this slice in exactly one point `k` of the Klein bottle, which lies
over `[t]` in the base circle; conversely, through every point of the slice passes such a
trajectory (`TauCeti.exists_isMIntegralCurve_neg_mgradient_sphereCircleHeight_sphereCircleSlice`).
So the space `𝓜(C, D)` of unparametrized trajectories is the Klein bottle, of dimension
`2 - 0 + 1 - 1 = 2`, and both endpoint maps `𝓜(C, D) → C` and `𝓜(C, D) → D` are its
projection to the base circle: the trajectory `[t, γ]` through `k` starts at the point
`[t, u, -1]` of `C` and ends at the point `[t, -u, -1]` of `D`, and `k` lies over `[t]`
(`TauCeti.proj_eq_of_mk_eq_sphereCircleSlice`).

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
* `TauCeti.existsUnique_mk_eq_sphereCircleSlice`: each trajectory from `C` to `D` meets the slice
  exactly once.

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

/-- The round metric on a sphere is in particular `C¹`. -/
private theorem isContMDiffRiemannianBundle_one_sphere {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {n : ℕ} [Fact (finrank ℝ F = n + 1)] :
    IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun y : sphere (0 : F) 1 ↦ TangentSpace (𝓡 n) y) :=
  IsContMDiffRiemannianBundle.of_le le_top

attribute [local instance] isContMDiffRiemannianBundle_one_sphere

/-! ### The gradient for the product metric -/

/-- `ε` times the height `Re w` on the circle is smooth. -/
private theorem contMDiff_mul_sphereHeight_one (ε : ℝ) {m : WithTop ℕ∞} :
    ContMDiff (𝓡 1) 𝓘(ℝ) m ((ε * ·) ∘ sphereHeight (1 : sphere (0 : ℂ) 1)) :=
  (contDiff_const.mul contDiff_id).contMDiff.comp (contMDiff_sphereHeight 1)

omit [Fact (finrank ℝ E = 2 + 1)] in
/-- The function `h` is the sum of the height on the sphere and `ε` times the height on the
circle. -/
private theorem sphereCircleHeight_eq_add (u : sphere (0 : E) 1) (ε : ℝ) :
    sphereCircleHeight u ε =
      sphereHeight u ∘ Prod.fst + ((ε * ·) ∘ sphereHeight (1 : sphere (0 : ℂ) 1)) ∘ Prod.snd :=
  funext fun x ↦ by simp [sphereCircleHeight_apply, sphereHeight_apply]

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
of `ε Re w`, for `ε > 0`, which converges to the minimum `-1` as `s → -∞` is constant: the function
does not increase along it and is already minimal at `-∞`. -/
theorem _root_.IsMIntegralCurve.eq_neg_one_of_neg_mgradient_mul_sphereHeight_one
    {w : ℝ → sphere (0 : ℂ) 1} (hε : 0 < ε)
    (hw : IsMIntegralCurve w (-mgradient (𝓡 1) ((ε * ·) ∘ sphereHeight (1 : sphere (0 : ℂ) 1))))
    (hlim : Tendsto w atBot (𝓝 (-1))) (s : ℝ) : w s = -1 := by
  have hg := contMDiff_mul_sphereHeight_one (m := 1) ε
  have hanti : Antitone (((ε * ·) ∘ sphereHeight (1 : sphere (0 : ℂ) 1)) ∘ w) :=
    hw.antitone_comp (fun _ ↦ hg.mdifferentiableAt one_ne_zero) fun _ ↦ by
      rw [Pi.neg_apply, mvfderiv_apply_neg_mgradient, neg_nonpos]
      positivity
  have hle : ε * sphereHeight 1 (w s) ≤ ε * sphereHeight 1 (-1) :=
    ge_of_tendsto ((hg.continuous.tendsto _).comp hlim)
      ((eventually_le_atBot s).mono fun t ht ↦ hanti ht)
  rw [sphereHeight_eq_neg_one_iff.2 rfl] at hle
  exact sphereHeight_eq_neg_one_iff.1
    (le_antisymm (le_of_mul_le_mul_left hle hε) (neg_one_le_sphereHeight 1 _))

/-! ### The sphere coordinate -/

/-- A negative gradient trajectory of the height through a pole is constant. -/
private theorem eq_of_isMIntegralCurve_neg_mgradient_sphereHeight {p : ℝ → sphere (0 : E) 1}
    (hp : IsMIntegralCurve p (-mgradient (𝓡 2) (sphereHeight u))) {t₀ : ℝ}
    (h : p t₀ = u ∨ p t₀ = -u) (s : ℝ) : p s = p t₀ :=
  hp.apply_eq_of_eq_zero
    (contMDiff_neg_mgradient_one (contMDiff_sphereHeight (m := 2) u)).contMDiffAt
    (by rwa [Pi.neg_apply, neg_eq_zero, mgradient_eq_zero_iff, mvfderiv_sphereHeight_eq_zero_iff])
    s

/-- A negative gradient trajectory of the height through a point off the poles never meets a pole,
so the height strictly decreases along it. -/
private theorem strictAnti_sphereHeight_of_isMIntegralCurve {p : ℝ → sphere (0 : E) 1}
    (hp : IsMIntegralCurve p (-mgradient (𝓡 2) (sphereHeight u)))
    (h₀ : sphereHeight u (p 0) ∈ Ioo (-1) 1) : StrictAnti (sphereHeight u ∘ p) := by
  have hf := contMDiff_sphereHeight (n := 2) (m := 1) u
  intro s t hst
  refine hp.lt_of_mvfderiv_apply_lt_zero (fun _ ↦ hf.mdifferentiableAt one_ne_zero)
    (fun _ ↦ ?_) ?_ hst
  · rw [Pi.neg_apply, mvfderiv_apply_neg_mgradient, neg_nonpos]
    positivity
  · rw [Pi.neg_apply, mvfderiv_apply_neg_mgradient, neg_lt_zero, sq_pos_iff, norm_ne_zero_iff,
      Ne, mgradient_eq_zero_iff, mvfderiv_sphereHeight_eq_zero_iff]
    intro hs
    rw [eq_of_isMIntegralCurve_neg_mgradient_sphereHeight hp hs 0] at h₀
    rcases hs with hs | hs
    · rw [hs, sphereHeight_eq_one_iff.2 rfl] at h₀
      exact h₀.2.false
    · rw [hs, sphereHeight_eq_neg_one_iff.2 rfl] at h₀
      exact h₀.1.false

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
    refine ⟨(neg_one_le_sphereHeight u _).lt_of_ne fun h ↦ ?_,
      (sphereHeight_le_one u _).lt_of_ne fun h ↦ ?_⟩
    · have hc := eq_of_isMIntegralCurve_neg_mgradient_sphereHeight hγ₁
        (.inr (sphereHeight_eq_neg_one_iff.1 h.symm))
      simp only [hc, sphereHeight_eq_neg_one_iff.1 h.symm] at hbot₁
      exact ne_neg_of_mem_unit_sphere ℝ u (tendsto_nhds_unique tendsto_const_nhds hbot₁).symm
    · have hc := eq_of_isMIntegralCurve_neg_mgradient_sphereHeight hγ₁
        (.inl (sphereHeight_eq_one_iff.1 h))
      simp only [hc, sphereHeight_eq_one_iff.1 h] at htop₁
      exact ne_neg_of_mem_unit_sphere ℝ u (tendsto_nhds_unique tendsto_const_nhds htop₁)
  · rintro ⟨h₂, h₁⟩
    have hsnd (l : Filter ℝ) : Tendsto (fun s ↦ (γ s).2) l (𝓝 (-1)) := by
      simp only [h₂]
      exact tendsto_const_nhds
    -- The sphere coordinate runs along a meridian from `u` to `-u`.
    have hγ' : IsMIntegralCurve (fun s ↦ (γ s).1) (-mgradient (𝓡 2) (id ∘ sphereHeight u)) := hγ₁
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

/-- **A trajectory from `(N, π)` to `(S, π)` crosses the equator exactly once.** Its height
`⟪p, u⟫` decreases strictly from `1` to `-1`. -/
theorem
    _root_.IsMIntegralCurve.existsUnique_sphereHeight_eq_zero_of_neg_mgradient_sphereCircleHeight :
    ∃! σ, sphereHeight u (γ σ).1 = 0 := by
  have h₁ := ((hγ.tendsto_atBot_and_tendsto_atTop_neg_mgradient_sphereCircleHeight_iff hε).1
    ⟨hbot, htop⟩).2
  have hanti := strictAnti_sphereHeight_of_isMIntegralCurve
    (isMIntegralCurve_neg_mgradient_sphereCircleHeight_iff.1 hγ).1 h₁
  have hcont : Continuous fun s ↦ sphereHeight u (γ s).1 :=
    (contMDiff_sphereHeight (n := 2) (m := 0) u).continuous.comp
      (continuous_fst.comp hγ.continuous)
  -- The height tends to `1` at `-∞` and to `-1` at `+∞`, so it takes the value `0`.
  have hb : Tendsto (fun s ↦ sphereHeight u (γ s).1) atBot (𝓝 1) := by
    have := ((contMDiff_sphereHeight (n := 2) (m := 0) u).continuous.tendsto u).comp
      ((continuous_fst.tendsto _).comp hbot)
    rwa [sphereHeight_eq_one_iff.2 rfl] at this
  have ht : Tendsto (fun s ↦ sphereHeight u (γ s).1) atTop (𝓝 (-1)) := by
    have := ((contMDiff_sphereHeight (n := 2) (m := 0) u).continuous.tendsto (-u)).comp
      ((continuous_fst.tendsto _).comp htop)
    rwa [sphereHeight_eq_neg_one_iff.2 rfl] at this
  obtain ⟨a, ha⟩ := (hb.eventually (lt_mem_nhds zero_lt_one)).exists
  obtain ⟨b, hb'⟩ := (ht.eventually (gt_mem_nhds neg_one_lt_zero)).exists
  obtain ⟨σ, hσ⟩ := intermediate_value_univ b a hcont ⟨hb'.le, ha.le⟩
  exact ⟨σ, hσ, fun τ hτ ↦ hanti.injective (hτ.trans hσ.symm)⟩

omit hε hbot htop in
/-- **A trajectory from `(N, π)` to `(S, π)` runs along a meridian.** If its sphere coordinate
crosses the equator at the point `e = p(σ)`, then at every time its sphere coordinate is the point
`c u + √(1 - c²) e` of the meridian through `e` at the height `c = ⟪p, u⟫`. So the trajectory is
determined, up to translation of time, by its longitude `e`. -/
theorem _root_.IsMIntegralCurve.coe_fst_eq_of_neg_mgradient_sphereCircleHeight {σ : ℝ}
    (hσ : sphereHeight u (γ σ).1 = 0) (s : ℝ) :
    ((γ s).1 : E) = sphereHeight u (γ s).1 • (u : E) +
      √(1 - sphereHeight u (γ s).1 ^ 2) • ((γ σ).1 : E) := by
  have hγ₁ := (isMIntegralCurve_neg_mgradient_sphereCircleHeight_iff.1 hγ).1
  have hδ : IsMIntegralCurve (fun r ↦ (γ (r + σ)).1) (-mgradient (𝓡 2) (id ∘ sphereHeight u)) :=
    hγ₁.comp_add σ
  have hcrit : (γ (0 + σ)).1 ∉ criticalPoints (𝓡 2) (id ∘ sphereHeight u) := by
    rw [mem_criticalPoints, id_comp, mvfderiv_sphereHeight_eq_zero_iff, zero_add]
    rintro (h | h)
    · rw [h, sphereHeight_eq_one_iff.2 rfl] at hσ
      exact one_ne_zero hσ
    · rw [h, sphereHeight_eq_neg_one_iff.2 rfl] at hσ
      exact neg_ne_zero.2 one_ne_zero hσ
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

/-- **The slice is a closed embedding of the Klein bottle** into the mapping torus of `τ`: it is
continuous and injective, and the Klein bottle is compact. -/
theorem isClosedEmbedding_sphereCircleSlice : IsClosedEmbedding (sphereCircleSlice j hj) :=
  (continuous_sphereCircleSlice j hj).isClosedEmbedding (sphereCircleSlice_injective j hj)

/-- A point of the equator `⟪p, u⟫ = 0` is `j z` for a point `z` of the unit circle, if the linear
isometry `j : ℂ → E` takes values in `u^⊥`: its image is a plane in the plane `u^⊥`. -/
theorem exists_unitSphereMap_eq (hju : ∀ z, ⟪j z, (u : E)⟫ = 0) {p : sphere (0 : E) 1}
    (hp : sphereHeight u p = 0) : ∃ z, j.unitSphereMap z = p := by
  have hle : LinearMap.range j.toLinearMap ≤ (ℝ ∙ (u : E))ᗮ := by
    rintro _ ⟨z, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.2 (hju z)
  have heq : LinearMap.range j.toLinearMap = (ℝ ∙ (u : E))ᗮ :=
    Submodule.eq_of_le_of_finrank_eq hle (by
      rw [LinearMap.finrank_range_of_inj j.injective, Complex.finrank_real_complex,
        Submodule.finrank_orthogonal_span_singleton (n := 2) (ne_zero_of_mem_unit_sphere u)])
  have hpu : (p : E) ∈ (ℝ ∙ (u : E))ᗮ := by
    rw [sphereHeight_apply] at hp
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.2 hp
  rw [← heq] at hpu
  obtain ⟨z, hz⟩ := hpu
  have hz1 : z ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, ← j.norm_map z]
    exact (congrArg norm hz).trans (norm_eq_of_mem_sphere p)
  exact ⟨⟨z, hz1⟩, Subtype.ext ((j.coe_unitSphereMap_apply _).trans hz)⟩

/-! ### The trajectory space is the Klein bottle -/

variable {u : sphere (0 : E) 1} {ε : ℝ} {γ : ℝ → sphere (0 : E) 1 × sphere (0 : ℂ) 1}

/-- **The trajectories from `(N, π)` to `(S, π)` form a Klein bottle.** Let `ε > 0`, let `v ≠ 0` be
orthogonal to `u`, and let the linear isometry `j : ℂ → E` take values in `u^⊥` and satisfy
`ρ ∘ j = j ∘ conj`. Let `γ` be a negative gradient trajectory of `h(p, w) = ⟪p, u⟫ + ε Re w` on
`S² × S¹` for the product of the round metrics, from `(u, -1)` to `(-u, -1)`, so that for each `t`
the curve `σ ↦ [t, γ σ]` is a trajectory of the induced function on the mapping torus `X` from the
point `[t, u, -1]` of the critical circle `C = (N, π)` to the point `[t, -u, -1]` of
`D = (S, π)`. Then it meets the level slice `TauCeti.sphereCircleSlice` in exactly one point `k` of
the Klein bottle, which lies over `[t]` (`TauCeti.proj_eq_of_mk_eq_sphereCircleSlice`).

Every point of the slice lies on such a trajectory
(`TauCeti.exists_isMIntegralCurve_neg_mgradient_sphereCircleHeight_sphereCircleSlice`), so the
space of unparametrized trajectories from `C` to `D` is identified with the Klein bottle, and both
endpoint maps to the circles `C` and `D` are its projection to the base circle `ℝ / ℤ`. -/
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
  obtain ⟨z, hz⟩ := exists_unitSphereMap_eq j hju hσ₀
  have hk : SmoothMappingTorus.mk (sphereCircleReflection v) t (γ σ₀) =
      sphereCircleSlice j hj (KleinBottle.mk t z) := by
    rw [sphereCircleSlice_mk, hz, ← h₂ σ₀]
  refine ⟨KleinBottle.mk t z, ⟨σ₀, hk⟩, fun k ⟨σ, hσ⟩ ↦ ?_⟩
  -- The induced function takes the value `-ε` on the slice, so `σ` is the equator crossing.
  have hF := congrArg (sphereCircleTorusHeight huv ε) hσ
  obtain ⟨⟨s, z'⟩, rfl⟩ := SmoothMappingTorus.uncurry_mk_surjective conjCircleDiffeomorph k
  have hσσ₀ : σ = σ₀ := by
    refine huniq σ ?_
    simp only [uncurry_apply_pair, sphereCircleSlice_mk, sphereCircleTorusHeight_mk,
      sphereCircleHeight_apply, h₂ σ] at hF
    rw [sphereHeight_apply]
    simpa [hju z'] using hF
  exact sphereCircleSlice_injective j hj (hσ.symm.trans (hσσ₀ ▸ hk))

/-- **The endpoint maps are the projection to the base circle.** If the trajectory `[t, γ]` meets
the slice at the point `k` of the Klein bottle, then `k` lies over `[t]`, the common image in
`ℝ / ℤ` of the starting point `[t, u, -1]` and the end point `[t, -u, -1]` of the trajectory. -/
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
  have hf : ContMDiff ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ) 2 (sphereCircleHeight u ε) :=
    sphereCircleHeight_eq_add u ε ▸ ((contMDiff_sphereHeight u).comp contMDiff_fst).add
      ((contMDiff_mul_sphereHeight_one ε).comp contMDiff_snd)
  have hX := contMDiff_neg_mgradient_one hf
  obtain ⟨γ, hγ0, hγ⟩ := (isCompleteVectorField_of_compactSpace hX).exists_isMIntegralCurve hX
    (j.unitSphereMap z, -1)
  refine ⟨γ, hγ0, hγ, (hγ.tendsto_atBot_and_tendsto_atTop_neg_mgradient_sphereCircleHeight_iff
    hε).2 ⟨fun s ↦ ?_, ?_⟩⟩
  · -- The circle coordinate starts at the critical point `-1` of `ε Re w`, so it stays there.
    have hγ₂ := (isMIntegralCurve_neg_mgradient_sphereCircleHeight_iff.1 hγ).2
    have hcrit : mvfderiv (𝓡 1) ((ε * ·) ∘ sphereHeight (1 : sphere (0 : ℂ) 1)) (γ 0).2 = 0 := by
      rw [mvfderiv_scalar_comp (φ := fun x ↦ ε * x)
        ((contMDiff_sphereHeight (m := 1) 1).mdifferentiableAt one_ne_zero) (by fun_prop),
        (mvfderiv_sphereHeight_eq_zero_iff 1 _).2 (.inr (by rw [hγ0])), smul_zero]
    rw [hγ₂.apply_eq_of_eq_zero (contMDiff_neg_mgradient_one
      (contMDiff_mul_sphereHeight_one (m := 2) ε)).contMDiffAt
      (by rw [Pi.neg_apply, neg_eq_zero, mgradient_eq_zero_iff, hcrit]) s, hγ0]
  · rw [hγ0, sphereHeight_apply]
    simp [hju z]

end Slice

end TauCeti
