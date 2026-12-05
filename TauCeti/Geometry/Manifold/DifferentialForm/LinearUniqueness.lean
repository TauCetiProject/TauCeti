/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Analysis.ODE.Gronwall.Uniqueness

/-!
# Uniqueness for linear first-order equations on manifolds

Let `M` be a `C¹` manifold, possibly with boundary or corners, and let `A` be a continuous
one-form on `M` whose values are continuous linear endomorphisms of a real normed space `F`. A
function `f : M → F`, differentiable on an open set `s`, solves the linear first-order equation

`df = A f`

on `s` when `df_x(v) = A_x(v)(f x)` for every point `x ∈ s` and tangent vector `v` at `x`. Such
an `f` is a parallel section of the trivial bundle `M × F` for the connection `d - A`. For
instance, a function `ξ` with values in a Lie algebra is parallel for the covariant derivative
`d_A ξ = dξ + [A, ξ]` of a connection form `A` exactly when it solves the equation with
coefficient `-[A, ·]`.

This file proves that two solutions of the same equation which agree at one point of an open
preconnected set agree on the whole set (`TauCeti.eqOn_of_mvfderiv_eq_clm_apply`), and that on a
preconnected manifold two solutions agreeing at one point are equal
(`TauCeti.eq_of_mvfderiv_eq_clm_apply`). So a parallel section is determined by its value at any
single point.

In the preferred chart at a point, the coordinate expressions of two solutions solve the linear
system with coefficient the coordinate expression of `A` (`TauCeti.RoughForm.inChartAt`), which is
continuous on the chart target (`TauCeti.IsSmoothForm.continuousOn_inChartAt`). The model range is
convex, so the uniqueness theorem for linear systems on convex sets
(`Convex.eqOn_of_hasFDerivWithinAt_clm_apply`) makes two solutions that agree at the centre of the
chart agree on a neighbourhood of it. Hence the set where two solutions agree is open, and it is
closed by continuity. Neither completeness nor finite dimension of `F` or of the model space is
needed.

## Main results

* `TauCeti.eventuallyEq_of_mvfderiv_eq_clm_apply`: two solutions agreeing at a point agree near
  it.
* `TauCeti.eqOn_of_mvfderiv_eq_clm_apply`: two solutions on an open preconnected set agreeing at
  one of its points agree on it.
* `TauCeti.eq_of_mvfderiv_eq_clm_apply`: on a preconnected manifold, two solutions agreeing at a
  point are equal.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience,
  1963, Chapter II, Section 3 (parallel sections are determined by their value at one point).
-/

public section

noncomputable section

open Set Filter
open scoped Manifold Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {A : RoughForm I M (F →L[ℝ] F) 1}

/-- The coefficient of the equation `df = A f` in the preferred chart at `x₀`: the coordinate
expression of `A`, read as a continuous linear map on the model space. -/
private def chartCoeff (A : RoughForm I M (F →L[ℝ] F) 1) (x₀ : M) (z : E) :
    E →L[ℝ] F →L[ℝ] F :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (0 : Fin 1)).symm (A.inChartAt x₀ z)

omit [IsManifold I 1 M] in
private theorem chartCoeff_apply (x₀ : M) (z : E) (w : E) :
    chartCoeff A x₀ z w = A.inChartAt x₀ z ![w] := by
  conv_rhs => rw [← (ContinuousAlternatingMap.ofSubsingleton ℝ E (F →L[ℝ] F)
    (0 : Fin 1)).apply_symm_apply (A.inChartAt x₀ z)]
  rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero]
  rfl

/-- In the preferred chart at `x₀`, a solution of `df = A f` at the point with coordinate `z`
reads as a solution of the linear system with coefficient `chartCoeff A x₀`, within the model
range. -/
private theorem hasFDerivWithinAt_comp_extChartAt_symm {f : M → F} (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt I x₀).target)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f ((extChartAt I x₀).symm z))
    (hfA : ∀ v, mvfderiv I f ((extChartAt I x₀).symm z) v =
      A ((extChartAt I x₀).symm z) ![v] (f ((extChartAt I x₀).symm z))) :
    HasFDerivWithinAt (f ∘ (extChartAt I x₀).symm)
      ((chartCoeff A x₀ z).flip ((f ∘ (extChartAt I x₀).symm) z)) (range I) z := by
  have h := (hf.hasMFDerivAt.comp_hasMFDerivWithinAt z
    (mdifferentiableWithinAt_extChartAt_symm hz).hasMFDerivWithinAt).hasFDerivWithinAt
  -- Both sides are `A` at `(extChartAt I x₀).symm z`, evaluated on the image of `w` under the
  -- differential of the inverse chart, applied to the value of `f`.
  have key (w : E) : (chartCoeff A x₀ z).flip ((f ∘ (extChartAt I x₀).symm) z) w =
      mfderiv I 𝓘(ℝ, F) f ((extChartAt I x₀).symm z)
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z w) := by
    rw [ContinuousLinearMap.flip_apply, chartCoeff_apply, RoughForm.inChartAt_apply]
    refine Eq.trans ?_ (hfA _).symm
    congr 2
    funext i
    fin_cases i
    rfl
  exact h.congr_fderiv (ContinuousLinearMap.ext key).symm

/-- **Local uniqueness for linear first-order equations.** Let `A` be a continuous
`(F →L[ℝ] F)`-valued one-form. Two functions `f`, `g : M → F` that are differentiable and solve
`df = A f` near `x₀`, and agree at `x₀`, agree near `x₀`. -/
theorem eventuallyEq_of_mvfderiv_eq_clm_apply (hA : IsSmoothForm I 0 A) {f g : M → F} {x₀ : M}
    (hf : ∀ᶠ x in 𝓝 x₀, MDifferentiableAt I 𝓘(ℝ, F) f x ∧
      ∀ v, mvfderiv I f x v = A x ![v] (f x))
    (hg : ∀ᶠ x in 𝓝 x₀, MDifferentiableAt I 𝓘(ℝ, F) g x ∧
      ∀ v, mvfderiv I g x v = A x ![v] (g x))
    (h₀ : f x₀ = g x₀) : f =ᶠ[𝓝 x₀] g := by
  set c := extChartAt I x₀
  -- In the chart, both solutions are defined on a neighbourhood `U` of `c x₀` within the range.
  set U := c.target ∩ c.symm ⁻¹' {x | (MDifferentiableAt I 𝓘(ℝ, F) f x ∧
      ∀ v, mvfderiv I f x v = A x ![v] (f x)) ∧ (MDifferentiableAt I 𝓘(ℝ, F) g x ∧
      ∀ v, mvfderiv I g x v = A x ![v] (g x))}
  have hU : U ∈ 𝓝[range I] c x₀ := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin x₀) ?_
    have := (continuousAt_extChartAt_symm (I := I) x₀).continuousWithinAt (s := range I)
    rw [ContinuousWithinAt, extChartAt_to_inv] at this
    exact this (hf.and hg)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
  set S := range I ∩ Metric.ball (c x₀) r
  have hSU : S ⊆ U := fun u hu ↦ hball ⟨hu.2, hu.1⟩
  have hcS : c x₀ ∈ S :=
    ⟨extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀), Metric.mem_ball_self hr⟩
  -- The coordinate expressions agree on the convex set `S`.
  have heq : EqOn (f ∘ c.symm) (g ∘ c.symm) S := by
    refine (I.convex_range.inter (convex_ball _ _)).eqOn_of_hasFDerivWithinAt_clm_apply
      (B := chartCoeff A x₀) ?_ (fun z hz ↦ ?_) (fun z hz ↦ ?_) hcS ?_
    · exact ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (0 : Fin 1)).symm.continuous
        |>.comp_continuousOn (hA.continuousOn_inChartAt x₀)).mono fun u hu ↦ (hSU hu).1
    · exact (hasFDerivWithinAt_comp_extChartAt_symm x₀ (hSU hz).1 (hSU hz).2.1.1
        (hSU hz).2.1.2).mono inter_subset_left
    · exact (hasFDerivWithinAt_comp_extChartAt_symm x₀ (hSU hz).1 (hSU hz).2.2.1
        (hSU hz).2.2.2).mono inter_subset_left
    · simpa [c, extChartAt_to_inv] using h₀
  -- Pull the agreement back to `M` through the chart.
  have hnear : ∀ᶠ y in 𝓝 x₀, c y ∈ Metric.ball (c x₀) r :=
    (continuousAt_extChartAt (I := I) x₀).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  filter_upwards [hnear, extChartAt_source_mem_nhds (I := I) x₀] with y hy hys
  have hyS : c y ∈ S := ⟨extChartAt_target_subset_range x₀ (c.map_source hys), hy⟩
  simpa only [Function.comp_apply, c.left_inv hys] using heq hyS

/-- **Uniqueness for linear first-order equations on a preconnected open set.** Let `A` be a
continuous `(F →L[ℝ] F)`-valued one-form and `s` an open preconnected set. Two functions `f`,
`g : M → F` that are differentiable on `s` and solve `df = A f` there, and agree at one point of
`s`, agree on `s`. -/
theorem eqOn_of_mvfderiv_eq_clm_apply (hA : IsSmoothForm I 0 A) {s : Set M} (hs : IsOpen s)
    (hs' : IsPreconnected s) {f g : M → F} (hf : MDifferentiableOn I 𝓘(ℝ, F) f s)
    (hg : MDifferentiableOn I 𝓘(ℝ, F) g s)
    (hfA : ∀ x ∈ s, ∀ v, mvfderiv I f x v = A x ![v] (f x))
    (hgA : ∀ x ∈ s, ∀ v, mvfderiv I g x v = A x ![v] (g x)) {x₀ : M} (hx₀ : x₀ ∈ s)
    (h₀ : f x₀ = g x₀) : EqOn f g s := by
  have hsol {u : M → F} (hu : MDifferentiableOn I 𝓘(ℝ, F) u s)
      (huA : ∀ x ∈ s, ∀ v, mvfderiv I u x v = A x ![v] (u x)) {x : M} (hx : x ∈ s) :
      ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, F) u y ∧ ∀ v, mvfderiv I u y v = A y ![v] (u y) :=
    eventually_of_mem (hs.mem_nhds hx) fun y hy ↦ ⟨hu.mdifferentiableAt (hs.mem_nhds hy), huA y hy⟩
  -- The set where the solutions agree is open in `s` by local uniqueness, and so is its
  -- complement in `s` by continuity.
  have hU₁ : IsOpen {x | x ∈ s ∧ f x = g x} := isOpen_iff_mem_nhds.mpr fun x ⟨hx, hfg⟩ ↦ by
    filter_upwards [hs.mem_nhds hx, eventuallyEq_of_mvfderiv_eq_clm_apply hA (hsol hf hfA hx)
      (hsol hg hgA hx) hfg] with y hy hyfg
    exact ⟨hy, hyfg⟩
  have hU₂ : IsOpen {x | x ∈ s ∧ f x ≠ g x} := isOpen_iff_mem_nhds.mpr fun x ⟨hx, hfg⟩ ↦ by
    have hcont : ContinuousAt (fun y ↦ (f y, g y)) x :=
      ((hf.mdifferentiableAt (hs.mem_nhds hx)).continuousAt).prodMk
        ((hg.mdifferentiableAt (hs.mem_nhds hx)).continuousAt)
    filter_upwards [hs.mem_nhds hx, hcont.eventually (isOpen_ne_fun continuous_fst
      continuous_snd |>.mem_nhds hfg)] with y hy hyfg
    exact ⟨hy, hyfg⟩
  intro x hx
  by_contra hne
  obtain ⟨p, -, hp₁, hp₂⟩ := hs' _ _ hU₁ hU₂
    (fun y hy ↦ (em (f y = g y)).imp (fun h ↦ ⟨hy, h⟩) fun h ↦ ⟨hy, h⟩)
    ⟨x₀, hx₀, hx₀, h₀⟩ ⟨x, hx, hx, hne⟩
  exact hp₂.2 hp₁.2

/-- **Parallel sections are determined by one value.** Let `A` be a continuous
`(F →L[ℝ] F)`-valued one-form on a preconnected manifold. Two differentiable functions
`f`, `g : M → F` solving `df = A f` that agree at one point are equal. -/
theorem eq_of_mvfderiv_eq_clm_apply [PreconnectedSpace M] (hA : IsSmoothForm I 0 A)
    {f g : M → F} (hf : MDifferentiable I 𝓘(ℝ, F) f) (hg : MDifferentiable I 𝓘(ℝ, F) g)
    (hfA : ∀ x v, mvfderiv I f x v = A x ![v] (f x))
    (hgA : ∀ x v, mvfderiv I g x v = A x ![v] (g x)) {x₀ : M} (h₀ : f x₀ = g x₀) : f = g :=
  funext fun x ↦ eqOn_of_mvfderiv_eq_clm_apply hA isOpen_univ isPreconnected_univ
    hf.mdifferentiableOn hg.mdifferentiableOn (fun y _ ↦ hfA y) (fun y _ ↦ hgA y)
    (mem_univ x₀) h₀ (mem_univ x)

end TauCeti
