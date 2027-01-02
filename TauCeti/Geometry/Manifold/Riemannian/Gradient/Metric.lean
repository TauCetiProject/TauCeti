/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Gradients for a given Riemannian metric

For a `C^n` Riemannian metric `g` on the tangent bundle of `M`, given as a
`Bundle.ContMDiffRiemannianMetric`, this file recognises the negative gradient of a function
`f : M → ℝ` for the inner product installed from `g` by its inner products. It also expresses the
gradient as the inverse of `g` applied to `df`, and deduces that the gradient depends on the metric
as smoothly as the metric depends on a parameter.

## Main results

* `Bundle.ContMDiffRiemannianMetric.inner_neg_mgradient_apply`: the negative gradient `v` of `f`
  satisfies `g (v, ·) = -df`.
* `Bundle.ContMDiffRiemannianMetric.neg_mgradient_eq_of_inner_eq_neg_mvfderiv`: if
  `g (v, ·) = -df_y`, then `v = -grad_g f y`.
* `Bundle.ContMDiffRiemannianMetric.mvfderiv_lt_zero_of_inner_eq_neg_mvfderiv`: if
  `g (v, ·) = -df_y` and `df_y ≠ 0`, then `df_y (v) < 0`.
* `Bundle.ContMDiffRiemannianMetric.inverse_inner_mvfderiv_eq_mgradient`: `g⁻¹ (df) = grad_g f`.
* `Bundle.ContMDiffRiemannianMetric.contMDiff_mgradient_family`: the gradients of a `C^(n+1)`
  function for a jointly `C^n` family of metrics form a jointly `C^n` family of vector fields.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- For a Riemannian metric `g` and a tangent vector `v` at `y` with `g (v, ·) = -df_y`, the vector
`v` is the negative gradient of `f` at `y`. -/
theorem neg_mgradient_eq_of_inner_eq_neg_mvfderiv
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ} {y : M}
    {v : TangentSpace I y} (hg : ∀ w, g.inner y v w = -mvfderiv I f y w) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    (-TauCeti.Manifold.mgradient I f y) = v := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [neg_eq_iff_eq_neg]
  refine ((TauCeti.Manifold.eq_mgradient_iff (I := I) (f := f) (x := y)).2 fun w ↦ ?_).symm
  rw [inner_neg_left, g.inner_eq y v w, hg, neg_neg]

/-- For a Riemannian metric `g` and a tangent vector `v` at `y` with `g (v, ·) = -df_y`, the
function `f` strictly decreases in the direction `v` where `df_y ≠ 0`: `df_y (v) < 0`. -/
theorem mvfderiv_lt_zero_of_inner_eq_neg_mvfderiv
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ} {y : M}
    {v : TangentSpace I y} (hg : ∀ w, g.inner y v w = -mvfderiv I f y w)
    (hy : mvfderiv I f y ≠ 0) : mvfderiv I f y v < 0 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [← g.neg_mgradient_eq_of_inner_eq_neg_mvfderiv hg, map_neg, neg_lt_zero]
  exact TauCeti.Manifold.mvfderiv_apply_mgradient_pos_iff.2 hy

/-- For a Riemannian metric `g`, the negative gradient `v` of `f` at `y` satisfies
`g (v, ·) = -df_y`. -/
theorem inner_neg_mgradient_apply
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) (y : M)
    (w : TangentSpace I y) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    g.inner y (-TauCeti.Manifold.mgradient I f y) w = -mvfderiv I f y w := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [← g.inner_eq, inner_neg_left, TauCeti.Manifold.inner_mgradient]

/-- For a Riemannian metric `g`, regarded as a map from tangent vectors to covectors, the gradient
of `f` is `g⁻¹ (df)`. -/
theorem inverse_inner_mvfderiv_eq_mgradient
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) (y : M) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    (g.inner y).inverse (mvfderiv I f y) = TauCeti.Manifold.mgradient I f y := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace I y) := inferInstanceAs (FiniteDimensional ℝ E)
  refine (TauCeti.Manifold.eq_mgradient_iff (I := I) (f := f) (x := y)).2 fun w ↦ ?_
  rw [g.inner_eq, (ContinuousLinearMap.isInvertible_of_pos (g.pos y)).self_apply_inverse]

/-- **Regularity of the gradient in the metric.** Let `g p` be a family of `C^n` Riemannian metrics,
indexed by a manifold, which is jointly `C^n` in the parameter and the base point. The gradients
of a `C^(n+1)` function `f` for the metrics `g p` form a jointly `C^n` family of vector fields. -/
theorem contMDiff_mgradient_family
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {g : N → ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)} {f : M → ℝ}
    (hg : ContMDiff (J.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun z : N × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) z.2
        ((g z.1).inner z.2)))
    (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) :
    ContMDiff (J.prod I) I.tangent n (fun z : N × M ↦
      (⟨z.2, letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g z.1).toRiemannianMetric⟩
        TauCeti.Manifold.mgradient I f z.2⟩ : TangentBundle I M)) := by
  have h := (ContMDiff.clm_bundle_inverse (b := Prod.snd)
    (ϕ := fun z : N × M ↦ (g z.1).inner z.2) hg fun z ↦
      have : FiniteDimensional ℝ (TangentSpace I z.2) := inferInstanceAs (FiniteDimensional ℝ E)
      ContinuousLinearMap.isInvertible_of_pos ((g z.1).pos z.2)).clm_bundle_apply
        (hf.contMDiff_totalSpaceMk_mvfderiv.comp contMDiff_snd)
  simpa only [inverse_inner_mvfderiv_eq_mgradient, Function.comp_apply] using h

end Bundle.ContMDiffRiemannianMetric
