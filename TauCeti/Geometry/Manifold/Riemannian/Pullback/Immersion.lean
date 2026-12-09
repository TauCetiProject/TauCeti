/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Induced
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.MFDeriv.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The metric induced by an immersion into a Riemannian manifold

Let `f : M → N` be a map from a finite-dimensional manifold to a manifold `N` carrying a
Riemannian metric (the instance `[RiemannianBundle (fun y : N ↦ TangentSpace J y)]`), and assume
that the manifold derivative of `f` is injective at every point. Then

`⟪v, w⟫_x = ⟪df_x v, df_x w⟫_{f x}`

is a Riemannian metric on `M`, the metric *induced* by `f` (the first fundamental form of the
immersion). This file packages it as a `RiemannianBundle` instance, `TauCeti.immersionMetric`,
that asks for no regularity at all: neither of `f` nor of the metric of `N`, and no finite
dimension of `N`. It is the instance-level form of the bare pullback
`Bundle.RiemannianMetric.pullback`, used to install the induced metric, for instance on a boundary
or on an immersed submanifold, before anything is known about its smoothness.

Its regularity is then a theorem: for a `C^(n+1)` map into a manifold whose metric is `C^n`, the
induced metric is `C^n`, for every `n : ℕ∞ω`. The induced metric agrees with the `C^n` pullback
`Bundle.ContMDiffRiemannianMetric.pullback` and, for a map into a real inner product space, with
`TauCeti.inducedRiemannianMetric`.

## Main definitions

* `TauCeti.immersionMetric`: the Riemannian metric induced by a map with injective differential.
* `TauCeti.immersionMetricRiemannianIsometry`: a diffeomorphism `Φ : M → N` is a Riemannian
  isometry from the metric induced by `Φ` to the metric of `N`.

## Main statements

* `TauCeti.immersionMetric_inner`: the induced inner product of two tangent vectors is the inner
  product of their images under the differential.
* `TauCeti.isContMDiffRiemannianBundle_immersionMetric`: the metric induced by a `C^(n+1)` map
  into a manifold with a `C^n` metric is `C^n`.
* `TauCeti.immersionMetric_eq_pullback`, `TauCeti.immersionMetric_eq_inducedRiemannianMetric`:
  comparison with the `C^n` pullback and with the metric induced by a map into an inner product
  space.
* `TauCeti.immersionMetric_id`, `TauCeti.immersionMetric_comp`: the identity induces the given
  metric, and inducing along a composite is inducing in two steps.
* `TauCeti.immersionMetric_eq_of_inner_mfderiv`: a map whose differential preserves inner
  products induces the metric the source already has; in particular this holds for Riemannian
  isometries and local Riemannian isometries.
* `TauCeti.immersionMetric_comp_of_inner_mfderiv`: composing with a map whose differential
  preserves inner products, such as an isometry of the target, does not change the induced metric.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 2
  (pullback metrics and induced metrics on immersed submanifolds).
-/

public section

open Bundle Manifold
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

section Definition

variable [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- The Riemannian metric induced on `M` by a map `f : M → N` whose manifold derivative is
injective at every point, into a manifold `N` with a Riemannian metric: the inner product of two
tangent vectors at `x` is the inner product at `f x` of their images under `mfderiv I J f x`. Only
the source is assumed finite-dimensional; no regularity of `f` or of the metric of `N` is needed
(see `TauCeti.isContMDiffRiemannianBundle_immersionMetric` for its regularity). -/
@[instance_reducible]
def immersionMetric (f : M → N) (hinj : ∀ x, Function.Injective (mfderiv I J f x)) :
    RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
  ⟨RiemannianBundle.g.pullback f hinj⟩

/-- The metric of `TauCeti.immersionMetric` is the bare pullback of the metric of the target. -/
theorem immersionMetric_g (f : M → N) (hinj : ∀ x, Function.Injective (mfderiv I J f x)) :
    (immersionMetric f hinj).g = RiemannianBundle.g.pullback f hinj :=
  (rfl)

/-- The induced inner product of two tangent vectors is the inner product of their images under
the differential. -/
@[simp]
theorem immersionMetric_inner (f : M → N) (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    (x : M) (v w : TangentSpace I x) :
    letI := immersionMetric f hinj
    ⟪v, w⟫_ℝ = ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ := by
  simp only [RiemannianMetric.inner_riemannianBundle, immersionMetric_g,
    RiemannianMetric.pullback_inner]

/-- The differential of `f` is an isometry from the induced metric at `x` onto its image. -/
theorem norm_mfderiv_immersionMetric (f : M → N)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x)) (x : M) (v : TangentSpace I x) :
    ‖mfderiv I J f x v‖ = (letI := immersionMetric f hinj; ‖v‖) := by
  let _ := immersionMetric f hinj
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, immersionMetric_inner]

end Definition

/-! ### Regularity and comparison with the existing pullbacks -/

section Regularity

variable [IsManifold I 1 M] [IsManifold J 1 N]

/-- For a `C^n` Riemannian metric `g` on `N` and a `C^(n+1)` map `f` with injective differential,
the metric induced by `f` from `g` is the `C^n` pullback metric `g.pullback f hf hinj`. -/
theorem immersionMetric_eq_pullback {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) {f : M → N}
    (hf : ContMDiff I J (n + 1) f) (hinj : ∀ x, Function.Injective (mfderiv I J f x)) :
    (letI : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
     immersionMetric f hinj) = ⟨(g.pullback f hf hinj).toRiemannianMetric⟩ := by
  rw [ContMDiffRiemannianMetric.toRiemannianMetric_pullback]
  rfl

/-- **Regularity of the induced metric.** The metric induced by a `C^(n+1)` map with injective
differential into a manifold whose Riemannian metric is `C^n` is `C^n`, for every `n : ℕ∞ω`. -/
theorem isContMDiffRiemannianBundle_immersionMetric {n : ℕ∞ω}
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J n F (fun y : N ↦ TangentSpace J y)] {f : M → N}
    (hf : ContMDiff I J (n + 1) f) (hinj : ∀ x, Function.Injective (mfderiv I J f x)) :
    letI := immersionMetric f hinj
    IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x) := by
  -- Package the metric of `N` as a `C^n` metric; installing it back gives the original instance,
  -- so the induced metric is the `C^n` pullback, which carries its own regularity instance.
  let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := J) (n := n) (F := F)
    (V := fun y : N ↦ TangentSpace J y)
  have hg : (⟨g.toRiemannianMetric⟩ : RiemannianBundle (fun y : N ↦ TangentSpace J y)) =
      ‹RiemannianBundle (fun y : N ↦ TangentSpace J y)› := by
    simp [g]
  have h := immersionMetric_eq_pullback g hf hinj
  rw [hg] at h
  rw [h]
  infer_instance

end Regularity

section InnerProductSpace

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {n : ℕ∞ω} [IsManifold I 1 M]

/-- For a `C^(n+1)` map into a real inner product space with injective differential, the metric
induced from the flat metric of the target is `TauCeti.inducedRiemannianMetric`. -/
theorem immersionMetric_eq_inducedRiemannianMetric {f : M → G}
    (hf : ContMDiff I 𝓘(ℝ, G) (n + 1) f) (hinj : ∀ x, Function.Injective (mvfderiv I f x)) :
    immersionMetric f (fun x ↦ injective_mvfderiv_iff.1 (hinj x)) =
      ⟨(inducedRiemannianMetric f hf hinj).toRiemannianMetric⟩ :=
  RiemannianBundle.ext fun x v w ↦ by
    rw [immersionMetric_g, RiemannianMetric.pullback_inner, ← mvfderiv_apply_eq_mfderiv_apply,
      ← mvfderiv_apply_eq_mfderiv_apply]
    -- On both sides the inner product of `G` is applied to `mvfderiv I f x v` and
    -- `mvfderiv I f x w`: on the left through the flat metric of `G`, whose fibres are `G`, and on
    -- the right through `toRiemannianMetric`, which keeps the inner products of the `C^n` metric.
    exact (inducedRiemannianMetric_inner f hf hinj x v w).symm

end InnerProductSpace

/-! ### Identity, composition and isometries -/

section Functoriality

/-- The identity induces the metric `M` already has. -/
@[simp]
theorem immersionMetric_id [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hinj : ∀ x, Function.Injective (mfderiv I I (id : M → M) x)) :
    immersionMetric id hinj = ‹RiemannianBundle (fun x : M ↦ TangentSpace I x)› :=
  RiemannianBundle.ext fun x v w ↦ by
    rw [immersionMetric_g, RiemannianMetric.pullback_id]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ G H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  [RiemannianBundle (fun z : P ↦ TangentSpace K z)]

/-- Inducing a metric along a composite `h ∘ f` is the same as inducing it along `h` and then along
`f`. -/
theorem immersionMetric_comp [FiniteDimensional ℝ F] {h : N → P} {f : M → N}
    (hinjh : ∀ y, Function.Injective (mfderiv J K h y))
    (hinjf : ∀ x, Function.Injective (mfderiv I J f x)) :
    immersionMetric (h ∘ f) (fun x ↦ injective_mfderiv_comp (hinjh (f x)) (hinjf x)) =
      letI := immersionMetric h hinjh
      immersionMetric f hinjf :=
  RiemannianBundle.ext fun x v w ↦ by
    -- Injective derivatives are derivatives at points of differentiability, so the chain rule
    -- applies.
    simp only [immersionMetric_g, RiemannianMetric.pullback_inner,
      mfderiv_comp x (mdifferentiableAt_of_mfderiv_injective (hinjh (f x)))
        (mdifferentiableAt_of_mfderiv_injective (hinjf x)),
      ContinuousLinearMap.comp_apply, Function.comp_apply]

/-- Composing with a map `h` whose differential preserves inner products, for instance an isometry
of the target, does not change the induced metric. -/
theorem immersionMetric_comp_of_inner_mfderiv [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    {h : N → P} {f : M → N}
    (hinner : ∀ y (v w : TangentSpace J y), ⟪mfderiv J K h y v, mfderiv J K h y w⟫_ℝ = ⟪v, w⟫_ℝ)
    (hinjf : ∀ x, Function.Injective (mfderiv I J f x)) :
    immersionMetric (h ∘ f) (fun x ↦ injective_mfderiv_comp
        (injective_mfderiv_of_inner_mfderiv fun v ↦ hinner (f x) v v) (hinjf x)) =
      immersionMetric f hinjf :=
  RiemannianBundle.ext fun x v w ↦ by
    -- A derivative preserving inner products is injective, hence a derivative at a point of
    -- differentiability, so the chain rule applies.
    have hh : MDifferentiableAt J K h (f x) :=
      mdifferentiableAt_of_inner_mfderiv fun v ↦ hinner (f x) v v
    simpa only [immersionMetric_g, RiemannianMetric.pullback_inner,
      mfderiv_comp x hh (mdifferentiableAt_of_mfderiv_injective (hinjf x)),
      ContinuousLinearMap.comp_apply, Function.comp_apply,
      RiemannianMetric.inner_riemannianBundle] using
      hinner (f x) (mfderiv I J f x v) (mfderiv I J f x w)

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- A map whose differential preserves inner products induces the metric `M` already has. -/
theorem immersionMetric_eq_of_inner_mfderiv {f : M → N}
    (hinner : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ) :
    immersionMetric f
        (fun x ↦ injective_mfderiv_of_inner_mfderiv fun v ↦ hinner x v v) =
      ‹RiemannianBundle (fun x : M ↦ TangentSpace I x)› :=
  RiemannianBundle.ext fun x v w ↦ by
    rw [immersionMetric_g, RiemannianMetric.pullback_inner]
    exact hinner x v w

/-- A Riemannian isometry `Φ : M → N` induces the metric `M` already has. -/
theorem RiemannianIsometry.immersionMetric_eq (Φ : RiemannianIsometry I J M N) :
    immersionMetric Φ
        (fun x ↦ injective_mfderiv_of_inner_mfderiv fun v ↦ Φ.inner_mfderiv x v v) =
      ‹RiemannianBundle (fun x : M ↦ TangentSpace I x)› :=
  immersionMetric_eq_of_inner_mfderiv Φ.inner_mfderiv

/-- A local Riemannian isometry `f : M → N` induces the metric `M` already has. -/
theorem IsLocalRiemannianIsometry.immersionMetric_eq {f : M → N}
    (hf : IsLocalRiemannianIsometry I J f) :
    immersionMetric f (fun x ↦ (hf.isInvertible_mfderiv x).injective) =
      ‹RiemannianBundle (fun x : M ↦ TangentSpace I x)› :=
  immersionMetric_eq_of_inner_mfderiv hf.inner_mfderiv

end Functoriality

section Isometry

variable [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- A diffeomorphism `Φ : M → N` is a Riemannian isometry from the metric it induces on `M` to the
metric of `N`. No regularity of the metric of `N` is needed. -/
def immersionMetricRiemannianIsometry (Φ : M ≃ₘ^∞⟮I, J⟯ N) :
    letI := immersionMetric Φ fun x ↦ (Φ.isInvertible_mfderiv (by simp) (x := x)).injective
    RiemannianIsometry I J M N :=
  letI := immersionMetric Φ fun x ↦ (Φ.isInvertible_mfderiv (by simp) (x := x)).injective
  { toDiffeomorph := Φ
    inner_mfderiv' := fun x v w ↦ (immersionMetric_inner Φ _ x v w).symm }

/-- As a function, `immersionMetricRiemannianIsometry Φ` is `Φ`. -/
@[simp]
theorem coe_immersionMetricRiemannianIsometry (Φ : M ≃ₘ^∞⟮I, J⟯ N) :
    letI := immersionMetric Φ fun x ↦ (Φ.isInvertible_mfderiv (by simp) (x := x)).injective
    ⇑(immersionMetricRiemannianIsometry Φ) = Φ :=
  (rfl)

end Isometry

end TauCeti
