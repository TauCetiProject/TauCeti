/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.KahlerMetric.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

/-!
# Kähler metrics on complex submanifolds

Let `f : N → M` be a holomorphic map of complex manifolds whose differentials carry the inner
products of a metric `g` on `N` to those of a metric `h` on `M`. If `h` is Hermitian, then so is
`g`, since `g(i v, i w) = h(df (i v), df (i w)) = h(i df v, i df w) = h(df v, df w) = g(v, w)`.
If `h` is moreover Kähler, then so is `g`: the fundamental form of `g` is the pullback of that of
`h` (`Bundle.ContMDiffRiemannianMetric.mpullback_fundamentalForm`), and pullback preserves closed
forms.

In particular the metric induced by a Kähler metric along a holomorphic immersion, such as the
inclusion of a complex submanifold (`Bundle.ContMDiffRiemannianMetric.pullback`), is Kähler: complex
submanifolds of Kähler manifolds are Kähler. The corresponding statement for Kähler forms is
`TauCeti.SmoothTwoForm.IsKahler.mpullback_ofComplexManifold`; here the metric itself is the datum.
Metrics are transported in the other direction, along surjective holomorphic maps, in
`TauCeti.Geometry.Manifold.Complex.KahlerMetric.Descent`.

## Main results

* `Bundle.ContMDiffRiemannianMetric.inner_I_smul_of_inner_mfderiv_comp`: a metric carried by a
  holomorphic map to a Hermitian metric is Hermitian, pointwise.
* `TauCeti.IsKahlerMetric.comap_of_inner_mfderiv`: a metric carried by a holomorphic map to a
  Kähler metric is Kähler.
* `Bundle.ContMDiffRiemannianMetric.pullback_inner_I_smul`,
  `TauCeti.IsKahlerMetric.pullback`: the pullback of a Hermitian or Kähler metric along a
  holomorphic immersion is Hermitian or Kähler.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 3.1.
-/

public section

noncomputable section

open Bundle TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y)}
  {h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)} {f : N → M}

namespace Bundle.ContMDiffRiemannianMetric

/-- **Hermitian metrics pull back along holomorphic maps.** If `f` is holomorphic at `y`, its
differential at `y` carries the inner product of `g` at `y` to that of `h` at `f y`, and `h` is
Hermitian at `f y`, then `g` is Hermitian at `y`. -/
theorem inner_I_smul_of_inner_mfderiv_comp {y : N} (hfd : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, E) f y)
    (hh : ∀ v w : E, h.inner (f y) (Complex.I • v) (Complex.I • w) = h.inner (f y) v w)
    (hinner : ∀ v w : TangentSpace 𝓘(ℝ, F) y,
      h.inner (f y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f y v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f y w) =
        g.inner y v w) (v w : F) :
    g.inner y (Complex.I • v) (Complex.I • w) = g.inner y v w := by
  suffices hJ : ∀ v w : TangentSpace 𝓘(ℝ, F) y,
      g.inner y (SmoothAlmostComplexStructure.ofComplexManifold F N y v)
          (SmoothAlmostComplexStructure.ofComplexManifold F N y w) = g.inner y v w by
    have hvw := hJ v w
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace y v,
      SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace y w] at hvw
    -- `hvw` is stated for tangent vectors, and `TangentSpace` is the model space by definition.
    exact hvw
  intro v w
  rw [← hinner, ← hinner, hfd.mfderiv_ofComplexManifold_apply, hfd.mfderiv_ofComplexManifold_apply,
    SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace,
    SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace]
  exact hh _ _

end Bundle.ContMDiffRiemannianMetric

/-- **Kähler metrics pull back along holomorphic maps.** If the differentials of a holomorphic
map `f` carry the inner products of `g` to those of a Kähler metric `h`, then `g` is a Kähler
metric. -/
theorem TauCeti.IsKahlerMetric.comap_of_inner_mfderiv [FiniteDimensional ℂ E]
    [FiniteDimensional ℂ F] (hK : IsKahlerMetric h) (hfd : MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, E) f)
    (hinner : ∀ (y : N) (v w : TangentSpace 𝓘(ℝ, F) y),
      h.inner (f y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f y v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f y w) =
        g.inner y v w) :
    IsKahlerMetric g :=
  have hg y := ContMDiffRiemannianMetric.inner_I_smul_of_inner_mfderiv_comp (hfd y)
    (hK.inner_I_smul (f y)) (hinner y)
  { inner_I_smul := hg
    isClosed_fundamentalForm := by
      rw [← g.mpullback_fundamentalForm hg h hK.inner_I_smul hfd.contMDiff_real hfd hinner]
      exact hK.isClosed_fundamentalForm.mpullback f hfd.contMDiff_real }

section Immersion

variable [FiniteDimensional ℂ F]

/-- The pullback of a Hermitian metric along a holomorphic immersion is Hermitian. -/
theorem Bundle.ContMDiffRiemannianMetric.pullback_inner_I_smul [CompleteSpace E]
    (hh : ∀ x (v w : E), h.inner x (Complex.I • v) (Complex.I • w) = h.inner x v w)
    (hfd : MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, E) f)
    (hinj : ∀ y, Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f y)) (y : N) (v w : F) :
    (h.pullback f hfd.contMDiff_real hinj).inner y (Complex.I • v) (Complex.I • w) =
      (h.pullback f hfd.contMDiff_real hinj).inner y v w :=
  inner_I_smul_of_inner_mfderiv_comp (hfd y) (hh (f y))
    (fun v w ↦ (h.pullback_inner _ _ _ y v w).symm) v w

/-- **Complex submanifolds of Kähler manifolds are Kähler.** The pullback of a Kähler metric along
a holomorphic immersion, such as the inclusion of a complex submanifold, is a Kähler metric. -/
theorem TauCeti.IsKahlerMetric.pullback [FiniteDimensional ℂ E] (hK : IsKahlerMetric h)
    (hfd : MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, E) f)
    (hinj : ∀ y, Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f y)) :
    IsKahlerMetric (h.pullback f hfd.contMDiff_real hinj) :=
  hK.comap_of_inner_mfderiv hfd fun y v w ↦ (h.pullback_inner _ _ _ y v w).symm

end Immersion
