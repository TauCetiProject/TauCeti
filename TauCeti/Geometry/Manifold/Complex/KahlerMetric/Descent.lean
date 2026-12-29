/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.KahlerMetric.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Quotient
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent

/-!
# Descending Kähler metrics

Let `f : M → N` be a surjective holomorphic map of complex manifolds whose differentials are
surjective and preserve the inner products of metrics `g` on `M` and `h` on `N`. If `g` is
Hermitian, then so is `h`, and if `g` is a Kähler metric, then so is `h`. The fundamental forms are
compared by their naturality under holomorphic maps preserving the metrics
(`Bundle.ContMDiffRiemannianMetric.mpullback_fundamentalForm`).

This applies to a metric `h` descended from `g` along a surjective holomorphic local diffeomorphism
(`Bundle.ContMDiffRiemannianMetric.descend`), such as the projection of a vector space to a complex
torus. It also applies to the orbit space of a group `G` acting on `M` freely and properly
discontinuously, by holomorphic maps preserving `g`, with the metric
`Bundle.ContMDiffRiemannianMetric.quotient`. There the fundamental form of the quotient metric is
the descent of the fundamental form of `g`. Examples are the quotients of the unit ball by
torsion-free discrete groups.

The action is assumed smooth for the complex model `𝓘(ℂ, E)` and for the real model `𝓘(ℝ, E)`,
since the metric and the forms live on the real manifold. The second assumption follows from the
first by `ContMDiffConstSMul.restrictScalars`.

## Main results

* `Bundle.ContMDiffRiemannianMetric.inner_I_smul_of_inner_mfderiv`,
  `TauCeti.IsKahlerMetric.of_inner_mfderiv`: the image of a Hermitian or Kähler metric under a
  surjective holomorphic map preserving inner products is Hermitian or Kähler.
* `Bundle.ContMDiffRiemannianMetric.descend_inner_I_smul`, `TauCeti.IsKahlerMetric.descend`: the
  same for the metric descended along a surjective holomorphic local diffeomorphism.
* `Bundle.ContMDiffRiemannianMetric.mpullback_smul_fundamentalForm`: the fundamental form of an
  invariant metric is invariant.
* `Bundle.ContMDiffRiemannianMetric.quotient_inner_I_smul`: the quotient of a Hermitian metric is
  Hermitian.
* `Bundle.ContMDiffRiemannianMetric.fundamentalForm_quotient`: its fundamental form is the descent
  of the fundamental form of the given metric.
* `TauCeti.IsKahlerMetric.quotient`: the quotient of a Kähler metric is a Kähler metric.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 3.1.
-/

public section

noncomputable section

open Bundle TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

section Descent

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)} {f : M → N}

namespace Bundle.ContMDiffRiemannianMetric

omit [FiniteDimensional ℂ E] in
/-- **Hermitian metrics descend.** Let `f` be a surjective holomorphic map whose differentials are
surjective and carry the inner products of `g` to those of `h`. If `g` is Hermitian, then so is
`h`. -/
theorem inner_I_smul_of_inner_mfderiv
    {h : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y)}
    (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)
    (hfd : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) f) (hsurj : Function.Surjective f)
    (hdf : ∀ x, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x))
    (hinner : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      h.inner (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x w) =
        g.inner x v w) (y : N) (v w : F) :
    h.inner y (Complex.I • v) (Complex.I • w) = h.inner y v w := by
  suffices hJ : ∀ v w : TangentSpace 𝓘(ℝ, F) y,
      h.inner y (SmoothAlmostComplexStructure.ofComplexManifold F N y v)
          (SmoothAlmostComplexStructure.ofComplexManifold F N y w) = h.inner y v w by
    have hvw := hJ v w
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace y v,
      SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace y w] at hvw
    -- `hvw` is stated for tangent vectors, and `TangentSpace` is the model space by definition.
    exact hvw
  obtain ⟨x, rfl⟩ := hsurj y
  intro v w
  obtain ⟨v, rfl⟩ := hdf x v
  obtain ⟨w, rfl⟩ := hdf x w
  rw [← (hfd x).mfderiv_ofComplexManifold_apply, ← (hfd x).mfderiv_ofComplexManifold_apply,
    hinner, hinner, g.inner_ofComplexManifold_apply hg]

end Bundle.ContMDiffRiemannianMetric

/-- **Kähler metrics descend.** Let `f` be a surjective holomorphic map whose differentials are
surjective and carry the inner products of `g` to those of `h`. If `g` is a Kähler metric, then so
is `h`. -/
theorem TauCeti.IsKahlerMetric.of_inner_mfderiv [FiniteDimensional ℂ F]
    {h : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y)}
    (hK : IsKahlerMetric g) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hfd : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) f) (hsurj : Function.Surjective f)
    (hdf : ∀ x, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x))
    (hinner : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      h.inner (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x w) =
        g.inner x v w) :
    IsKahlerMetric h where
  inner_I_smul :=
    ContMDiffRiemannianMetric.inner_I_smul_of_inner_mfderiv hK.inner_I_smul hfd hsurj hdf hinner
  isClosed_fundamentalForm := by
    rw [← SmoothForm.isClosed_mpullback_iff_of_surjective hf hsurj hdf,
      g.mpullback_fundamentalForm hK.inner_I_smul _ _ hf hfd hinner]
    exact hK.isClosed_fundamentalForm

variable (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) (∞ + 1) f)
  (hfd : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) f) (hsurj : Function.Surjective f)
  (hg : ∀ (x x' : M) (v w : TangentSpace 𝓘(ℝ, E) x) (v' w' : TangentSpace 𝓘(ℝ, E) x'),
    f x = f x' → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x' v' →
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x w = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x' w' →
    g.inner x v w = g.inner x' v' w')

omit [FiniteDimensional ℂ E] in
include hfd in
/-- The metric descended from a Hermitian metric along a surjective holomorphic local diffeomorphism
is Hermitian. -/
theorem Bundle.ContMDiffRiemannianMetric.descend_inner_I_smul
    (hgI : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)
    (y : N) (v w : F) :
    (g.descend hf hsurj hg).inner y (Complex.I • v) (Complex.I • w) =
      (g.descend hf hsurj hg).inner y v w :=
  inner_I_smul_of_inner_mfderiv hgI hfd hsurj
    (fun x ↦ (hf.isInvertible_mfderiv (by simp) x).surjective)
    (g.descend_inner_mfderiv hf hsurj hg) y v w

include hfd in
/-- The metric descended from a Kähler metric along a surjective holomorphic local diffeomorphism is
a Kähler metric. -/
theorem TauCeti.IsKahlerMetric.descend [FiniteDimensional ℂ F] (hK : IsKahlerMetric g) :
    IsKahlerMetric (g.descend hf hsurj hg) :=
  hK.of_inner_mfderiv (hf.contMDiff.of_le (by simp)) hfd hsurj
    (fun x ↦ (hf.isInvertible_mfderiv (by simp) x).surjective)
    (g.descend_inner_mfderiv hf hsurj hg)

end Descent

namespace Bundle.ContMDiffRiemannianMetric

section Quotient

variable {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul 𝓘(ℂ, E) ∞ G M]
  [ContMDiffConstSMul 𝓘(ℝ, E) ∞ G M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  (hG : ∀ (a : G) (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
    g.inner (a • x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (a • ·) x v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (a • ·) x w) = g.inner x v w)
  (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)

include hG in
/-- The fundamental form of a Hermitian metric is invariant under every action by holomorphic maps
preserving the metric. -/
theorem mpullback_smul_fundamentalForm (a : G) :
    SmoothForm.mpullback (a • · : M → M) (contMDiff_const_smul a) (g.fundamentalForm hg) =
      g.fundamentalForm hg :=
  g.mpullback_fundamentalForm hg g hg (contMDiff_const_smul a)
    ((contMDiff_const_smul (I := 𝓘(ℂ, E)) (n := ∞) a).mdifferentiable (by simp)) (hG a)

variable [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M] [IsCancelSMul G M] [T2Space M]
  [LocallyCompactSpace M]

omit [FiniteDimensional ℂ E] in
include hg in
/-- **The quotient of a Hermitian metric is Hermitian**, for a free, properly discontinuous action
by holomorphic maps preserving the metric. -/
theorem quotient_inner_I_smul (y : MulAction.orbitRel.Quotient G M) (v w : E) :
    (g.quotient hG).inner y (Complex.I • v) (Complex.I • w) = (g.quotient hG).inner y v w :=
  inner_I_smul_of_inner_mfderiv hg
    (mdifferentiable_quotientMk (I := 𝓘(ℂ, E)) (n := ∞) (by simp)) Quotient.mk_surjective
    (fun x ↦ ((isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, E)) (n := ∞)
      (G := G) (M := M)).isInvertible_mfderiv (by simp) x).surjective)
    (g.quotient_inner_mfderiv hG) y v w

/-- **The fundamental form of a quotient metric** is the descent of the fundamental form of the
given metric. -/
theorem fundamentalForm_quotient :
    (g.quotient hG).fundamentalForm (g.quotient_inner_I_smul hG hg) =
      SmoothForm.descend (g.fundamentalForm hg) (g.mpullback_smul_fundamentalForm hG hg) :=
  SmoothForm.eq_descend_iff.2 <|
    g.mpullback_fundamentalForm hg _ _ _
      (mdifferentiable_quotientMk (I := 𝓘(ℂ, E)) (n := ∞) (G := G) (by simp))
      (g.quotient_inner_mfderiv hG)

end Quotient

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti

variable {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul 𝓘(ℂ, E) ∞ G M]
  [ContMDiffConstSMul 𝓘(ℝ, E) ∞ G M]
  [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M] [IsCancelSMul G M] [T2Space M]
  [LocallyCompactSpace M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}

/-- **The quotient of a Kähler metric is a Kähler metric**, for a free, properly discontinuous
action by holomorphic maps preserving the metric. -/
theorem IsKahlerMetric.quotient (hK : IsKahlerMetric g)
    (hG : ∀ (a : G) (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      g.inner (a • x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (a • ·) x v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (a • ·) x w) = g.inner x v w) :
    IsKahlerMetric (g.quotient hG) :=
  have hq := isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, E)) (n := ∞) (G := G) (M := M)
  hK.of_inner_mfderiv hq.contMDiff
    (mdifferentiable_quotientMk (I := 𝓘(ℂ, E)) (n := ∞) (by simp)) Quotient.mk_surjective
    (fun x ↦ (hq.isInvertible_mfderiv (by simp) x).surjective) (g.quotient_inner_mfderiv hG)

end TauCeti
