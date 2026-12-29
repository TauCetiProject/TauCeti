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
# Kähler metrics on quotient manifolds

Let `g` be a Hermitian metric on a complex manifold `M`, and let `h` be a Hermitian metric on a
complex manifold `N`. If the differential of a holomorphic map `f : M → N` preserves the inner
products, then `f` pulls the fundamental form of `h` back to that of `g`: indeed
`h(i df v, df w) = h(df (i v), df w) = g(i v, w)`.

Let a group `G` act on `M` freely and properly discontinuously, by holomorphic maps preserving `g`.
Then `g` descends to a metric on the complex manifold `M / G`
(`Bundle.ContMDiffRiemannianMetric.quotient`). The descended metric is Hermitian, its fundamental
form is the descent of the fundamental form of `g`, and it is a Kähler metric when `g` is one.
Examples are complex tori and the quotients of the unit ball by torsion-free discrete groups.

The action is assumed smooth for the complex model `𝓘(ℂ, E)` and for the real model `𝓘(ℝ, E)`,
since the metric and the forms live on the real manifold. The second assumption follows from the
first by `ContMDiffConstSMul.restrictScalars`.

## Main results

* `Bundle.ContMDiffRiemannianMetric.mpullback_fundamentalForm`: the fundamental form is natural
  under holomorphic maps preserving the metrics.
* `Bundle.ContMDiffRiemannianMetric.mpullback_smul_fundamentalForm`: the fundamental form of an
  invariant metric is invariant.
* `Bundle.ContMDiffRiemannianMetric.inner_quotient_I_smul`: the quotient of a Hermitian metric is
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

namespace Bundle.ContMDiffRiemannianMetric

section Pullback

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

/-- **The fundamental form is natural.** A holomorphic map whose differential carries the inner
products of a Hermitian metric `g` to those of a Hermitian metric `h` pulls the fundamental form of
`h` back to the fundamental form of `g`. -/
theorem mpullback_fundamentalForm
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y))
    (hh : ∀ y (v w : F), h.inner y (Complex.I • v) (Complex.I • w) = h.inner y v w)
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hfd : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) f)
    (hinner : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      h.inner (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x w) =
        g.inner x v w) :
    SmoothForm.mpullback f hf (h.fundamentalForm hh) = g.fundamentalForm hg := by
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  rw [SmoothForm.eval₂_mpullback, eval₂_fundamentalForm, eval₂_fundamentalForm,
    ← (hfd x).mfderiv_ofComplexManifold_apply, hinner]

end Pullback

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

omit [FiniteDimensional ℂ E] [ContMDiffConstSMul 𝓘(ℝ, E) ∞ G M] in
/-- The orbit projection of a free, properly discontinuous action by holomorphic maps is
holomorphic. -/
private theorem mdifferentiable_quotientMk :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (Quotient.mk (MulAction.orbitRel G M)) :=
  (isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ, E)) (n := ∞)).contMDiff.mdifferentiable (by simp)

omit [FiniteDimensional ℂ E] in
include hg in
/-- **The quotient of a Hermitian metric is Hermitian**, for a free, properly discontinuous action
by holomorphic maps preserving the metric. -/
theorem inner_quotient_I_smul (y : MulAction.orbitRel.Quotient G M) (v w : E) :
    (g.quotient hG).inner y (Complex.I • v) (Complex.I • w) = (g.quotient hG).inner y v w := by
  suffices h : ∀ v w : TangentSpace 𝓘(ℝ, E) y,
      (g.quotient hG).inner y
          (SmoothAlmostComplexStructure.ofComplexManifold E (MulAction.orbitRel.Quotient G M) y v)
          (SmoothAlmostComplexStructure.ofComplexManifold E (MulAction.orbitRel.Quotient G M) y w) =
        (g.quotient hG).inner y v w by
    have hvw := h v w
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace y v,
      SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace y w] at hvw
    -- `hvw` is stated for tangent vectors, and `TangentSpace` is the model space by definition.
    exact hvw
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  have hq := (isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, E)) (n := ∞)
    (G := G) (M := M)).isInvertible_mfderiv (by simp) x
  intro v w
  obtain ⟨v, rfl⟩ := hq.surjective v
  obtain ⟨w, rfl⟩ := hq.surjective w
  rw [← (mdifferentiable_quotientMk (G := G) x).mfderiv_ofComplexManifold_apply,
    ← (mdifferentiable_quotientMk (G := G) x).mfderiv_ofComplexManifold_apply,
    quotient_inner_mfderiv, quotient_inner_mfderiv, g.inner_ofComplexManifold_apply hg]

/-- **The fundamental form of a quotient metric** is the descent of the fundamental form of the
given metric. -/
theorem fundamentalForm_quotient :
    (g.quotient hG).fundamentalForm (g.inner_quotient_I_smul hG hg) =
      SmoothForm.descend (g.fundamentalForm hg) (g.mpullback_smul_fundamentalForm hG hg) :=
  SmoothForm.eq_descend_iff.2 <|
    g.mpullback_fundamentalForm hg _ _ _ (mdifferentiable_quotientMk (G := G))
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
    IsKahlerMetric (g.quotient hG) where
  inner_I_smul := g.inner_quotient_I_smul hG hK.inner_I_smul
  isClosed_fundamentalForm := by
    rw [g.fundamentalForm_quotient hG hK.inner_I_smul, SmoothForm.isClosed_descend_iff]
    exact hK.isClosed_fundamentalForm

end TauCeti
