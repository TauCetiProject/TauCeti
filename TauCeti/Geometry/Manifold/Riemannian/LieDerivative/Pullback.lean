/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.LieDerivative
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback

/-!
# Pullback of the metric Lie derivative

The Lie derivative of a pulled back metric along a pulled back vector field is the pullback
of the original Lie derivative. The differential of the map must be invertible everywhere.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle VectorField
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- If `X'` has the values of the pullback of `X`, the Lie derivative along `X'` of the
pulled-back metric is the pullback of the Lie derivative along `X` of the original metric. -/
theorem lieDerivative_pullback_of_isInvertible
    (g : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _))
    {f : M → N} (hf : ContMDiff I J (∞ + 1) f) (hinv : ∀ x, (mfderiv I J f x).IsInvertible)
    (X : Cₛ^∞⟮J; F, (TangentSpace J : N → Type _)⟯)
    (X' : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX' : ⇑X' = mpullback I J f X) (x : M) (u v : TangentSpace I x) :
    let g' := g.pullback f hf (fun y ↦ (hinv y).injective)
    g'.lieDerivative X' x u v =
      g.lieDerivative X (f x) (mfderiv I J f x u) (mfderiv I J f x v) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨(g.pullback f hf (fun y ↦ (hinv y).injective)).toRiemannianMetric⟩
  let _ : RiemannianBundle (TangentSpace J : N → Type _) := ⟨g.toRiemannianMetric⟩
  have hiso := g.isLocalRiemannianIsometry_pullback_of_isInvertible hf hinv
  have hX := X.contMDiff.mdifferentiable (by simp) (f x)
  dsimp only
  rw [lieDerivative_apply, lieDerivative_apply, pullback_inner, pullback_inner, hX']
  rw [hiso.mfderiv_leviCivitaConnection_mpullback hX u,
    hiso.mfderiv_leviCivitaConnection_mpullback hX v]

end Bundle.ContMDiffRiemannianMetric
