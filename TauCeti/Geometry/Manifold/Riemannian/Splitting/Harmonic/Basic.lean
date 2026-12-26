/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Splitting.ParallelGradient
public import TauCeti.Geometry.Manifold.Riemannian.Bochner.Vanishing

/-!
# Splitting by a smooth harmonic function

The Bochner formula reduces splitting by a harmonic function of unit gradient to
parallel-gradient splitting when Ricci curvature is nonnegative along the gradient.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Filter Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace ContMDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [EMetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
  {f : M → ℝ}

/-- A smooth harmonic function with unit gradient on a complete connected Riemannian
manifold splits the manifold into the real line and its complete connected zero level if
Ricci curvature is nonnegative in the gradient direction. -/
theorem hasRiemannianZeroLevelProduct_of_laplaceBeltrami_eq_zero
    (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hunit : ∀ x, inner ℝ (mgradient I f x) (mgradient I f x) = 1)
    (hh : laplaceBeltrami I f = 0)
    (hr : ∀ x, 0 ≤ (CovariantDerivative.leviCivitaConnection I M).ricciTensor x
      (mgradient I f x) (mgradient I f x)) :
    hf.HasRiemannianZeroLevelProduct hunit := by
  apply hf.hasRiemannianZeroLevelProduct_of_hessian_eq_zero hunit
  have hn (x : M) : ‖mgradient I f x‖ = 1 := by
    have h := hunit x
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (mgradient I f x)]
  exact fun x ↦
    hf.hessian_eq_zero_of_eventually_laplaceBeltrami_eq_zero_of_eventually_norm_mgradient_eq_const
      x (EventuallyEq.of_eq hh) (c := 1) (Eventually.of_forall hn) (hr x)

end ContMDiff
