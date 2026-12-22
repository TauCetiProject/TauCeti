/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Geometry.RicciFlow.HamiltonIvey

/-!
# Full curvature bounds from Hamilton–Ivey pinching

At a point of a three-dimensional Riemannian manifold, assume the Hamilton–Ivey inequality
for the least sectional curvature and a nonnegative real parameter `t`. This gives
a pointwise bound on the full curvature norm in terms of an upper scalar curvature bound.
The explicit estimate here is `13 * max R₀ (exp 4)` for a scalar upper bound `R₀`.

## References

* J. W. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Clay Mathematics
  Monographs 3 (2007), Theorem 4.26 for the pinching inequality. Corollary 4.33 illustrates
  the passage from pinching to a norm bound.
* [LeanEval Poincaré formalization](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Module TauCeti.FourTensor
open scoped ContDiff Manifold

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]
  (hcov : CovariantDerivative.IsMetricCompatible
    (V := fun y : M ↦ TangentSpace I y) cov)

include hcov in
/-- The logarithmic Hamilton–Ivey inequality and an upper scalar curvature bound `R₀`
give the pointwise full-norm bound `13 * max R₀ (exp 4)`. -/
theorem riemannCurvatureNorm_le_of_hamiltonIvey
    (hzero : cov.torsion = 0) (x : M) (hd : finrank ℝ (TangentSpace I x) = 3)
    {t R₀ : ℝ} (ht : 0 ≤ t) (hR : cov.scalarCurvature x ≤ R₀)
    (hpinch : 0 < -sectionalMin (cov.curvatureFourTensor x) →
      2 * (-sectionalMin (cov.curvatureFourTensor x)) *
        (Real.log (-sectionalMin (cov.curvatureFourTensor x)) + Real.log (1 + t) - 3) ≤
        cov.scalarCurvature x) :
    cov.riemannCurvatureNorm x ≤ 13 * max R₀ (Real.exp 4) := by
  have hX := TauCeti.le_max_exp_four_of_hamiltonIvey ht hpinch
  have hmax := hX.trans (max_le_max_right _ hR)
  apply cov.riemannCurvatureNorm_le_of_sectionalMin_ge hcov hzero x hd
  · exact neg_le.mp hmax
  · exact hR.trans (le_max_left _ _)

end CovariantDerivative

end
