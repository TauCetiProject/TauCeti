/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Harnack.Matrix.Basic
public import TauCeti.Geometry.RicciFlow.Harnack.Matrix.Reaction

/-!
# The Harnack reaction in a tangent frame

First Bianchi and positive semidefiniteness of the frame matrix give a nonnegative
reaction on arbitrary two-tensor and vector tests.

## References

* B. Chow et al., *The Ricci Flow: Techniques and Applications, Part II*, §15.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Matrix TauCeti.Manifold TauCeti.RicciFlow.Harnack
open scoped ContDiff InnerProductSpace Manifold

namespace CovariantDerivative

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- At a point satisfying first Bianchi, the reaction of a positive semidefinite Harnack
matrix is nonnegative on every two-tensor and vector test. -/
theorem hamiltonReaction_nonneg_of_harnackMatrix_posSemidef
    (τ : ℝ) (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (hbianchi : ∀ u v z w : TangentSpace I x, cov.curvatureFourTensor x ![u, v, z, w] +
      cov.curvatureFourTensor x ![v, z, u, w] + cov.curvatureFourTensor x ![z, u, v, w] = 0)
    (hQ : (cov.harnackMatrix τ x b).PosSemidef)
    (U : ι → ι → ℝ) (W : ι → ℝ) :
    0 ≤ hamiltonReaction
      (fun a c d e ↦ cov.curvatureFourTensor x ![b a, b c, b d, b e])
      (fun a c d ↦ cov.harnackP x (b a) (b c) (b d))
      (fun a c ↦ cov.harnackM τ x (b a) (b c)) U W :=
  hamiltonReaction_nonneg_of_posSemidef _ _ _ U W
    (fun a c d e ↦ hbianchi (b a) (b c) (b d) (b e))
    (by rwa [← cov.harnackMatrix_def])

end CovariantDerivative
