/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Harnack.Matrix.Basic
public import TauCeti.Geometry.RicciFlow.Harnack.Matrix.CoordinateChange

/-!
# Frame independence of Hamilton's matrix

Nonnegativity of the Hamilton block in an orthonormal frame implies nonnegativity on
any family of tangent vectors, without requiring orthonormality or independence.
The positivity condition is independent of the orthonormal basis.

## References

* B. Chow et al., *The Ricci Flow: Techniques and Applications, Part II*, §15.4.5.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Matrix TauCeti.RicciFlow.Harnack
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

variable {ι : Type*} [Fintype ι]

/-- Evaluating the Hamilton tensors on an arbitrary family of tangent vectors gives
a congruence of the Harnack matrix in an orthonormal basis. -/
theorem hamiltonBlock_eq_hamiltonFrameChange_mul_harnackMatrix_mul_transpose (τ : ℝ) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) {κ : Type*}
    (e : κ → TangentSpace I x) :
    hamiltonBlock (fun a c d f ↦ cov.curvatureFourTensor x ![e a, e c, e d, e f])
      (fun a c d ↦ cov.harnackP x (e a) (e c) (e d)) (fun a c ↦ cov.harnackM τ x (e a) (e c)) =
      hamiltonFrameChange (Matrix.of fun a i ↦ (b.repr (e a)) i) * cov.harnackMatrix τ x b *
        (hamiltonFrameChange (Matrix.of fun a i ↦ (b.repr (e a)) i))ᵀ := by
  rw [cov.harnackMatrix_def, ← hamiltonBlock_eq_hamiltonFrameChange_mul_mul_transpose]
  simp only [Matrix.of_apply]
  congr 1
  · funext a c d f
    exact cov.curvatureFourTensor_eq_sum_repr x b (e a) (e c) (e d) (e f)
  · funext a c d
    exact cov.harnackP_eq_sum_repr x b (e a) (e c) (e d)
  · funext a c
    exact cov.harnackM_eq_sum_repr τ x b (e a) (e c)

/-- Positivity in an orthonormal frame gives positivity on an arbitrary family of tangent
vectors, without assuming independence of that family. -/
theorem hamiltonBlock_posSemidef_of_harnackMatrix_posSemidef (τ : ℝ) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (hQ : (cov.harnackMatrix τ x b).PosSemidef) {κ : Type*}
    (e : κ → TangentSpace I x) :
    (hamiltonBlock (fun a c d f ↦ cov.curvatureFourTensor x ![e a, e c, e d, e f])
      (fun a c d ↦ cov.harnackP x (e a) (e c) (e d))
      (fun a c ↦ cov.harnackM τ x (e a) (e c))).PosSemidef := by
  rw [cov.hamiltonBlock_eq_hamiltonFrameChange_mul_harnackMatrix_mul_transpose τ x b e]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hQ.mul_mul_conjTranspose_same (hamiltonFrameChange _)

/-- Changing the orthonormal frame does not change the positivity condition. -/
theorem harnackMatrix_posSemidef_iff (τ : ℝ) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) {κ : Type*} [Fintype κ]
    (e : OrthonormalBasis κ ℝ (TangentSpace I x)) :
    (cov.harnackMatrix τ x b).PosSemidef ↔ (cov.harnackMatrix τ x e).PosSemidef := by
  constructor
  · intro h
    rw [cov.harnackMatrix_def]
    exact cov.hamiltonBlock_posSemidef_of_harnackMatrix_posSemidef τ x b h e
  · intro h
    rw [cov.harnackMatrix_def]
    exact cov.hamiltonBlock_posSemidef_of_harnackMatrix_posSemidef τ x e h b

end CovariantDerivative
