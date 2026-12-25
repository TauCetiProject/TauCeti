/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Weyl.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Sectional curvature in dimension three

The three-dimensional Weyl decomposition expresses the sectional curvature of an
orthonormal pair in terms of Ricci and scalar curvature. Where the Ricci tensor is `a` times
the metric, every tangent two-plane has sectional curvature `a / 2`.

## References

* A. L. Besse, *Einstein Manifolds*, §1.G.
* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Claim 18.12.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]

/-- In dimension three, the sectional curvature of an orthonormal pair is the sum of
its two Ricci curvatures minus half the scalar curvature. -/
theorem
  sectionalCurvature_eq_ricciTensor_add_ricciTensor_sub_scalarCurvature_div_two_of_finrank_eq_three
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (u v : TangentSpace I x) (h : Orthonormal ℝ ![u, v]) :
    cov.sectionalCurvature hcov x u v =
      cov.ricciTensor x u u + cov.ricciTensor x v v - cov.scalarCurvature x / 2 := by
  have hi := orthonormal_iff_ite.mp h
  have huu : inner ℝ u u = 1 := by simpa using hi 0 0
  have hvv : inner ℝ v v = 1 := by simpa using hi 1 1
  have huv : inner ℝ u v = 0 := by simpa using hi 0 1
  have hvu : inner ℝ v u = 0 := (real_inner_comm _ _).trans huv
  rw [cov.sectionalCurvature_eq_of_orthonormal hcov x u v h, ← riemannCurvatureTensor_apply,
    hcov.riemannCurvatureTensor_eq_kulkarniNomizu_of_finrank_eq_three cov x hdim,
    LinearMap.BilinForm.kulkarniNomizu_apply]
  simp only [innerₗ_apply_apply, cov.schoutenTensor_apply, hdim, huu, hvv, huv, hvu,
    mul_zero, sub_zero, mul_one]
  ring

/-- In dimension three, Ricci curvature equal to `a` times the metric at a point gives
sectional curvature `a / 2` there. -/
theorem IsMetricCompatible.hasSectionalCurvatureAt_of_ricciTensor_eq_smul_inner_of_finrank_eq_three
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 3) {a : ℝ}
    (hRic : cov.ricciTensor x = a • innerₗ (TangentSpace I x)) :
    cov.HasSectionalCurvatureAt hcov x (a / 2) := by
  have hScal : cov.scalarCurvature x = 3 * a := by
    simpa only [hdim, Nat.cast_ofNat] using
      cov.scalarCurvature_eq_of_ricciTensor_eq_smul_inner x a hRic
  apply cov.hasSectionalCurvatureAt_of_curvatureTensor_eq_smul_inner_sub hcov x
  intro u v w
  apply ext_inner_right ℝ
  intro z
  rw [← cov.riemannCurvatureTensor_apply,
    hcov.riemannCurvatureTensor_eq_kulkarniNomizu_of_finrank_eq_three cov x hdim,
    LinearMap.BilinForm.kulkarniNomizu_apply]
  simp only [cov.schoutenTensor_apply, hdim, hRic, hScal, LinearMap.smul_apply, smul_eq_mul,
    innerₗ_apply_apply, real_inner_smul_left, inner_sub_left, Nat.cast_ofNat]
  ring

/-- In dimension three, Ricci curvature equal to a fixed multiple `a` of the metric gives
constant sectional curvature `a / 2`. -/
theorem IsMetricCompatible.hasConstantSectionalCurvature_of_ricciTensor_eq_smul_inner_of_dim_three
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (hdim : Module.finrank ℝ E = 3) {a : ℝ}
    (hRic : ∀ x : M, cov.ricciTensor x = a • innerₗ (TangentSpace I x)) :
    cov.HasConstantSectionalCurvature hcov (a / 2) :=
  (cov.hasConstantSectionalCurvature_iff hcov (a / 2)).mpr fun x ↦
    hcov.hasSectionalCurvatureAt_of_ricciTensor_eq_smul_inner_of_finrank_eq_three
      x (by rw [TauCeti.finrank_tangentSpace, hdim]) (hRic x)

end CovariantDerivative
