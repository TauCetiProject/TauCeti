/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Norm.Operator
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.OperatorTrace
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Trace
import TauCeti.Analysis.InnerProductSpace.Trace.Free

/-!
# The full curvature norm and the curvature operator

The square of the full Riemann curvature norm equals four times the trace of the adjoint
of the curvature endomorphism composed with the endomorphism. Both ordered pairs of tensor
indices contribute a factor of two. For a torsion-free metric connection this gives
`|Rm|² = 4 ∑ᵢ λᵢ²`, where the eigenvalues of the curvature operator are counted with
multiplicity.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 4.
* [LeanEval Poincaré formalization](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle
open scoped ContDiff Manifold RealInnerProductSpace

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

/-- The squared full Riemann norm is four times the squared Hilbert–Schmidt norm of the curvature
operator. This trace identity also holds for metric connections with torsion. -/
theorem riemannCurvatureNorm_sq_eq_four_mul_trace_adjoint_comp (x : M) :
    cov.riemannCurvatureNorm x ^ 2 = 4 * LinearMap.trace ℝ (⋀[ℝ]^2 (TangentSpace I x))
      ((cov.curvatureEndomorphism hcov x).adjoint ∘ₗ cov.curvatureEndomorphism hcov x) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let w (i j : Fin (Module.finrank ℝ (TangentSpace I x))) :=
    exteriorPower.ιMulti ℝ 2 ![b i, b j]
  let A := cov.curvatureEndomorphism hcov x
  have hpair i j k l :
      cov.riemannCurvatureTensor x (b i) (b j) (b k) (b l) = ⟪A (w i j), w l k⟫ := by
    dsimp only [A, w]
    rw [cov.inner_curvatureEndomorphism_ιMulti]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cov.riemannCurvatureTensor_apply]
  have hsum (z : ⋀[ℝ]^2 (TangentSpace I x)) :
      ∑ k, ∑ l, ⟪z, w l k⟫ ^ 2 = 2 * ⟪z, z⟫ := by
    rw [Finset.sum_comm]
    simpa only [pow_two, w] using b.sum_sum_inner_ιMulti_two_mul_inner_ιMulti_two z z
  rw [cov.riemannCurvatureNorm_sq_eq_sum x b]
  simp_rw [hpair, hsum, ← LinearMap.adjoint_inner_left A]
  simp only [← LinearMap.comp_apply, ← Finset.mul_sum, w]
  rw [b.sum_inner_ιMulti_two_eq_two_mul_trace (A.adjoint ∘ₗ A)]
  ring

/-- For a torsion-free metric connection, the squared full Riemann norm is four times the
sum of the squares of all eigenvalues of the curvature operator. -/
theorem riemannCurvatureNorm_sq_eq_four_mul_sum_eigenvalues_sq
    (ht : cov.torsion = 0) (x : M) {n : ℕ}
    (hn : Module.finrank ℝ (⋀[ℝ]^2 (TangentSpace I x)) = n) :
    cov.riemannCurvatureNorm x ^ 2 = 4 * ∑ i,
      ((cov.isSymmetric_curvatureEndomorphism hcov ht x).eigenvalues hn i) ^ 2 := by
  let hA := cov.isSymmetric_curvatureEndomorphism hcov ht x
  have hsum :
      ∑ i : Fin n, ‖cov.curvatureEndomorphism hcov x (hA.eigenvectorBasis hn i)‖ ^ 2 =
        ∑ i : Fin n, (hA.eigenvalues hn i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hA.apply_eigenvectorBasis hn i, norm_smul, (hA.eigenvectorBasis hn).orthonormal.1 i,
      mul_one, Real.norm_eq_abs, sq_abs]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [cov.riemannCurvatureNorm_sq_eq_four_mul_trace_adjoint_comp hcov x,
    LinearMap.trace_adjoint_comp_self_eq_sum_norm_apply_sq
      (cov.curvatureEndomorphism hcov x) (hA.eigenvectorBasis hn)]
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using congrArg (fun R : ℝ ↦ 4 * R) hsum

end CovariantDerivative

end
