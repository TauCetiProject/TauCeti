/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.ThreeDimensional
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.FourTensor.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Norm.Spectrum

/-!
# The curvature spectrum in dimension three

The eigenvalues of the curvature endomorphism determine scalar curvature and the full
Riemann curvature norm. In dimension three the least eigenvalue is the least sectional
curvature, since every unit bivector is the wedge of an orthonormal pair.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 4.
* [LeanEval Poincaré formalization](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Module TauCeti.FourTensor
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

/-- In dimension three, the minimum sectional curvature equals the smallest eigenvalue of
the curvature operator of a torsion-free metric connection. -/
theorem sectionalMin_eq_eigenvalues (ht : cov.torsion = 0) (x : M)
    (hd : finrank ℝ (TangentSpace I x) = 3) :
    sectionalMin (cov.curvatureFourTensor x) =
      ((cov.isSymmetric_curvatureEndomorphism hcov ht x).eigenvalues
        (exteriorPower.finrank_eq_three_of_finrank_eq_three hd) (2 : Fin 3)) := by
  let A := cov.curvatureEndomorphism hcov x
  have hA : A.IsSymmetric := cov.isSymmetric_curvatureEndomorphism hcov ht x
  have hq (u v : TangentSpace I x) (huv : Orthonormal ℝ ![u, v]) :
      cov.curvatureFourTensor x ![u, v, u, v] =
        ⟪A (exteriorPower.ιMulti ℝ 2 ![u, v]), exteriorPower.ιMulti ℝ 2 ![u, v]⟫ := by
    rw [← cov.sectionalCurvature_eq_curvatureFourTensor_of_orthonormal hcov x huv,
      cov.sectionalCurvature_eq_curvatureEndomorphism hcov x u v,
      real_inner_self_eq_norm_sq, huv.norm_ιMulti, one_pow, div_one]
  have hleast := hA.isLeast_inner_ιMulti_eigenvalues hd
  obtain ⟨u, v, huv, hvalue⟩ := hleast.1
  apply le_antisymm
  · exact (sectionalMin_le_of_orthonormal _ huv).trans_eq ((hq u v huv).trans hvalue)
  · apply le_sectionalMin_of_forall_le ⟨![u, v], huv⟩
    intro w z hwz
    rw [hq w z hwz]
    exact hleast.2 ⟨w, z, hwz, rfl⟩

include hcov in
/-- In dimension three, the decreasing operator spectrum records the least sectional
curvature, the scalar curvature, and the full curvature norm. -/
theorem exists_antitone_sectionalMin_scalarCurvature_riemannCurvatureNorm_sq
    (ht : cov.torsion = 0) (x : M)
    (hd : finrank ℝ (TangentSpace I x) = 3) :
    ∃ k : Fin 3 → ℝ, Antitone k ∧ sectionalMin (cov.curvatureFourTensor x) = k 2 ∧
      cov.scalarCurvature x = 2 * ∑ i, k i ∧
      cov.riemannCurvatureNorm x ^ 2 = 4 * ∑ i, (k i) ^ 2 := by
  have hB := exteriorPower.finrank_eq_three_of_finrank_eq_three hd
  let hA := cov.isSymmetric_curvatureEndomorphism hcov ht x
  refine ⟨hA.eigenvalues hB, hA.eigenvalues_antitone hB, ?_, ?_, ?_⟩
  · exact cov.sectionalMin_eq_eigenvalues hcov ht x hd
  · rw [cov.scalarCurvature_eq_two_mul_trace_curvatureEndomorphism hcov x,
      hA.trace_eq_sum_eigenvalues hB]
    simp
  · exact cov.riemannCurvatureNorm_sq_eq_four_mul_sum_eigenvalues_sq hcov ht x hB

include hcov in
/-- Bounds on the least sectional curvature and on scalar curvature bound the full curvature
norm on a three-dimensional tangent space. -/
theorem riemannCurvatureNorm_le_of_sectionalMin_ge
    (hzero : cov.torsion = 0) (x : M) (hd : finrank ℝ (TangentSpace I x) = 3)
    {K : ℝ} (hsec : -K ≤ sectionalMin (cov.curvatureFourTensor x))
    (hscal : cov.scalarCurvature x ≤ K) :
    cov.riemannCurvatureNorm x ≤ 13 * K := by
  obtain ⟨k, hk, hmin, hR, hnorm⟩ :=
    cov.exists_antitone_sectionalMin_scalarCurvature_riemannCurvatureNorm_sq hcov hzero x hd
  have hlower (i : Fin 3) : -K ≤ k i :=
    (hsec.trans_eq hmin).trans (hk (by omega : i ≤ (2 : Fin 3)))
  have hsum : 2 * (k 0 + k 1 + k 2) ≤ K := by
    simpa only [hR, Fin.sum_univ_three] using hscal
  have hK : 0 ≤ K := by linarith [hlower 0, hlower 1, hlower 2]
  have hupper (i : Fin 3) : k i ≤ 3 * K :=
    (hk (Fin.zero_le i)).trans (by linarith [hlower 1, hlower 2])
  have hsq (i : Fin 3) : (k i) ^ 2 ≤ 9 * K ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (hupper i))
      (show 0 ≤ 3 * K + k i by linarith [hlower i])]
  rw [Fin.sum_univ_three] at hnorm
  exact le_of_sq_le_sq (by nlinarith only [hnorm, hsq 0, hsq 1, hsq 2, sq_nonneg K])
    (by positivity)

end CovariantDerivative

end
