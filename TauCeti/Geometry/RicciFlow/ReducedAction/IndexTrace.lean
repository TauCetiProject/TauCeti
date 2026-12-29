/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Derivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Endomorphism
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi

/-!
# Trace of the square-time reduced action index density

The connection-time term in the index density has two covariant Ricci contractions.
Their sum vanishes along an orthonormal frame by contracted Bianchi. The remaining
trace involves only the speed, Ricci, scalar curvature and its Laplacian.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 6–7.
-/

public noncomputable section

open Bundle TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace CovariantDerivative

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞] in
/-- The index density for the square-time action, with curve velocity `u`, variation field
`v` and spatial covariant rate `w`. The final two terms come from differentiating the slice
Levi-Civita connection under Ricci flow. -/
def reducedActionIndexDensity (s : ℝ) (x : M) (u v w : TangentSpace I x) : ℝ :=
  ⟪w, w⟫_ℝ - cov.riemannCurvatureTensor x v u u v +
    2 * s ^ 2 * (I.hessianForm cov.scalarCurvature x) v v -
    4 * s * cov.derivRicciTensor x u v v + 2 * s * cov.derivRicciTensor x v v u

/-- Evaluate the index density on the velocity, variation field and spatial covariant rate. -/
theorem reducedActionIndexDensity_def
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (s : ℝ) (x : M) (u v w : TangentSpace I x) :
    cov.reducedActionIndexDensity s x u v w =
      ⟪w, w⟫_ℝ - cov.riemannCurvatureTensor x v u u v +
        2 * s ^ 2 * (I.hessianForm cov.scalarCurvature x) v v -
        4 * s * cov.derivRicciTensor x u v v + 2 * s * cov.derivRicciTensor x v v u := (rfl)

local notation "g" => ContMDiffNondegenerateMetric.ofRiemannianBundle I M
local notation "A[" cov "]" => CovariantDerivative.ricciEndomorphism cov g

/-- The trace on scalar-weighted Ricci-adapted fields. Here `f` is the weight and `d` is its
square-time derivative, so `d • e - (2 * s * f) • Ric♯ e` is the spatial covariant rate. -/
theorem IsLeviCivitaConnection.sum_reducedActionIndexDensity
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsLeviCivitaConnection)
    {ι : Type*} [Fintype ι] (x : M) (e : OrthonormalBasis ι ℝ (TangentSpace I x))
    (s f d : ℝ) (u : TangentSpace I x) :
    (∑ i, cov.reducedActionIndexDensity s x u (f • e i)
      (d • e i - (2 * s * f) • A[cov] x (e i))) =
      (Fintype.card ι : ℝ) * d ^ 2 - 4 * s * f * d * cov.scalarCurvature x +
        f ^ 2 * (4 * s ^ 2 * (∑ i, ∑ j, cov.ricciTensor x (e i) (e j) ^ 2) +
          2 * s ^ 2 * laplaceBeltrami I cov.scalarCurvature x - cov.ricciTensor x u u) := by
  have hkin (i : ι) :
      ⟪d • e i - (2 * s * f) • A[cov] x (e i), d • e i - (2 * s * f) • A[cov] x (e i)⟫_ℝ =
      d ^ 2 - 4 * s * f * d * cov.ricciTensor x (e i) (e i) +
        4 * s ^ 2 * f ^ 2 * ⟪A[cov] x (e i), A[cov] x (e i)⟫_ℝ := by
    have hpair : ⟪e i, A[cov] x (e i)⟫_ℝ = cov.ricciTensor x (e i) (e i) := by
      rw [real_inner_comm, cov.inner_ricciEndomorphism_ofRiemannianBundle]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      e.inner_eq_one, hpair, cov.inner_ricciEndomorphism_ofRiemannianBundle]
    ring
  have hRm := cov.ricciTensor_eq_sum_riemannCurvatureTensor x e u u
  have hH : (∑ i, (I.hessianForm cov.scalarCurvature x) (e i) (e i)) =
      laplaceBeltrami I cov.scalarCurvature x := by
    simpa only [I.hessianForm_apply] using
      (laplaceBeltrami_eq_sum_hessian I cov.scalarCurvature x e).symm
  have hdiv := hcov.isMetricCompatible.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature
    hcov.torsion x e u
  simp_rw [hcov.isMetricCompatible.derivRicciTensor_comm hcov.torsion x (e _) u] at hdiv
  have htrace := hcov.isMetricCompatible.sum_derivRicciTensor_self_eq_mvfderiv_scalarCurvature x e u
  simp only [reducedActionIndexDensity_def, hkin, map_smul, LinearMap.smul_apply, smul_apply,
    smul_eq_mul]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← cov.scalarCurvature_eq_sum x e, cov.sum_inner_ricciEndomorphism_self x e, ← hRm, hH,
    htrace.trans hdiv.symm]
  ring

end CovariantDerivative
