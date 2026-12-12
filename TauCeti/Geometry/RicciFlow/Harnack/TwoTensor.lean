/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Endomorphism.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann

/-!
# Hamilton's two-tensor

The rough Laplacian, scalar Hessian, curvature reaction and elapsed-time term
define the bilinear part of Hamilton's matrix Harnack quadratic. The curvature
reaction is the trace of a curvature endomorphism composed with raised Ricci.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Appendix F.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle TauCeti.Manifold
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

local notation "g" => ContMDiffNondegenerateMetric.ofRiemannianBundle I M
local notation "∇" => leviCivitaConnection I M
local notation "A" => cov.ricciEndomorphism g

/-- The curvature contraction in Hamilton's two-tensor, traced against raised Ricci. -/
def curvatureRicciTrace (x : M) (u v : TangentSpace I x) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x)
    ((A x).toLinearMap.comp (((cov.curvatureTensor x).flip u).flip v))

/-- Evaluate the curvature contraction as a trace in an orthonormal basis. -/
theorem curvatureRicciTrace_eq_sum (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    cov.curvatureRicciTrace x u v =
      ∑ j, cov.ricciTensor x (cov.curvatureTensor x (b j) u v) (b j) := by
  rw [curvatureRicciTrace, LinearMap.trace_eq_sum_inner _ b]
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, ContinuousLinearMap.coe_coe]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm, cov.inner_ricciEndomorphism_ofRiemannianBundle]

/-- Hamilton's two-tensor at elapsed time `τ`. The rough Laplacian of raised Ricci
appears with a minus sign because `roughLaplacian` is the negative metric trace. -/
def harnackM (τ : ℝ) (x : M) (u v : TangentSpace I x) : ℝ :=
  -⟪(cov.hom cov).roughLaplacian ∇ A x u, v⟫_ℝ -
    hessian I cov.scalarCurvature x u v / 2 +
    2 * cov.curvatureRicciTrace x u v -
    ⟪A x u, A x v⟫_ℝ +
    cov.ricciTensor x u v / (2 * τ)

/-- Evaluation of Hamilton's two-tensor in terms of the native curvature operations. -/
theorem harnackM_def (τ : ℝ) (x : M) (u v : TangentSpace I x) :
    cov.harnackM τ x u v =
      -⟪(cov.hom cov).roughLaplacian ∇ A x u, v⟫_ℝ -
        hessian I cov.scalarCurvature x u v / 2 +
        2 * cov.curvatureRicciTrace x u v -
        ⟪A x u, A x v⟫_ℝ +
        cov.ricciTensor x u v / (2 * τ) := (rfl)

private theorem harnackM_eq_inner_sum (τ : ℝ) (x : M) (u v : TangentSpace I x) :
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    cov.harnackM τ x u v =
      -⟪(cov.hom cov).roughLaplacian ∇ A x u, v⟫_ℝ -
        ⟪∇ (mgradient I cov.scalarCurvature) x u, v⟫_ℝ / 2 +
        2 * (∑ j, cov.ricciTensor x (cov.curvatureTensor x (b j) u v) (b j)) -
        ⟪A x u, A x v⟫_ℝ + cov.ricciTensor x u v / (2 * τ) := by
  dsimp only
  rw [harnackM_def, I.hessian_eq_inner_leviCivitaConnection_mgradient,
    cov.curvatureRicciTrace_eq_sum x (stdOrthonormalBasis ℝ (TangentSpace I x))]

/-- Hamilton's two-tensor as a bilinear form at a point. -/
def harnackMBilin (τ : ℝ) (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ (cov.harnackM τ x)
    (fun u u' v ↦ by
      simp only [harnackM_eq_inner_sum, map_add, LinearMap.add_apply, inner_add_left,
        Finset.sum_add_distrib]
      ring)
    (fun r u v ↦ by
      simp only [harnackM_eq_inner_sum, map_smul, LinearMap.smul_apply, real_inner_smul_left,
        smul_eq_mul, ← Finset.mul_sum]
      ring)
    (fun u v v' ↦ by
      simp only [harnackM_eq_inner_sum, map_add, LinearMap.add_apply, inner_add_right,
        Finset.sum_add_distrib]
      ring)
    (fun r u v ↦ by
      simp only [harnackM_eq_inner_sum, map_smul, LinearMap.smul_apply, real_inner_smul_right,
        smul_eq_mul, ← Finset.mul_sum]
      ring)

/-- The bundled bilinear form evaluates to Hamilton's two-tensor. -/
@[simp]
theorem harnackMBilin_apply (τ : ℝ) (x : M) (u v : TangentSpace I x) :
    cov.harnackMBilin τ x u v = cov.harnackM τ x u v :=
  LinearMap.mk₂_apply ..

/-- The Ricci square in Hamilton's two-tensor is the squared fibre norm of raised Ricci
after tracing in an orthonormal basis. -/
theorem sum_inner_ricciEndomorphism_self (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, ⟪A x (b i), A x (b i)⟫_ℝ =
      ∑ i, ∑ j, cov.ricciTensor x (b i) (b j) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_self_eq_norm_sq, ← b.sum_sq_inner_left]
  simp only [cov.inner_ricciEndomorphism_ofRiemannianBundle]

variable {cov}

/-- The curvature contraction in Hamilton's two-tensor, in orthonormal coordinates. -/
theorem IsLeviCivitaConnection.curvatureRicciTrace_eq_sum_riemannCurvatureTensor
    (hcov : CovariantDerivative.IsLeviCivitaConnection (I := I) (M := M) cov)
    (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    cov.curvatureRicciTrace x u v =
      ∑ j, ∑ k, cov.riemannCurvatureTensor x (b j) u v (b k) *
        cov.ricciTensor x (b j) (b k) := by
  rw [cov.curvatureRicciTrace_eq_sum x b]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hcov.isMetricCompatible.ricciTensor_comm (cov := cov) hcov.torsion x,
    ← cov.inner_ricciEndomorphism_ofRiemannianBundle,
    real_inner_comm, ← b.sum_inner_mul_inner]
  simp only [cov.riemannCurvatureTensor_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_comm (A x (b j)) (b k), cov.inner_ricciEndomorphism_ofRiemannianBundle]

/-- The curvature reaction contracts to squared Ricci norm. -/
theorem IsLeviCivitaConnection.sum_curvatureRicciTrace_self
    (hcov : CovariantDerivative.IsLeviCivitaConnection (I := I) (M := M) cov)
    (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, cov.curvatureRicciTrace x (b i) (b i) =
      ∑ j, ∑ k, cov.ricciTensor x (b j) (b k) ^ 2 := by
  simp_rw [hcov.curvatureRicciTrace_eq_sum_riemannCurvatureTensor x b]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul, pow_two]
  congr 1
  rw [cov.ricciTensor_eq_sum_riemannCurvatureTensor x b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cov.riemannCurvatureTensor_antisymm_first x (b j) (b i) (b i) (b k),
    hcov.isMetricCompatible.riemannCurvatureTensor_antisymm_last
      cov x (b i) (b j) (b i) (b k), neg_neg]

/-- The trace of Hamilton's two-tensor has the scalar Laplacian, squared Ricci norm
and elapsed-time scalar curvature term. -/
theorem IsLeviCivitaConnection.sum_harnackM_self
    (hcov : CovariantDerivative.IsLeviCivitaConnection (I := I) (M := M) cov) (τ : ℝ) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, cov.harnackM τ x (b i) (b i) =
      laplaceBeltrami I cov.scalarCurvature x / 2 +
        (∑ i, ∑ j, cov.ricciTensor x (b i) (b j) ^ 2) + cov.scalarCurvature x / (2 * τ) := by
  have hrough :
      ∑ i, ⟪(cov.hom cov).roughLaplacian ∇ A x (b i), b i⟫_ℝ =
        -laplaceBeltrami I cov.scalarCurvature x := by
    have h := cov.trace_roughLaplacian_ricciEndomorphism x
    simpa only [LinearMap.trace_eq_sum_inner _ b, ContinuousLinearMap.coe_coe,
      real_inner_comm (b _)] using h
  simp only [harnackM_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    hrough, ← laplaceBeltrami_eq_sum_hessian I _ x b,
    hcov.sum_curvatureRicciTrace_self x b, cov.sum_inner_ricciEndomorphism_self x b,
    ← cov.scalarCurvature_eq_sum x b]
  ring

end CovariantDerivative
