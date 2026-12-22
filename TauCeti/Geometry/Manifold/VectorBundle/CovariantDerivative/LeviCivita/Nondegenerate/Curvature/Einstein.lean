/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Trace
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical

/-!
# Scalar curvature and the Einstein tensor for nondegenerate metrics

The scalar curvature `S = tr_g Ric` and the Einstein tensor `G = Ric - (S / 2) g` of a smooth
connection with respect to a nondegenerate metric `g` of any signature, and the vacuum Einstein
equations with cosmological constant `Λ`.

## Main definitions and results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `scalarCurvature`, `einsteinTensor`: the scalar curvature and the Einstein tensor.
* `scalarCurvature_eq_sum_div`: `S = ∑ i, Ric(e_i, e_i) / g(e_i, e_i)` in an orthogonal basis.
* `scalarCurvature_eq_of_apply_eq_inner` and
  `Bundle.ContMDiffRiemannianMetric.scalarCurvature_toNondegenerateMetric`: for a positive definite
  metric this is the Riemannian scalar curvature.
* `IsVacuumEinstein`: the vacuum Einstein equations `G + Λ g = 0`, and
  `isVacuumEinstein_iff_ricciTensor_eq_smul`: in dimension `d ≠ 2` they are
  `Ric = (2 Λ / (d - 2)) g`.
* `ricciTensor_eq_of_curvatureTensor_eq` and `scalarCurvature_eq_of_curvatureTensor_eq`: the Ricci
  tensor and the scalar curvature of constant curvature.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 3.
* J. Barzen, F. Leymann, *Mathematics of Spacetime: A Guided Tour Through The Underlying
  Differential Topology and Differential Geometry*,
  [arXiv:2606.02616](https://arxiv.org/abs/2606.02616), Theorem 8, for constant curvature.
-/

public section

open Bundle Module
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {k : ℕ∞ω}
  (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- The **scalar curvature** `S = tr_g Ric` of a smooth connection on the tangent bundle with
respect to a nondegenerate metric `g` of any signature. -/
def scalarCurvature (x : M) : ℝ :=
  LinearMap.BilinForm.traceOf (g.nondegenerate x) (cov.ricciTensor x)

theorem scalarCurvature_def (x : M) :
    g.scalarCurvature cov x =
      LinearMap.BilinForm.traceOf (g.nondegenerate x) (cov.ricciTensor x) := (rfl)

/-- In a `g`-orthogonal basis, `S = ∑ i, Ric(e_i, e_i) / g(e_i, e_i)`. For a `g`-orthonormal basis
this is `∑ i, ε_i Ric(e_i, e_i)` with `ε_i = g(e_i, e_i) ∈ {1, -1}`. -/
theorem scalarCurvature_eq_sum_div {ι : Type*} [Fintype ι] (x : M)
    (b : Basis ι ℝ (TangentSpace I x)) (hb : (g x).toBilinForm.IsOrthoᵢ b) :
    g.scalarCurvature cov x = ∑ i, cov.ricciTensor x (b i) (b i) / g x (b i) (b i) :=
  LinearMap.BilinForm.traceOf_eq_sum_div (g.nondegenerate x) (cov.ricciTensor x) b hb

/-- The scalar curvature is the endomorphism trace of the Ricci tensor composed with the inverse
metric. -/
theorem scalarCurvature_eq_trace_inverse_ricciTensor (x : M) :
    g.scalarCurvature cov x = traceCLM ℝ (TangentSpace I x)
      ((g x).inverse ∘L (cov.ricciTensor x).toContinuousBilinearMap) := by
  rw [scalarCurvature_def, traceCLM_apply]
  refine LinearMap.BilinForm.traceOf_eq_trace _ fun v w ↦ ?_
  simp

/-- With respect to the inner product of a Riemannian bundle, the scalar curvature is
`CovariantDerivative.scalarCurvature`. -/
theorem scalarCurvature_eq_of_apply_eq_inner [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {x : M} (hg : ∀ v w : TangentSpace I x, g x v w = inner ℝ v w) :
    g.scalarCurvature cov x = cov.scalarCurvature x := by
  rw [scalarCurvature_def, cov.scalarCurvature_apply]
  exact LinearMap.BilinForm.traceOf_eq_metricTrace _ hg _

/-- The **Einstein tensor** `G = Ric - (S / 2) g` of a smooth connection on the tangent bundle with
respect to a nondegenerate metric `g` of any signature. -/
def einsteinTensor (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  cov.ricciTensor x - (g.scalarCurvature cov x / 2) • (g x).toBilinForm

theorem einsteinTensor_def (x : M) :
    g.einsteinTensor cov x =
      cov.ricciTensor x - (g.scalarCurvature cov x / 2) • (g x).toBilinForm := (rfl)

theorem einsteinTensor_apply (x : M) (u v : TangentSpace I x) :
    g.einsteinTensor cov x u v =
      cov.ricciTensor x u v - g.scalarCurvature cov x / 2 * g x u v := (rfl)

/-- The metric trace of the Einstein tensor is `(1 - d / 2) S`. -/
theorem traceOf_einsteinTensor (x : M) :
    LinearMap.BilinForm.traceOf (g.nondegenerate x) (g.einsteinTensor cov x) =
      (1 - finrank ℝ E / 2) * g.scalarCurvature cov x := by
  have hd : finrank ℝ (TangentSpace I x) = finrank ℝ E := rfl
  have hg := LinearMap.BilinForm.traceOf_self (g.nondegenerate x)
  rw [einsteinTensor, map_sub, map_smul, ← scalarCurvature_def, hg, hd, smul_eq_mul]
  ring

/-- If `Ric = c g` at a point, then `S = d c` there. -/
theorem scalarCurvature_eq_of_ricciTensor_eq_smul {x : M} {c : ℝ}
    (h : cov.ricciTensor x = c • (g x).toBilinForm) :
    g.scalarCurvature cov x = finrank ℝ E * c := by
  have hd : finrank ℝ (TangentSpace I x) = finrank ℝ E := rfl
  rw [scalarCurvature_def, h, map_smul, smul_eq_mul, mul_comm, ← hd]
  exact congrArg (· * c) (LinearMap.BilinForm.traceOf_self (g.nondegenerate x))

/-- **The vacuum Einstein equations with cosmological constant.** In dimension `d ≠ 2`, the
equation `G + Λ g = 0` at a point is `Ric = (2 Λ / (d - 2)) g`, at every signature. -/
theorem einsteinTensor_add_smul_eq_zero_iff (hd : finrank ℝ E ≠ 2) (Λ : ℝ) (x : M) :
    g.einsteinTensor cov x + Λ • (g x).toBilinForm = 0 ↔
      cov.ricciTensor x = (2 * Λ / (finrank ℝ E - 2)) • (g x).toBilinForm := by
  have hd' : (finrank ℝ E : ℝ) - 2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hd)
  have key {V : Type _} [AddCommGroup V] [Module ℝ V] (A G : V) (a : ℝ) :
      A - a • G + Λ • G = 0 ↔ A = (a - Λ) • G := by
    rw [← sub_eq_zero (a := A), sub_smul, sub_sub_eq_add_sub, sub_add_eq_add_sub]
  refine (key (cov.ricciTensor x) (g x).toBilinForm _).trans ?_
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hS := g.scalarCurvature_eq_of_ricciTensor_eq_smul cov h
    rw [h]
    congr 1
    field_simp
    linear_combination -2 * hS
  · rw [g.scalarCurvature_eq_of_ricciTensor_eq_smul cov h, h]
    congr 1
    field_simp
    ring

/-- The **vacuum Einstein equations** `G + Λ g = 0` with cosmological constant `Λ`, for a smooth
connection and a nondegenerate metric `g` of any signature. -/
def IsVacuumEinstein (Λ : ℝ) : Prop :=
  ∀ x, g.einsteinTensor cov x + Λ • (g x).toBilinForm = 0

theorem isVacuumEinstein_def (Λ : ℝ) :
    g.IsVacuumEinstein cov Λ ↔ ∀ x, g.einsteinTensor cov x + Λ • (g x).toBilinForm = 0 :=
  Iff.rfl

/-- In dimension `d ≠ 2`, the vacuum Einstein equations with cosmological constant `Λ` are
`Ric = (2 Λ / (d - 2)) g`. -/
theorem isVacuumEinstein_iff_ricciTensor_eq_smul (hd : finrank ℝ E ≠ 2) (Λ : ℝ) :
    g.IsVacuumEinstein cov Λ ↔
      ∀ x, cov.ricciTensor x = (2 * Λ / (finrank ℝ E - 2)) • (g x).toBilinForm :=
  forall_congr' fun x ↦ g.einsteinTensor_add_smul_eq_zero_iff cov hd Λ x

/-- In dimension `d ≠ 2`, the vacuum Einstein equations without cosmological constant are
`Ric = 0`. -/
theorem isVacuumEinstein_zero_iff (hd : finrank ℝ E ≠ 2) :
    g.IsVacuumEinstein cov 0 ↔ ∀ x, cov.ricciTensor x = 0 := by
  simp [g.isVacuumEinstein_iff_ricciTensor_eq_smul cov hd]

variable {cov}

/-- If `R(u, v)w = κ (g(v, w) u - g(u, w) v)` at a point, then `Ric = (d - 1) κ g` there. -/
theorem ricciTensor_eq_of_curvatureTensor_eq {x : M} {κ : ℝ}
    (h : ∀ u v w : TangentSpace I x,
      cov.curvatureTensor x u v w = κ • (g x v w • u - g x u w • v)) :
    cov.ricciTensor x = ((finrank ℝ E - 1 : ℝ) * κ) • (g x).toBilinForm := by
  rw [mul_smul]
  refine cov.ricciTensor_eq_of_curvatureTensor_eq_smul_sub x (κ • (g x).toBilinForm)
    fun u v w ↦ ?_
  rw [h, smul_sub, smul_smul, smul_smul]
  rfl

/-- If `R(u, v)w = κ (g(v, w) u - g(u, w) v)` at a point, then `S = d (d - 1) κ` there. -/
theorem scalarCurvature_eq_of_curvatureTensor_eq {x : M} {κ : ℝ}
    (h : ∀ u v w : TangentSpace I x,
      cov.curvatureTensor x u v w = κ • (g x v w • u - g x u w • v)) :
    g.scalarCurvature cov x = finrank ℝ E * (finrank ℝ E - 1) * κ := by
  rw [g.scalarCurvature_eq_of_ricciTensor_eq_smul cov (g.ricciTensor_eq_of_curvatureTensor_eq h),
    mul_assoc]

end TauCeti.Manifold.ContMDiffNondegenerateMetric

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The scalar curvature of a Riemannian metric, regarded as a nondegenerate metric with a smooth
Levi-Civita connection, is its Riemannian scalar curvature. -/
theorem scalarCurvature_toNondegenerateMetric
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : g.toNondegenerateMetric.IsLeviCivitaConnection cov) (x : M) :
    g.toNondegenerateMetric.scalarCurvature cov x = g.scalarCurvature x :=
  (g.toNondegenerateMetric.scalarCurvature_eq_trace_inverse_ricciTensor cov x).trans
    (g.scalarCurvature_eq_trace_inverse_ricciTensor cov hcov x).symm

end Bundle.ContMDiffRiemannianMetric
