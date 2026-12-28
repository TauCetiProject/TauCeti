/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Divergence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Trace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.DifferentiatedSymmetries
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.ContractedBianchi

/-!
# The contracted Bianchi identity for Riemannian metrics

Let `∇` be a smooth connection on the tangent bundle of a Riemannian manifold `M`. The
metric-free first contraction of the second Bianchi identity,

`tr (z ↦ (∇_z R)(u, v) w) = (∇_u Ric)(v, w) - (∇_v Ric)(u, w)`,

is `CovariantDerivative.trace_derivCurvatureTensor_eq_sub`. For a metric-compatible torsion-free
connection, pair symmetry of `⟪(∇_v R)(Y, Z) σ, U⟫`, from
`CovariantDerivative.IsMetricCompatible.inner_derivCurvatureTensor_swap_pairs` in
`DifferentiatedSymmetries`, turns it into the Riemannian divergence formula

`∑ᵢ (∇_{eᵢ} Rm)(eᵢ, u, v, w) = (∇_w Ric)(u, v) - (∇_v Ric)(u, w)`,

with `Rm(u, v, w, z) = ⟨R(u, v)w, z⟩`. The twice contracted second Bianchi identity

`2 ∑ᵢ (∇_{eᵢ} Ric)(eᵢ, v) = d Scal(v)`,

that is `2 div Ric = d Scal`, is the Riemannian case of the identity for nondegenerate metrics of
any signature,
`IsMetricCompatible.two_smul_divergenceBilinearTensor_ricciTensor_eq_mvfderiv_scalarCurvature` in
the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`. These differential contractions
underlie the divergence of the Weyl tensor and the Cotton tensor.

## Main results

* `CovariantDerivative.IsMetricCompatible.sum_inner_derivCurvatureTensor_self_eq_sub`: the
  Riemannian divergence formula.
* `CovariantDerivative.IsMetricCompatible.sum_derivRicciTensor_self_eq_mvfderiv_scalarCurvature`:
  the trace of `∇Ric` is the derivative of scalar curvature.
* `CovariantDerivative.IsMetricCompatible.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature`:
  the twice contracted second Bianchi identity `2 div Ric = d Scal`.
* `IsMetricCompatible.two_smul_divergenceBilinearTensor_ricciTensor_eq_mvfderiv_scalarCurvature`,
  in the namespace `CovariantDerivative`: the same identity for the divergence of the Ricci tensor
  as a field of bilinear forms.
* `CovariantDerivative.rieszDual_divergenceBilinearTensor_ricciTensor_eq_mgradient` and
  `CovariantDerivative.divergence_rieszDual_divergenceBilinearTensor_ricciTensor`: for the
  Levi-Civita connection, `div Ric = ½ grad Scal` and `div (div Ric) = ½ Δ Scal`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 7 (the contracted Bianchi identity).
-/

public section

open Bundle TauCeti.Manifold.ContMDiffNondegenerateMetric
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
/-- A connection compatible with the metric of a Riemannian bundle is compatible with that metric
regarded as a nondegenerate metric. -/
private theorem IsMetricCompatible.isMetricCompatible_ofRiemannianBundle
    (hcov : CovariantDerivative.IsMetricCompatible
      (V := fun y : M ↦ TangentSpace I y) cov) :
    (ofRiemannianBundle I M).IsMetricCompatible cov :=
  (isMetricCompatible_iff_of_apply_eq_inner (ofRiemannianBundle_apply I M)).2 hcov

variable (cov) in
/-- The scalar curvature with respect to the metric of a Riemannian bundle, regarded as a
nondegenerate metric, is the Riemannian scalar curvature. -/
private theorem scalarCurvature_ofRiemannianBundle :
    (ofRiemannianBundle I M).scalarCurvature cov = cov.scalarCurvature :=
  funext fun x ↦ scalarCurvature_eq_of_apply_eq_inner _ cov (ofRiemannianBundle_apply I M x)

/-- For a metric-compatible torsion-free connection, the covariant derivative of Ricci is
symmetric in the two Ricci arguments. -/
theorem IsMetricCompatible.derivRicciTensor_comm
    (hcov : CovariantDerivative.IsMetricCompatible
      (V := fun y : M ↦ TangentSpace I y) cov) (ht : cov.torsion = 0)
    (x : M) (u v : TangentSpace I x) :
    cov.derivRicciTensor x u v = cov.derivRicciTensor x v u :=
  hcov.isMetricCompatible_ofRiemannianBundle.derivRicciTensor_comm (by simp) ht x u v

/-- The divergence of the metric-lowered Riemann tensor is the antisymmetrized derivative of
Ricci curvature. The sign uses `Rm(u, v, w, z) = ⟨R(u, v)w, z⟩`. -/
theorem IsMetricCompatible.sum_inner_derivCurvatureTensor_self_eq_sub {ι : Type*} [Fintype ι]
    (hcov : CovariantDerivative.IsMetricCompatible
      (V := fun y : M ↦ TangentSpace I y) cov) (ht : cov.torsion = 0)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v w : TangentSpace I x) :
    ∑ i, inner ℝ (cov.derivCurvatureTensor cov x (b i) (b i) u v) w =
      cov.derivRicciTensor x u v w - cov.derivRicciTensor x u w v := by
  have h (i : ι) :
      inner ℝ (cov.derivCurvatureTensor cov x (b i) (b i) u v) w =
        -inner ℝ (b i) (cov.derivCurvatureTensor cov x (b i) v w u) := by
    rw [cov.derivCurvatureTensor_antisymm cov x (b i) (b i) u,
      LinearMap.neg_apply, inner_neg_left,
      hcov.inner_derivCurvatureTensor_swap_pairs ht, real_inner_comm]
  simp_rw [h]
  rw [Finset.sum_neg_distrib, cov.sum_inner_derivCurvatureTensor_eq_sub ht,
    hcov.derivRicciTensor_comm ht x w u, hcov.derivRicciTensor_comm ht x v u]
  ring

/-- For a metric-compatible connection, the metric trace of the covariant derivative of Ricci
curvature is the derivative of scalar curvature: `∑ᵢ (∇_v Ric)(eᵢ, eᵢ) = d Scal(v)` in any
orthonormal basis. -/
theorem IsMetricCompatible.sum_derivRicciTensor_self_eq_mvfderiv_scalarCurvature
    {ι : Type*} [Fintype ι]
    (hcov : CovariantDerivative.IsMetricCompatible
      (V := fun y : M ↦ TangentSpace I y) cov)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    ∑ i, cov.derivRicciTensor x (b i) (b i) v = mvfderiv I cov.scalarCurvature x v := by
  rw [← scalarCurvature_ofRiemannianBundle cov,
    hcov.isMetricCompatible_ofRiemannianBundle.mvfderiv_scalarCurvature (by simp),
    LinearMap.BilinForm.traceOf_eq_sum_inv_smul _ _ _ b.toBasis
      (LinearMap.isOrthoᵢ_def.2 fun i j hij ↦ by simpa using b.inner_eq_zero hij)]
  simp [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]

/-- **The twice contracted second Bianchi identity** `2 div Ric = d Scal`, as an identity of
covectors with the divergence `CovariantDerivative.divergenceBilinearTensor` of the Ricci tensor. -/
theorem IsMetricCompatible.two_smul_divergenceBilinearTensor_ricciTensor_eq_mvfderiv_scalarCurvature
    (hcov : CovariantDerivative.IsMetricCompatible
      (V := fun y : M ↦ TangentSpace I y) cov) (ht : cov.torsion = 0) (x : M) :
    (2 : ℝ) • cov.divergenceBilinearTensor (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x =
      mvfderiv I cov.scalarCurvature x := by
  rw [← scalarCurvature_ofRiemannianBundle cov,
    ← divergenceBilinearTensor_eq_of_apply_eq_inner _ cov _ (ofRiemannianBundle_apply I M x)]
  exact hcov.isMetricCompatible_ofRiemannianBundle
    |>.two_smul_divergenceBilinearTensor_ricciTensor_eq_mvfderiv_scalarCurvature (by simp) ht x

/-- **The twice contracted second Bianchi identity** `2 div Ric = d Scal`: for a metric-compatible
torsion-free connection, `2 ∑ᵢ (∇_{eᵢ} Ric)(eᵢ, v) = d Scal(v)` in any orthonormal basis. -/
theorem IsMetricCompatible.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature
    {ι : Type*} [Fintype ι]
    (hcov : CovariantDerivative.IsMetricCompatible
      (V := fun y : M ↦ TangentSpace I y) cov) (ht : cov.torsion = 0)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    2 * ∑ i, cov.derivRicciTensor x (b i) v (b i) = mvfderiv I cov.scalarCurvature x v := by
  rw [← hcov.two_smul_divergenceBilinearTensor_ricciTensor_eq_mvfderiv_scalarCurvature ht,
    _root_.smul_apply, smul_eq_mul, cov.divergenceBilinearTensor_apply_eq_sum _ b,
    ← derivRicciTensor_def]

open TauCeti.Manifold in
/-- **The contracted second Bianchi identity for vector fields** `div Ric = ½ grad Scal`: the
vector field dual to the divergence of the Ricci tensor of the Levi-Civita connection is half the
gradient of scalar curvature. -/
theorem rieszDual_divergenceBilinearTensor_ricciTensor_eq_mgradient :
    (fun y ↦ Riemannian.Tensor.rieszDual y ((leviCivitaConnection I M).divergenceBilinearTensor
      (fun z ↦ ((leviCivitaConnection I M).ricciTensor z).toContinuousBilinearMap) y)) =
      mgradient I ((2⁻¹ : ℝ) • (leviCivitaConnection I M).scalarCurvature) := by
  have hLC := isLeviCivitaConnection_leviCivitaConnection (M := M) I
  have hcov := hLC.isMetricCompatible
  funext y
  rw [mgradient_smul, Pi.smul_apply, mgradient_def,
    ← hcov.two_smul_divergenceBilinearTensor_ricciTensor_eq_mvfderiv_scalarCurvature hLC.torsion y,
    ← map_smul, smul_smul]
  norm_num

open TauCeti.Manifold in
/-- **The doubly contracted second Bianchi identity** `div (div Ric) = ½ Δ Scal` for the
Levi-Civita connection, with `Δ = div ∘ grad`. -/
theorem divergence_rieszDual_divergenceBilinearTensor_ricciTensor (x : M) :
    divergence I (fun y ↦ Riemannian.Tensor.rieszDual y
      ((leviCivitaConnection I M).divergenceBilinearTensor
        (fun z ↦ ((leviCivitaConnection I M).ricciTensor z).toContinuousBilinearMap) y)) x =
      (2⁻¹ : ℝ) * laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x := by
  rw [rieszDual_divergenceBilinearTensor_ricciTensor_eq_mgradient, ← laplaceBeltrami_def,
    laplaceBeltrami_smul I _
      (((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).of_le (by simp))]

end CovariantDerivative
