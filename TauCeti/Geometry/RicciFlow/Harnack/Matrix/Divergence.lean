/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Endomorphism.SecondDerivative
public import TauCeti.Geometry.RicciFlow.Harnack.Matrix.CurvatureJet
public import TauCeti.Geometry.RicciFlow.Harnack.TwoTensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric

/-!
# Divergence in Hamilton's Harnack quadratic

Tracing the covariant derivative of Hamilton's three-tensor gives its two-tensor
with the curvature and elapsed-time corrections removed. Together with the
curvature divergence identity, this cancels the derivative and time corrections
in the Harnack quadratic against the prescribed first jets of the test two-form.

## References

* B. Chow et al., *The Ricci Flow: Techniques and Applications, Part II*, §15.4.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold BigOperators

namespace CovariantDerivative

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞]

/-- The covariant derivative of Hamilton's three-tensor, with the derivative direction first.
The remaining slots are ordered as in `harnackP`. -/
def derivHarnackP (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (x : M) (e a b c : TangentSpace I x) : ℝ :=
  cov.secondCovariantDerivativeRicciTensor x e a b c -
    cov.secondCovariantDerivativeRicciTensor x e b a c

/-- On vector fields, the derivative of the three-tensor is the derivative of its scalar
evaluation minus the connection correction for each of the three input fields. -/
theorem derivHarnackP_apply (x : M) (e : TangentSpace I x)
    {U V W : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U))
    (hV : CMDiff ∞ (T% V)) (hW : MDiffAt (T% W) x) :
    cov.derivHarnackP x e (U x) (V x) (W x) =
      mvfderiv I (fun y ↦ cov.harnackP y (U y) (V y) (W y)) x e -
        cov.harnackP x (cov U x e) (V x) (W x) -
        cov.harnackP x (U x) (cov V x e) (W x) -
        cov.harnackP x (U x) (V x) (cov W x e) := by
  have hK := cov.bilinear.contMDiff_covariantDerivative (n := ∞)
    (by simpa using cov.contMDiff_ricciTensor)
  have hu := hU.mdifferentiableAt (by simp) (x := x)
  have hv := hV.mdifferentiableAt (by simp) (x := x)
  have h1 := ((hK.mdifferentiableAt (by simp)).clm_bundle_apply hu).clm_bundle_apply₂_trivial hv hW
  have h2 := ((hK.mdifferentiableAt (by simp)).clm_bundle_apply hv).clm_bundle_apply₂_trivial hu hW
  simp only [bilinear_ricciTensor_apply] at h1 h2
  rw [derivHarnackP, secondCovariantDerivativeRicciTensor_def,
    secondCovariantDerivativeRicciTensor_def,
    cov.secondCovariantDerivative_bilinear_apply cov cov.contMDiff_ricciTensor hU x hv hW,
    cov.secondCovariantDerivative_bilinear_apply cov cov.contMDiff_ricciTensor hV x hu hW]
  simp only [cov.harnackP_def, bilinear_ricciTensor_apply]
  rw [mvfderiv_fun_sub h1 h2, sub_apply]
  ring

/-- Antisymmetry in the first two three-tensor arguments survives differentiation. -/
theorem derivHarnackP_antisymm (x : M) (e a b c : TangentSpace I x) :
    cov.derivHarnackP x e a b c = -cov.derivHarnackP x e b a c := by
  simp only [derivHarnackP, neg_sub]

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Tracing the derivative and first three-tensor slots gives the two-tensor minus
the curvature trace and the reciprocal-time correction (Chow et al., (15.47)). -/
theorem IsLeviCivitaConnection.sum_derivHarnackP_eq_harnackM_sub
    (hcov : CovariantDerivative.IsLeviCivitaConnection I cov) (τ : ℝ)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    (∑ i, cov.derivHarnackP x (b i) (b i) u v) =
      cov.harnackM τ x u v - cov.curvatureRicciTrace x u v - cov.ricciTensor x u v / (2 * τ) := by
  let A := cov.ricciEndomorphism (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
  have hm := hcov.isMetricCompatible
  have hcomm := hcov.sum_secondCovariantDerivativeRicciTensor_commutator_eq_sum_sub_sum x b u v
  have hh := hm.two_mul_sum_secondCovariantDerivativeRicciTensor_eq_hessian hcov.torsion x b u v
  have hslots (a c : TangentSpace I x) (i : ι) :
      cov.secondCovariantDerivativeRicciTensor x a c v (b i) =
        cov.secondCovariantDerivativeRicciTensor x a c (b i) v :=
    hm.secondCovariantDerivativeRicciTensor_tensor_slots_comm hcov.torsion x a c _ _
  have hsq : (∑ i, cov.ricciTensor x u (b i) * cov.ricciTensor x (b i) v) =
      inner ℝ (A x u) (A x v) := by
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (A x v) (b i)]
    simp only [A, cov.inner_ricciEndomorphism_ofRiemannianBundle]
    rw [IsMetricCompatible.ricciTensor_comm (cov := cov) hm hcov.torsion x (b i) v]
  have hcurv : (∑ i, ∑ j, cov.ricciTensor x (b i) (b j) *
      inner ℝ (cov.curvatureTensor x u (b i) (b j)) v) = cov.curvatureRicciTrace x u v := by
    rw [hcov.curvatureRicciTrace_eq_sum_riemannCurvatureTensor x b]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cov.riemannCurvatureTensor_apply, cov.curvatureTensor_antisymm x u (b i),
      LinearMap.neg_apply, inner_neg_left, hm.inner_curvatureTensor_eq_neg,
      neg_neg, real_inner_comm, mul_comm]
  simp only [Finset.sum_sub_distrib, hslots, hsq, hcurv] at hcomm
  rw [cov.harnackM_def, hcov.neg_inner_roughLaplacian_ricciEndomorphism_eq_sum x b]
  simp only [derivHarnackP, Finset.sum_sub_distrib]
  linarith only [hcomm, hh]

/-- Hamilton's Ricci divergence cancels the derivative and reciprocal-time terms in the vector
part of his quadratic evolution, using the actual geometric tensors. -/
theorem IsLeviCivitaConnection.harnackM_prescribed_jet_cancellation
    (hcov : CovariantDerivative.IsLeviCivitaConnection I cov) (τ : ℝ)
    (x : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (frame : OrthonormalBasis ι ℝ (TangentSpace I x)) (W : ι → ℝ) :
    let R := fun a b c d ↦ cov.riemannCurvatureTensor x (frame a) (frame b) (frame d) (frame c)
    let dP := fun e a b c ↦ cov.derivHarnackP x (frame e) (frame a) (frame b) (frame c)
    let Ric := fun a b ↦ cov.ricciTensor x (frame a) (frame b)
    let M := fun b d ↦ cov.harnackM τ x (frame b) (frame d)
    let k := (2 * τ)⁻¹
    2 * (∑ e, ∑ a, ∑ b, ∑ c, Ric e a * (dP e a b c + dP e a c b) * W b * W c) -
      4 * (∑ e, ∑ a, ∑ b, ∑ c,
        dP e a b c * TauCeti.RicciFlow.Harnack.prescribedJet Ric W k e a b * W c) +
      4 * k * (∑ b, ∑ d, M b d * W b * W d) -
      2 * k ^ 2 * (∑ b, ∑ d, Ric b d * W b * W d) +
      2 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d, R a b c d * Ric e a * W b * Ric e c * W d) -
      2 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d, R a b c d *
        TauCeti.RicciFlow.Harnack.prescribedJet Ric W k e a b *
        TauCeti.RicciFlow.Harnack.prescribedJet Ric W k e c d) = 0 := by
  apply TauCeti.RicciFlow.Harnack.hamiltonM_prescribed_jet_cancellation
  · intro a b c d
    rw [cov.riemannCurvatureTensor_apply, cov.riemannCurvatureTensor_apply,
      cov.curvatureTensor_antisymm x (frame a) (frame b), LinearMap.neg_apply, inner_neg_left]
  · intro a b c d
    rw [cov.riemannCurvatureTensor_apply, cov.riemannCurvatureTensor_apply,
      hcov.isMetricCompatible.inner_curvatureTensor_eq_neg, real_inner_comm]
  · intro b d
    exact (cov.ricciTensor_eq_sum_riemannCurvatureTensor x frame (frame b) (frame d)).symm
  · intro a b
    exact IsMetricCompatible.ricciTensor_comm (cov := cov) hcov.isMetricCompatible
      hcov.torsion x (frame a) (frame b)
  · intro e a b c
    exact cov.derivHarnackP_antisymm x (frame e) (frame a) (frame b) (frame c)
  · intro b d
    rw [← hcov.curvatureRicciTrace_eq_sum_riemannCurvatureTensor x frame (frame b) (frame d),
      hcov.sum_derivHarnackP_eq_harnackM_sub τ x frame]
    ring

end CovariantDerivative
