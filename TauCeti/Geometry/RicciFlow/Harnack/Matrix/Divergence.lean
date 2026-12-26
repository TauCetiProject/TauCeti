/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Endomorphism.SecondDerivative
public import TauCeti.Geometry.RicciFlow.Harnack.Matrix.PrescribedJet
public import TauCeti.Geometry.RicciFlow.Harnack.ThreeTensor
public import TauCeti.Geometry.RicciFlow.Harnack.TwoTensor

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
    rw [cov.riemannCurvatureTensor_antisymm_first x (b i) u,
      hm.riemannCurvatureTensor_antisymm_last cov x u (b i), neg_neg,
      cov.riemannCurvatureTensor_apply, mul_comm]
  simp only [Finset.sum_sub_distrib, hslots, hsq, hcurv] at hcomm
  rw [cov.harnackM_def, hcov.neg_inner_roughLaplacian_ricciEndomorphism_eq_sum x b]
  simp only [derivHarnackP_def, Finset.sum_sub_distrib]
  linarith only [hcomm, hh]

/-- Hamilton's Ricci divergence cancels the derivative and reciprocal-time terms in the vector
part of his quadratic evolution, using the actual geometric tensors. -/
theorem IsLeviCivitaConnection.sum_derivHarnackP_add_harnackM_prescribedJet_eq_zero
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
  apply TauCeti.RicciFlow.Harnack.sum_derivative_add_curvature_prescribedJet_eq_zero
  · intro a b c d
    exact cov.riemannCurvatureTensor_antisymm_first x _ _ _ _
  · intro a b c d
    exact hcov.isMetricCompatible.riemannCurvatureTensor_antisymm_last cov x _ _ _ _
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
