/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Harnack.ThreeTensor
public import TauCeti.Geometry.RicciFlow.Harnack.Matrix.PrescribedJet

/-!
# Curvature derivative cancellation in the Harnack quadratic

The Levi-Civita curvature symmetries and the contracted second Bianchi identity
give the cancellation of the curvature derivative and elapsed-time three-tensor
contributions against the prescribed first jets of the test two-form.

## References

* B. Chow et al., *The Ricci Flow: Techniques and Applications, Part II*, §15.4.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle TauCeti.RicciFlow.Harnack
open scoped ContDiff InnerProductSpace Manifold BigOperators

namespace CovariantDerivative

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Contracting the derivative of the metric-lowered curvature over the
derivative and first curvature slots gives Hamilton's three-tensor. -/
theorem IsLeviCivitaConnection.sum_derivCurvatureTensor_eq_harnackP
    (hcov : CovariantDerivative.IsLeviCivitaConnection (I := I) (M := M) cov)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v w : TangentSpace I x) :
    (∑ i, inner ℝ (cov.derivCurvatureTensor cov x (b i) (b i) u w) v) =
      cov.harnackP x v w u := by
  rw [hcov.isMetricCompatible.sum_inner_derivCurvatureTensor_self_eq_sub hcov.torsion,
    cov.harnackP_def,
    hcov.isMetricCompatible.derivRicciTensor_comm hcov.torsion x u w,
    hcov.isMetricCompatible.derivRicciTensor_comm hcov.torsion x u v]

/-- The curvature derivative and time correction cancel in Hamilton's mixed
quadratic evolution, by the differentiated curvature symmetries and contracted
Bianchi identity. The prescribed jet is formed from the actual Ricci tensor. -/
theorem IsLeviCivitaConnection.harnackP_prescribed_jet_cancellation
    (hcov : CovariantDerivative.IsLeviCivitaConnection (I := I) (M := M) cov)
    (x : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (frame : OrthonormalBasis ι ℝ (TangentSpace I x))
    (U : ι → ι → ℝ) (W : ι → ℝ) (k : ℝ) :
    let Ric := fun a c ↦ cov.ricciTensor x (frame a) (frame c)
    let P := fun a c d ↦ cov.harnackP x (frame a) (frame c) (frame d)
    let dR := fun e a c d f ↦ inner ℝ
      (cov.derivCurvatureTensor cov x (frame e) (frame a) (frame c) (frame f)) (frame d);
    -(4 * (∑ a, ∑ c, ∑ d, ∑ e, ∑ f, Ric e f * dR e a c d f * U a c * W d)) +
      4 * k * (∑ a, ∑ c, ∑ d, P a c d * U a c * W d) -
      4 * (∑ e, ∑ a, ∑ c, ∑ d, ∑ f,
        dR e a c d f * TauCeti.RicciFlow.Harnack.prescribedJet Ric W k e a c * U d f) = 0 := by
  apply TauCeti.RicciFlow.Harnack.hamiltonP_prescribed_jet_cancellation
  · intro e a c d f
    rw [cov.derivCurvatureTensor_antisymm cov x (frame e) (frame a) (frame c),
      LinearMap.neg_apply, inner_neg_left]
  · intro e a c d f
    rw [hcov.isMetricCompatible.inner_derivCurvatureTensor_swap_pairs hcov.torsion,
      cov.derivCurvatureTensor_antisymm cov x (frame e) (frame f) (frame d),
      LinearMap.neg_apply, inner_neg_left,
      hcov.isMetricCompatible.inner_derivCurvatureTensor_eq_neg cov, real_inner_comm, neg_neg]
  · intro e a c d f
    rw [hcov.isMetricCompatible.inner_derivCurvatureTensor_eq_neg cov, real_inner_comm]
  · intro c d f
    exact hcov.sum_derivCurvatureTensor_eq_harnackP x frame (frame c) (frame d) (frame f)

end CovariantDerivative
