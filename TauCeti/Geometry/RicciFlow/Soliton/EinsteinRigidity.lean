/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Soliton.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Einstein
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Weyl.Sectional
import TauCeti.Geometry.RicciFlow.Soliton.Conservation

/-!
# Rigidity of Einstein gradient Ricci solitons

In dimension other than two, a gradient Ricci soliton whose Ricci tensor is pointwise
proportional to the metric with nowhere-zero factor has vanishing potential gradient and
locally constant potential. In dimension three, nowhere-zero scalar curvature ensures that
the factor is nowhere zero, and all tangent two-planes have sectional curvature `c / 2`,
where `c` is the soliton constant.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.Manifold.SatisfiesGradientRicciSolitonEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {f : M → ℝ} {c : ℝ} (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f c)

local notation "∇" => leviCivitaConnection I M

include hsol

/-- In dimension other than two, the potential gradient of an Einstein gradient Ricci soliton
with nonzero Einstein factor vanishes. -/
theorem mgradient_eq_zero_of_ricciTensor_eq_smul_inner
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hdim : Module.finrank ℝ E ≠ 2)
    {a : M → ℝ} (hEin : ∀ x, ∇.ricciTensor x = a x • innerₗ (TangentSpace I x))
    (ha : ∀ x, a x ≠ 0) :
    mgradient I f = 0 := by
  funext x
  have hd := ∇.hasMFDerivAt_zero_of_ricciTensor_eq_smul_inner
    (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) hdim
    (x := x) (Filter.Eventually.of_forall hEin)
  have hscale : ∇.scalarCurvature = (Module.finrank ℝ E : ℝ) • a := by
    funext y
    simpa only [TauCeti.finrank_tangentSpace, Pi.smul_apply, smul_eq_mul] using
      ∇.scalarCurvature_eq_of_ricciTensor_eq_smul_inner y (a y) (hEin y)
  have hz : mvfderiv I ∇.scalarCurvature x (mgradient I f x) = 0 := by
    rw [hscale, TauCeti.mvfderiv_const_smul_field]
    simp [mvfderiv, hd.mfderiv]
  rw [hsol.mvfderiv_scalarCurvature hf, hEin x, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul, innerₗ_apply_apply, real_inner_self_eq_norm_sq] at hz
  have hn := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by norm_num))).resolve_left (ha x)
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hn)

/-- In dimension other than two, an Einstein gradient Ricci soliton with nonzero Einstein factor
has locally constant potential. -/
theorem isLocallyConstant_of_ricciTensor_eq_smul_inner
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hdim : Module.finrank ℝ E ≠ 2)
    {a : M → ℝ} (hEin : ∀ x, ∇.ricciTensor x = a x • innerₗ (TangentSpace I x))
    (ha : ∀ x, a x ≠ 0) : IsLocallyConstant f := by
  have hgrad := hsol.mgradient_eq_zero_of_ricciTensor_eq_smul_inner hf hdim hEin ha
  apply (hf.mdifferentiable (by simp)).isLocallyConstant_of_mfderiv_eq_zero
  intro x
  exact mvfderiv_eq_zero_iff.mp (mgradient_eq_zero_iff.mp (congrFun hgrad x))

/-- A three-dimensional gradient Ricci soliton with pointwise Einstein Ricci tensor and
nowhere-zero scalar curvature has locally constant potential and constant sectional curvature
`c / 2`. -/
theorem isLocallyConstant_and_hasConstantSectionalCurvature_of_ricciTensor_eq_smul_inner
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hdim : Module.finrank ℝ E = 3)
    (hR : ∀ x : M, ∇.scalarCurvature x ≠ 0)
    (hEin : ∀ x : M, ∇.ricciTensor x = (∇.scalarCurvature x / 3) • innerₗ (TangentSpace I x)) :
    IsLocallyConstant f ∧
      ∇.HasConstantSectionalCurvature (isMetricCompatible_leviCivitaConnection I) (c / 2) := by
  have ha (x : M) : ∇.scalarCurvature x / 3 ≠ 0 :=
    div_ne_zero (hR x) (by norm_num)
  have hgrad := hsol.mgradient_eq_zero_of_ricciTensor_eq_smul_inner hf (by omega) hEin ha
  refine ⟨hsol.isLocallyConstant_of_ricciTensor_eq_smul_inner hf (by omega) hEin ha, ?_⟩
  have hRic (x : M) : ∇.ricciTensor x = c • innerₗ (TangentSpace I x) := by
    ext v w
    simpa [I.hessian_eq_inner_leviCivitaConnection_mgradient, hgrad, LinearMap.smul_apply,
      smul_eq_mul, innerₗ_apply_apply] using
      satisfiesGradientRicciSolitonEquation_iff.mp hsol x v w
  exact (isMetricCompatible_leviCivitaConnection I)
    |>.hasConstantSectionalCurvature_of_ricciTensor_eq_smul_inner_of_dim_three hdim hRic

end TauCeti.Manifold.SatisfiesGradientRicciSolitonEquation
