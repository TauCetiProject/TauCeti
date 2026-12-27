/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Soliton.Conservation
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.RicciBounds

/-!
# Scalar curvature of gradient Ricci solitons

On a gradient Ricci soliton, scalar curvature satisfies
`ΔR - ⟪grad f, grad R⟫ = 2 c R - 2 |Ric|²`.
The differential inequality obtained by tracing the square of Ricci is useful at
negative minima of localized scalar curvature.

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
  {f : M → ℝ} {c : ℝ}

local notation "∇" => leviCivitaConnection I M

/-- The Hessian of scalar curvature is the covariant derivative of the soliton identity
`dR = 2 Ric(·, grad f)`. -/
theorem hessian_scalarCurvature_apply
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f c)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) (u v : TangentSpace I x) :
    hessian I ∇.scalarCurvature x u v =
      2 * (∇.derivRicciTensor x v (mgradient I f x) u +
        ∇.ricciTensor x v (∇ (mgradient I f) x u)) := by
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hVd : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient (by simpa using hf)
  have hfun : (fun y ↦ mvfderiv I ∇.scalarCurvature y (V y)) =
      (2 : ℝ) • fun y ↦ ∇.ricciTensor y (V y) (mgradient I f y) :=
    funext fun y ↦ hsol.mvfderiv_scalarCurvature hf y (V y)
  rw [hessian_apply_eq_mvfderiv_sub_of_isLeviCivitaConnection
      (isLeviCivitaConnection_leviCivitaConnection I)
      (∇.contMDiff_scalarCurvature (n := 2)).contMDiffAt u V hVd,
    hfun, TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul,
    hsol.mvfderiv_scalarCurvature hf, ∇.derivRicciTensor_apply hVd (hG.mdifferentiableAt (by simp))]
  ring

private theorem sum_ricciTensor_covariantDerivative_mgradient
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f c)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (∑ i, ∇.ricciTensor x (b i) (∇ (mgradient I f) x (b i))) =
      c * ∇.scalarCurvature x - ∑ i, ∑ j, ∇.ricciTensor x (b i) (b j) ^ 2 := by
  classical
  rw [∇.scalarCurvature_eq_sum x b, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hsol.ricciTensor_covariantDerivative_mgradient x b]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hsym := (isMetricCompatible_leviCivitaConnection I)
    |>.ricciTensor_comm (cov := ∇) (torsion_leviCivitaConnection_eq_zero I) x (b j) (b i)
  rw [hsym, pow_two]

/-- The drifted scalar Laplacian on a gradient Ricci soliton is twice the soliton scale times
the scalar curvature minus twice the sum of squared Ricci coefficients. -/
theorem laplaceBeltrami_scalarCurvature_sub_mvfderiv
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f c)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    laplaceBeltrami I ∇.scalarCurvature x -
        mvfderiv I ∇.scalarCurvature x (mgradient I f x) =
      2 * c * ∇.scalarCurvature x - 2 * ∑ i, ∑ j, ∇.ricciTensor x (b i) (b j) ^ 2 := by
  have hB := (isMetricCompatible_leviCivitaConnection I)
    |>.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature
      (torsion_leviCivitaConnection_eq_zero I) x b (mgradient I f x)
  rw [laplaceBeltrami_eq_sum_hessian I _ x b]
  simp only [hsol.hessian_scalarCurvature_apply hf, ← Finset.mul_sum, Finset.sum_add_distrib,
    hsol.sum_ricciTensor_covariantDerivative_mgradient]
  linarith

/-- The drifted scalar Laplacian is at most `2 c R - (2 / n) * R²`, where `n` is the
dimension. The square term vanishes in dimension zero. -/
theorem laplaceBeltrami_scalarCurvature_sub_mvfderiv_le
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f c)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    laplaceBeltrami I ∇.scalarCurvature x -
        mvfderiv I ∇.scalarCurvature x (mgradient I f x) ≤
      2 * c * ∇.scalarCurvature x -
        (2 / Module.finrank ℝ E) * ∇.scalarCurvature x ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [hsol.laplaceBeltrami_scalarCurvature_sub_mvfderiv hf x b]
  linarith only [∇.two_div_finrank_mul_scalarCurvature_sq_le x b]

end TauCeti.Manifold.SatisfiesGradientRicciSolitonEquation
