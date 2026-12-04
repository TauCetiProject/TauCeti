/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Soliton.Conservation
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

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

private theorem hessian_scalarCurvature_self
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f c)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) (v : TangentSpace I x) :
    hessian I ∇.scalarCurvature x v v =
      2 * (∇.derivRicciTensor x v (mgradient I f x) v +
        ∇.ricciTensor x v (∇ (mgradient I f) x v)) := by
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hVd : MDiffAt (T% V) x := hV.mdifferentiable (by simp) x
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hGd : MDiffAt (T% (mgradient I f)) x :=
    (contMDiffAt_mgradient (n := 1)
      (hf.contMDiffAt.of_le (by simp))).mdifferentiableAt (by simp)
  have hR : ContMDiffAt I 𝓘(ℝ) 2 ∇.scalarCurvature x :=
    (∇.contMDiff_scalarCurvature (n := ⊤)).contMDiffAt.of_le (by simp)
  rw [hessian_apply_eq_mvfderiv_sub x hR V V hVd]
  have hfun : (fun y ↦ mvfderiv I ∇.scalarCurvature y (V y)) =
      (2 : ℝ) • fun y ↦ ∇.ricciTensor y (V y) (mgradient I f y) :=
    funext fun y ↦ hsol.mvfderiv_scalarCurvature hf y (V y)
  rw [hfun, TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul,
    hsol.mvfderiv_scalarCurvature hf, ∇.derivRicciTensor_apply hVd hGd]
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
  let v := ∇ (mgradient I f) x (b i)
  have hcoeff (j : ι) :
      inner ℝ (b j) v = c * (if i = j then 1 else 0) - ∇.ricciTensor x (b i) (b j) := by
    rw [real_inner_comm, ← I.hessian_eq_inner_leviCivitaConnection_mgradient, ← b.inner_eq_ite]
    linarith [(satisfiesGradientRicciSolitonEquation_iff.mp hsol) x (b i) (b j)]
  calc
    ∇.ricciTensor x (b i) v = ∇.ricciTensor x (b i) (∑ j, inner ℝ (b j) v • b j) :=
      congrArg (∇.ricciTensor x (b i)) (b.sum_repr' v).symm
    _ = c * ∇.ricciTensor x (b i) (b i) - ∑ j, ∇.ricciTensor x (b i) (b j) ^ 2 := by
      simp only [map_sum, map_smul, smul_eq_mul, hcoeff, sub_mul, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum, pow_two]
      simp [ite_mul]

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
  simp only [hsol.hessian_scalarCurvature_self hf, ← Finset.mul_sum, Finset.sum_add_distrib,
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
  let Q : ℝ := ∑ i, ∑ j, ∇.ricciTensor x (b i) (b j) ^ 2
  rw [hsol.laplaceBeltrami_scalarCurvature_sub_mvfderiv hf x b]
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hn : Module.finrank ℝ E = 0
  · simp only [hn, Nat.cast_zero, div_zero, zero_mul, sub_zero]
    dsimp only [Q] at hQ
    linarith
  have hdiag : (∑ i, ∇.ricciTensor x (b i) (b i) ^ 2) ≤ Q :=
    Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
      (fun j _ ↦ sq_nonneg (∇.ricciTensor x (b i) (b j))) (Finset.mem_univ i)
  have hsq : ∇.scalarCurvature x ^ 2 ≤ (Module.finrank ℝ E : ℝ) * Q := by
    have hs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i ↦ ∇.ricciTensor x (b i) (b i))
    rw [← ∇.scalarCurvature_eq_sum x b] at hs
    simp only [Finset.card_univ, Fintype.card_fin, TauCeti.finrank_tangentSpace] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg _))
  have hnpos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hreaction : (2 / Module.finrank ℝ E) * ∇.scalarCurvature x ^ 2 ≤ 2 * Q := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hnpos).mpr (by nlinarith)
  dsimp only [Q] at hreaction
  linarith

end TauCeti.Manifold.SatisfiesGradientRicciSolitonEquation
