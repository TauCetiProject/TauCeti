/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The curvature of a complex linear connection

If a connection on a complex vector bundle commutes with multiplication by `i`, then so do its
curvature endomorphisms: `R(u, v) (i w) = i R(u, v) w`
(`CovariantDerivative.curvatureTensor_I_smul`).
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]

/-- The curvature of a connection which commutes with multiplication by `i` is complex linear. -/
theorem curvatureTensor_I_smul (cov : CovariantDerivative I F V)
    [cov.ContMDiffCovariantDerivative ∞]
    (hI : ∀ ⦃σ : Π x : M, V x⦄ ⦃x : M⦄, MDiffAt (T% σ) x →
      cov (Complex.I • σ) x = Complex.I • cov σ x)
    (x : M) (u v : TangentSpace I x) (w : V x) :
    cov.curvatureTensor x u v (Complex.I • w) = Complex.I • cov.curvatureTensor x u v w := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I F ∞ w
  have hIσ : CMDiff ∞ (T% (Complex.I • σ)) :=
    contMDiff_const.smul_totalSpace hσ
  have hd {τ : Π y : M, V y} (hτ : CMDiff ∞ (T% τ)) (y : M) : MDiffAt (T% τ) y :=
    hτ.mdifferentiable (by simp) y
  have hin (Z : Π y : M, TangentSpace I y) :
      (fun y ↦ cov (Complex.I • σ) y (Z y)) = Complex.I • fun y ↦ cov σ y (Z y) := by
    funext y
    rw [hI (hd hσ y), smul_apply, Pi.smul_apply]
  have h1 := cov.curvatureTensor_apply x hX hY hσ
  have h2 := cov.curvatureTensor_apply x hX hY hIσ
  rw [Pi.smul_apply] at h2
  rw [h1, h2, curvatureOperator_apply, curvatureOperator_apply, hin, hin,
    hI (hd (cov.contMDiff_apply hY hσ) x), hI (hd (cov.contMDiff_apply hX hσ) x),
    hI (hd hσ x)]
  simp only [smul_apply, smul_sub]

end CovariantDerivative
