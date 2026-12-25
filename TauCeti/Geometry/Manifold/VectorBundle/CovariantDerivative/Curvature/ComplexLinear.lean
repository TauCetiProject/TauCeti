/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.Complexification
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hom

/-!
# The curvature of a complex linear connection

If a connection on a complex vector bundle commutes with multiplication by `i`, then so do its
curvature endomorphisms: `R(u, v) (i w) = i R(u, v) w`
(`CovariantDerivative.curvatureTensor_I_smul`). This is the case of multiplication by `i` in the
statement that a parallel homomorphism intertwines the curvatures
(`CovariantDerivative.curvatureTensor_clm_apply_of_hom_eq_zero`).
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [FiniteDimensional ℝ F]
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
  -- Multiplication by `i` is a parallel endomorphism of `V`, so it commutes with the curvature.
  let A (y : M) : V y →L[ℝ] V y := Complex.smulIEquiv (V y)
  have hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞ (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun z ↦ V z →L[ℝ] V z) y (A y)) := TauCeti.contMDiff_smulIEquiv_bundle
  have hAσ (σ : Π y : M, V y) : (fun y ↦ A y (σ y)) = Complex.I • σ :=
    funext fun y ↦ Complex.smulIEquiv_apply (σ y)
  have hpar (y : M) : cov.hom cov A y = 0 := by
    ext a b
    rw [hom_apply_eq_extend cov cov (hA.mdifferentiable (by simp) y), hAσ,
      hI (mdifferentiableAt_extend I F b)]
    simp [A]
  simpa [A] using curvatureTensor_clm_apply_of_hom_eq_zero cov cov isOpen_univ (Set.mem_univ x)
    hA.contMDiffOn (fun y _ ↦ hpar y) u v w

end CovariantDerivative
