/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Covariant derivatives commuting with multiplication by `i`

Mathlib's covariant derivatives on a real vector bundle satisfy the Leibniz rule for real-valued
functions. On a complex vector bundle over a real manifold, a covariant derivative which commutes
with multiplication by `i` satisfies it for complex-valued functions as well:
`∇(f σ) = f ∇σ + df ⊗ σ` (`IsCovariantDerivativeOn.leibniz_complex`). For any covariant derivative,
the failure `∇(i σ) - i ∇σ` to commute with multiplication by `i` is tensorial
(`IsCovariantDerivativeOn.tensorialAt_apply_I_smul_sub`).

For such a covariant derivative, multiplication by `i` is a parallel endomorphism of the bundle: its
covariant derivative for the connection induced on the endomorphism bundle is zero
(`CovariantDerivative.hom_smulIEquiv_eq_zero`).
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold

namespace IsCovariantDerivativeOn

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[ℝ] V x)} {u : Set M}
  {σ : Π x : M, V x} {x : M}

/-- **Complex Leibniz rule.** A covariant derivative over `u` which commutes with multiplication by
`i` on the section `σ` at a point of `u` satisfies `∇(f σ) = f ∇σ + df ⊗ σ` there, for a
complex-valued function `f` which is real differentiable at that point. -/
theorem leibniz_complex (hcov : IsCovariantDerivativeOn F cov u) {f : M → ℂ}
    (hσ : MDiffAt (T% σ) x) (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (hI : cov (Complex.I • σ) x = Complex.I • cov σ x) (hx : x ∈ u := by trivial) :
    cov (f • σ) x = f x • cov σ x + (d% f x).smulRight (σ x) := by
  have ha : MDiffAt (Complex.reCLM ∘ f) x :=
    Complex.reCLM.differentiableAt.comp_mdifferentiableAt hf
  have hb : MDiffAt (Complex.imCLM ∘ f) x :=
    Complex.imCLM.differentiableAt.comp_mdifferentiableAt hf
  have hIσ := hσ.const_smul_section Complex.I
  ext v
  rw [Complex.smul_eq_reCLM_comp_smul_add_imCLM_comp_smul_I_smul,
    hcov.add (ha.smul_section hσ) (hb.smul_section hIσ) hx, add_apply,
    hcov.leibniz_apply hσ ha v hx, hcov.leibniz_apply hIσ hb v hx, hI,
    Complex.reCLM.mvfderiv_comp_apply hf, Complex.imCLM.mvfderiv_comp_apply hf, add_add_add_comm]
  simp only [add_apply, smul_apply, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.re_smul_add_im_smul]

omit [VectorBundle ℝ F V] in
/-- The failure `σ ↦ ∇(i σ) - i ∇σ` of a covariant derivative over `u` on a complex bundle to
commute with multiplication by `i` is tensorial at the points of `u`. So it vanishes at a point as
soon as it does on sections taking every value there. -/
theorem tensorialAt_apply_I_smul_sub (hcov : IsCovariantDerivativeOn F cov u)
    (hx : x ∈ u := by trivial) :
    TensorialAt I F (fun σ ↦ cov (Complex.I • σ) x - Complex.I • cov σ x) x where
  smul {g τ} hg hτ := by
    have h := hcov.leibniz (hτ.const_smul_section Complex.I) hg hx
    have h' := hcov.leibniz hτ hg hx
    rw [smul_comm Complex.I g τ, h, h']
    ext v
    simp [smul_sub, smul_comm Complex.I]
  add {τ τ'} hτ hτ' := by
    rw [smul_add, hcov.add (hτ.const_smul_section Complex.I) (hτ'.const_smul_section Complex.I) hx,
      hcov.add hτ hτ' hx]
    ext v
    simp only [add_apply, sub_apply, smul_apply, smul_add]
    abel

end IsCovariantDerivativeOn

namespace CovariantDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousConstSMul ℂ (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]

/-- **Multiplication by `i` is parallel** at a point where the covariant derivative commutes with
it: its covariant derivative for the connection induced on the endomorphism bundle is zero. -/
theorem hom_smulIEquiv_eq_zero (cov : CovariantDerivative I F V) {x : M}
    (hI : ∀ ⦃σ : Π x : M, V x⦄, MDiffAt (T% σ) x → cov (Complex.I • σ) x = Complex.I • cov σ x) :
    cov.hom cov (fun y ↦ (Complex.smulIEquiv (V y)).toContinuousLinearMap) x = 0 := by
  by_cases hA : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y
      (Complex.smulIEquiv (V y)).toContinuousLinearMap) x
  · ext v w
    have hσ : (fun y ↦ (Complex.smulIEquiv (V y)).toContinuousLinearMap (extend F w y)) =
        Complex.I • extend F w :=
      funext fun y ↦ Complex.smulIEquiv_apply (extend F w y)
    rw [hom_apply_eq_extend cov cov hA, hσ, hI (mdifferentiableAt_extend I F w)]
    simp
  · exact hom_eq_zero_of_not_mdifferentiableAt cov cov hA

end CovariantDerivative
