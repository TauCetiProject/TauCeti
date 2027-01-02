/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ComplexLinear
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Restriction

/-!
# Restricting distributional sections of complex bundles to open subsets

Let `V → M` be a smooth vector bundle over a manifold whose fibres are vector spaces over a normed
field extension `𝕜` of `ℝ`, and `U` an open subset of `M`. Extension by zero of the tests of `V|_U`
(`TauCeti.BundleDistribution.testExtensionCLM`) commutes with multiplication by every `c : 𝕜` on
the fibres (`TauCeti.BundleDistribution.testExtensionCLM_precompCLM_fiberSMulCLM`).

For a complex bundle, a distributional section `u` of `V` is a real functional, and it is the real
part of exactly one complex-linear functional `u_ℂ` (`TauCeti.BundleDistribution.extendComplexCLM`).
Consequently the restriction `u|_U` (`TauCeti.BundleDistribution.restrictCLM`) respects the complex
structure:

* it is complex-linear, `(c u)|_U = c u|_U`
  (`TauCeti.BundleDistribution.restrictCLM_constSMulCLM`);
* it commutes with the passage to complex-linear functionals, `(u|_U)_ℂ = (u_ℂ)|_U`
  (`TauCeti.BundleDistribution.extendComplexCLM_restrictCLM`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions on manifolds with values in vector bundles, and their
  restrictions).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open TauCeti.DensityBundle (openHomBundle)
open scoped ContDiff Manifold

namespace TauCeti.BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] {U : Opens M}

section FiberSMul

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, IsScalarTower ℝ 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle 𝕜 F V] [ContMDiffVectorBundle ∞ F V I]

/-- **Extension by zero commutes with fibrewise scalars.** Extending by zero a dual-density test of
`V|_U` precomposed with multiplication by `c` on the fibres gives the extension of the test,
precomposed with multiplication by `c`. -/
theorem testExtensionCLM_precompCLM_fiberSMulCLM (c : 𝕜)
    (s : BundleTest I (F →L[ℝ] ℝ) (openHomBundle (I := I) (V := V) (U := U))) :
    testExtensionCLM (I := I) (F := F) (V := V)
        (BundleTest.precompCLM (contMDiff_fiberSMulCLM F
          ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V) c) s) =
      BundleTest.precompCLM (contMDiff_fiberSMulCLM F V c)
        (testExtensionCLM (I := I) (F := F) (V := V) s) := by
  refine BundleTest.ext fun x ↦ ?_
  rw [BundleTest.precompCLM_apply]
  by_cases hx : x ∈ U
  · lift x to U using hx
    rw [testExtensionCLM_apply_of_mem, testExtensionCLM_apply_of_mem]
    refine (DensityBundle.openHomEquiv_apply x _).trans ((BundleTest.precompCLM_apply _ s x).trans
      (ContinuousLinearMap.ext fun v ↦ ?_))
    -- Both sides are `s x (c v)`, on the fibre of the pullback of `V` and on the fibre `V x`.
    exact (congrArg (s x) (fiberSMulCLM_apply F _ c x v)).trans
      ((DFunLike.congr_fun (DensityBundle.openHomEquiv_apply x (s x)) (c • v)).symm.trans
        (congrArg (DensityBundle.openHomEquiv x (s x)) (fiberSMulCLM_apply F V c (x : M) v).symm))
  · rw [testExtensionCLM_apply_of_notMem _ hx, testExtensionCLM_apply_of_notMem _ hx,
      ContinuousLinearMap.zero_comp]

end FiberSMul

section Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]

/-- **Restriction is complex-linear**: `(c u)|_U = c u|_U` for a complex number `c` and a
distributional section `u` of a complex bundle. -/
@[simp]
theorem restrictCLM_constSMulCLM (c : ℂ) (u : BundleDistribution I M F V) :
    restrictCLM (I := I) (F := F) (V := V) (U := U) (constSMulCLM c u) =
      constSMulCLM c (restrictCLM (I := I) (F := F) (V := V) (U := U) u) := by
  refine DFunLike.ext _ _ fun s ↦ ?_
  rw [restrictCLM_apply, constSMulCLM_apply, constSMulCLM_apply, restrictCLM_apply,
    testExtensionCLM_precompCLM_fiberSMulCLM]

/-- **Restriction commutes with the passage to complex-linear functionals**:
`(u|_U)_ℂ = (u_ℂ)|_U` for a distributional section `u` of a complex bundle, where `u_ℂ` is the
complex-linear functional with real part `u`. -/
theorem extendComplexCLM_restrictCLM (u : BundleDistribution I M F V) :
    extendComplexCLM (restrictCLM (I := I) (F := F) (V := V) (U := U) u) =
      restrictCLM (I := I) (F := F) (V := V) (U := U) (extendComplexCLM u) := by
  refine DFunLike.ext _ _ fun s ↦ ?_
  rw [restrictCLM_apply, extendComplexCLM_apply, extendComplexCLM_apply, restrictCLM_apply,
    restrictCLM_apply, testExtensionCLM_precompCLM_fiberSMulCLM]

end Complex

end TauCeti.BundleDistribution
