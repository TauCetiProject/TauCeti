/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ComplexLinear
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Restriction

/-!
# Restricting distributional sections of complex bundles to open subsets

Let `V → M` be a smooth complex vector bundle over a manifold and `U` an open subset of `M`. A
distributional section `u` of `V` is a real functional, and it is the real part of exactly one
complex-linear functional `u_ℂ` (`TauCeti.BundleDistribution.extendComplexCLM`). This file shows
that the restriction `u|_U` (`TauCeti.BundleDistribution.restrictCLM`) respects the complex
structure:

* it is complex-linear, `(c u)|_U = c u|_U`
  (`TauCeti.BundleDistribution.restrictCLM_constSMulCLM`);
* it commutes with the passage to complex-linear functionals, `(u|_U)_ℂ = (u_ℂ)|_U`
  (`TauCeti.BundleDistribution.extendComplexCLM_restrictCLM`).

Both hold because the extension by zero of the tests of `V|_U` is complex-linear, for the complex
structure `τ ↦ τ ∘ i` (`TauCeti.BundleDistribution.testExtensionCLM_precompCLM_fiberSMulCLM`).
Consequently the complex wave front set of a restriction is the part over `U` of that of `u`:

`WF((u|_U)_ℂ) = WF(u_ℂ) ∩ T*U`

(`TauCeti.BundleDistribution.waveFrontSet_extendComplexCLM_restrictCLM`), and a bound for
`WF(u_ℂ)` can be checked on the members of an open cover
(`TauCeti.BundleDistribution.waveFrontSet_extendComplexCLM_subset_of_forall_restrictCLM`). These
refine the statements for `WF(u)`, which is the symmetrization of `WF(u_ℂ)` under `ξ ↦ -ξ`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions on manifolds with values in vector bundles, and their
  restrictions) and §8.2 (wave front sets on manifolds).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open TauCeti.DensityBundle (openHomBundle)
open scoped ContDiff Manifold

namespace TauCeti.BundleDistribution

section Restrict

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] {U : Opens M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]

/-- **Extension by zero is complex-linear.** Extending by zero a dual-density test of `V|_U`
precomposed with multiplication by `c` on the fibres gives the extension of the test, precomposed
with multiplication by `c`. -/
theorem testExtensionCLM_precompCLM_fiberSMulCLM (c : ℂ)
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

/-- **Restriction is complex-linear**: `(c u)|_U = c u|_U` for a complex number `c` and a
distributional section `u` of a complex bundle. -/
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

end Restrict

section WaveFrontSet

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]

/-- **The complex wave front set of a restriction.** For a distributional section `u` of a complex
bundle, a covector of `U` lies in the wave front set of the complex-linear functional `(u|_U)_ℂ`
exactly when, viewed on `M`, it lies in that of `u_ℂ`. -/
theorem waveFrontSet_extendComplexCLM_restrictCLM {U : Opens M} [LindelofSpace U]
    (u : BundleDistribution I M F V) :
    BundleTest.waveFrontSet I
        (extendComplexCLM (restrictCLM (I := I) (F := F) (V := V) (U := U) u)) =
      CotangentBundle.openInclusion U ⁻¹' BundleTest.waveFrontSet I (extendComplexCLM u) := by
  have := FiniteDimensional.complexToReal F
  rw [extendComplexCLM_restrictCLM, waveFrontSet_restrictCLM]

/-- **Bounds for complex wave front sets are local.** The wave front set of `u_ℂ` lies in `Γ` as
soon as, for every member `U i` of an open cover, that of `(u|_{U i})_ℂ` lies in the part of `Γ`
over `U i`. -/
theorem waveFrontSet_extendComplexCLM_subset_of_forall_restrictCLM {ι : Type*} {U : ι → Opens M}
    [∀ i, LindelofSpace (U i)] (hU : ⨆ i, U i = ⊤) {u : BundleDistribution I M F V}
    {Γ : Set (CotangentBundle I M)}
    (h : ∀ i, BundleTest.waveFrontSet I
      (extendComplexCLM (restrictCLM (I := I) (F := F) (V := V) (U := U i) u)) ⊆
        CotangentBundle.openInclusion (U i) ⁻¹' Γ) :
    BundleTest.waveFrontSet I (extendComplexCLM u) ⊆ Γ := by
  have := FiniteDimensional.complexToReal F
  refine waveFrontSet_subset_of_forall_waveFrontSet_restrictCLM_subset hU fun i ↦ ?_
  rw [← extendComplexCLM_restrictCLM]
  exact h i

end WaveFrontSet

end TauCeti.BundleDistribution
