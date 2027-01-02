/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Restriction.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Restriction

/-!
# Restricting distributional sections of complex bundles to open subsets

Let `V → M` be a smooth complex vector bundle over a manifold and `U` an open subset of `M`. A
distributional section `u` of `V` is a real functional, and it is the real part of exactly one
complex-linear functional `u_ℂ` (`TauCeti.BundleDistribution.extendComplexCLM`). Since restriction
commutes with this passage, `(u|_U)_ℂ = (u_ℂ)|_U`
(`TauCeti.BundleDistribution.extendComplexCLM_restrictCLM`), the complex wave front set of a
restriction is the part over `U` of that of `u`:

`WF((u|_U)_ℂ) = WF(u_ℂ) ∩ T*U`

(`TauCeti.BundleDistribution.waveFrontSet_extendComplexCLM_restrictCLM`), and a bound for
`WF(u_ℂ)` can be checked on the members of an open cover
(`TauCeti.BundleDistribution.waveFrontSet_extendComplexCLM_subset_of_forall_restrictCLM`). These
refine the statements for `WF(u)`, which is the symmetrization of `WF(u_ℂ)` under `ξ ↦ -ξ`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §8.2 (wave front sets on manifolds).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.BundleDistribution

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
@[simp]
theorem waveFrontSet_extendComplexCLM_restrictCLM {U : Opens M}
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
    (hU : ⨆ i, U i = ⊤) {u : BundleDistribution I M F V}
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
