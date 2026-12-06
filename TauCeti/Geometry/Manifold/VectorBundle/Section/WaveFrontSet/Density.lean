/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Density
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Bundle.Map

/-!
# Wave front sets of scalar distributions and of distribution densities

On a manifold `M` the scalar distributions `TauCeti.BundleDistribution I M ℝ (Trivial M ℝ)`, the
functionals on dual-density tests, and the distribution densities, the functionals on the scalar
tests `TauCeti.BundleTest I ℝ (Trivial M ℝ)`, both have wave front sets in the cotangent bundle
(`TauCeti.BundleTest.waveFrontSet`). Pullbacks and products of distributions are taken in the
first convention, pushforwards and external tensor products in the second. A smooth density `μ`
without zeros identifies the two (`TauCeti.BundleDistribution.smulDensityCLE`), sending `T` to the
distribution density `s ↦ T (s μ)`. This file shows that the identification changes no
microlocal regularity, so that wave front set bounds proved in one convention hold in the other:

* for every invariant notion of microlocal regularity `P`, such as microlocal smoothness or
  microlocal `H^s` regularity, `T` satisfies `P` at a covector exactly when `s ↦ T (s μ)` does
  (`TauCeti.BundleDistribution.isMicrolocallyAt_smulDensityCLE_iff`);
* the wave front set, the `H^s` wave front set and the singular support do not change
  (`TauCeti.BundleDistribution.waveFrontSet_smulDensityCLE`,
  `TauCeti.BundleDistribution.sobolevWaveFrontSet_smulDensityCLE`,
  `TauCeti.BundleDistribution.singularSupport_smulDensityCLE`), and likewise for the inverse
  identification.

In particular the choice of `μ` does not matter for these sets.

## The argument

The identification is the transpose of the smooth bundle isomorphism
`t ↦ (r ↦ r t μ_x)` from the trivial line to its dual densities
(`TauCeti.scalarDualDensityEquiv`), acting on tests. The transpose by a smooth bundle map with a
smooth right inverse preserves every invariant notion of microlocal regularity
(`TauCeti.BundleTest.isMicrolocallyAt_localOperatorDualCLM_mapLinearMap_iff`): read in a chart and
frames, it multiplies the components of a functional by smooth functions, and so does its
inverse.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions and distribution densities on manifolds) and §8.2 (wave
  front sets of distributions on manifolds).
-/

public section

open Bundle Set
open scoped Manifold ContDiff CompactConvergenceCLM Distributions

namespace TauCeti.BundleDistribution

open BundleTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M] {μ : Cₛ^∞⟮I; ℝ, DensityBundle I M⟯} (hμ : ∀ x, μ x ≠ 0)

/-- The identification of scalar distributions with distribution densities by `μ` is the transpose
of the smooth bundle isomorphism `t ↦ (r ↦ r t μ_x)` acting on tests. -/
private theorem smulDensityCLE_eq_localOperatorDualCLM
    (T : BundleDistribution I M ℝ (Trivial M ℝ)) :
    smulDensityCLE μ hμ T =
      localOperatorDualCLM (ContMDiffSection.mapLinearMap
          (fun x ↦ ((scalarDualDensityEquiv μ hμ x).toLinearEquiv :
            Trivial M ℝ x →ₗ[ℝ] (Trivial M ℝ x →L[ℝ] DensityBundle I M x)))
          (contMDiff_scalarDualDensityEquiv hμ))
        (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq _
          (contMDiff_scalarDualDensityEquiv hμ)) T := by
  ext s
  rw [smulDensityCLE_apply, localOperatorDualCLM_apply, ← mapCLM_eq_localOperatorCLM]
  exact congrArg T (BundleTest.ext fun x ↦ by simp [BundleTest.smulDensityCLE_apply])

/-- **The identification of scalar distributions with distribution densities preserves microlocal
regularity.** For a smooth density `μ` without zeros and every invariant notion of microlocal
regularity `P`, a scalar distribution `T` satisfies `P` at a covector exactly when the distribution
density `s ↦ T (s μ)` does. -/
theorem isMicrolocallyAt_smulDensityCLE_iff
    {P : (Ω : TopologicalSpace.Opens E) → 𝓓'(Ω, ℂ) → E → E → Prop}
    (hP : Distribution.IsInvariantMicrolocalRegularity P)
    {T : BundleDistribution I M ℝ (Trivial M ℝ)} {x : M} {ξ : TangentSpace I x →L[ℝ] ℝ} :
    IsMicrolocallyAt P (smulDensityCLE μ hμ T) x ξ ↔ IsMicrolocallyAt P T x ξ := by
  rw [smulDensityCLE_eq_localOperatorDualCLM]
  exact isMicrolocallyAt_localOperatorDualCLM_mapLinearMap_iff _
    (ψ := fun x ↦ ((scalarDualDensityEquiv μ hμ x).toLinearEquiv.symm :
      (Trivial M ℝ x →L[ℝ] DensityBundle I M x) →ₗ[ℝ] Trivial M ℝ x))
    (contMDiff_scalarDualDensityEquiv_symm hμ)
    (fun x v ↦ (scalarDualDensityEquiv μ hμ x).apply_symm_apply v) hP

/-- **The identification of scalar distributions with distribution densities preserves wave front
sets.** For a smooth density `μ` without zeros, the distribution density `s ↦ T (s μ)` has the same
wave front set as the scalar distribution `T`. -/
@[simp]
theorem waveFrontSet_smulDensityCLE (T : BundleDistribution I M ℝ (Trivial M ℝ)) :
    waveFrontSet I (smulDensityCLE μ hμ T) = waveFrontSet I T := by
  ext p
  simp only [mem_waveFrontSet_iff, isMicrolocallySmoothAt_def,
    isMicrolocallyAt_smulDensityCLE_iff hμ
      Distribution.isInvariantMicrolocalRegularity_isMicrolocallySmoothAt]

/-- The scalar distribution `σ ↦ S (σ(1) / μ)` corresponding to a distribution density `S` under a
smooth density `μ` without zeros has the same wave front set as `S`. -/
@[simp]
theorem waveFrontSet_smulDensityCLE_symm (S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) :
    waveFrontSet I ((smulDensityCLE μ hμ).symm S) = waveFrontSet I S := by
  rw [← waveFrontSet_smulDensityCLE hμ, ContinuousLinearEquiv.apply_symm_apply]

section

variable [MeasurableSpace E] [BorelSpace E]

/-- For a smooth density `μ` without zeros, the distribution density `s ↦ T (s μ)` has the same
`H^s` wave front set as the scalar distribution `T`. -/
@[simp]
theorem sobolevWaveFrontSet_smulDensityCLE (s : ℝ) (T : BundleDistribution I M ℝ (Trivial M ℝ)) :
    sobolevWaveFrontSet I s (smulDensityCLE μ hμ T) = sobolevWaveFrontSet I s T := by
  ext p
  simp only [mem_sobolevWaveFrontSet_iff, isMicrolocallySobolevAt_def,
    isMicrolocallyAt_smulDensityCLE_iff hμ
      (Distribution.isInvariantMicrolocalRegularity_isMicrolocallySobolevAt s)]

/-- The scalar distribution corresponding to a distribution density `S` under a smooth density `μ`
without zeros has the same `H^s` wave front set as `S`. -/
@[simp]
theorem sobolevWaveFrontSet_smulDensityCLE_symm (s : ℝ)
    (S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) :
    sobolevWaveFrontSet I s ((smulDensityCLE μ hμ).symm S) = sobolevWaveFrontSet I s S := by
  rw [← sobolevWaveFrontSet_smulDensityCLE hμ, ContinuousLinearEquiv.apply_symm_apply]

/-- For a smooth density `μ` without zeros, the distribution density `s ↦ T (s μ)` has the same
singular support as the scalar distribution `T`. -/
@[simp]
theorem singularSupport_smulDensityCLE (T : BundleDistribution I M ℝ (Trivial M ℝ)) :
    singularSupport I (smulDensityCLE μ hμ T) = singularSupport I T := by
  rw [← proj_image_waveFrontSet, ← proj_image_waveFrontSet, waveFrontSet_smulDensityCLE]

/-- The scalar distribution corresponding to a distribution density `S` under a smooth density `μ`
without zeros has the same singular support as `S`. -/
@[simp]
theorem singularSupport_smulDensityCLE_symm (S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) :
    singularSupport I ((smulDensityCLE μ hμ).symm S) = singularSupport I S := by
  rw [← singularSupport_smulDensityCLE hμ, ContinuousLinearEquiv.apply_symm_apply]

end

end TauCeti.BundleDistribution
