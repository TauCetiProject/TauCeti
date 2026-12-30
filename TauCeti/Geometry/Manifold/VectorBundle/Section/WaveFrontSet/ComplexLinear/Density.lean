/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ConstSMul
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.ComplexValued
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleMap

/-!
# The complex wave front set of a functional on the tests of a complex bundle

Let `V → M` be a complex vector bundle and `T` a real functional on the tests of `V`; for `V = B*`
these are the distribution densities with values in `B`. The wave front set `WF(T)` of a real
functional is symmetric under `ξ ↦ -ξ`. The complex-linear functional `T_ℂ s = T s - i T (i s)` with
real part `T` (`CompactConvergenceCLM.extendComplexCLM`) has a wave front set `WF(T_ℂ)` which need
not be symmetric, and `WF(T)` is its symmetrization,

`WF(T) = WF(T_ℂ) ∪ -WF(T_ℂ)`

(`TauCeti.BundleTest.waveFrontSet_eq_waveFrontSet_extendComplexCLM_union`). The same holds on the
`H^s` scale, and `T` and `T_ℂ` have the same singular support. So a bound for `WF(T_ℂ)` implies the
symmetrized bound for `WF(T)`, but not conversely.

The proof is that `Re T_ℂ = T`, that `Im T_ℂ` is the multiple `s ↦ T (-i s)` of `T`, that nonzero
multiples have the same wave front set since `v ↦ c v` is a bundle isomorphism
(`TauCeti.BundleTest.waveFrontSet_precompSMulCLM`), and that a functional whose real and imaginary
parts have the same wave front set has the symmetrization of its own as that set
(`TauCeti.BundleTest.waveFrontSet_re_postcomp_of_waveFrontSet_im_postcomp_eq`).

For distributional sections of `V`, which are functionals on the tests of the bundle of maps from
`V` to densities, the corresponding statements are in
`TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.ComplexLinear`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions with values in complex vector bundles) and §8.2 (wave front
  sets on manifolds and in vector bundles).
-/

public section

open Bundle Set TopologicalSpace CompactConvergenceCLM
open scoped ContDiff Manifold CompactConvergenceCLM Distributions

namespace TauCeti.BundleTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M]

/-! ### Complex-linear extensions -/

section Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- **The wave front set of a real functional on the tests of a complex bundle is the symmetrized
wave front set of its complex-linear extension**: `WF(T) = WF(T_ℂ) ∪ -WF(T_ℂ)`. -/
theorem waveFrontSet_eq_waveFrontSet_extendComplexCLM_union (T : BundleTest I F V →L_c[ℝ] ℝ) :
    waveFrontSet I T = waveFrontSet I (extendComplexCLM T) ∪
      {p | TotalSpace.mk p.proj (-p.snd) ∈ waveFrontSet I (extendComplexCLM T)} := by
  have h := waveFrontSet_re_postcomp_of_waveFrontSet_im_postcomp_eq (T := extendComplexCLM T)
    (by rw [re_postcomp_extendComplexCLM, im_postcomp_extendComplexCLM,
      waveFrontSet_precompSMulCLM (neg_ne_zero.2 Complex.I_ne_zero)])
  rwa [re_postcomp_extendComplexCLM] at h

/-- The wave front set of the complex-linear extension `T_ℂ` lies in that of `T`. -/
theorem waveFrontSet_extendComplexCLM_subset (T : BundleTest I F V →L_c[ℝ] ℝ) :
    waveFrontSet I (extendComplexCLM T) ⊆ waveFrontSet I T :=
  waveFrontSet_eq_waveFrontSet_extendComplexCLM_union T ▸ subset_union_left

section

variable [MeasurableSpace E] [BorelSpace E]

/-- The `H^s` wave front set of a real functional on the tests of a complex bundle is the
symmetrized `H^s` wave front set of its complex-linear extension:
`WF_s(T) = WF_s(T_ℂ) ∪ -WF_s(T_ℂ)`. -/
theorem sobolevWaveFrontSet_eq_sobolevWaveFrontSet_extendComplexCLM_union (r : ℝ)
    (T : BundleTest I F V →L_c[ℝ] ℝ) :
    sobolevWaveFrontSet I r T = sobolevWaveFrontSet I r (extendComplexCLM T) ∪
      {p | TotalSpace.mk p.proj (-p.snd) ∈ sobolevWaveFrontSet I r (extendComplexCLM T)} := by
  have h := sobolevWaveFrontSet_re_postcomp_of_sobolevWaveFrontSet_im_postcomp_eq r
    (T := extendComplexCLM T) (by rw [re_postcomp_extendComplexCLM, im_postcomp_extendComplexCLM,
      sobolevWaveFrontSet_precompSMulCLM r (neg_ne_zero.2 Complex.I_ne_zero)])
  rwa [re_postcomp_extendComplexCLM] at h

/-- A real functional on the tests of a complex bundle and its complex-linear extension have the
same singular support. -/
@[simp]
theorem singularSupport_extendComplexCLM (T : BundleTest I F V →L_c[ℝ] ℝ) :
    singularSupport I (extendComplexCLM T) = singularSupport I T := by
  have h := singularSupport_re_postcomp_of_singularSupport_im_postcomp_eq (T := extendComplexCLM T)
    (by rw [re_postcomp_extendComplexCLM, im_postcomp_extendComplexCLM,
      singularSupport_precompSMulCLM (neg_ne_zero.2 Complex.I_ne_zero)])
  rw [← h, re_postcomp_extendComplexCLM]

end

end Complex

end TauCeti.BundleTest
