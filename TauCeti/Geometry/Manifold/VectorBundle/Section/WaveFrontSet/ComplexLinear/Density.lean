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
(`TauCeti.BundleTest.waveFrontSet_precompSMulCLM`), and that the wave front sets of the real and
imaginary parts of a functional together form its symmetrized wave front set
(`TauCeti.BundleTest.waveFrontSet_re_union_waveFrontSet_im`).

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

/-! ### Constant multiples -/

section PrecompSMul

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedSpace 𝕂 F]
  [IsScalarTower ℝ 𝕂 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module 𝕂 (V x)] [∀ x, IsScalarTower ℝ 𝕂 (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle 𝕂 F V]
  [ContMDiffVectorBundle ∞ F V I]
  {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

omit [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ] in
/-- The multiple `s ↦ T (c s)` is the transpose of the bundle map `v ↦ c v` applied to `T`. -/
private theorem precompSMulCLM_eq_localOperatorDualCLM (c : 𝕂) (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    precompSMulCLM (RingHom.id ℝ) 𝕜 c T = localOperatorDualCLM
      (ContMDiffSection.mapLinearMap (fun x ↦ DistribSMul.toLinearMap ℝ (V x) c)
        (contMDiff_distribSMul_toLinearMap I F V c)) (fun _ _ ↦
        ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq _ _) T := by
  ext s
  rw [precompSMulCLM_apply, localOperatorDualCLM_apply, ← mapCLM_eq_localOperatorCLM,
    mapCLM_distribSMul_toLinearMap]

/-- For an invariant notion of microlocal regularity `P`, a nonzero multiple `s ↦ T (c s)` of a
functional `T` satisfies `P` at a covector exactly when `T` does. -/
theorem isMicrolocallyAt_precompSMulCLM_iff {P : (Ω : Opens E) → 𝓓'(Ω, ℂ) → E → E → Prop}
    (hP : Distribution.IsInvariantMicrolocalRegularity P) {c : 𝕂} (hc : c ≠ 0)
    {T : BundleTest I F V →L_c[ℝ] 𝕜} {x : M} {ξ : TangentSpace I x →L[ℝ] ℝ} :
    IsMicrolocallyAt P (precompSMulCLM (RingHom.id ℝ) 𝕜 c T) x ξ ↔ IsMicrolocallyAt P T x ξ := by
  rw [precompSMulCLM_eq_localOperatorDualCLM]
  exact isMicrolocallyAt_localOperatorDualCLM_mapLinearMap_iff _
    (ψ := fun x ↦ DistribSMul.toLinearMap ℝ (V x) c⁻¹)
    (contMDiff_distribSMul_toLinearMap I F V c⁻¹) (fun x v ↦ smul_inv_smul₀ hc v) hP

/-- A nonzero multiple `s ↦ T (c s)` of a functional `T` has the wave front set of `T`. -/
@[simp]
theorem waveFrontSet_precompSMulCLM {c : 𝕂} (hc : c ≠ 0) (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    waveFrontSet I (precompSMulCLM (RingHom.id ℝ) 𝕜 c T) = waveFrontSet I T := by
  ext p
  simp only [mem_waveFrontSet_iff, isMicrolocallySmoothAt_def, isMicrolocallyAt_precompSMulCLM_iff
    Distribution.isInvariantMicrolocalRegularity_isMicrolocallySmoothAt hc]

section

variable [MeasurableSpace E] [BorelSpace E]

/-- A nonzero multiple `s ↦ T (c s)` of a functional `T` has the `H^s` wave front set of `T`. -/
@[simp]
theorem sobolevWaveFrontSet_precompSMulCLM (r : ℝ) {c : 𝕂} (hc : c ≠ 0)
    (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    sobolevWaveFrontSet I r (precompSMulCLM (RingHom.id ℝ) 𝕜 c T) = sobolevWaveFrontSet I r T := by
  ext p
  simp only [mem_sobolevWaveFrontSet_iff, isMicrolocallySobolevAt_def,
    isMicrolocallyAt_precompSMulCLM_iff
      (Distribution.isInvariantMicrolocalRegularity_isMicrolocallySobolevAt r) hc]

/-- A nonzero multiple `s ↦ T (c s)` of a functional `T` has the singular support of `T`. -/
@[simp]
theorem singularSupport_precompSMulCLM {c : 𝕂} (hc : c ≠ 0) (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    singularSupport I (precompSMulCLM (RingHom.id ℝ) 𝕜 c T) = singularSupport I T := by
  rw [← proj_image_waveFrontSet, ← proj_image_waveFrontSet, waveFrontSet_precompSMulCLM hc]

end

end PrecompSMul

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
  have h := waveFrontSet_re_union_waveFrontSet_im (extendComplexCLM T)
  rw [re_postcomp_extendComplexCLM, im_postcomp_extendComplexCLM,
    waveFrontSet_precompSMulCLM (neg_ne_zero.2 Complex.I_ne_zero), union_self] at h
  rw [h]
  exact congrArg _ (Set.ext fun p ↦ mem_waveFrontSet_conj_postcomp_iff)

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
  have h := sobolevWaveFrontSet_re_union_sobolevWaveFrontSet_im r (extendComplexCLM T)
  rw [re_postcomp_extendComplexCLM, im_postcomp_extendComplexCLM,
    sobolevWaveFrontSet_precompSMulCLM r (neg_ne_zero.2 Complex.I_ne_zero), union_self] at h
  rw [h]
  exact congrArg _ (Set.ext fun p ↦ mem_sobolevWaveFrontSet_conj_postcomp_iff)

/-- A real functional on the tests of a complex bundle and its complex-linear extension have the
same singular support. -/
@[simp]
theorem singularSupport_extendComplexCLM (T : BundleTest I F V →L_c[ℝ] ℝ) :
    singularSupport I (extendComplexCLM T) = singularSupport I T := by
  rw [← singularSupport_re_union_singularSupport_im, re_postcomp_extendComplexCLM,
    im_postcomp_extendComplexCLM, singularSupport_precompSMulCLM (neg_ne_zero.2 Complex.I_ne_zero),
    union_self]

end

end Complex

end TauCeti.BundleTest
