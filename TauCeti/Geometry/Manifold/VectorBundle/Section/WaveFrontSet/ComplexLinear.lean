/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ComplexLinear
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.ComplexValued
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleMap

/-!
# The complex wave front set of a distributional section of a complex bundle

Let `u` be a distributional section of a complex vector bundle `V → M`. As a real functional on
dual-density tests it has a wave front set `WF(u)` which is symmetric under `ξ ↦ -ξ`. The
complex-linear functional `u_ℂ` with real part `u`
(`TauCeti.BundleDistribution.extendComplexCLM`) has a wave front set `WF(u_ℂ)` which need not be
symmetric; it is the wave front set of `u` as a distribution with complex values. This file shows
that `WF(u)` is its symmetrization,

`WF(u) = WF(u_ℂ) ∪ -WF(u_ℂ)`

(`TauCeti.BundleDistribution.waveFrontSet_eq_waveFrontSet_extendComplexCLM_union`), that the same
holds on the `H^s` scale, and that `u` and `u_ℂ` have the same singular support. So a bound for
`WF(u_ℂ)` always implies the symmetrized bound for `WF(u)`.

The proof is that `Re u_ℂ = u` and `Im u_ℂ = (-i) u`, that the bundle isomorphism `v ↦ -i v` changes
no wave front set, and that the wave front sets of the real and imaginary parts of a functional
together form its symmetrized wave front set
(`TauCeti.BundleTest.waveFrontSet_re_union_waveFrontSet_im`).

The same remark for functionals `T` on the bundle tests of a complex bundle with `T (i s) = -i T s`:
the imaginary part of `T` is its real part composed with `i`, so `T` is microlocally regular
wherever its real part is (`TauCeti.BundleTest.IsMicrolocallyAt.of_re_of_conjLinear`).

The normal set of a smooth map is symmetric under `ξ ↦ -ξ`, so the wave front condition for pulling
`u` back can be checked on `WF(u_ℂ)`
(`TauCeti.BundleDistribution.comp_mfderiv_ne_zero_extendComplexCLM_iff`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §8.1 (after Definition 8.1.2, the wave front set of a real distribution) and §8.2
  (wave front sets of distributional sections of vector bundles).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped ContDiff Manifold CompactConvergenceCLM Distributions

/-! ### Real parts of conjugate-linear functionals -/

namespace TauCeti.BundleTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {T : BundleTest I F V →L_c[ℝ] ℂ}

/-- **The real part of a conjugate-linear functional controls its microlocal regularity.** Let `T`
be a functional on the bundle tests of a complex bundle with `T (i s) = -i T s`. If its real part
satisfies an invariant notion of microlocal regularity at a covector `ξ`, then so does `T`. -/
theorem IsMicrolocallyAt.of_re_of_conjLinear {P : (Ω : Opens E) → 𝓓'(Ω, ℂ) → E → E → Prop}
    (hP : Distribution.IsInvariantMicrolocalRegularity P)
    (hT : ∀ s, T (Complex.I • s) = -(Complex.I * T s)) {x : M} {ξ : TangentSpace I x →L[ℝ] ℝ}
    (h : IsMicrolocallyAt P (Complex.reCLM.postcompCompactConvergenceCLM _ T) x ξ) :
    IsMicrolocallyAt P T x ξ := by
  have (x : M) : IsTopologicalAddGroup (V x) := VectorBundle.isTopologicalAddGroup ℂ F V x
  have (x : M) : ContinuousSMul ℝ (V x) := VectorBundle.continuousSMul ℝ F V x
  -- Multiplication by `i` is a smooth bundle map, and `Im T = Re T ∘ i`.
  have hI : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞ fun p : TotalSpace F V ↦
      (⟨p.proj, (fiberSMulCLM F V Complex.I p.proj).toLinearMap p.snd⟩ : TotalSpace F V) :=
    ((contMDiff_fiberSMulCLM F V Complex.I).comp (Bundle.contMDiff_proj V)).clm_bundle_apply
      (v := fun p : TotalSpace F V ↦ p.snd) contMDiff_id
  have him : Complex.imCLM.postcompCompactConvergenceCLM _ T = localOperatorDualCLM
      (ContMDiffSection.mapLinearMap (fun x ↦ (fiberSMulCLM F V Complex.I x).toLinearMap) hI)
      (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq _ _)
      (Complex.reCLM.postcompCompactConvergenceCLM _ T) := by
    ext s
    have hs : mapCLM (fun x ↦ (fiberSMulCLM F V Complex.I x).toLinearMap) hI s = Complex.I • s :=
      BundleTest.ext fun x ↦ by simp
    simp only [localOperatorDualCLM_apply, ← mapCLM_eq_localOperatorCLM, hs,
      ContinuousLinearMap.postcompCompactConvergenceCLM_apply_apply, hT]
    simp
  exact ((isMicrolocallyAt_re_and_im_iff hP).1
    ⟨h, him ▸ h.localOperatorDualCLM_mapLinearMap hI hP⟩).1

end TauCeti.BundleTest

/-! ### Complex-linear extensions of distributional sections -/

namespace TauCeti.BundleDistribution

open BundleTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]

/-- For an invariant notion of microlocal regularity `P`, a nonzero complex multiple `c u` of a
distributional section satisfies `P` at a covector exactly when `u` does. -/
theorem isMicrolocallyAt_constSMulCLM_iff {P : (Ω : Opens E) → 𝓓'(Ω, ℂ) → E → E → Prop}
    (hP : Distribution.IsInvariantMicrolocalRegularity P) {c : ℂ} (hc : c ≠ 0)
    {u : BundleDistribution I M F V} {x : M} {ξ : TangentSpace I x →L[ℝ] ℝ} :
    IsMicrolocallyAt P (constSMulCLM c u) x ξ ↔ IsMicrolocallyAt P u x ξ := by
  rw [constSMulCLM_eq_mapCLM, mapCLM_eq_localOperatorDualCLM]
  exact isMicrolocallyAt_localOperatorDualCLM_mapLinearMap_iff _
    (contMDiff_precompLinearMap (contMDiff_fiberSMulCLM F V c⁻¹))
    (fun x τ ↦ ContinuousLinearMap.ext fun v ↦ by simp [smul_smul, hc]) hP

/-- A nonzero complex multiple of a distributional section has the same wave front set. -/
@[simp]
theorem waveFrontSet_constSMulCLM {c : ℂ} (hc : c ≠ 0) (u : BundleDistribution I M F V) :
    waveFrontSet I (constSMulCLM c u) = waveFrontSet I u := by
  ext p
  simp only [mem_waveFrontSet_iff, isMicrolocallySmoothAt_def, isMicrolocallyAt_constSMulCLM_iff
    Distribution.isInvariantMicrolocalRegularity_isMicrolocallySmoothAt hc]

/-- A complex multiple of a distributional section has no larger wave front set. -/
theorem waveFrontSet_constSMulCLM_subset (c : ℂ) (u : BundleDistribution I M F V) :
    waveFrontSet I (constSMulCLM c u) ⊆ waveFrontSet I u := by
  rw [constSMulCLM_eq_mapCLM]
  exact waveFrontSet_mapCLM_subset _ u

/-- **The wave front set of a distributional section is the symmetrized wave front set of its
complex-linear extension**: `WF(u) = WF(u_ℂ) ∪ -WF(u_ℂ)`. -/
theorem waveFrontSet_eq_waveFrontSet_extendComplexCLM_union (u : BundleDistribution I M F V) :
    waveFrontSet I u = waveFrontSet I (extendComplexCLM u) ∪
      {p | TotalSpace.mk p.proj (-p.snd) ∈ waveFrontSet I (extendComplexCLM u)} := by
  have h := waveFrontSet_re_union_waveFrontSet_im (extendComplexCLM u)
  rw [re_postcomp_extendComplexCLM, im_postcomp_extendComplexCLM,
    waveFrontSet_constSMulCLM (neg_ne_zero.2 Complex.I_ne_zero), union_self] at h
  rw [h]
  exact congrArg _ (ext fun p ↦ mem_waveFrontSet_conj_postcomp_iff)

/-- The wave front set of the complex-linear extension `u_ℂ` lies in that of `u`. -/
theorem waveFrontSet_extendComplexCLM_subset (u : BundleDistribution I M F V) :
    waveFrontSet I (extendComplexCLM u) ⊆ waveFrontSet I u :=
  waveFrontSet_eq_waveFrontSet_extendComplexCLM_union u ▸ subset_union_left

/-- **The wave front hypothesis for pulling back can be tested on `u_ℂ`.** The wave front set of a
distributional section `u` of a complex bundle avoids the normal set of a map `f` exactly when the
wave front set of the complex-linear functional `u_ℂ` does, because the normal set is symmetric
under `ξ ↦ -ξ`. -/
theorem comp_mfderiv_ne_zero_extendComplexCLM_iff {D A X : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [TopologicalSpace A] {J : ModelWithCorners ℝ D A} [TopologicalSpace X]
    [ChartedSpace A X] {u : BundleDistribution I M F V} {f : X → M} :
    (∀ p ∈ waveFrontSet I (extendComplexCLM u), ∀ x, f x = p.proj →
        p.snd ∘L mfderiv J I f x ≠ 0) ↔
      ∀ p ∈ waveFrontSet I u, ∀ x, f x = p.proj → p.snd ∘L mfderiv J I f x ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h p hp ↦
    h p ((waveFrontSet_eq_waveFrontSet_extendComplexCLM_union u).superset (Or.inl hp))⟩
  simpa only [re_postcomp_extendComplexCLM] using BundleTest.comp_mfderiv_ne_zero_re_postcomp h

section

variable [MeasurableSpace E] [BorelSpace E]

/-- A nonzero complex multiple of a distributional section has the same `H^s` wave front set. -/
@[simp]
theorem sobolevWaveFrontSet_constSMulCLM (s : ℝ) {c : ℂ} (hc : c ≠ 0)
    (u : BundleDistribution I M F V) :
    sobolevWaveFrontSet I s (constSMulCLM c u) = sobolevWaveFrontSet I s u := by
  ext p
  simp only [mem_sobolevWaveFrontSet_iff, isMicrolocallySobolevAt_def,
    isMicrolocallyAt_constSMulCLM_iff
      (Distribution.isInvariantMicrolocalRegularity_isMicrolocallySobolevAt s) hc]

/-- The `H^s` wave front set of a distributional section is the symmetrized `H^s` wave front set of
its complex-linear extension: `WF_s(u) = WF_s(u_ℂ) ∪ -WF_s(u_ℂ)`. -/
theorem sobolevWaveFrontSet_eq_sobolevWaveFrontSet_extendComplexCLM_union (s : ℝ)
    (u : BundleDistribution I M F V) :
    sobolevWaveFrontSet I s u = sobolevWaveFrontSet I s (extendComplexCLM u) ∪
      {p | TotalSpace.mk p.proj (-p.snd) ∈ sobolevWaveFrontSet I s (extendComplexCLM u)} := by
  have h := sobolevWaveFrontSet_re_union_sobolevWaveFrontSet_im s (extendComplexCLM u)
  rw [re_postcomp_extendComplexCLM, im_postcomp_extendComplexCLM,
    sobolevWaveFrontSet_constSMulCLM s (neg_ne_zero.2 Complex.I_ne_zero), union_self] at h
  rw [h]
  exact congrArg _ (ext fun p ↦ mem_sobolevWaveFrontSet_conj_postcomp_iff)

/-- A distributional section of a complex bundle and its complex-linear extension have the same
singular support. -/
@[simp]
theorem singularSupport_extendComplexCLM (u : BundleDistribution I M F V) :
    singularSupport I (extendComplexCLM u) = singularSupport I u := by
  rw [← singularSupport_re_union_singularSupport_im, re_postcomp_extendComplexCLM,
    im_postcomp_extendComplexCLM, ← proj_image_waveFrontSet, ← proj_image_waveFrontSet,
    waveFrontSet_constSMulCLM (neg_ne_zero.2 Complex.I_ne_zero), union_self]

end

end TauCeti.BundleDistribution
