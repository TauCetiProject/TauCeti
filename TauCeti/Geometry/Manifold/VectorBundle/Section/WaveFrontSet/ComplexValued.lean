/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.SobolevWaveFrontSet.SingularSupport
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet

/-!
# Wave front sets of complex functionals: conjugation, real and imaginary parts

Let `V → M` be a smooth real vector bundle over a smooth manifold, and let `T` be a complex-valued
continuous real-linear functional on the bundle tests `TauCeti.BundleTest I F V`. Its wave front set
`TauCeti.BundleTest.waveFrontSet` need not be symmetric under `ξ ↦ -ξ`. This file computes what
complex conjugation, and passing to the real and imaginary parts, do to it. Write `conj T`, `Re T`
and `Im T` for the functionals `s ↦ conj (T s)`, `s ↦ Re (T s)` and `s ↦ Im (T s)`, the last two
with real values. Then

`WF(conj T) = -WF(T)`   and   `WF(Re T) ∪ WF(Im T) = WF(T) ∪ WF(conj T)`,

so the wave front sets of the real and imaginary parts together form exactly the symmetrized wave
front set `WF(T) ∪ -WF(T)`, and this union does not determine `WF(T)`. The asymmetry disappears
after projection to `M`: the singular supports of `T` and `conj T` agree, and they are the union of
those of `Re T` and `Im T`. The same holds for the `H^s` wave front sets and `H^s` singular
supports.

## The argument

Conjugation reflects microlocal smoothness and microlocal `H^s` regularity of the components of
`T` in the frequency variable (`TauCeti.BundleTest.isMicrolocallyAt_conj_postcomp_iff`), and the
real and imaginary parts of `T` both satisfy an invariant notion of microlocal regularity at `ξ`
exactly when `T` and `conj T` both do (`TauCeti.BundleTest.isMicrolocallyAt_re_and_im_iff`). The
statements about wave front sets are the
cases of microlocal smoothness and microlocal `H^s` regularity of the corresponding statements about
singular sets (`TauCeti.BundleTest.microlocalSingularSet`). Those about singular supports follow at
the zero covector, where microlocal smoothness is smoothness near the base point.

## Main results

* `TauCeti.BundleTest.waveFrontSet_algebraMap_postcomp`,
  `TauCeti.BundleTest.singularSupport_algebraMap_postcomp`: a real functional has the same wave
  front set and singular support when it is read as a complex one.
* `TauCeti.BundleTest.mem_waveFrontSet_conj_postcomp_iff`: `WF(conj T) = -WF(T)`.
* `TauCeti.BundleTest.comp_mfderiv_ne_zero_conj_postcomp`: the wave front hypothesis for pulling
  back along a map passes from `T` to `conj T`; likewise
  `TauCeti.BundleTest.comp_mfderiv_ne_zero_re_postcomp` and
  `TauCeti.BundleTest.comp_mfderiv_ne_zero_im_postcomp` for `Re T` and `Im T`.
* `TauCeti.BundleTest.waveFrontSet_re_union_waveFrontSet_im`:
  `WF(Re T) ∪ WF(Im T) = WF(T) ∪ WF(conj T)`.
* `TauCeti.BundleTest.singularSupport_conj_postcomp`,
  `TauCeti.BundleTest.singularSupport_re_union_singularSupport_im`: the singular supports.
* `TauCeti.BundleTest.waveFrontSet_re_postcomp_of_waveFrontSet_im_postcomp_eq`,
  `TauCeti.BundleTest.singularSupport_re_postcomp_of_singularSupport_im_postcomp_eq`: if the real
  and imaginary parts have the same wave front set, it is `WF(T) ∪ -WF(T)`, and likewise for the
  singular supports.
* `TauCeti.BundleTest.mem_sobolevWaveFrontSet_conj_postcomp_iff`,
  `TauCeti.BundleTest.sobolevWaveFrontSet_re_union_sobolevWaveFrontSet_im`,
  `TauCeti.BundleTest.sobolevSingularSupport_conj_postcomp`,
  `TauCeti.BundleTest.sobolevSingularSupport_re_union_sobolevSingularSupport_im`,
  `TauCeti.BundleTest.sobolevWaveFrontSet_re_postcomp_of_sobolevWaveFrontSet_im_postcomp_eq`: the
  versions for `H^s` regularity.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §8.1 and §8.2.
-/

public section

noncomputable section

open Set TopologicalSpace Complex Distribution ContinuousLinearMap Bundle
open scoped Manifold ContDiff Distributions CompactConvergenceCLM

namespace TauCeti.BundleTest

variable {E H M F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]
  {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

/-! ### The wave front set -/

/-- The wave front set of `T` does not depend on the field `T` is taken to have values in: it does
not change when `T` is read with values in a larger field `𝕜'`, for instance when a real functional
is read as a complex one. -/
theorem waveFrontSet_algebraMap_postcomp {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
    [NormedAlgebra 𝕜' ℂ] [IsScalarTower ℝ 𝕜' ℂ] [NormedAlgebra 𝕜 𝕜'] [IsScalarTower ℝ 𝕜 𝕜']
    [IsScalarTower 𝕜 𝕜' ℂ]
    (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    waveFrontSet I (((algebraMapCLM 𝕜 𝕜').restrictScalars ℝ).postcompCompactConvergenceCLM _ T) =
      waveFrontSet I T := by
  simp only [waveFrontSet_eq_microlocalSingularSet, microlocalSingularSet_algebraMap_postcomp]

/-- The conjugate of a complex functional `T` is microlocally smooth at `ξ` exactly when `T` is
microlocally smooth at `-ξ`. -/
theorem isMicrolocallySmoothAt_conj_postcomp_iff {T : BundleTest I F V →L_c[ℝ] ℂ} {x : M}
    {ξ : TangentSpace I x →L[ℝ] ℝ} :
    IsMicrolocallySmoothAt (conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ T) x ξ ↔
      IsMicrolocallySmoothAt T x (-ξ) := by
  simp only [isMicrolocallySmoothAt_def]
  exact isMicrolocallyAt_conj_postcomp_iff fun _ _ _ _ ↦
    Distribution.isMicrolocallySmoothAt_conj_iff

/-- **Conjugation reflects the wave front set**: `WF(conj T) = -WF(T)`. -/
theorem mem_waveFrontSet_conj_postcomp_iff {T : BundleTest I F V →L_c[ℝ] ℂ}
    {p : CotangentBundle I M} :
    p ∈ waveFrontSet I (conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ T) ↔
      TotalSpace.mk p.proj (-p.snd) ∈ waveFrontSet I T := by
  simp only [waveFrontSet_eq_microlocalSingularSet]
  exact mem_microlocalSingularSet_conj_postcomp_iff fun _ _ _ _ ↦
    Distribution.isMicrolocallySmoothAt_conj_iff

/-- If the wave front set of a complex functional `T` satisfies the wave front hypothesis for
pulling back along `f`, so does that of its conjugate, the reflected set. -/
theorem comp_mfderiv_ne_zero_conj_postcomp {D A X : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [TopologicalSpace A] {J : ModelWithCorners ℝ D A} [TopologicalSpace X]
    [ChartedSpace A X] {T : BundleTest I F V →L_c[ℝ] ℂ} {f : X → M}
    (hT : ∀ p ∈ waveFrontSet I T, ∀ x, f x = p.proj → p.snd ∘L mfderiv J I f x ≠ 0) :
    ∀ p ∈ waveFrontSet I (conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ T),
      ∀ x, f x = p.proj → p.snd ∘L mfderiv J I f x ≠ 0 := fun _ hp x hx h0 ↦
  hT _ (mem_waveFrontSet_conj_postcomp_iff.1 hp) x hx <|
    (ContinuousLinearMap.neg_comp _ _).trans (neg_eq_zero.2 h0)

/-- **The wave front sets of the real and imaginary parts** of a complex functional `T` together
form the symmetrized wave front set of `T`: `WF(Re T) ∪ WF(Im T) = WF(T) ∪ WF(conj T)`, and
`WF(conj T) = -WF(T)` by `TauCeti.BundleTest.mem_waveFrontSet_conj_postcomp_iff`. -/
theorem waveFrontSet_re_union_waveFrontSet_im (T : BundleTest I F V →L_c[ℝ] ℂ) :
    waveFrontSet I (reCLM.postcompCompactConvergenceCLM _ T) ∪
        waveFrontSet I (imCLM.postcompCompactConvergenceCLM _ T) =
      waveFrontSet I T ∪
        waveFrontSet I (conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ T) := by
  simp only [waveFrontSet_eq_microlocalSingularSet]
  exact microlocalSingularSet_re_union_microlocalSingularSet_im
    isInvariantMicrolocalRegularity_isMicrolocallySmoothAt T

/-- If the real and imaginary parts of a complex functional `T` have the same wave front set, it is
the symmetrized wave front set of `T`: `WF(Re T) = WF(T) ∪ -WF(T)`. This applies to the
complex-linear extension of a real functional, whose imaginary part is a multiple of its real
part. -/
theorem waveFrontSet_re_postcomp_of_waveFrontSet_im_postcomp_eq {T : BundleTest I F V →L_c[ℝ] ℂ}
    (h : waveFrontSet I (imCLM.postcompCompactConvergenceCLM _ T) =
      waveFrontSet I (reCLM.postcompCompactConvergenceCLM _ T)) :
    waveFrontSet I (reCLM.postcompCompactConvergenceCLM _ T) =
      waveFrontSet I T ∪ {p | TotalSpace.mk p.proj (-p.snd) ∈ waveFrontSet I T} := by
  have hT := waveFrontSet_re_union_waveFrontSet_im T
  rw [h, union_self] at hT
  rw [hT]
  exact congrArg _ (Set.ext fun p ↦ mem_waveFrontSet_conj_postcomp_iff)

/-- If the wave front set of a complex functional `T` satisfies the wave front hypothesis for
pulling back along `f`, then so does that of its real part. -/
theorem comp_mfderiv_ne_zero_re_postcomp {D A X : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [TopologicalSpace A] {J : ModelWithCorners ℝ D A} [TopologicalSpace X]
    [ChartedSpace A X] {T : BundleTest I F V →L_c[ℝ] ℂ} {f : X → M}
    (hT : ∀ p ∈ waveFrontSet I T, ∀ x, f x = p.proj → p.snd ∘L mfderiv J I f x ≠ 0) :
    ∀ p ∈ waveFrontSet I (reCLM.postcompCompactConvergenceCLM _ T),
      ∀ x, f x = p.proj → p.snd ∘L mfderiv J I f x ≠ 0 := fun p hp ↦
  ((waveFrontSet_re_union_waveFrontSet_im T).subset (Or.inl hp)).elim (hT p)
    (comp_mfderiv_ne_zero_conj_postcomp hT p)

/-- If the wave front set of a complex functional `T` satisfies the wave front hypothesis for
pulling back along `f`, then so does that of its imaginary part. -/
theorem comp_mfderiv_ne_zero_im_postcomp {D A X : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [TopologicalSpace A] {J : ModelWithCorners ℝ D A} [TopologicalSpace X]
    [ChartedSpace A X] {T : BundleTest I F V →L_c[ℝ] ℂ} {f : X → M}
    (hT : ∀ p ∈ waveFrontSet I T, ∀ x, f x = p.proj → p.snd ∘L mfderiv J I f x ≠ 0) :
    ∀ p ∈ waveFrontSet I (imCLM.postcompCompactConvergenceCLM _ T),
      ∀ x, f x = p.proj → p.snd ∘L mfderiv J I f x ≠ 0 := fun p hp ↦
  ((waveFrontSet_re_union_waveFrontSet_im T).subset (Or.inr hp)).elim (hT p)
    (comp_mfderiv_ne_zero_conj_postcomp hT p)

/-! ### The `H^s` wave front set -/

variable [MeasurableSpace E] [BorelSpace E]

/-- The `H^s` wave front set of `T` does not depend on the field `T` is taken to have values in. -/
theorem sobolevWaveFrontSet_algebraMap_postcomp (s : ℝ) (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    sobolevWaveFrontSet I s
        (((algebraMapCLM 𝕜 ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _ T) =
      sobolevWaveFrontSet I s T := by
  simp only [sobolevWaveFrontSet_eq_microlocalSingularSet,
    microlocalSingularSet_algebraMap_postcomp]

/-- The conjugate of a complex functional `T` is microlocally `H^s` at `ξ` exactly when `T` is
microlocally `H^s` at `-ξ`. -/
theorem isMicrolocallySobolevAt_conj_postcomp_iff {s : ℝ} {T : BundleTest I F V →L_c[ℝ] ℂ} {x : M}
    {ξ : TangentSpace I x →L[ℝ] ℝ} :
    IsMicrolocallySobolevAt s
        (conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ T) x ξ ↔
      IsMicrolocallySobolevAt s T x (-ξ) := by
  simp only [isMicrolocallySobolevAt_def]
  exact isMicrolocallyAt_conj_postcomp_iff fun _ _ _ _ ↦
    Distribution.isMicrolocallySobolevAt_conj_iff

/-- Conjugation reflects the `H^s` wave front set: `WF^s(conj T) = -WF^s(T)`. -/
theorem mem_sobolevWaveFrontSet_conj_postcomp_iff {s : ℝ} {T : BundleTest I F V →L_c[ℝ] ℂ}
    {p : CotangentBundle I M} :
    p ∈ sobolevWaveFrontSet I s
        (conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ T) ↔
      TotalSpace.mk p.proj (-p.snd) ∈ sobolevWaveFrontSet I s T := by
  simp only [sobolevWaveFrontSet_eq_microlocalSingularSet]
  exact mem_microlocalSingularSet_conj_postcomp_iff fun _ _ _ _ ↦
    Distribution.isMicrolocallySobolevAt_conj_iff

/-- The `H^s` wave front sets of the real and imaginary parts of a complex functional `T` together
form the symmetrized `H^s` wave front set of `T`. -/
theorem sobolevWaveFrontSet_re_union_sobolevWaveFrontSet_im (s : ℝ)
    (T : BundleTest I F V →L_c[ℝ] ℂ) :
    sobolevWaveFrontSet I s (reCLM.postcompCompactConvergenceCLM _ T) ∪
        sobolevWaveFrontSet I s (imCLM.postcompCompactConvergenceCLM _ T) =
      sobolevWaveFrontSet I s T ∪
        sobolevWaveFrontSet I s
          (conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ T) := by
  simp only [sobolevWaveFrontSet_eq_microlocalSingularSet]
  exact microlocalSingularSet_re_union_microlocalSingularSet_im
    (isInvariantMicrolocalRegularity_isMicrolocallySobolevAt s) T

/-- If the real and imaginary parts of a complex functional `T` have the same `H^s` wave front set,
it is the symmetrized `H^s` wave front set of `T`: `WF_s(Re T) = WF_s(T) ∪ -WF_s(T)`. -/
theorem sobolevWaveFrontSet_re_postcomp_of_sobolevWaveFrontSet_im_postcomp_eq (s : ℝ)
    {T : BundleTest I F V →L_c[ℝ] ℂ}
    (h : sobolevWaveFrontSet I s (imCLM.postcompCompactConvergenceCLM _ T) =
      sobolevWaveFrontSet I s (reCLM.postcompCompactConvergenceCLM _ T)) :
    sobolevWaveFrontSet I s (reCLM.postcompCompactConvergenceCLM _ T) =
      sobolevWaveFrontSet I s T ∪
        {p | TotalSpace.mk p.proj (-p.snd) ∈ sobolevWaveFrontSet I s T} := by
  have hT := sobolevWaveFrontSet_re_union_sobolevWaveFrontSet_im s T
  rw [h, union_self] at hT
  rw [hT]
  exact congrArg _ (Set.ext fun p ↦ mem_sobolevWaveFrontSet_conj_postcomp_iff)

/-! ### Singular supports -/

/-- The `H^s` singular support of `T` does not depend on the field `T` is taken to have values
in. -/
theorem sobolevSingularSupport_algebraMap_postcomp (s : ℝ) (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    sobolevSingularSupport I s
        (((algebraMapCLM 𝕜 ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _ T) =
      sobolevSingularSupport I s T := by
  ext x
  simp only [mem_sobolevSingularSupport_iff, isLocallySobolevAt_algebraMap_postcomp_iff]

/-- The singular support of `T` does not depend on the field `T` is taken to have values in. -/
theorem singularSupport_algebraMap_postcomp (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    singularSupport I (((algebraMapCLM 𝕜 ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _ T) =
      singularSupport I T := by
  ext x
  simp only [mem_singularSupport_iff, Bundle.Trivialization.chartComponent_algebraMap_postcomp]

/-- The conjugate of a complex functional has the same `H^s` singular support. -/
theorem sobolevSingularSupport_conj_postcomp (s : ℝ) (T : BundleTest I F V →L_c[ℝ] ℂ) :
    sobolevSingularSupport I s
        (conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ T) =
      sobolevSingularSupport I s T := by
  ext x
  simp only [mem_sobolevSingularSupport_iff, isLocallySobolevAt_conj_postcomp_iff]

/-- The `H^s` singular support of a complex functional is the union of those of its real and
imaginary parts. -/
theorem sobolevSingularSupport_re_union_sobolevSingularSupport_im (s : ℝ)
    (T : BundleTest I F V →L_c[ℝ] ℂ) :
    sobolevSingularSupport I s (reCLM.postcompCompactConvergenceCLM _ T) ∪
        sobolevSingularSupport I s (imCLM.postcompCompactConvergenceCLM _ T) =
      sobolevSingularSupport I s T := by
  -- At the zero covector, microlocal `H^s` regularity is `H^s` regularity near the point.
  ext x
  have h := isMicrolocallyAt_re_and_im_iff (T := T) (x := x) (ξ := 0)
    (isInvariantMicrolocalRegularity_isMicrolocallySobolevAt s)
  simp only [← isMicrolocallySobolevAt_def, isMicrolocallySobolevAt_zero_covector_iff,
    isLocallySobolevAt_conj_postcomp_iff, and_self] at h
  simp only [mem_union, mem_sobolevSingularSupport_iff, ← h]
  tauto

/-- The conjugate of a complex functional has the same singular support. -/
theorem singularSupport_conj_postcomp (T : BundleTest I F V →L_c[ℝ] ℂ) :
    singularSupport I (conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ T) =
      singularSupport I T := by
  ext x
  simp only [mem_singularSupport_iff, Bundle.Trivialization.chartComponent_conj_postcomp,
    Distribution.singularSupport_conj]

/-- **The singular support of a complex functional** is the union of those of its real and
imaginary parts. -/
theorem singularSupport_re_union_singularSupport_im (T : BundleTest I F V →L_c[ℝ] ℂ) :
    singularSupport I (reCLM.postcompCompactConvergenceCLM _ T) ∪
        singularSupport I (imCLM.postcompCompactConvergenceCLM _ T) =
      singularSupport I T := by
  -- At the zero covector, microlocal smoothness is smoothness near the point.
  ext x
  have h := isMicrolocallyAt_re_and_im_iff (T := T) (x := x) (ξ := 0)
    isInvariantMicrolocalRegularity_isMicrolocallySmoothAt
  simp only [← isMicrolocallySmoothAt_def, isMicrolocallySmoothAt_zero_iff_notMem_singularSupport,
    singularSupport_conj_postcomp, and_self] at h
  simp only [mem_union]
  tauto

/-- If the real and imaginary parts of a complex functional `T` have the same singular support, it
is the singular support of `T`. -/
theorem singularSupport_re_postcomp_of_singularSupport_im_postcomp_eq
    {T : BundleTest I F V →L_c[ℝ] ℂ}
    (h : singularSupport I (imCLM.postcompCompactConvergenceCLM _ T) =
      singularSupport I (reCLM.postcompCompactConvergenceCLM _ T)) :
    singularSupport I (reCLM.postcompCompactConvergenceCLM _ T) = singularSupport I T := by
  rw [← singularSupport_re_union_singularSupport_im, h, union_self]

end TauCeti.BundleTest
