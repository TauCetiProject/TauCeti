/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.SobolevWaveFrontSet.SingularSupport
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet
import TauCeti.Topology.Algebra.Module.Spaces.CompactConvergenceCLM

/-!
# Wave front sets of complex functionals: conjugation, real and imaginary parts

Let `V → M` be a smooth real vector bundle over a smooth manifold, and let `T` be a complex-valued
continuous real-linear functional on the bundle tests `TauCeti.BundleTest I F V`. Its wave front set
`TauCeti.BundleTest.waveFrontSet` need not be symmetric under `ξ ↦ -ξ`. This file computes what
complex conjugation, and passing to the real and imaginary parts, do to it. Write `conj T`, `Re T`
and `Im T` for the functionals `s ↦ conj (T s)`, `s ↦ Re (T s)` and `s ↦ Im (T s)`, the last two
with real values. Then

`WF(conj T) = -WF(T)`   and   `WF(Re T) ∪ WF(Im T) = WF(T) ∪ WF(conj T)`,

so the real and imaginary parts together see exactly the symmetrized wave front set `WF(T) ∪ -WF(T)`
and do not determine `WF(T)`. On a manifold without boundary the asymmetry disappears after
projection to `M`: the singular supports of `T` and `conj T` agree, and they are the union of those
of `Re T` and `Im T`. The same holds for the `H^s` wave front sets and `H^s` singular supports.

## The argument

Conjugation reflects microlocal smoothness and microlocal `H^s` regularity of the components of
`T` in the frequency variable (`TauCeti.BundleTest.isMicrolocallyAt_conj_postcomp_iff`). Since
`Re T = (T + conj T) / 2` and `Im T = i (conj T - T) / 2`, both parts are regular where `T` and
`conj T` are. Conversely `T = Re T + i Im T`, and `conj T = Re T - i Im T`. This works for every
invariant notion of microlocal regularity that conjugation reflects
(`TauCeti.BundleTest.isMicrolocallyAt_re_and_im_iff`).

## Main results

* `TauCeti.BundleTest.isMicrolocallyAt_re_and_im_iff`: `Re T` and `Im T` satisfy a notion of
  microlocal regularity at `ξ` exactly when `T` satisfies it at `ξ` and at `-ξ`.
* `TauCeti.BundleTest.waveFrontSet_algebraMap_postcomp`,
  `TauCeti.BundleTest.singularSupport_algebraMap_postcomp`: a real functional has the same wave
  front set and singular support when it is read as a complex one.
* `TauCeti.BundleTest.mem_waveFrontSet_conj_postcomp_iff`: `WF(conj T) = -WF(T)`.
* `TauCeti.BundleTest.waveFrontSet_re_union_waveFrontSet_im`:
  `WF(Re T) ∪ WF(Im T) = WF(T) ∪ WF(conj T)`.
* `TauCeti.BundleTest.singularSupport_conj_postcomp`,
  `TauCeti.BundleTest.singularSupport_re_union_singularSupport_im`: the singular supports.
* `TauCeti.BundleTest.mem_sobolevWaveFrontSet_conj_postcomp_iff`,
  `TauCeti.BundleTest.sobolevWaveFrontSet_re_union_sobolevWaveFrontSet_im`,
  `TauCeti.BundleTest.sobolevSingularSupport_conj_postcomp`,
  `TauCeti.BundleTest.sobolevSingularSupport_re_union_sobolevSingularSupport_im`: the versions for
  `H^s` regularity.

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

/-! ### Real and imaginary parts and invariant notions of microlocal regularity -/

section Generic

variable {P : (Ω : Opens E) → 𝓓'(Ω, ℂ) → E → E → Prop} {T : BundleTest I F V →L_c[ℝ] ℂ}
  {x : M} {ξ : TangentSpace I x →L[ℝ] ℝ}

/-- **Real and imaginary parts.** Let `P` be an invariant notion of microlocal regularity which
complex conjugation reflects in the frequency variable. The real and the imaginary part of a complex
functional `T` on bundle tests both satisfy `P` at `ξ` exactly when `T` satisfies `P` at `ξ` and at
`-ξ`. -/
theorem isMicrolocallyAt_re_and_im_iff (hP : IsInvariantMicrolocalRegularity P)
    (hconj : ∀ (Ω : Opens E) (S : 𝓓'(Ω, ℂ)) (y η : E),
      P Ω (mapCLM conjCLE.toContinuousLinearMap S) y η ↔ P Ω S y (-η)) :
    IsMicrolocallyAt P (reCLM.postcompCompactConvergenceCLM _ T) x ξ ∧
        IsMicrolocallyAt P (imCLM.postcompCompactConvergenceCLM _ T) x ξ ↔
      IsMicrolocallyAt P T x ξ ∧ IsMicrolocallyAt P T x (-ξ) := by
  -- Read the two parts as complex functionals `R` and `J`, and write `Tc` for the conjugate of `T`.
  rw [← isMicrolocallyAt_conj_postcomp_iff hconj,
    ← isMicrolocallyAt_algebraMap_postcomp_iff (T := reCLM.postcompCompactConvergenceCLM _ T),
    ← isMicrolocallyAt_algebraMap_postcomp_iff (T := imCLM.postcompCompactConvergenceCLM _ T)]
  set Tc := conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM (BundleTest I F V) T
    with hTc
  set R := ((algebraMapCLM ℝ ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _
    (reCLM.postcompCompactConvergenceCLM (BundleTest I F V) T) with hR
  set J := ((algebraMapCLM ℝ ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _
    (imCLM.postcompCompactConvergenceCLM (BundleTest I F V) T) with hJ
  have hRs (s : BundleTest I F V) : R s = ((T s).re : ℂ) := by
    simp only [hR, postcompCompactConvergenceCLM_apply_apply]
    rfl
  have hJs (s : BundleTest I F V) : J s = ((T s).im : ℂ) := by
    simp only [hJ, postcompCompactConvergenceCLM_apply_apply]
    rfl
  have hTs (s : BundleTest I F V) : Tc s = (starRingEnd ℂ) (T s) := by
    simp only [hTc, postcompCompactConvergenceCLM_apply_apply]
    rfl
  constructor
  · rintro ⟨h, h'⟩
    have hT : T = R + Complex.I • J := by
      ext s
      simp [hRs, hJs, mul_comm Complex.I, re_add_im]
    have hT' : Tc = R + (-Complex.I) • J := by
      ext s
      apply Complex.ext <;> simp [hRs, hJs, hTs]
    rw [hT', hT]
    exact ⟨h.add hP (h'.smul hP _), h.add hP (h'.smul hP _)⟩
  · rintro ⟨h, h'⟩
    have hR' : R = (2⁻¹ : ℂ) • (T + Tc) := by
      ext s
      simp [hRs, hTs, re_eq_add_conj, div_eq_inv_mul, mul_add]
    have hJ' : J = (-Complex.I / 2) • (T + (-1 : ℂ) • Tc) := by
      ext s
      apply Complex.ext <;> simp [hJs, hTs]
      ring
    rw [hR', hJ']
    exact ⟨(h.add hP h').smul hP _, (h.add hP (h'.smul hP _)).smul hP _⟩

/-- For an invariant notion of microlocal regularity `P` which complex conjugation reflects in the
frequency variable, the singular sets of the real and imaginary parts of a complex functional `T`
together form those of `T` and of its conjugate. -/
theorem microlocalSingularSet_re_union_microlocalSingularSet_im
    (hP : IsInvariantMicrolocalRegularity P)
    (hconj : ∀ (Ω : Opens E) (S : 𝓓'(Ω, ℂ)) (y η : E),
      P Ω (mapCLM conjCLE.toContinuousLinearMap S) y η ↔ P Ω S y (-η))
    (T : BundleTest I F V →L_c[ℝ] ℂ) :
    microlocalSingularSet I P (reCLM.postcompCompactConvergenceCLM _ T) ∪
        microlocalSingularSet I P (imCLM.postcompCompactConvergenceCLM _ T) =
      microlocalSingularSet I P T ∪ microlocalSingularSet I P
        (conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ T) := by
  ext p
  have h := isMicrolocallyAt_re_and_im_iff (T := T) (ξ := p.snd) hP hconj
  simp only [mem_union, mem_microlocalSingularSet_iff, isMicrolocallyAt_conj_postcomp_iff hconj]
  tauto

end Generic

/-! ### The wave front set -/

/-- The wave front set of `T` does not depend on the field `T` is taken to have values in: a real
functional has the same wave front set when it is read as a complex one. -/
theorem waveFrontSet_algebraMap_postcomp (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    waveFrontSet I (((algebraMapCLM 𝕜 ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _ T) =
      waveFrontSet I T := by
  ext p
  simp only [mem_waveFrontSet_iff, isMicrolocallySmoothAt_def,
    isMicrolocallyAt_algebraMap_postcomp_iff]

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
  rw [mem_waveFrontSet_iff, mem_waveFrontSet_iff, isMicrolocallySmoothAt_conj_postcomp_iff,
    neg_ne_zero]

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
    isInvariantMicrolocalRegularity_isMicrolocallySmoothAt
    (fun _ _ _ _ ↦ Distribution.isMicrolocallySmoothAt_conj_iff) T

/-! ### The `H^s` wave front set -/

variable [MeasurableSpace E] [BorelSpace E]

/-- The `H^s` wave front set of `T` does not depend on the field `T` is taken to have values in. -/
theorem sobolevWaveFrontSet_algebraMap_postcomp (s : ℝ) (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    sobolevWaveFrontSet I s
        (((algebraMapCLM 𝕜 ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _ T) =
      sobolevWaveFrontSet I s T := by
  ext p
  simp only [mem_sobolevWaveFrontSet_iff, isMicrolocallySobolevAt_def,
    isMicrolocallyAt_algebraMap_postcomp_iff]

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
  rw [mem_sobolevWaveFrontSet_iff, mem_sobolevWaveFrontSet_iff,
    isMicrolocallySobolevAt_conj_postcomp_iff, neg_ne_zero]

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
    (isInvariantMicrolocalRegularity_isMicrolocallySobolevAt s)
    (fun _ _ _ _ ↦ Distribution.isMicrolocallySobolevAt_conj_iff) T

/-! ### Singular supports -/

/-- The `H^s` singular support of `T` does not depend on the field `T` is taken to have values
in. -/
theorem sobolevSingularSupport_algebraMap_postcomp (s : ℝ) (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    sobolevSingularSupport I s
        (((algebraMapCLM 𝕜 ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _ T) =
      sobolevSingularSupport I s T := by
  ext x
  simp only [mem_sobolevSingularSupport_iff, isLocallySobolevAt_def, isLocallyAt_def,
    Bundle.Trivialization.chartComponent_algebraMap_postcomp]

/-- The singular support of `T` does not depend on the field `T` is taken to have values in. -/
theorem singularSupport_algebraMap_postcomp (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    singularSupport I (((algebraMapCLM 𝕜 ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _ T) =
      singularSupport I T := by
  ext x
  simp only [mem_singularSupport_iff, Bundle.Trivialization.chartComponent_algebraMap_postcomp]

section Boundaryless

variable [I.Boundaryless]

/-- On a manifold without boundary, the conjugate of a complex functional has the same `H^s`
singular support. -/
theorem sobolevSingularSupport_conj_postcomp (s : ℝ) (T : BundleTest I F V →L_c[ℝ] ℂ) :
    sobolevSingularSupport I s
        (conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ T) =
      sobolevSingularSupport I s T := by
  simp only [← proj_image_sobolevWaveFrontSet]
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, mem_sobolevWaveFrontSet_conj_postcomp_iff.1 hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨TotalSpace.mk p.proj (-p.snd),
      mem_sobolevWaveFrontSet_conj_postcomp_iff.2 (by simpa using hp), rfl⟩

/-- On a manifold without boundary, the `H^s` singular support of a complex functional is the union
of those of its real and imaginary parts. -/
theorem sobolevSingularSupport_re_union_sobolevSingularSupport_im (s : ℝ)
    (T : BundleTest I F V →L_c[ℝ] ℂ) :
    sobolevSingularSupport I s (reCLM.postcompCompactConvergenceCLM _ T) ∪
        sobolevSingularSupport I s (imCLM.postcompCompactConvergenceCLM _ T) =
      sobolevSingularSupport I s T := by
  simp only [← proj_image_sobolevWaveFrontSet, ← image_union]
  rw [sobolevWaveFrontSet_re_union_sobolevWaveFrontSet_im, image_union,
    proj_image_sobolevWaveFrontSet, proj_image_sobolevWaveFrontSet,
    sobolevSingularSupport_conj_postcomp, union_self]

/-- On a manifold without boundary, the conjugate of a complex functional has the same singular
support. -/
theorem singularSupport_conj_postcomp (T : BundleTest I F V →L_c[ℝ] ℂ) :
    singularSupport I (conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ T) =
      singularSupport I T := by
  simp only [singularSupport_eq_closure_iUnion_sobolevSingularSupport,
    sobolevSingularSupport_conj_postcomp]

/-- **The singular support of a complex functional** on a manifold without boundary is the union of
those of its real and imaginary parts. -/
theorem singularSupport_re_union_singularSupport_im (T : BundleTest I F V →L_c[ℝ] ℂ) :
    singularSupport I (reCLM.postcompCompactConvergenceCLM _ T) ∪
        singularSupport I (imCLM.postcompCompactConvergenceCLM _ T) =
      singularSupport I T := by
  simp only [← proj_image_waveFrontSet, ← image_union]
  rw [waveFrontSet_re_union_waveFrontSet_im, image_union, proj_image_waveFrontSet,
    proj_image_waveFrontSet, singularSupport_conj_postcomp, union_self]

end Boundaryless

end TauCeti.BundleTest
