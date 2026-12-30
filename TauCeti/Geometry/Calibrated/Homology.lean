/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Calibrated.Kahler
public import TauCeti.Geometry.Manifold.SmoothSingular.FundamentalClass

/-!
# Volume minimization in an integral homology class

Let `φ` be a calibration of degree `k ≥ 1` on a Riemannian manifold `M`, and let `f : N → M` be an
immersion of a compact oriented `k`-manifold calibrated by `φ`. This file proves the fundamental
theorem of calibrations in its homological form: `f` has the least volume among all immersions
`f' : N' → M` of compact oriented `k`-manifolds in the same integral homology class, that is, with
`f_*[N] = f'_*[N']` in `Hₖ(M; ℤ)`. The competitor has the same volume exactly when `φ` calibrates it
too. In particular `f` minimizes volume in its homotopy class.

The hypothesis on homology classes implies that `f` and `f'` have the same integrals of all smooth
closed `k`-forms
(`TauCeti.integralTopForm_mpullback_eq_of_singularHomologyMap_intFundamentalClass_eq`), which is
the hypothesis of `TauCeti.immersionVolume_le_of_isCalibratedImmersion`. It is stronger than that
hypothesis, which only sees the homology classes with real coefficients. The sources `N` and `N'`
are closed manifolds which need not be connected or diffeomorphic. The degree is positive because
the fundamental class of a smooth orientation used here,
`TauCeti.Manifold.Orientation.toHomologicalOrientation`, is defined in positive dimension.

For a Kähler metric, the calibrations `ω ^ r / r!` give Wirtinger's theorem: a compact complex
manifold holomorphically immersed in a Kähler manifold minimizes volume in its homology class.

## Main results

* `TauCeti.immersionVolume_le_of_isCalibratedImmersion_of_singularHomologyMap_eq`,
  `TauCeti.immersionVolume_eq_iff_isCalibratedImmersion_of_singularHomologyMap_eq`: calibrated
  immersions minimize volume in their integral homology class, and the equality case.
* `TauCeti.immersionVolume_le_of_isCalibratedImmersion_of_homotopic`: calibrated immersions
  minimize volume in their homotopy class.
* `TauCeti.immersionVolume_le_of_isKahlerMetric_of_singularHomologyMap_eq`,
  `TauCeti.immersionVolume_eq_iff_of_isKahlerMetric_of_singularHomologyMap_eq`: holomorphic
  immersions into Kähler manifolds minimize volume in their integral homology class, and the
  equality case.

## References

* R. Harvey and H. B. Lawson, *Calibrated geometries*, Acta Math. **148** (1982), 47–157,
  Theorem II.4.2.
* R. C. McLean, *Deformations of calibrated submanifolds*, Comm. Anal. Geom. **6** (1998), 705–747,
  Section 1.
-/

public section

noncomputable section

open Bundle Manifold Module
open scoped Bundle ContDiff Manifold

namespace TauCeti

section Calibration

variable {E H : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E' H' N : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [ChartedSpace E' N] [IsManifold I' ∞ N] [T2Space N]
  [CompactSpace N]
  {n : ℕ} {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {φ : RoughForm I M ℝ (n + 1)}

section Homology

variable {E'' H'' N' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} [I''.Boundaryless]
  [TopologicalSpace N'] [ChartedSpace H'' N'] [ChartedSpace E'' N'] [IsManifold I'' ∞ N']
  [T2Space N'] [CompactSpace N']

/-- **Calibrated immersions minimize volume in their integral homology class.** Let `φ` be a
calibration of positive degree and `f : N → M` an immersion of a compact oriented manifold without
boundary calibrated by `φ`. Then the volume of `f` is at most that of every immersion `f' : N' → M`
of a compact oriented manifold without boundary with `f_*[N] = f'_*[N']` in the integral homology
of `M`. -/
theorem immersionVolume_le_of_isCalibratedImmersion_of_singularHomologyMap_eq
    (hφ : IsCalibration g φ) (hE' : finrank ℝ E' = n + 1) (hE'' : finrank ℝ E'' = n + 1)
    {f : N → M} (hf : ContMDiff I' I ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin (n + 1))) (hcal : IsCalibratedImmersion g φ f hf hinj o)
    {f' : N' → M} (hf' : ContMDiff I'' I ∞ f')
    (hinj' : ∀ x, Function.Injective (mfderiv I'' I f' x))
    (o' : Manifold.Orientation I'' N' (Fin (n + 1)))
    (hhom : ContinuousMap.singularHomologyMap ℤ (n + 1) ⟨f, hf.continuous⟩
        ((o.toHomologicalOrientation hE').intFundamentalClass hE') =
      ContinuousMap.singularHomologyMap ℤ (n + 1) ⟨f', hf'.continuous⟩
        ((o'.toHomologicalOrientation hE'').intFundamentalClass hE'')) :
    immersionVolume g f (hf.of_le (by simp)) hinj o ≤
      immersionVolume g f' (hf'.of_le (by simp)) hinj' o' :=
  immersionVolume_le_of_isCalibratedImmersion g φ hφ f hf hinj o hcal f' hf' hinj' o'
    fun _ hη hdη ↦ integralTopForm_mpullback_eq_of_singularHomologyMap_intFundamentalClass_eq
      hE' hE'' o o' hf hf' hhom hη hdη

/-- **Equality case of volume minimization in an integral homology class.** Under the hypotheses of
`TauCeti.immersionVolume_le_of_isCalibratedImmersion_of_singularHomologyMap_eq`, the competitor
`f'` has the same volume as the calibrated immersion `f` exactly when it is calibrated by `φ`, with
its orientation `o'`. -/
theorem immersionVolume_eq_iff_isCalibratedImmersion_of_singularHomologyMap_eq
    (hφ : IsCalibration g φ) (hE' : finrank ℝ E' = n + 1) (hE'' : finrank ℝ E'' = n + 1)
    {f : N → M} (hf : ContMDiff I' I ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin (n + 1))) (hcal : IsCalibratedImmersion g φ f hf hinj o)
    {f' : N' → M} (hf' : ContMDiff I'' I ∞ f')
    (hinj' : ∀ x, Function.Injective (mfderiv I'' I f' x))
    (o' : Manifold.Orientation I'' N' (Fin (n + 1)))
    (hhom : ContinuousMap.singularHomologyMap ℤ (n + 1) ⟨f, hf.continuous⟩
        ((o.toHomologicalOrientation hE').intFundamentalClass hE') =
      ContinuousMap.singularHomologyMap ℤ (n + 1) ⟨f', hf'.continuous⟩
        ((o'.toHomologicalOrientation hE'').intFundamentalClass hE'')) :
    immersionVolume g f (hf.of_le (by simp)) hinj o =
        immersionVolume g f' (hf'.of_le (by simp)) hinj' o' ↔
      IsCalibratedImmersion g φ f' hf' hinj' o' :=
  immersionVolume_eq_iff_isCalibratedImmersion g φ hφ f hf hinj o hcal f' hf' hinj' o'
    fun _ hη hdη ↦ integralTopForm_mpullback_eq_of_singularHomologyMap_intFundamentalClass_eq
      hE' hE'' o o' hf hf' hhom hη hdη

/-- Homologous smooth maps have the same integrals of closed forms, for orientations in a degree
`k` which is only propositionally a successor. -/
private theorem integralTopForm_mpullback_eq_of_singularHomologyMap_reindex_eq {k : ℕ}
    (hk : k = n + 1) (hE' : finrank ℝ E' = n + 1) (hE'' : finrank ℝ E'' = n + 1)
    (o : Manifold.Orientation I' N (Fin k)) (o' : Manifold.Orientation I'' N' (Fin k))
    {f : N → M} (hf : ContMDiff I' I ∞ f) {f' : N' → M} (hf' : ContMDiff I'' I ∞ f')
    (hhom : ContinuousMap.singularHomologyMap ℤ (n + 1) ⟨f, hf.continuous⟩
        (((o.reindex (finCongr hk)).toHomologicalOrientation hE').intFundamentalClass hE') =
      ContinuousMap.singularHomologyMap ℤ (n + 1) ⟨f', hf'.continuous⟩
        (((o'.reindex (finCongr hk)).toHomologicalOrientation hE'').intFundamentalClass hE''))
    {η : RoughForm I M ℝ k} (hη : IsSmoothForm I ∞ η) (hdη : mextDeriv η = 0) :
    integralTopForm o (mpullback I' I f η) = integralTopForm o' (mpullback I'' I f' η) := by
  subst hk
  exact integralTopForm_mpullback_eq_of_singularHomologyMap_intFundamentalClass_eq hE' hE'' o o'
    hf hf' (by simpa using hhom) hη hdη

end Homology

/-- **Calibrated immersions minimize volume in their homotopy class.** An immersion `f : N → M` of a
compact oriented manifold of positive dimension without boundary, calibrated by some `φ`, has volume
at most that of every immersion `f' : N → M` homotopic to it through continuous maps. -/
theorem immersionVolume_le_of_isCalibratedImmersion_of_homotopic
    (hφ : IsCalibration g φ) {f : N → M} (hf : ContMDiff I' I ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin (n + 1))) (hcal : IsCalibratedImmersion g φ f hf hinj o)
    {f' : N → M} (hf' : ContMDiff I' I ∞ f')
    (hinj' : ∀ x, Function.Injective (mfderiv I' I f' x))
    (hhom : ContinuousMap.Homotopic (⟨f, hf.continuous⟩ : C(N, M)) ⟨f', hf'.continuous⟩) :
    immersionVolume g f (hf.of_le (by simp)) hinj o ≤
      immersionVolume g f' (hf'.of_le (by simp)) hinj' o := by
  have hE' : finrank ℝ E' = n + 1 := by simpa using o.card_eq.symm
  exact immersionVolume_le_of_isCalibratedImmersion_of_singularHomologyMap_eq hφ hE' hE' hf hinj o
    hcal hf' hinj' o
    (LinearMap.congr_fun (ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ (n + 1) hhom) _)

end Calibration

section Kahler

open scoped ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {F N : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N] [T2Space N] [CompactSpace N]
  {E'' H'' N' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} [I''.Boundaryless]
  [TopologicalSpace N'] [ChartedSpace H'' N'] [ChartedSpace E'' N'] [IsManifold I'' ∞ N']
  [T2Space N'] [CompactSpace N'] {n : ℕ}

/-- **Holomorphic immersions into Kähler manifolds minimize volume in their integral homology
class.** Let `f : N → M` be a holomorphic immersion of a compact complex manifold of positive
dimension `r`, with its canonical orientation, into a Kähler manifold. Then the volume of `f` is at
most that of every immersion `f' : N' → M` of a compact oriented manifold without boundary with
`f_*[N] = f'_*[N']` in `H₂ᵣ(M; ℤ)`. The orientations are reindexed along `2 r = n + 1`, the form of
a positive dimension in `TauCeti.Manifold.Orientation.toHomologicalOrientation`. -/
theorem immersionVolume_le_of_isKahlerMetric_of_singularHomologyMap_eq (hg : IsKahlerMetric g)
    (hF : 2 * finrank ℂ F = n + 1) (hE'' : finrank ℝ E'' = n + 1) {f : N → M}
    (hhol : MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, E) f)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x))
    {f' : N' → M} (hf' : ContMDiff I'' 𝓘(ℝ, E) ∞ f')
    (hinj' : ∀ x, Function.Injective (mfderiv I'' 𝓘(ℝ, E) f' x))
    (o' : Manifold.Orientation I'' N' (Fin (2 * finrank ℂ F)))
    (hhom : ContinuousMap.singularHomologyMap ℤ (n + 1) ⟨f, hhol.continuous⟩
        ((((complexManifoldOrientation F N).reindex (finCongr hF)).toHomologicalOrientation
          ((finrank_real_of_complex F).trans hF)).intFundamentalClass
            ((finrank_real_of_complex F).trans hF)) =
      ContinuousMap.singularHomologyMap ℤ (n + 1) ⟨f', hf'.continuous⟩
        (((o'.reindex (finCongr hF)).toHomologicalOrientation hE'').intFundamentalClass hE'')) :
    immersionVolume g f hhol.contMDiff_real hinj (complexManifoldOrientation F N) ≤
      immersionVolume g f' (hf'.of_le (by simp)) hinj' o' :=
  immersionVolume_le_of_isKahlerMetric hg hhol hinj hf' hinj' o' fun _ hη hdη ↦
    integralTopForm_mpullback_eq_of_singularHomologyMap_reindex_eq hF _ hE'' _ o'
      hhol.contMDiff_real hf' hhom hη hdη

/-- **Equality in the homological volume bound for holomorphic immersions.** Under the hypotheses of
`TauCeti.immersionVolume_le_of_isKahlerMetric_of_singularHomologyMap_eq`, the competitor `f'` has
the same volume as the holomorphic immersion `f` exactly when it is calibrated by `ω ^ r / r!`, with
its orientation `o'`, for the fundamental form `ω` of `g`. -/
theorem immersionVolume_eq_iff_of_isKahlerMetric_of_singularHomologyMap_eq (hg : IsKahlerMetric g)
    (hF : 2 * finrank ℂ F = n + 1) (hE'' : finrank ℝ E'' = n + 1) {f : N → M}
    (hhol : MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, E) f)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x))
    {f' : N' → M} (hf' : ContMDiff I'' 𝓘(ℝ, E) ∞ f')
    (hinj' : ∀ x, Function.Injective (mfderiv I'' 𝓘(ℝ, E) f' x))
    (o' : Manifold.Orientation I'' N' (Fin (2 * finrank ℂ F)))
    (hhom : ContinuousMap.singularHomologyMap ℤ (n + 1) ⟨f, hhol.continuous⟩
        ((((complexManifoldOrientation F N).reindex (finCongr hF)).toHomologicalOrientation
          ((finrank_real_of_complex F).trans hF)).intFundamentalClass
            ((finrank_real_of_complex F).trans hF)) =
      ContinuousMap.singularHomologyMap ℤ (n + 1) ⟨f', hf'.continuous⟩
        (((o'.reindex (finCongr hF)).toHomologicalOrientation hE'').intFundamentalClass hE'')) :
    immersionVolume g f hhol.contMDiff_real hinj (complexManifoldOrientation F N) =
        immersionVolume g f' (hf'.of_le (by simp)) hinj' o' ↔
      IsCalibratedImmersion g
        (SmoothTwoForm.volumeForm (g.fundamentalForm hg.inner_I_smul) (finrank ℂ F)).val
        f' hf' hinj' o' :=
  immersionVolume_eq_iff_of_isKahlerMetric hg hhol hinj hf' hinj' o' fun _ hη hdη ↦
    integralTopForm_mpullback_eq_of_singularHomologyMap_reindex_eq hF _ hE'' _ o'
      hhol.contMDiff_real hf' hhom hη hdη

end Kahler

end TauCeti
