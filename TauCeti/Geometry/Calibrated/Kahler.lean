/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Power
public import TauCeti.Geometry.Calibrated.FundamentalTheorem
public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.Volume

/-!
# Kähler calibrations

Let `(M, g)` be a Riemannian manifold with a smooth almost complex structure `J` that is
orthogonal for `g`, and let `ω(u, w) = g(J u, w)` be its Kähler two-form
(`TauCeti.SmoothAlmostComplexStructure.kahlerTwoForm`). Its **normalized power** `ω ^ r / r!` is
the smooth `2r`-form `TauCeti.SmoothTwoForm.volumeForm (J.kahlerTwoForm hJ) r`.
At every point it is the normalized Kähler power of the tangent space
(`TauCeti.AlmostComplexStructure.kahlerPowerForm`), so by the Wirtinger inequality it has comass at
most one everywhere. When `ω` is closed, which holds on a Kähler manifold, so is `ω ^ r / r!`
(`TauCeti.SmoothTwoForm.isClosed_volumeForm`), and it is a calibration.

Let `f : N → M` be an immersion of a manifold of dimension `2r` with an almost complex structure
`j`, pseudoholomorphic (`df ∘ j = J ∘ df`), and orient `N` by the complex orientation of `j`.
Each tangent space of `N` then has a positive basis, orthonormal for `f^* g`, which `df` carries
to a frame calibrated by `ω ^ r / r!`, so `f` is a calibrated immersion. By the fundamental
theorem of calibrations, a compact pseudoholomorphic immersion has least volume among compact
oriented competitors with the same integrals of every smooth closed `2r`-form, with equality
exactly for the competitors calibrated by `ω ^ r / r!`. Integrability of `J` plays no role: the
statements hold on every almost Kähler manifold, and in particular for compact complex
submanifolds of Kähler manifolds.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.volumeForm_kahlerTwoForm_apply`: the value of
  `ω ^ r / r!` at a point is the normalized Kähler power of the tangent space.
* `TauCeti.SmoothAlmostComplexStructure.isCalibration_volumeForm_kahlerTwoForm`: `ω ^ r / r!` is a
  calibration when `ω` is closed.
* `TauCeti.SmoothAlmostComplexStructure.isCalibratedImmersion_volumeForm_kahlerTwoForm`:
  pseudoholomorphic immersions, with their complex orientation, are calibrated by `ω ^ r / r!`.
* `TauCeti.SmoothAlmostComplexStructure.immersionVolume_le_of_isPseudoholomorphic` and
  `TauCeti.SmoothAlmostComplexStructure.immersionVolume_eq_iff_of_isPseudoholomorphic`: compact
  pseudoholomorphic immersions minimize volume among competitors with the same periods, with
  equality exactly for the competitors calibrated by `ω ^ r / r!`.

## References

* R. Harvey and H. B. Lawson, *Calibrated geometries*, Acta Math. **148** (1982), 47–157,
  Theorem II.4.2 and Section II.6.
-/

public section

noncomputable section

open Bundle Manifold Module
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {J : SmoothAlmostComplexStructure I M}

variable (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
include hJ

/-- At every point, the normalized power `ω ^ r / r!` of the Kähler two-form is the normalized
Kähler power of the tangent space. -/
theorem volumeForm_kahlerTwoForm_apply (r : ℕ) (x : M) :
    (SmoothTwoForm.volumeForm (J.kahlerTwoForm hJ) r).val x =
      (letI : FiniteDimensional ℝ (TangentSpace I x) :=
        VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
       (J.almostComplexStructureAt x).kahlerPowerForm r) := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  rw [SmoothTwoForm.volumeForm_apply, kahlerTwoForm_apply,
    AlmostComplexStructure.kahlerPowerForm_def]

/-- The normalized top power of an orthogonal almost complex structure's fundamental form
is the Riemannian volume form for its complex orientation. -/
theorem volumeForm_kahlerTwoForm_eq_riemannianVolumeForm {r : ℕ}
    (hr : finrank ℝ E = 2 * r) :
    (SmoothTwoForm.volumeForm (J.kahlerTwoForm hJ) r).val =
      riemannianVolumeForm (J.orientation hr) := by
  funext x
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  have hJx (u w : TangentSpace I x) :
      ⟪J.almostComplexStructureAt x u, J.almostComplexStructureAt x w⟫ = ⟪u, w⟫ := by
    simpa only [almostComplexStructureAt_apply] using hJ x u w
  have hdim : finrank ℝ (TangentSpace I x) = 2 * r := (finrank_tangentSpace x).trans hr
  obtain ⟨b, hb, hcal⟩ :=
    AlmostComplexStructure.exists_basis_orientation_eq_and_isCalibratedFrame_kahlerPowerForm
      hJx (J.almostComplexStructureAt x) hdim (L := LinearMap.id)
      Function.injective_id (fun _ ↦ rfl)
  have hframe : ((J.almostComplexStructureAt x).kahlerPowerForm r).IsCalibratedFrame b := by
    simpa only [LinearMap.id_coe, Function.id_comp] using hcal
  refine eq_riemannianVolumeForm_of_apply_of_orthonormal _ x _ b
    (by rw [orientationAt_orientation, hb]) hframe.orthonormal ?_
  rw [volumeForm_kahlerTwoForm_apply hJ]
  exact hframe.apply_eq_one

/-- **Kähler calibrations.** When the Kähler two-form `ω` of an orthogonal smooth almost complex
structure is closed, `ω ^ r / r!` is a calibration. -/
theorem isCalibration_volumeForm_kahlerTwoForm (hω : (J.kahlerTwoForm hJ).IsClosed) (r : ℕ) :
    IsCalibration
      (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E))
      (SmoothTwoForm.volumeForm (J.kahlerTwoForm hJ) r).val := by
  refine (isCalibration_iff _ _).2
    ⟨(SmoothTwoForm.volumeForm (J.kahlerTwoForm hJ) r).isSmoothForm,
      (SmoothForm.isClosed_def _).1 (SmoothTwoForm.isClosed_volumeForm hω r), fun x v hv ↦ ?_⟩
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  have hJx (u w : TangentSpace I x) :
      ⟪J.almostComplexStructureAt x u, J.almostComplexStructureAt x w⟫ = ⟪u, w⟫ := by
    simpa only [almostComplexStructureAt_apply] using hJ x u w
  have hvo : Orthonormal ℝ v := orthonormal_iff_ite.2 fun i i' ↦ by
    rw [← hv i i', ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
      Bundle.RiemannianMetric.inner_riemannianBundle]
  rw [volumeForm_kahlerTwoForm_apply hJ, ← Real.norm_eq_abs]
  exact (ContinuousAlternatingMap.opNorm_le_iff_le_orthonormal zero_le_one).1
    (AlmostComplexStructure.norm_kahlerPowerForm_le hJx r) v hvo

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {j : SmoothAlmostComplexStructure I' N} {r : ℕ}

/-- **Pseudoholomorphic immersions are calibrated.** An immersion `f` of a manifold of dimension
`2r` with an almost complex structure `j`, pseudoholomorphic for `j` and an orthogonal `J`, is
calibrated by `ω ^ r / r!` for the complex orientation of `j`. -/
theorem isCalibratedImmersion_volumeForm_kahlerTwoForm (hr : finrank ℝ E' = 2 * r) {f : N → M}
    (hf : ContMDiff I' I ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (hfj : IsPseudoholomorphic j J f) :
    IsCalibratedImmersion
      (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E))
      (SmoothTwoForm.volumeForm (J.kahlerTwoForm hJ) r).val f hf hinj (j.orientation hr) := by
  let : RiemannianBundle (fun x : N ↦ TangentSpace I' x) :=
    ⟨((ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E)).pullback
      f hf hinj).toRiemannianMetric⟩
  rw [isCalibratedImmersion_iff]
  funext x
  let _ : FiniteDimensional ℝ (TangentSpace I (f x)) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) (f x)
  let _ : FiniteDimensional ℝ (TangentSpace I' x) :=
    VectorBundle.finiteDimensional ℝ E' (TangentSpace I') x
  have hJx (u w : TangentSpace I (f x)) :
      ⟪J.almostComplexStructureAt (f x) u, J.almostComplexStructureAt (f x) w⟫ = ⟪u, w⟫ := by
    simpa only [almostComplexStructureAt_apply] using hJ (f x) u w
  -- The differential carries a positive basis of `T_x N` to a calibrated frame of `T_{f x} M`.
  obtain ⟨b, hb, hcal⟩ :=
    AlmostComplexStructure.exists_basis_orientation_eq_and_isCalibratedFrame_kahlerPowerForm hJx
      (j.almostComplexStructureAt x) hr (L := (mfderiv I' I f x : _ →ₗ[ℝ] _)) (hinj x)
      fun u ↦ by
        simpa only [almostComplexStructureAt_apply, ContinuousLinearMap.coe_coe] using
          (hfj.isPseudoholomorphicAt x).mfderiv_apply_commute u
  have horth : Orthonormal ℝ b := by
    refine (ContMDiffRiemannianMetric.orthonormal_pullback_iff _ f hf hinj x b).2 fun i i' ↦ ?_
    rw [ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
      ← Bundle.RiemannianMetric.inner_riemannianBundle]
    exact orthonormal_iff_ite.1 hcal.orthonormal i i'
  refine eq_riemannianVolumeForm_of_apply_of_orthonormal _ x _ b
    (by rw [orientationAt_orientation, hb]) horth ?_
  rw [mpullback_apply, volumeForm_kahlerTwoForm_apply hJ]
  exact hcal.apply_eq_one

variable {E'' H'' N' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace N']
  [ChartedSpace H'' N'] [IsManifold I'' 1 N'] [CompactSpace N']

/-- **Pseudoholomorphic immersions minimize volume.** On an almost complex manifold whose Kähler
two-form is closed, a pseudoholomorphic immersion `f` of a `2r`-manifold, with its complex
orientation, has volume at most that of every compact oriented competitor `f'` with the same
integrals of every smooth closed `2r`-form. When `N` is compact, the volume of `f` is the
Riemannian total volume of `N` for the pulled-back metric
(`TauCeti.immersionVolume_eq_riemannianTotalVolume`). -/
theorem immersionVolume_le_of_isPseudoholomorphic (hω : (J.kahlerTwoForm hJ).IsClosed)
    (hr : finrank ℝ E' = 2 * r) {f : N → M} (hf : ContMDiff I' I ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I' I f x)) (hfj : IsPseudoholomorphic j J f)
    {f' : N' → M} (hf' : ContMDiff I'' I ∞ f')
    (hinj' : ∀ x, Function.Injective (mfderiv I'' I f' x))
    (o' : Manifold.Orientation I'' N' (Fin (2 * r)))
    (hhom : ∀ η : RoughForm I M ℝ (2 * r), IsSmoothForm I ∞ η → mextDeriv η = 0 →
      integralTopForm (j.orientation hr) (mpullback I' I f η) =
        integralTopForm o' (mpullback I'' I f' η)) :
    immersionVolume
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E))
        f (hf.of_le (by simp)) hinj (j.orientation hr) ≤
      immersionVolume
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E))
        f' (hf'.of_le (by simp)) hinj' o' :=
  immersionVolume_le_of_isCalibratedImmersion _ _
    (isCalibration_volumeForm_kahlerTwoForm hJ hω r) f hf hinj _
    (isCalibratedImmersion_volumeForm_kahlerTwoForm hJ hr hf hinj hfj) f' hf' hinj' o' hhom

/-- **Equality in the volume bound for pseudoholomorphic immersions.** Under the hypotheses of
`immersionVolume_le_of_isPseudoholomorphic`, the competitor `f'` has the same volume as the
pseudoholomorphic immersion `f` exactly when it is calibrated by `ω ^ r / r!` with its
orientation `o'`. -/
theorem immersionVolume_eq_iff_of_isPseudoholomorphic (hω : (J.kahlerTwoForm hJ).IsClosed)
    (hr : finrank ℝ E' = 2 * r) {f : N → M} (hf : ContMDiff I' I ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I' I f x)) (hfj : IsPseudoholomorphic j J f)
    {f' : N' → M} (hf' : ContMDiff I'' I ∞ f')
    (hinj' : ∀ x, Function.Injective (mfderiv I'' I f' x))
    (o' : Manifold.Orientation I'' N' (Fin (2 * r)))
    (hhom : ∀ η : RoughForm I M ℝ (2 * r), IsSmoothForm I ∞ η → mextDeriv η = 0 →
      integralTopForm (j.orientation hr) (mpullback I' I f η) =
        integralTopForm o' (mpullback I'' I f' η)) :
    immersionVolume
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E))
        f (hf.of_le (by simp)) hinj (j.orientation hr) =
      immersionVolume
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E))
        f' (hf'.of_le (by simp)) hinj' o' ↔
      IsCalibratedImmersion
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E))
        (SmoothTwoForm.volumeForm (J.kahlerTwoForm hJ) r).val f' hf' hinj' o' :=
  immersionVolume_eq_iff_isCalibratedImmersion _ _
    (isCalibration_volumeForm_kahlerTwoForm hJ hω r) f hf hinj _
    (isCalibratedImmersion_volumeForm_kahlerTwoForm hJ hr hf hinj hfj) f' hf' hinj' o' hhom

end TauCeti.SmoothAlmostComplexStructure
