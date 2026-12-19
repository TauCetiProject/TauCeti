/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Power
public import TauCeti.Geometry.Calibrated.FundamentalTheorem
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Complex.KahlerMetric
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
statements hold on every almost Kähler manifold. Conversely, the tangent planes of an immersion
calibrated by `ω ^ r / r!` are complex: `J` preserves the image of each differential.

On a complex manifold with a Kähler metric `g` (`TauCeti.IsKahlerMetric`), these results apply to
the fundamental form `ω(v, w) = g(i v, w)` and to holomorphic immersions of complex manifolds with
their canonical orientation (`TauCeti.complexManifoldOrientation`). Hence compact holomorphic
immersions minimize volume among compact competitors with the same periods; this is volume
minimization of compact complex submanifolds. On a noncompact source `immersionVolume` is `0`
(`TauCeti.immersionVolume_eq_zero_of_not_compactSpace`), so the bound is then vacuous.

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
* `TauCeti.SmoothAlmostComplexStructure.apply_mfderiv_mem_range_of_isCalibratedImmersion`: the
  tangent planes of an immersion calibrated by `ω ^ r / r!` are invariant under `J`.
* `TauCeti.IsKahlerMetric.isCalibration_volumeForm_fundamentalForm`: on a complex manifold with a
  Kähler metric, `ω ^ r / r!` is a calibration for the fundamental form `ω`.
* `TauCeti.isCalibratedImmersion_volumeForm_fundamentalForm`: holomorphic immersions, with their
  canonical orientation, are calibrated by `ω ^ r / r!`.
* `TauCeti.ofComplexManifold_apply_mfderiv_mem_range_of_isCalibratedImmersion`: immersions
  calibrated by `ω ^ r / r!` have complex tangent planes.
* `TauCeti.immersionVolume_le_of_isKahlerMetric` and
  `TauCeti.immersionVolume_eq_iff_of_isKahlerMetric`: compact holomorphic immersions into Kähler
  manifolds minimize volume among compact competitors with the same periods, with equality exactly
  for the competitors calibrated by `ω ^ r / r!`.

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

/-- **Calibrated immersions are complex.** If an immersion `f` of a manifold of dimension `2r` is
calibrated by `ω ^ r / r!` for some orientation, then its tangent planes are complex: `J` maps the
image of each differential of `f` into itself. -/
theorem apply_mfderiv_mem_range_of_isCalibratedImmersion (hr : finrank ℝ E' = 2 * r) {f : N → M}
    {hf : ContMDiff I' I ∞ f} {hinj : ∀ x, Function.Injective (mfderiv I' I f x)}
    {o : Manifold.Orientation I' N (Fin (2 * r))}
    (hcal : IsCalibratedImmersion
      (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E))
      (SmoothTwoForm.volumeForm (J.kahlerTwoForm hJ) r).val f hf hinj o)
    (x : N) (v : TangentSpace I' x) :
    J (f x) (mfderiv I' I f x v) ∈ LinearMap.range (mfderiv I' I f x).toLinearMap := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · -- A manifold of dimension zero has only zero tangent vectors.
    have : Subsingleton E' := finrank_zero_iff.1 (by simpa using hr)
    obtain rfl : v = 0 := Subsingleton.elim (α := E') v 0
    simp
  have : NeZero (2 * r) := ⟨by omega⟩
  obtain ⟨b, -, horth, hval⟩ :=
    (isCalibratedImmersion_iff_exists_orthonormal_basis _ _ f hf hinj o).1 hcal x
  let _ : FiniteDimensional ℝ (TangentSpace I (f x)) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) (f x)
  have hJx (u w : TangentSpace I (f x)) :
      ⟪J.almostComplexStructureAt (f x) u, J.almostComplexStructureAt (f x) w⟫ = ⟪u, w⟫ := by
    simpa only [almostComplexStructureAt_apply] using hJ (f x) u w
  -- The differential carries `b` to a frame calibrated by the normalized Kähler power.
  have hframe : ((J.almostComplexStructureAt (f x)).kahlerPowerForm r).IsCalibratedFrame
      (mfderiv I' I f x ∘ b) := by
    refine ContinuousAlternatingMap.isCalibratedFrame_iff.2
      ⟨orthonormal_iff_ite.2 fun i i' ↦ ?_, ?_⟩
    · rw [← horth i i', ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
        Bundle.RiemannianMetric.inner_riemannianBundle]
      simp only [Function.comp_apply]
    · rw [← volumeForm_kahlerTwoForm_apply hJ]
      exact hval
  -- Its span, which `J` preserves, lies in the image of the differential.
  have hspan : Submodule.span ℝ (Set.range (mfderiv I' I f x ∘ b)) ≤
      LinearMap.range (mfderiv I' I f x).toLinearMap :=
    Submodule.span_le.2 ((Set.range_comp_subset_range _ _).trans (LinearMap.coe_range _).ge)
  rw [← b.sum_repr v]
  simp only [map_sum, map_smul]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  refine Submodule.smul_mem _ _ (hspan ?_)
  simpa only [almostComplexStructureAt_apply, Function.comp_apply] using
    AlmostComplexStructure.apply_mem_span_range_of_isCalibratedFrame_kahlerPowerForm hJx hframe i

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

/-! ### Kähler metrics on complex manifolds -/

namespace TauCeti

open SmoothAlmostComplexStructure
open scoped ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}

/-- **Kähler calibrations on complex manifolds.** For a Kähler metric with fundamental form `ω`,
the normalized power `ω ^ r / r!` is a calibration. -/
theorem IsKahlerMetric.isCalibration_volumeForm_fundamentalForm (hg : IsKahlerMetric g) (r : ℕ) :
    IsCalibration g (SmoothTwoForm.volumeForm (g.fundamentalForm hg.inner_I_smul) r).val := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hJ := g.inner_ofComplexManifold_apply hg.inner_I_smul
  have h := isCalibration_volumeForm_kahlerTwoForm hJ
    (g.fundamentalForm_eq_kahlerTwoForm hg.inner_I_smul hJ ▸ hg.isClosed_fundamentalForm) r
  rwa [g.ofIsContMDiffRiemannianBundle_eq, ← g.fundamentalForm_eq_kahlerTwoForm hg.inner_I_smul hJ]
    at h

/-- **Calibrated immersions into Hermitian manifolds have complex tangent planes.** For a Hermitian
metric with fundamental form `ω`, if an immersion `f` of a manifold of dimension `2r` is calibrated
by `ω ^ r / r!` for some orientation, then multiplication by `i` maps the image of each
differential of `f` into itself. -/
theorem ofComplexManifold_apply_mfderiv_mem_range_of_isCalibratedImmersion
    {E' H' P : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace P] [ChartedSpace H' P]
    [IsManifold I' ∞ P]
    (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w) {r : ℕ}
    (hr : finrank ℝ E' = 2 * r) {f : P → M} {hf : ContMDiff I' 𝓘(ℝ, E) ∞ f}
    {hinj : ∀ x, Function.Injective (mfderiv I' 𝓘(ℝ, E) f x)}
    {o : Manifold.Orientation I' P (Fin (2 * r))}
    (hcal : IsCalibratedImmersion g (SmoothTwoForm.volumeForm (g.fundamentalForm hg) r).val
      f hf hinj o)
    (x : P) (v : TangentSpace I' x) :
    ofComplexManifold E M (f x) (mfderiv I' 𝓘(ℝ, E) f x v) ∈
      LinearMap.range (mfderiv I' 𝓘(ℝ, E) f x).toLinearMap := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hJ : ∀ (x : M) (u w : TangentSpace 𝓘(ℝ, E) x),
      ⟪ofComplexManifold E M x u, ofComplexManifold E M x w⟫ = ⟪u, w⟫ :=
    g.inner_ofComplexManifold_apply hg
  refine apply_mfderiv_mem_range_of_isCalibratedImmersion hJ hr (hf := hf) (hinj := hinj) (o := o)
    ?_ x v
  rwa [g.ofIsContMDiffRiemannianBundle_eq, ← g.fundamentalForm_eq_kahlerTwoForm hg hJ]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

/-- **Holomorphic immersions are calibrated.** For a Hermitian metric with fundamental form `ω`, a
holomorphic immersion of a complex manifold of complex dimension `r`, with its canonical
orientation, is calibrated by `ω ^ r / r!`. -/
theorem isCalibratedImmersion_volumeForm_fundamentalForm
    (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w) {f : N → M}
    (hhol : MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, E) f)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x)) :
    IsCalibratedImmersion g (SmoothTwoForm.volumeForm (g.fundamentalForm hg) (finrank ℂ F)).val
      f hhol.contMDiff_real hinj (complexManifoldOrientation F N) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hJ := g.inner_ofComplexManifold_apply hg
  have h := isCalibratedImmersion_volumeForm_kahlerTwoForm hJ (finrank_real_of_complex F)
    hhol.contMDiff_real hinj
    (isPseudoholomorphic_ofComplexManifold_iff.2 hhol)
  rwa [g.ofIsContMDiffRiemannianBundle_eq, orientation_ofComplexManifold,
    ← g.fundamentalForm_eq_kahlerTwoForm hg hJ] at h

variable {E'' H'' N' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace N']
  [ChartedSpace H'' N'] [IsManifold I'' 1 N'] [CompactSpace N']

/-- **Holomorphic immersions into Kähler manifolds minimize volume.** For a Kähler metric `g`, a
holomorphic immersion `f` of a complex manifold of complex dimension `r`, with its canonical
orientation, has volume at most that of every compact oriented competitor `f'` with the same
integrals of every smooth closed `2r`-form. When `N` is compact, the volume of `f` is the
Riemannian total volume of `N` for the pulled-back metric
(`TauCeti.immersionVolume_eq_riemannianTotalVolume`). On noncompact `N` the volume of `f` is `0`
(`TauCeti.immersionVolume_eq_zero_of_not_compactSpace`), so the result is meaningful only for
compact `N`. -/
theorem immersionVolume_le_of_isKahlerMetric (hg : IsKahlerMetric g) {f : N → M}
    (hhol : MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, E) f)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x))
    {f' : N' → M} (hf' : ContMDiff I'' 𝓘(ℝ, E) ∞ f')
    (hinj' : ∀ x, Function.Injective (mfderiv I'' 𝓘(ℝ, E) f' x))
    (o' : Manifold.Orientation I'' N' (Fin (2 * finrank ℂ F)))
    (hhom : ∀ η : RoughForm 𝓘(ℝ, E) M ℝ (2 * finrank ℂ F), IsSmoothForm 𝓘(ℝ, E) ∞ η →
      mextDeriv η = 0 →
        integralTopForm (complexManifoldOrientation F N) (mpullback 𝓘(ℝ, F) 𝓘(ℝ, E) f η) =
          integralTopForm o' (mpullback I'' 𝓘(ℝ, E) f' η)) :
    immersionVolume g f hhol.contMDiff_real hinj (complexManifoldOrientation F N) ≤
      immersionVolume g f' (hf'.of_le (by simp)) hinj' o' :=
  immersionVolume_le_of_isCalibratedImmersion _ _
    (hg.isCalibration_volumeForm_fundamentalForm _) f hhol.contMDiff_real hinj _
    (isCalibratedImmersion_volumeForm_fundamentalForm hg.inner_I_smul hhol hinj)
    f' hf' hinj' o' hhom

/-- **Equality in the volume bound for holomorphic immersions.** Under the hypotheses of
`TauCeti.immersionVolume_le_of_isKahlerMetric`, the competitor `f'` has the same volume as the
holomorphic immersion `f` exactly when it is calibrated by `ω ^ r / r!` with its orientation `o'`,
for the fundamental form `ω` of `g`. When `N` is compact, the volume of `f` is the Riemannian total
volume of `N` for the pulled-back metric (`TauCeti.immersionVolume_eq_riemannianTotalVolume`). On
noncompact `N` the volume of `f` is `0` (`TauCeti.immersionVolume_eq_zero_of_not_compactSpace`), so
the result is meaningful only for compact `N`. -/
theorem immersionVolume_eq_iff_of_isKahlerMetric (hg : IsKahlerMetric g) {f : N → M}
    (hhol : MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, E) f)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x))
    {f' : N' → M} (hf' : ContMDiff I'' 𝓘(ℝ, E) ∞ f')
    (hinj' : ∀ x, Function.Injective (mfderiv I'' 𝓘(ℝ, E) f' x))
    (o' : Manifold.Orientation I'' N' (Fin (2 * finrank ℂ F)))
    (hhom : ∀ η : RoughForm 𝓘(ℝ, E) M ℝ (2 * finrank ℂ F), IsSmoothForm 𝓘(ℝ, E) ∞ η →
      mextDeriv η = 0 →
        integralTopForm (complexManifoldOrientation F N) (mpullback 𝓘(ℝ, F) 𝓘(ℝ, E) f η) =
          integralTopForm o' (mpullback I'' 𝓘(ℝ, E) f' η)) :
    immersionVolume g f hhol.contMDiff_real hinj (complexManifoldOrientation F N) =
        immersionVolume g f' (hf'.of_le (by simp)) hinj' o' ↔
      IsCalibratedImmersion g
        (SmoothTwoForm.volumeForm (g.fundamentalForm hg.inner_I_smul) (finrank ℂ F)).val
        f' hf' hinj' o' :=
  immersionVolume_eq_iff_isCalibratedImmersion _ _
    (hg.isCalibration_volumeForm_fundamentalForm _) f hhol.contMDiff_real hinj _
    (isCalibratedImmersion_volumeForm_fundamentalForm hg.inner_I_smul hhol hinj)
    f' hf' hinj' o' hhom

end TauCeti
