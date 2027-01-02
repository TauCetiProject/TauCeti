/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import TauCeti.Analysis.Quasiregular.Beltrami
public import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule

/-!
# Postcomposition of quasiregular maps with holomorphic maps

A `K`-quasiregular map `f` precomposed with a holomorphic map `g` is again `K`-quasiregular:
the weak chain rule gives the weak derivative `Dg(f z) ∘ Df(z)`, the outer dilatation of `Dg` is
`1` (a complex-linear map satisfies `‖L‖² ≤ det L`), and the determinant multiplies.

## Main results

* `TauCeti.IsQuasiregularOn.postcomp_differentiableOn`: postcomposition with a holomorphic map on
  an open set `W` containing `f '' Ω` preserves quasiregularity with the same constant.
* `TauCeti.IsQuasiregularOn.postcomp_holomorphic`: the globally holomorphic case.
-/

public section

noncomputable section

open Complex MeasureTheory Module Set TopologicalSpace Topology
open scoped RealInnerProductSpace

namespace TauCeti

/-- On a compact subset `k ⊆ Ω`, the continuous derivative `fderiv ℝ g` is bounded on the compact
image `f '' k`. -/
private lemma exists_bound_norm_fderivOn_image {f g : ℂ → ℂ} {Ω W : Opens ℂ}
    (hf_cont : ContinuousOn f (Ω : Set ℂ)) (hDg_cont : ContinuousOn (fderiv ℝ g) (W : Set ℂ))
    (hmaps : MapsTo f (Ω : Set ℂ) (W : Set ℂ)) {k : Set ℂ} (hkΩ : k ⊆ (Ω : Set ℂ))
    (hk : IsCompact k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ f '' k, ‖fderiv ℝ g y‖ ≤ C := by
  have hkimg : IsCompact (f '' k) := hk.image_of_continuousOn (hf_cont.mono hkΩ)
  have hcont_bd : ContinuousOn (fun y => ‖fderiv ℝ g y‖) (f '' k) :=
    hDg_cont.norm.mono ((Set.image_mono hkΩ).trans hmaps.image_subset)
  obtain ⟨C, hC⟩ :=
    (hkimg.image_of_continuousOn hcont_bd).isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
  have hmem := Metric.mem_closedBall.mp (hC ⟨y, hy, rfl⟩)
  have hmem' : ‖fderiv ℝ g y‖ ≤ C := by simpa [dist_eq_norm] using hmem
  exact hmem'.trans (le_max_left _ _)

/-- Local integrability of `‖(Dg (f ·)) ∘ Df‖ⁿ` for holomorphic `g` and continuous `f`, from local
integrability of `‖Df‖ⁿ`: on a compact subset `k ⊆ Ω`, the image `f '' k` is compact, so the
continuous `fderiv ℝ g` is bounded there. -/
private lemma locallyIntegrableOn_norm_pow_comp_holomorphic {K : ℝ} {f g : ℂ → ℂ} {Ω W : Opens ℂ}
    {Df : ℂ → ℂ →L[ℝ] ℂ}
    (hf : IsQuasiregularOn K Ω f) (hDf : HasWeakFDerivOn volume Ω f Df)
    (hDg_cont : ContinuousOn (fderiv ℝ g) (W : Set ℂ))
    (hmaps : MapsTo f (Ω : Set ℂ) (W : Set ℂ))
    (hDcomp : HasWeakFDerivOn volume Ω (fun z => g (f z))
      (fun z => (fderiv ℝ g (f z)).comp (Df z))) :
    LocallyIntegrableOn (fun z => ‖(fderiv ℝ g (f z)).comp (Df z)‖ ^ finrank ℝ ℂ) Ω volume := by
  have hAE0 : AEStronglyMeasurable (fun z => (fderiv ℝ g (f z)).comp (Df z))
      (volume.restrict (Ω : Set ℂ)) :=
    hDcomp.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hAE : AEStronglyMeasurable
      (fun z => ‖(fderiv ℝ g (f z)).comp (Df z)‖ ^ finrank ℝ ℂ)
      (volume.restrict (Ω : Set ℂ)) :=
    (continuous_norm.pow (finrank ℝ ℂ)).comp_aestronglyMeasurable hAE0
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  intro k hkΩ hk
  obtain ⟨C, hC0, hC⟩ :=
    exists_bound_norm_fderivOn_image hf.continuousOn hDg_cont hmaps hkΩ hk
  have hIntDf : IntegrableOn (fun z => ‖Df z‖ ^ finrank ℝ ℂ) k volume :=
    (hf.locallyIntegrableOn_norm_pow hDf).integrableOn_compact_subset hkΩ hk
  have hIntC : IntegrableOn (fun z => C ^ finrank ℝ ℂ * ‖Df z‖ ^ finrank ℝ ℂ) k volume := by
    have h := hIntDf.const_mul (C ^ finrank ℝ ℂ)
    simpa [IntegrableOn] using h
  have hAEk : AEStronglyMeasurable
      (fun z => ‖(fderiv ℝ g (f z)).comp (Df z)‖ ^ finrank ℝ ℂ) (volume.restrict k) :=
    hAE.mono_measure (Measure.restrict_mono hkΩ le_rfl)
  refine Integrable.mono hIntC hAEk ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
  have hcomp : ‖(fderiv ℝ g (f z)).comp (Df z)‖ ≤ ‖fderiv ℝ g (f z)‖ * ‖Df z‖ :=
    ContinuousLinearMap.opNorm_comp_le (fderiv ℝ g (f z)) (Df z)
  have hleC : ‖fderiv ℝ g (f z)‖ ≤ C := hC (f z) (mem_image_of_mem f hz)
  have hpow : ‖(fderiv ℝ g (f z)).comp (Df z)‖ ^ finrank ℝ ℂ ≤
      (C * ‖Df z‖) ^ finrank ℝ ℂ := by
    refine pow_le_pow_left₀ (norm_nonneg _) (hcomp.trans ?_) _
    exact mul_le_mul_of_nonneg_right hleC (norm_nonneg _)
  rw [mul_pow] at hpow
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
    abs_of_nonneg (mul_nonneg (pow_nonneg hC0 _) (pow_nonneg (norm_nonneg _) _))]
  exact hpow

/-- For a holomorphic `g`, the real derivative at a point satisfies `‖Dg‖² ≤ det Dg`. -/
private lemma holomorphic_norm_fderiv_sq_le_det {g : ℂ → ℂ} {W : Opens ℂ}
    (hg : DifferentiableOn ℂ g (W : Set ℂ)) {y : ℂ} (hy : y ∈ (W : Set ℂ)) :
    ‖fderiv ℝ g y‖ ^ 2 ≤ LinearMap.det (fderiv ℝ g y : ℂ →ₗ[ℝ] ℂ) := by
  have hd : DifferentiableAt ℂ g y := hg.differentiableAt (W.isOpen.mem_nhds hy)
  have hzero : conjWirtingerDeriv g y = 0 := hd.conjWirtingerDeriv_eq_zero
  have h1 : conjWirtingerDeriv g y 1 = 0 := by simp [hzero]
  have hconj : (fderiv ℝ g y : ℂ →ₗ[ℝ] ℂ).conjCoeff = 0 := by
    simpa [LinearMap.conjCoeff_def, conjWirtingerDeriv_apply, smul_eq_mul, div_eq_mul_inv,
      mul_comm] using h1
  have h := (ContinuousLinearMap.norm_sq_le_mul_det_iff_norm_conjCoeff_le (k := 0)
    (by norm_num) (fderiv ℝ g y)).2 (by simpa using hconj)
  simpa using h

/-- The a.e. outer-dilatation inequality for postcomposition with a holomorphic map. -/
private lemma ae_norm_pow_le_mul_det_postcomp {K : ℝ} {f g : ℂ → ℂ} {Ω W : Opens ℂ}
    {Df : ℂ → ℂ →L[ℝ] ℂ} (hf : IsQuasiregularOn K Ω f)
    (hDf : HasWeakFDerivOn volume Ω f Df) (hg : DifferentiableOn ℂ g (W : Set ℂ))
    (hmaps : MapsTo f (Ω : Set ℂ) (W : Set ℂ)) :
    ∀ᵐ z ∂volume.restrict (Ω : Set ℂ),
      ‖(fderiv ℝ g (f z)).comp (Df z)‖ ^ finrank ℝ ℂ ≤
        K * LinearMap.det (((fderiv ℝ g (f z)).comp (Df z) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := by
  filter_upwards [hf.ae_norm_pow_le_mul_det hDf,
    ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzΩ
  have hgL := holomorphic_norm_fderiv_sq_le_det hg (hmaps hzΩ)
  have hL_nonneg : 0 ≤ LinearMap.det (fderiv ℝ g (f z) : ℂ →ₗ[ℝ] ℂ) :=
    le_trans (pow_nonneg (norm_nonneg _) _) hgL
  have hcomp : ‖(fderiv ℝ g (f z)).comp (Df z)‖ ^ 2 ≤
      ‖fderiv ℝ g (f z)‖ ^ 2 * ‖Df z‖ ^ 2 := by
    have h := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ g (f z)) (Df z)
    calc ‖(fderiv ℝ g (f z)).comp (Df z)‖ ^ 2 ≤
          (‖fderiv ℝ g (f z)‖ * ‖Df z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = ‖fderiv ℝ g (f z)‖ ^ 2 * ‖Df z‖ ^ 2 := mul_pow _ _ _
  have hz' : ‖Df z‖ ^ 2 ≤ K * LinearMap.det (Df z : ℂ →ₗ[ℝ] ℂ) := by
    simpa [Complex.finrank_real_complex] using hz
  have hprod1 : ‖fderiv ℝ g (f z)‖ ^ 2 * ‖Df z‖ ^ 2 ≤
      LinearMap.det (fderiv ℝ g (f z) : ℂ →ₗ[ℝ] ℂ) * ‖Df z‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hgL (pow_nonneg (norm_nonneg _) _)
  have hprod2 : LinearMap.det (fderiv ℝ g (f z) : ℂ →ₗ[ℝ] ℂ) * ‖Df z‖ ^ 2 ≤
      LinearMap.det (fderiv ℝ g (f z) : ℂ →ₗ[ℝ] ℂ) *
        (K * LinearMap.det (Df z : ℂ →ₗ[ℝ] ℂ)) :=
    mul_le_mul_of_nonneg_left hz' hL_nonneg
  have hdet : LinearMap.det
      (((fderiv ℝ g (f z)).comp (Df z) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      LinearMap.det (fderiv ℝ g (f z) : ℂ →ₗ[ℝ] ℂ) *
        LinearMap.det (Df z : ℂ →ₗ[ℝ] ℂ) :=
    LinearMap.det_comp (fderiv ℝ g (f z) : ℂ →ₗ[ℝ] ℂ) (Df z : ℂ →ₗ[ℝ] ℂ)
  rw [hdet, Complex.finrank_real_complex]
  calc ‖(fderiv ℝ g (f z)).comp (Df z)‖ ^ 2
      ≤ LinearMap.det (fderiv ℝ g (f z) : ℂ →ₗ[ℝ] ℂ) * ‖Df z‖ ^ 2 := hcomp.trans hprod1
    _ ≤ LinearMap.det (fderiv ℝ g (f z) : ℂ →ₗ[ℝ] ℂ) *
          (K * LinearMap.det (Df z : ℂ →ₗ[ℝ] ℂ)) := hprod2
    _ = K * (LinearMap.det (fderiv ℝ g (f z) : ℂ →ₗ[ℝ] ℂ) *
          LinearMap.det (Df z : ℂ →ₗ[ℝ] ℂ)) := by ring

/-- **Postcomposition with a holomorphic map preserves quasiregularity with the same constant.**
If `f` is `K`-quasiregular on `Ω`, `g` is holomorphic on an open set `W`, and `f` maps `Ω` into
`W`, then `g ∘ f` is `K`-quasiregular on `Ω`. -/
theorem IsQuasiregularOn.postcomp_differentiableOn {K : ℝ} {f g : ℂ → ℂ} {Ω W : Opens ℂ}
    (hf : IsQuasiregularOn K Ω f) (hg : DifferentiableOn ℂ g (W : Set ℂ))
    (hmaps : MapsTo f (Ω : Set ℂ) (W : Set ℂ)) :
    IsQuasiregularOn K Ω (fun z : ℂ => g (f z)) := by
  obtain ⟨Df, hDf⟩ := hf.exists_hasWeakFDerivOn
  have hgℂ : ContDiffOn ℂ 1 g (W : Set ℂ) := hg.contDiffOn (n := 1) W.isOpen
  have hgℝ : ContDiffOn ℝ 1 g (W : Set ℂ) := hgℂ.restrict_scalars ℝ
  have hDcomp : HasWeakFDerivOn volume Ω (fun z : ℂ => g (f z))
      (fun z => (fderiv ℝ g (f z)).comp (Df z)) :=
    hDf.contDiffOn_comp hf.continuousOn W.isOpen hgℝ hmaps
  have hDg_cont : ContinuousOn (fderiv ℝ g) (W : Set ℂ) :=
    hgℝ.continuousOn_fderiv_of_isOpen W.isOpen le_rfl
  have hloc := locallyIntegrableOn_norm_pow_comp_holomorphic hf hDf hDg_cont hmaps hDcomp
  rw [isQuasiregularOn_iff hDcomp]
  exact ⟨hf.one_le, hg.continuousOn.comp hf.continuousOn hmaps, hloc,
    ae_norm_pow_le_mul_det_postcomp hf hDf hg hmaps⟩

/-- **Postcomposition with a globally holomorphic map** preserves quasiregularity with the same
constant. -/
theorem IsQuasiregularOn.postcomp_holomorphic {K : ℝ} {f g : ℂ → ℂ} {Ω : Opens ℂ}
    (hf : IsQuasiregularOn K Ω f) (hg : Differentiable ℂ g) :
    IsQuasiregularOn K Ω (fun z : ℂ => g (f z)) :=
  hf.postcomp_differentiableOn (W := ⊤) hg.differentiableOn (mapsTo_univ _ _)

end TauCeti

end

end
