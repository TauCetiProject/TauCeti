/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Analysis.Quasiregular.Euclidean
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
public import TauCeti.MeasureTheory.Function.Jacobian

/-!
# Precomposition of quasiregular maps with a `C¹` embedding

A `K`-quasiregular map `f` precomposed with a real-`C¹` embedding `g` of outer dilatation at most
`K_g` is `K * K_g`-quasiregular on the source domain: the weak chain rule for `C¹` changes of
variables gives `Df(g x) ∘ Dg(x)`, null sets pull back along `g`, and the determinants multiply.

## Main result

* `TauCeti.IsQuasiregularOn.precomp_contDiffOn`: precomposition with a `C¹` embedding `g` of
  outer dilatation at most `K_g` multiplies the constant by `K_g`.
-/

public section

noncomputable section

open Complex MeasureTheory Module Set TopologicalSpace Topology
open scoped RealInnerProductSpace

namespace TauCeti

/-- On a compact subset `k ⊆ Ω'`, the continuous derivative `fderiv ℝ g` is bounded. -/
private lemma exists_bound_norm_fderivOn_set {g : ℂ → ℂ} {Ω' : Opens ℂ}
    (hDg_cont : ContinuousOn (fderiv ℝ g) (Ω' : Set ℂ)) {k : Set ℂ}
    (hkΩ' : k ⊆ (Ω' : Set ℂ)) (hk : IsCompact k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ k, ‖fderiv ℝ g x‖ ≤ C := by
  have hcont_bd : ContinuousOn (fun x => ‖fderiv ℝ g x‖) k := hDg_cont.norm.mono hkΩ'
  obtain ⟨C, hC⟩ := (hk.image_of_continuousOn hcont_bd).isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have hmem := Metric.mem_closedBall.mp (hC ⟨x, hx, rfl⟩)
  have hmem' : ‖fderiv ℝ g x‖ ≤ C := by simpa [dist_eq_norm] using hmem
  exact hmem'.trans (le_max_left _ _)

/-- Local integrability of `‖(Df (g ·)) ∘ Dg‖ⁿ` from local integrability of `‖Df (g ·)‖ⁿ` and
continuity of `fderiv ℝ g`. -/
private lemma locallyIntegrableOn_norm_pow_comp_precomp {f g : ℂ → ℂ} {Ω' : Opens ℂ}
    {Df : ℂ → ℂ →L[ℝ] ℂ}
    (hDg_cont : ContinuousOn (fderiv ℝ g) (Ω' : Set ℂ))
    (hLocPre : LocallyIntegrableOn (fun x => ‖Df (g x)‖ ^ finrank ℝ ℂ) Ω' volume)
    (hDcomp : HasWeakFDerivOn volume Ω' (fun z => f (g z))
      (fun z => (Df (g z)).comp (fderiv ℝ g z))) :
    LocallyIntegrableOn (fun z => ‖(Df (g z)).comp (fderiv ℝ g z)‖ ^ finrank ℝ ℂ) Ω' volume := by
  have hAE0 : AEStronglyMeasurable (fun z => (Df (g z)).comp (fderiv ℝ g z))
      (volume.restrict (Ω' : Set ℂ)) :=
    hDcomp.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hAE : AEStronglyMeasurable
      (fun z => ‖(Df (g z)).comp (fderiv ℝ g z)‖ ^ finrank ℝ ℂ)
      (volume.restrict (Ω' : Set ℂ)) :=
    (continuous_norm.pow (finrank ℝ ℂ)).comp_aestronglyMeasurable hAE0
  rw [locallyIntegrableOn_iff Ω'.isOpen.isLocallyClosed]
  intro k hkΩ' hk
  obtain ⟨C, hC0, hC⟩ := exists_bound_norm_fderivOn_set hDg_cont hkΩ' hk
  have hIntDf : IntegrableOn (fun x => ‖Df (g x)‖ ^ finrank ℝ ℂ) k volume :=
    hLocPre.integrableOn_compact_subset hkΩ' hk
  have hIntC : IntegrableOn (fun x => C ^ finrank ℝ ℂ * ‖Df (g x)‖ ^ finrank ℝ ℂ) k volume := by
    have h := hIntDf.const_mul (C ^ finrank ℝ ℂ)
    simpa [IntegrableOn] using h
  have hAEk : AEStronglyMeasurable
      (fun z => ‖(Df (g z)).comp (fderiv ℝ g z)‖ ^ finrank ℝ ℂ) (volume.restrict k) :=
    hAE.mono_measure (Measure.restrict_mono hkΩ' le_rfl)
  refine Integrable.mono hIntC hAEk ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
  have hcomp : ‖(Df (g z)).comp (fderiv ℝ g z)‖ ≤
      ‖Df (g z)‖ * ‖fderiv ℝ g z‖ :=
    ContinuousLinearMap.opNorm_comp_le (Df (g z)) (fderiv ℝ g z)
  have hleC : ‖fderiv ℝ g z‖ ≤ C := hC z hz
  have hpow : ‖(Df (g z)).comp (fderiv ℝ g z)‖ ^ finrank ℝ ℂ ≤
      (C * ‖Df (g z)‖) ^ finrank ℝ ℂ := by
    refine pow_le_pow_left₀ (norm_nonneg _) (hcomp.trans ?_) _
    calc ‖Df (g z)‖ * ‖fderiv ℝ g z‖ ≤ ‖Df (g z)‖ * C :=
          mul_le_mul_of_nonneg_left hleC (norm_nonneg (Df (g z)))
      _ = C * ‖Df (g z)‖ := by rw [mul_comm]
  rw [mul_pow] at hpow
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
    abs_of_nonneg (mul_nonneg (pow_nonneg hC0 _) (pow_nonneg (norm_nonneg _) _))]
  exact hpow

/-- The a.e. outer-dilatation inequality for precomposition with a `C¹` embedding of outer
dilatation at most `K_g`. -/
private lemma ae_norm_pow_le_mul_det_precomp_contDiff {K K_g : ℝ} {f g : ℂ → ℂ} {Ω Ω' : Opens ℂ}
    {Df : ℂ → ℂ →L[ℝ] ℂ} (hf : IsQuasiregularOn K Ω f)
    (hDf : HasWeakFDerivOn volume Ω f Df) (hg : DifferentiableOn ℝ g (Ω' : Set ℂ))
    (hinj : InjOn g (Ω' : Set ℂ))
    (hdet : ∀ x ∈ (Ω' : Set ℂ), (fderiv ℝ g x).det ≠ 0)
    (hDg : ∀ x ∈ (Ω' : Set ℂ),
      ‖fderiv ℝ g x‖ ^ 2 ≤ K_g * LinearMap.det (fderiv ℝ g x : ℂ →ₗ[ℝ] ℂ))
    (hmaps : MapsTo g (Ω' : Set ℂ) (Ω : Set ℂ)) :
    ∀ᵐ x ∂volume.restrict (Ω' : Set ℂ),
      ‖(Df (g x)).comp (fderiv ℝ g x)‖ ^ finrank ℝ ℂ ≤
        (K * K_g) *
          LinearMap.det (((Df (g x)).comp (fderiv ℝ g x) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := by
  have hpre : ∀ᵐ y ∂volume.restrict (Ω : Set ℂ),
      ‖Df y‖ ^ finrank ℝ ℂ ≤ K * LinearMap.det (Df y : ℂ →ₗ[ℝ] ℂ) :=
    hf.ae_norm_pow_le_mul_det hDf
  have hpre' := ae_restrict_comp_of_differentiableOn (μ := volume)
    (s := (Ω' : Set ℂ)) (t := (Ω : Set ℂ)) (f := g) Ω'.isOpen hg hinj hdet hmaps hpre
  filter_upwards [hpre', ae_restrict_mem Ω'.isOpen.measurableSet] with x hx hxΩ'
  have hDgx := hDg x hxΩ'
  have hcomp : ‖(Df (g x)).comp (fderiv ℝ g x)‖ ^ 2 ≤
      ‖Df (g x)‖ ^ 2 * ‖fderiv ℝ g x‖ ^ 2 := by
    have h := ContinuousLinearMap.opNorm_comp_le (Df (g x)) (fderiv ℝ g x)
    calc ‖(Df (g x)).comp (fderiv ℝ g x)‖ ^ 2 ≤
          (‖Df (g x)‖ * ‖fderiv ℝ g x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = ‖Df (g x)‖ ^ 2 * ‖fderiv ℝ g x‖ ^ 2 := mul_pow _ _ _
  have hx' : ‖Df (g x)‖ ^ 2 ≤ K * LinearMap.det (Df (g x) : ℂ →ₗ[ℝ] ℂ) := by
    simpa [Complex.finrank_real_complex] using hx
  have hDf_nonneg : 0 ≤ K * LinearMap.det (Df (g x) : ℂ →ₗ[ℝ] ℂ) :=
    le_trans (pow_nonneg (norm_nonneg _) _) hx'
  have hprod1 : ‖Df (g x)‖ ^ 2 * ‖fderiv ℝ g x‖ ^ 2 ≤
      (K * LinearMap.det (Df (g x) : ℂ →ₗ[ℝ] ℂ)) * ‖fderiv ℝ g x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hx' (pow_nonneg (norm_nonneg _) _)
  have hprod2 : (K * LinearMap.det (Df (g x) : ℂ →ₗ[ℝ] ℂ)) * ‖fderiv ℝ g x‖ ^ 2 ≤
      (K * LinearMap.det (Df (g x) : ℂ →ₗ[ℝ] ℂ)) *
        (K_g * LinearMap.det (fderiv ℝ g x : ℂ →ₗ[ℝ] ℂ)) :=
    mul_le_mul_of_nonneg_left hDgx hDf_nonneg
  have hdet' : LinearMap.det
      (((Df (g x)).comp (fderiv ℝ g x) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      LinearMap.det (Df (g x) : ℂ →ₗ[ℝ] ℂ) *
        LinearMap.det (fderiv ℝ g x : ℂ →ₗ[ℝ] ℂ) :=
    LinearMap.det_comp (Df (g x) : ℂ →ₗ[ℝ] ℂ) (fderiv ℝ g x : ℂ →ₗ[ℝ] ℂ)
  rw [hdet', Complex.finrank_real_complex]
  calc ‖(Df (g x)).comp (fderiv ℝ g x)‖ ^ 2
      ≤ (K * LinearMap.det (Df (g x) : ℂ →ₗ[ℝ] ℂ)) * ‖fderiv ℝ g x‖ ^ 2 := hcomp.trans hprod1
    _ ≤ (K * LinearMap.det (Df (g x) : ℂ →ₗ[ℝ] ℂ)) *
          (K_g * LinearMap.det (fderiv ℝ g x : ℂ →ₗ[ℝ] ℂ)) := hprod2
    _ = (K * K_g) * (LinearMap.det (Df (g x) : ℂ →ₗ[ℝ] ℂ) *
          LinearMap.det (fderiv ℝ g x : ℂ →ₗ[ℝ] ℂ)) := by ring

/-- **Precomposition with a `C¹` embedding of outer dilatation at most `K_g`.** If `f` is
`K`-quasiregular on `Ω`, `g` is a real-`C¹` embedding of `Ω'` into `Ω` with
`‖Dg x‖² ≤ K_g det Dg x` on `Ω'`, then `f ∘ g` is `K * K_g`-quasiregular on `Ω'`. -/
theorem IsQuasiregularOn.precomp_contDiffOn {K K_g : ℝ} {f g : ℂ → ℂ} {Ω Ω' : Opens ℂ}
    (hf : IsQuasiregularOn K Ω f) (hg : ContDiffOn ℝ 1 g (Ω' : Set ℂ))
    (hinj : InjOn g (Ω' : Set ℂ))
    (hdet : ∀ x ∈ (Ω' : Set ℂ), (fderiv ℝ g x).det ≠ 0) (hKg : 1 ≤ K_g)
    (hDg : ∀ x ∈ (Ω' : Set ℂ),
      ‖fderiv ℝ g x‖ ^ 2 ≤ K_g * LinearMap.det (fderiv ℝ g x : ℂ →ₗ[ℝ] ℂ))
    (hmaps : MapsTo g (Ω' : Set ℂ) (Ω : Set ℂ)) :
    IsQuasiregularOn (K * K_g) Ω' (fun z : ℂ => f (g z)) := by
  obtain ⟨Df, hDf⟩ := hf.exists_hasWeakFDerivOn
  have hg_diff : DifferentiableOn ℝ g (Ω' : Set ℂ) := hg.differentiableOn (by norm_num)
  have hDcomp : HasWeakFDerivOn volume Ω' (fun z : ℂ => f (g z))
      (fun z => (Df (g z)).comp (fderiv ℝ g z)) :=
    hDf.comp_contDiffOn_diffeo hg hdet hmaps
  have hDg_cont : ContinuousOn (fderiv ℝ g) (Ω' : Set ℂ) :=
    hg.continuousOn_fderiv_of_isOpen Ω'.isOpen le_rfl
  have hLocPre : LocallyIntegrableOn (fun x => ‖Df (g x)‖ ^ finrank ℝ ℂ) Ω' volume :=
    (hf.locallyIntegrableOn_norm_pow hDf).comp_contDiffOn_diffeo Ω'.isOpen hg hdet hmaps
  have hloc := locallyIntegrableOn_norm_pow_comp_precomp hDg_cont hLocPre hDcomp
  rw [isQuasiregularOn_iff hDcomp]
  exact ⟨by nlinarith [hf.one_le, hKg], hf.continuousOn.comp hg.continuousOn hmaps, hloc,
    ae_norm_pow_le_mul_det_precomp_contDiff hf hDf hg_diff hinj hdet hDg hmaps⟩

end TauCeti

end

end
