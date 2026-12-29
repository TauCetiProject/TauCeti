/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Separation
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Compress
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectrumOf

/-!
# The spectral measure of a reduced restriction

Let `A` be a self-adjoint partial linear map on a complex Hilbert space `H` with spectral measure
`P_A`, and let `U` be a closed subspace of `H` with orthogonal projection `Q`. Then `U` reduces `A`
exactly when `Q` commutes with every spectral projection `P_A(B)`
(`IsSelfAdjoint.isReducing_iff_forall_commute_spectralPVM_proj`). In that case the reduced
restriction `A|_U` is self-adjoint (`LinearPMap.IsReducing.isSelfAdjoint_restrict`), and its
spectral measure is the compression `B ↦ P_A(B)|_U` of `P_A` to `U`
(`IsSelfAdjoint.spectralPVM_restrict`): the resolvent of `A|_U` is the restriction of the
resolvent of `A`, so the compression satisfies the resolvent formula of `A|_U`, which
characterizes its spectral measure. Consequently the vector spectral measures of `A|_U` are those
of `A` (`IsSelfAdjoint.spectralPVM_restrict_diag`), and the spectrum of `A|_U` is the support of
`P_A` on `U`: a real `t` lies in it exactly when `P_A((t - ε, t + ε)) Q ≠ 0` for every `ε > 0`
(`IsSelfAdjoint.ofReal_mem_spectrum_restrict_iff`), that is, when every interval around `t` is
charged by the spectral measure of some vector of `U`
(`IsSelfAdjoint.spectrum_restrict_eq_image_spectrumOf`).

## Main results

* `IsSelfAdjoint.isReducing_iff_forall_commute_spectralPVM_proj`: `U` reduces `A` exactly when its
  orthogonal projection commutes with every spectral projection of `A`.
* `IsSelfAdjoint.spectralPVM_restrict`: the spectral measure of `A|_U` is the compression of
  `P_A` to `U`.
* `IsSelfAdjoint.spectralPVM_restrict_diag`: `μ^{A|_U}_u = μ^A_u` for `u ∈ U`.
* `IsSelfAdjoint.ofReal_mem_spectrum_restrict_iff`: `t ∈ σ(A|_U)` exactly when
  `P_A((t - ε, t + ε)) Q ≠ 0` for every `ε > 0`.
* `IsSelfAdjoint.spectrum_restrict_eq_image_spectrumOf`: `σ(A|_U)` is the support of `P_A` on
  the vectors of `U`.
* `IsSelfAdjoint.spectrum_eq_image_spectrumOf`: `σ(A)` is the support of `P_A`.
* `IsSelfAdjoint.spectrum_restrict_range_spectralPVM_proj_subset`: the spectrum of `A` restricted
  to the range of `P_A(B)` lies in the closure of `σ(A) ∩ B`.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, Lemma 2.24 (reduction by a projection commuting with the resolvent), Theorem 3.7
  (uniqueness of the spectral measure) and Corollary 4.6.
-/

public section

noncomputable section

open TauCeti
open scoped InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- **Reducing subspaces of a self-adjoint operator.** A subspace `U` with an orthogonal
projection reduces a self-adjoint partial linear map `A` exactly when its orthogonal projection
commutes with every spectral projection of `A`. -/
theorem _root_.IsSelfAdjoint.isReducing_iff_forall_commute_spectralPVM_proj
    (hA : IsSelfAdjoint A) (U : Submodule ℂ H) [U.HasOrthogonalProjection] :
    A.IsReducing U ↔ ∀ B hB, Commute ((A.spectralPVM hA).proj B hB) U.starProjection := by
  rw [isReducing_iff_intertwines_starProjection, hA.intertwines_iff_forall_commute_spectralPVM_proj]

variable {U : Submodule ℂ H} [CompleteSpace U]

/-- **The spectral measure of a reduced restriction.** If a closed subspace `U` reduces a
self-adjoint partial linear map `A`, the spectral measure of the reduced restriction `A|_U` is the
compression `B ↦ P_A(B)|_U` of the spectral measure of `A` to `U`. -/
theorem _root_.IsSelfAdjoint.spectralPVM_restrict (hA : IsSelfAdjoint A) (hR : A.IsReducing U) :
    (A.restrict hR.isInvariant.apply_mem).spectralPVM (hR.isSelfAdjoint_restrict hA) =
      (A.spectralPVM hA).compress U
        ((hA.isReducing_iff_forall_commute_spectralPVM_proj U).1 hR) := by
  symm
  refine ((hR.isSelfAdjoint_restrict hA).eq_spectralPVM_iff _).2 fun z hz u ↦ ?_
  have hzA : z ∈ A.continuousResolventSet := hA.mem_continuousResolventSet_of_im_ne_zero hz.ne'
  -- The resolvent of the reduced restriction is the restriction of the resolvent of `A`.
  rw [resolvent_eq_of_isResolventAt (hR.isResolventAt_restrict (isResolventAt_resolvent hzA)),
    ProjValMeasure.compress_diag, Submodule.coe_inner, ContinuousLinearMap.coe_restrict_apply]
  exact hA.inner_resolvent_apply_eq_integral hzA u

/-- The spectral projections of a reduced restriction `A|_U` are the restrictions to `U` of the
spectral projections of `A`. -/
theorem _root_.IsSelfAdjoint.coe_spectralPVM_restrict_proj_apply (hA : IsSelfAdjoint A)
    (hR : A.IsReducing U) (B : Set ℝ) (hB : MeasurableSet B) (u : U) :
    (((A.restrict hR.isInvariant.apply_mem).spectralPVM (hR.isSelfAdjoint_restrict hA)).proj B hB
      u : H) = (A.spectralPVM hA).proj B hB u := by
  rw [hA.spectralPVM_restrict hR, ProjValMeasure.coe_compress_proj_apply]

/-- **Vector spectral measures of a reduced restriction.** For `u` in a closed subspace `U`
reducing a self-adjoint partial linear map `A`, the spectral measure of `u` for the reduced
restriction `A|_U` is its spectral measure for `A`. -/
theorem _root_.IsSelfAdjoint.spectralPVM_restrict_diag (hA : IsSelfAdjoint A)
    (hR : A.IsReducing U) (u : U) :
    ((A.restrict hR.isInvariant.apply_mem).spectralPVM (hR.isSelfAdjoint_restrict hA)).diag u =
      (A.spectralPVM hA).diag u := by
  rw [hA.spectralPVM_restrict hR, ProjValMeasure.compress_diag]

/-- **The spectrum of a reduced restriction.** If a closed subspace `U` with orthogonal projection
`Q` reduces a self-adjoint partial linear map `A`, a real number `t` lies in the spectrum of the
reduced restriction `A|_U` exactly when `P_A((t - ε, t + ε)) Q ≠ 0` for every `ε > 0`. -/
theorem _root_.IsSelfAdjoint.ofReal_mem_spectrum_restrict_iff (hA : IsSelfAdjoint A)
    (hR : A.IsReducing U) (t : ℝ) :
    (t : ℂ) ∈ (A.restrict hR.isInvariant.apply_mem).spectrum ↔
      ∀ ε > 0, (A.spectralPVM hA).proj (Set.Ioo (t - ε) (t + ε)) measurableSet_Ioo *
        U.starProjection ≠ 0 := by
  rw [(hR.isSelfAdjoint_restrict hA).ofReal_mem_spectrum_iff, hA.spectralPVM_restrict hR]
  simp only [ne_eq, ProjValMeasure.compress_proj_eq_zero_iff]

/-- **The spectrum of a reduced restriction is the support of the spectral measure on the
subspace.** If a closed subspace `U` reduces a self-adjoint partial linear map `A`, the spectrum
of the reduced restriction `A|_U` consists of the real points `t` every neighbourhood of which is
charged by the spectral measure `μ^A_f` of some `f ∈ U`. -/
theorem _root_.IsSelfAdjoint.spectrum_restrict_eq_image_spectrumOf (hA : IsSelfAdjoint A)
    (hR : A.IsReducing U) :
    (A.restrict hR.isInvariant.apply_mem).spectrum =
      ((↑) : ℝ → ℂ) '' (A.spectralPVM hA).spectrumOf (· ∈ U) :=
  (hR.isSelfAdjoint_restrict hA).spectrum_eq_image_of_forall_ofReal_mem_iff fun t ↦
    (hA.ofReal_mem_spectrum_restrict_iff hR t).trans
      ProjValMeasure.mem_spectrumOf_mem_iff_forall_Ioo.symm

/-- **The spectrum of a self-adjoint operator is the support of its spectral measure.** It
consists of the real points `t` every neighbourhood of which is charged by the spectral measure
`μ^A_f` of some vector `f`. -/
theorem _root_.IsSelfAdjoint.spectrum_eq_image_spectrumOf (hA : IsSelfAdjoint A) :
    A.spectrum = ((↑) : ℝ → ℂ) '' (A.spectralPVM hA).spectrumOf fun _ ↦ True :=
  hA.spectrum_eq_image_of_forall_ofReal_mem_iff fun t ↦ by
    have h := ProjValMeasure.mem_spectrumOf_mem_iff_forall_Ioo (P := A.spectralPVM hA) (U := ⊤)
      (t := t)
    simp only [Submodule.mem_top, Submodule.starProjection_top, ← ContinuousLinearMap.one_def,
      mul_one] at h
    exact (hA.ofReal_mem_spectrum_iff t).trans h.symm

/-- **Spectral inclusion for a spectral subspace.** The spectrum of the restriction of a
self-adjoint operator `A` to the range of `P_A(B)` is contained in the closure of
`σ(A) ∩ B`. -/
theorem _root_.IsSelfAdjoint.spectrum_restrict_range_spectralPVM_proj_subset
    (hA : IsSelfAdjoint A) {B : Set ℝ} (hB : MeasurableSet B) :
    (A.restrict (hA.isReducing_range_spectralPVM_proj B hB).isInvariant.apply_mem).spectrum ⊆
      _root_.closure (A.spectrum ∩ ((↑) : ℝ → ℂ) '' B) := by
  intro z hz
  have hR := hA.isReducing_range_spectralPVM_proj B hB
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : ℂ) = z :=
    (hR.isSelfAdjoint_restrict hA).spectrum_subset_range_ofReal hz
  have hmem := (hA.ofReal_mem_spectrum_restrict_iff hR t).1 hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_contra! hno
  refine hmem ε hε ?_
  rw [ProjValMeasure.starProjection_range_proj, (A.spectralPVM hA).proj_inter _ _ _ hB]
  refine hA.spectralPVM_proj_eq_zero_of_forall_mem_continuousResolventSet _ fun s hs ↦ ?_
  by_contra hsA
  have hdist : dist (t : ℂ) (s : ℂ) < ε := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_lt_iff]
    exact ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
  exact not_le_of_gt hdist (hno s ⟨(A.mem_spectrum_iff _).2 hsA, s, hs.2, rfl⟩)

private theorem spectrum_subset_closure_of_toPMap_top_eq_restrict
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A) {s₀ : Set ℝ} (hs₀ : MeasurableSet s₀)
    {A₀ : ((A.spectralPVM hA).proj s₀ hs₀).range →L[ℂ] ((A.spectralPVM hA).proj s₀ hs₀).range}
    (hA₀ : (A₀ : _ →ₗ[ℂ] _).toPMap ⊤ =
      A.restrict (hA.isReducing_range_spectralPVM_proj s₀ hs₀).isInvariant.apply_mem) :
    _root_.spectrum ℂ A₀ ⊆ _root_.closure (A.spectrum ∩ ((↑) : ℝ → ℂ) '' s₀) := by
  intro z hz
  have h1 : z ∈ (A₀.toLinearMap.toPMap ⊤).spectrum := by
    rwa [ContinuousLinearMap.spectrum_toPMap_top]
  rw [hA₀] at h1
  exact hA.spectrum_restrict_range_spectralPVM_proj_subset hs₀ h1

/-- **Spectral separation of bounded spectral restrictions.** If `s, t ⊆ ℝ` are separated by `δ`
for self-adjoint operators `A, B` and `A₀, B₀` are everywhere-defined bounded operators agreeing
with the restrictions of `A, B` to spectral subspaces for measurable subsets `s₀ ⊆ s` and
`t₀ ⊆ t`, then the spectra of `A₀` and `B₀` are separated by `δ`. -/
theorem SpectralSetsSeparated.le_norm_sub_of_toPMap_top_eq_restrict
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {A : E →ₗ.[ℂ] E} {B : F →ₗ.[ℂ] F} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {s t s₀ t₀ : Set ℝ} (hs₀ : MeasurableSet s₀) (ht₀ : MeasurableSet t₀)
    (hss : s₀ ⊆ s) (htt : t₀ ⊆ t) {δ : ℝ} (hsep : SpectralSetsSeparated A B s t δ)
    {A₀ : ((A.spectralPVM hA).proj s₀ hs₀).range →L[ℂ] ((A.spectralPVM hA).proj s₀ hs₀).range}
    {B₀ : ((B.spectralPVM hB).proj t₀ ht₀).range →L[ℂ] ((B.spectralPVM hB).proj t₀ ht₀).range}
    (hA₀ : (A₀ : _ →ₗ[ℂ] _).toPMap ⊤ =
      A.restrict (hA.isReducing_range_spectralPVM_proj s₀ hs₀).isInvariant.apply_mem)
    (hB₀ : (B₀ : _ →ₗ[ℂ] _).toPMap ⊤ =
      B.restrict (hB.isReducing_range_spectralPVM_proj t₀ ht₀).isInvariant.apply_mem) :
    ∀ z ∈ _root_.spectrum ℂ A₀, ∀ w ∈ _root_.spectrum ℂ B₀, δ ≤ ‖z - w‖ :=
  fun _ hz _ hw ↦ (hsep.mono_sets hss htt).le_norm_sub_of_mem_closure
    (spectrum_subset_closure_of_toPMap_top_eq_restrict hA hs₀ hA₀ hz)
    (spectrum_subset_closure_of_toPMap_top_eq_restrict hB ht₀ hB₀ hw)

end LinearPMap
