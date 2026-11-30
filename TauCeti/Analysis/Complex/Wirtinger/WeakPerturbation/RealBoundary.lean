/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.LaplaceReflection
public import TauCeti.Analysis.Complex.ReImTopology
public import TauCeti.Analysis.Complex.Wirtinger.WeakPerturbation
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.HalfPlane.Reflection
import TauCeti.Analysis.Sobolev.Local.Reflection.Odd
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# A first-order estimate up to a flat real boundary

A small measurable perturbation of the Cauchy–Riemann operator on the upper half of a symmetric
coordinate domain satisfies an `Lᵖ` estimate on smaller half-domains, including at the flat side.
The target real boundary subspace is the fixed subspace of an isometric conjugation. Conjugation
reflects the error of the coefficient from multiplication by `I` with the same pointwise bound:
below the axis the reflected coefficient is `-R A(conj z) R`, as in McDuff–Salamon's reflection.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.4, equation (B.4.3) and Lemma B.4.6.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal NNReal

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
private theorem norm_reflectFDerivL_le (R : F ≃ₗᵢ[ℝ] F) (D : ℂ →L[ℝ] F) :
    ‖reflectFDerivL R.toContinuousLinearEquiv.toContinuousLinearMap D‖ ≤ ‖D‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  rw [reflectFDerivL_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  simpa only [R.norm_map, Complex.norm_conj] using D.le_opNorm (conj z)

/-- Multiplication by the imaginary unit as a real-linear map. -/
private def mulIL : F →L[ℝ] F := I • ContinuousLinearMap.id ℝ F

omit [CompleteSpace F] in
@[simp]
private theorem mulIL_apply (w : F) : mulIL w = I • w := rfl

omit [CompleteSpace F] in
private theorem reflectedCoefficient_bound (R : F ≃ₗᵢ[ℝ] F)
    {U : Opens ℂ} (hU : ∀ z ∈ U, conj z ∈ U)
    {A : ℂ → F →L[ℝ] F} {δ : ℝ≥0}
    (hA : ∀ z ∈ U.upperHalf, ∀ w, ‖A z w - I • w‖ ≤ δ * ‖w‖)
    {z : ℂ} (hz : z ∈ U) (w : F) :
    ‖(mulIL (F := F) + crReflectionCoeff R.toContinuousLinearEquiv
      (fun z ↦ A z - mulIL) z) w - I • w‖ ≤ δ * ‖w‖ := by
  let A₀ := crReflectionCoeff R.toContinuousLinearEquiv (fun z ↦ A z - mulIL)
  have heq : ((mulIL (F := F)) + A₀ z) w - I • w = A₀ z w := by
    rw [add_apply, mulIL_apply]
    abel
  rw [heq]
  dsimp only [A₀]
  rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
  · rw [crReflectionCoeff_apply_of_im_neg hneg, norm_neg]
    -- The inverse of `R` as a continuous linear equivalence is the inverse isometry.
    rw [show R.toContinuousLinearEquiv.symm w = R.symm w from rfl]
    simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv, R.norm_map, sub_apply,
      mulIL_apply]
    have h := hA (conj z) (Opens.mem_upperHalf.2 ⟨hU z hz, by simpa using hneg⟩) (R.symm w)
    simpa only [R.symm.norm_map] using h
  · rw [crReflectionCoeff_of_im_eq_zero hzero, zero_apply, norm_zero]
    positivity
  · rw [crReflectionCoeff_of_im_pos hpos]
    exact hA z (Opens.mem_upperHalf.2 ⟨hz, hpos⟩) w

omit [CompleteSpace F] in
private theorem ae_reflectedEquation (R : F ≃ₗᵢ[ℝ] F)
    (hR : Involutive R) (hRI : ∀ w, R (I • w) = -(I • R w)) {U : Opens ℂ}
    (hU : ∀ z ∈ U, conj z ∈ U) {A : ℂ → F →L[ℝ] F} {D : ℂ → ℂ →L[ℝ] F} {f : ℂ → F}
    (heq : ∀ᵐ z ∂volume.restrict U.upperHalf, D z 1 + A z (D z I) = f z) :
    let L := R.toContinuousLinearEquiv.toContinuousLinearMap
    let D' := twistedReflection (reflectFDerivL L) D
    let A' : ℂ → F →L[ℝ] F := fun z ↦
      mulIL + crReflectionCoeff R.toContinuousLinearEquiv (fun z ↦ A z - mulIL) z
    ∀ᵐ z ∂volume.restrict U, D' z 1 + A' z (D' z I) = twistedReflection L f z := by
  intro L D' A'
  rw [Opens.coe_upperHalf] at heq
  have hneg := ae_restrict_im_neg_of_ae_restrict_im_pos (fun z hz _ ↦ hU z hz) heq
  have hpos := (ae_restrict_iff' (U.isOpen.measurableSet.inter
    (measurableSet_lt measurable_const measurable_im))).1 heq
  have hneg' := (ae_restrict_iff' (U.isOpen.measurableSet.inter
    (measurableSet_lt measurable_im measurable_const))).1 hneg
  refine (ae_restrict_iff' U.isOpen.measurableSet).2 ?_
  filter_upwards [Complex.ae_im_ne_zero, hpos, hneg'] with z hz hp hn hzU
  rcases lt_or_gt_of_ne hz with hzneg | hzpos
  · have hRinv (w : F) : R.toContinuousLinearEquiv.symm w = R w :=
      R.injective ((R.toContinuousLinearEquiv.apply_symm_apply w).trans (hR w).symm)
    have hA' (w : F) : A' z w = -R (A (conj z) (R w)) := by
      dsimp only [A']
      rw [add_apply, crReflectionCoeff_apply_of_im_neg hzneg, hRinv, mulIL_apply, sub_apply,
        mulIL_apply]
      simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv]
      rw [map_sub, hRI, hR]
      abel
    dsimp only [D']
    rw [twistedReflection_of_im_neg hzneg, hA', twistedReflection_of_im_neg hzneg]
    simp only [L, reflectFDerivL_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [map_one, conj_I, map_neg, hR, map_neg, map_neg, neg_neg, ← map_add]
    exact congrArg R (hn ⟨hzU, hzneg⟩)
  · have hA' : A' z = A z := by
      dsimp only [A']
      rw [crReflectionCoeff_of_im_pos hzpos]
      abel
    dsimp only [D']
    rw [twistedReflection_of_im_pos hzpos, hA', twistedReflection_of_im_pos hzpos]
    exact hp ⟨hzU, hzpos⟩

omit [CompleteSpace F] in
private theorem halfDiscEstimate {p : ℝ≥0∞} (hp : 1 ≤ p) {δ C : ℝ≥0}
    (R : F ≃ₗᵢ[ℝ] F) (hR : Involutive R) (hRI : ∀ w, R (I • w) = -(I • R w))
    {U : Opens ℂ} (hU : ∀ z ∈ U, conj z ∈ U) {K : Set ℂ} (hKm : MeasurableSet K)
    (hC : ∀ (u f : ℂ → F) (D : ℂ → ℂ →L[ℝ] F) (A : ℂ → F →L[ℝ] F),
      HasWeakFDerivOn volume U u D → MemLp u p (volume.restrict U) →
      MemLp D p (volume.restrict U) → AEStronglyMeasurable A (volume.restrict U) →
      (∀ z ∈ U, ∀ w, ‖A z w - I • w‖ ≤ δ * ‖w‖) →
      (∀ᵐ z ∂volume.restrict U, D z 1 + A z (D z I) = f z) →
      eLpNorm D p (volume.restrict K) ≤
        C * (eLpNorm f p (volume.restrict U) + eLpNorm u p (volume.restrict U)))
    {u f : ℂ → F} {D : ℂ → ℂ →L[ℝ] F} {A : ℂ → F →L[ℝ] F}
    (hu : MemLp u p (volume.restrict U.upperHalf)) (hDp : MemLp D p (volume.restrict U.upperHalf))
    (hA : AEStronglyMeasurable A (volume.restrict U.upperHalf))
    (hAδ : ∀ z ∈ U.upperHalf, ∀ w, ‖A z w - I • w‖ ≤ δ * ‖w‖)
    (heq : ∀ᵐ z ∂volume.restrict U.upperHalf, D z 1 + A z (D z I) = f z)
    (hD : let L := R.toContinuousLinearEquiv.toContinuousLinearMap
      HasWeakFDerivOn volume U (twistedReflection L u) (twistedReflection (reflectFDerivL L) D)) :
    eLpNorm D p (volume.restrict (K ∩ {z : ℂ | 0 < z.im})) ≤
      (2 * C : ℝ≥0) * (eLpNorm f p (volume.restrict U.upperHalf) +
        eLpNorm u p (volume.restrict U.upperHalf)) := by
  let L := R.toContinuousLinearEquiv.toContinuousLinearMap
  let D' := twistedReflection (reflectFDerivL L) D
  let A' : ℂ → F →L[ℝ] F := fun z ↦
    mulIL + crReflectionCoeff R.toContinuousLinearEquiv (fun z ↦ A z - mulIL) z
  have hL (w : F) : ‖L w‖ ≤ ‖w‖ := le_of_eq (R.norm_map w)
  have hU' : MapsTo (starRingEnd ℂ) (U : Set ℂ) U := fun _ hz ↦ hU _ hz
  have hμ := restrict_inter_setOf_im_nonneg_eq_restrict_upperHalf U
  have hbound (g : ℂ → F) : eLpNorm (twistedReflection L g) p (volume.restrict U) ≤
      2 * eLpNorm g p (volume.restrict U.upperHalf) := by
    simpa only [hμ] using eLpNorm_twistedReflection_le hU' hL hp g
  have hLp := (hμ ▸ hu).twistedReflection hU' hL hp
  have hDLp := (hμ ▸ hDp).twistedReflection hU' (norm_reflectFDerivL_le R) hp
  have hm : AEStronglyMeasurable A' (volume.restrict U) := by
    have hc : AEStronglyMeasurable (fun z ↦ A z - mulIL)
        (volume.restrict ((U : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im})) := by
      rw [hμ]
      exact hA.sub (aestronglyMeasurable_const (b := (mulIL : F →L[ℝ] F)))
    simp only [A', crReflectionCoeff_def]
    exact aestronglyMeasurable_const.add (hc.twistedReflection hU _)
  have hleft : D =ᵐ[volume.restrict (K ∩ {z : ℂ | 0 < z.im})] D' :=
    (ae_restrict_mem (hKm.inter (measurableSet_lt measurable_const measurable_im))).mono
      fun z hz ↦ (twistedReflection_of_im_pos hz.2).symm
  rw [eLpNorm_congr_ae hleft]
  calc
    _ ≤ eLpNorm D' p (volume.restrict K) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono_set _ inter_subset_left)
    _ ≤ C * (eLpNorm (twistedReflection L f) p (volume.restrict U) +
        eLpNorm (twistedReflection L u) p (volume.restrict U)) :=
      hC _ _ _ _ hD hLp hDLp hm (fun z hz w ↦ reflectedCoefficient_bound R hU hAδ hz w)
        (ae_reflectedEquation R hR hRI hU heq)
    _ ≤ _ := by
      push_cast
      rw [mul_comm (2 : ℝ≥0∞) (C : ℝ≥0∞), mul_assoc, mul_add (2 : ℝ≥0∞)]
      gcongr
      · exact hbound f
      · exact hbound u

/-- A weak derivative of the twisted reflection gives the perturbation estimate on the upper
half of a symmetric domain. The reflected derivative is obtained by conjugating its input and
output below the axis. This formulation accepts weak reflection constructed from trace data. -/
theorem exists_eLpNorm_weakFDeriv_upperHalf_le_of_twistedReflection {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ ⦃U : Opens ℂ⦄ ⦃K : Set ℂ⦄, (∀ z ∈ U, conj z ∈ U) →
      IsCompact K → K ⊆ U → ∃ C : ℝ≥0,
      ∀ (R : F ≃ₗᵢ[ℝ] F), Involutive R → (∀ w, R (I • w) = -(I • R w)) →
        ∀ (u f : ℂ → F) (D : ℂ → ℂ →L[ℝ] F) (A : ℂ → F →L[ℝ] F),
        (let L := R.toContinuousLinearEquiv.toContinuousLinearMap
         HasWeakFDerivOn volume U (twistedReflection L u)
           (twistedReflection (reflectFDerivL L) D)) →
        MemLp u p (volume.restrict U.upperHalf) →
        MemLp D p (volume.restrict U.upperHalf) →
        AEStronglyMeasurable A (volume.restrict U.upperHalf) →
        (∀ z ∈ U.upperHalf, ∀ w, ‖A z w - I • w‖ ≤ δ * ‖w‖) →
        (∀ᵐ z ∂volume.restrict U.upperHalf, D z 1 + A z (D z I) = f z) →
        eLpNorm D p (volume.restrict (K ∩ {z : ℂ | 0 < z.im})) ≤
          C * (eLpNorm f p (volume.restrict U.upperHalf) +
            eLpNorm u p (volume.restrict U.upperHalf)) := by
  obtain ⟨δ, hδ, hEstimate⟩ :=
    exists_eLpNorm_weakFDeriv_le_of_norm_sub_I_smul_le (F := F) hp hp_top
  refine ⟨δ, hδ, fun U K hU hK hKU ↦ ?_⟩
  obtain ⟨C, hC⟩ := hEstimate hK hKU
  exact ⟨2 * C, fun R hR hRI u f D A hD hu hDp hA hAδ heq ↦
    halfDiscEstimate hp.le R hR hRI hU hK.measurableSet hC hu hDp hA hAδ heq hD⟩

/-- Estimate on the upper half of a symmetric domain for the strong Sobolev equation
`∂ₛu + A ∂ₜu = f`. The larger half-domain includes continuous boundary values in the fixed
real subspace of the target conjugation. The coefficient is constrained only on the open upper
half; its values on the real axis are irrelevant. Taking the larger domain to
be a disc centred on the real axis gives the estimate on a smaller half-disc. -/
theorem exists_eLpNorm_weakFDeriv_upperHalf_le_of_norm_sub_I_smul_le {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ ⦃U : Opens ℂ⦄ ⦃K : Set ℂ⦄, (∀ z ∈ U, conj z ∈ U) →
      IsCompact K → K ⊆ U → ∃ C : ℝ≥0,
      ∀ (R : F ≃ₗᵢ[ℝ] F), Involutive R → (∀ w, R (I • w) = -(I • R w)) →
        ∀ (u f : ℂ → F) (D : ℂ → ℂ →L[ℝ] F) (A : ℂ → F →L[ℝ] F),
        HasWeakFDerivOn volume U.upperHalf u D →
        ContinuousOn u ((U : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}) →
        (∀ x : ℝ, (x : ℂ) ∈ U → R (u x) = u x) →
        MemLp u p (volume.restrict U.upperHalf) →
        MemLp D p (volume.restrict U.upperHalf) →
        AEStronglyMeasurable A (volume.restrict U.upperHalf) →
        (∀ z ∈ U.upperHalf, ∀ w, ‖A z w - I • w‖ ≤ δ * ‖w‖) →
        (∀ᵐ z ∂volume.restrict U.upperHalf, D z 1 + A z (D z I) = f z) →
        eLpNorm D p (volume.restrict (K ∩ {z : ℂ | 0 < z.im})) ≤
          C * (eLpNorm f p (volume.restrict U.upperHalf) +
            eLpNorm u p (volume.restrict U.upperHalf)) := by
  obtain ⟨δ, hδ, hEstimate⟩ :=
    exists_eLpNorm_weakFDeriv_upperHalf_le_of_twistedReflection (F := F) hp hp_top
  refine ⟨δ, hδ, fun U K hU hK hKU ↦ ?_⟩
  obtain ⟨C, hC⟩ := hEstimate hU hK hKU
  refine ⟨C, fun R hR hRI u f D A hD hc hfix hu hDp hA hAδ heq ↦ ?_⟩
  refine hC R hR hRI u f D A ?_ hu hDp hA hAδ heq
  have hμ := restrict_inter_setOf_im_nonneg_eq_restrict_upperHalf U
  have hD₁ : MemLpLoc 1 ((U : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}) D := by
    apply MemLpLoc.mono_exponent (p := p) _ hp.le
    exact MemLp.memLpLoc (hμ ▸ hDp)
  rw [← Opens.interior_inter_setOf_im_nonneg_eq_upperHalf] at hD
  simp only [reflectFDerivL_def]
  exact hD.twistedReflection (fun z hz _ ↦ hU z hz)
    R.toContinuousLinearEquiv.toContinuousLinearMap hc hfix hD₁

end TauCeti
