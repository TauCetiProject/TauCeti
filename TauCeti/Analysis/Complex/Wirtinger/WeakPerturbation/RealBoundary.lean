/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.LaplaceReflection
public import TauCeti.Analysis.Complex.ReImTopology
public import TauCeti.Analysis.Complex.Wirtinger.WeakPerturbation
import TauCeti.Analysis.Sobolev.Local.Reflection.Odd
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# A first-order estimate up to a flat real boundary

A small measurable perturbation of the Cauchy–Riemann operator on the upper half of a symmetric
coordinate domain satisfies an `Lᵖ` estimate on smaller half-domains, including at the flat side.
The target real boundary subspace is the fixed subspace of an isometric conjugation. Conjugation
reflects the error of the coefficient from multiplication by `I` with the same pointwise bound.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal NNReal

namespace TauCeti

/-- Reflection by a contraction preserves `Lᵖ` membership and at most doubles the norm. -/
private theorem memLp_twistedReflection_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {U : Opens ℂ} (hU : ∀ z ∈ U, conj z ∈ U)
    (L : G →L[ℝ] G) (hL : ∀ w, ‖L w‖ ≤ ‖w‖) {g : ℂ → G}
    (hg : MemLp g p (volume.restrict U.upperHalf)) :
    MemLp (twistedReflection L g) p (volume.restrict U) ∧
      eLpNorm (twistedReflection L g) p (volume.restrict U) ≤
        2 * eLpNorm g p (volume.restrict U.upperHalf) := by
  let H : Set ℂ := {z : ℂ | 0 < z.im}
  have hH : MeasurableSet H := measurableSet_lt measurable_const measurable_im
  have hupper : volume.restrict (H ∩ (U : Set ℂ)) = volume.restrict U.upperHalf := by
    rw [Opens.coe_upperHalf, inter_comm]
  have hind : MemLp (H.indicator g) p (volume.restrict U) := by
    rw [memLp_indicator_iff_restrict hH.nullMeasurableSet, Measure.restrict_restrict hH, hupper]
    exact hg
  have hpre : (conjLIE : ℂ → ℂ) ⁻¹' (U : Set ℂ) = (U : Set ℂ) := by
    ext z
    change conj z ∈ U ↔ z ∈ U
    exact ⟨fun hz ↦ by simpa using hU (conj z) hz, hU z⟩
  have hconj := conjLIE.measurePreserving.restrict_preimage_emb
    conjLIE.toHomeomorph.measurableEmbedding (U : Set ℂ)
  rw [hpre] at hconj
  have hindc := hind.comp_measurePreserving hconj
  have hc : eLpNorm (H.indicator g ∘ conjLIE) p (volume.restrict U) =
      eLpNorm (H.indicator g) p (volume.restrict U) :=
    eLpNorm_comp_measurePreserving hind.aestronglyMeasurable hconj
  have hle : eLpNorm (fun z ↦ L ((H.indicator g ∘ conjLIE) z)) p (volume.restrict U) ≤
      eLpNorm (H.indicator g) p (volume.restrict U) := by
    rw [← hc]
    exact eLpNorm_mono_ae (L.continuous.comp_aestronglyMeasurable hindc.aestronglyMeasurable)
      (.of_forall fun z ↦ hL _)
  have hbound : eLpNorm (twistedReflection L g) p (volume.restrict U) ≤
      2 * eLpNorm g p (volume.restrict U.upperHalf) := by
    rw [funext (twistedReflection_def L g)]
    refine (eLpNorm_add_le hp).trans ((add_le_add le_rfl hle).trans_eq ?_)
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hH.nullMeasurableSet,
      Measure.restrict_restrict hH, hupper, two_mul]
  exact ⟨hbound.trans_lt (ENNReal.mul_lt_top (by simp) hg.eLpNorm_lt_top), hbound⟩

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The action on derivative fields induced by conjugating both source and target. -/
private def reflectFDerivL (L : F →L[ℝ] F) : (ℂ →L[ℝ] F) →L[ℝ] ℂ →L[ℝ] F :=
  (ContinuousLinearMap.compL ℝ ℂ F F L).comp
    ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip (conjCLE : ℂ →L[ℝ] ℂ))

omit [CompleteSpace F] in
private theorem norm_reflectFDerivL_le (R : F ≃ₗᵢ[ℝ] F) (D : ℂ →L[ℝ] F) :
    ‖reflectFDerivL R.toContinuousLinearEquiv.toContinuousLinearMap D‖ ≤ ‖D‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  change ‖R (D (conj z))‖ ≤ ‖D‖ * ‖z‖
  simpa only [R.norm_map, Complex.norm_conj] using D.le_opNorm (conj z)

/-- The action on the coefficient error induced by reflection of the normal coordinate. -/
private def reflectCoefficientL (L : F →L[ℝ] F) : (F →L[ℝ] F) →L[ℝ] F →L[ℝ] F :=
  -((ContinuousLinearMap.compL ℝ F F F L).comp ((ContinuousLinearMap.compL ℝ F F F).flip L))

/-- Multiplication by the imaginary unit as a real-linear map. -/
private def mulIL : F →L[ℝ] F := I • ContinuousLinearMap.id ℝ F

omit [CompleteSpace F] in
private theorem reflectedCoefficient_of_pos (L : F →L[ℝ] F) (A : ℂ → F →L[ℝ] F)
    {z : ℂ} (hz : 0 < z.im) :
    (mulIL (F := F) + twistedReflection (reflectCoefficientL L) (fun z ↦ A z - mulIL) z) = A z := by
  rw [twistedReflection_of_im_pos hz]
  abel

omit [CompleteSpace F] in
private theorem reflectedCoefficient_of_neg (R : F ≃ₗᵢ[ℝ] F) (hR : Involutive R)
    (hRI : ∀ w, R (I • w) = -(I • R w)) (A : ℂ → F →L[ℝ] F) {z : ℂ} (hz : z.im < 0)
    (w : F) :
    (mulIL (F := F) +
      twistedReflection (reflectCoefficientL R.toContinuousLinearEquiv.toContinuousLinearMap)
        (fun z ↦ A z - mulIL) z) w = -R (A (conj z) (R w)) := by
  rw [twistedReflection_of_im_neg hz]
  change I • w + -R (A (conj z) (R w) - I • R w) = _
  rw [map_sub, hRI, hR]
  abel

omit [CompleteSpace F] in
private theorem reflectedCoefficient_bound (R : F ≃ₗᵢ[ℝ] F) (hR : Involutive R)
    (hRI : ∀ w, R (I • w) = -(I • R w)) {U : Opens ℂ} (hU : ∀ z ∈ U, conj z ∈ U)
    {A : ℂ → F →L[ℝ] F} {δ : ℝ≥0}
    (hA : ∀ z ∈ U.upperHalf, ∀ w, ‖A z w - I • w‖ ≤ δ * ‖w‖)
    {z : ℂ} (hz : z ∈ U) (w : F) :
    ‖(mulIL (F := F) +
      twistedReflection (reflectCoefficientL R.toContinuousLinearEquiv.toContinuousLinearMap)
        (fun z ↦ A z - mulIL) z) w - I • w‖ ≤ δ * ‖w‖ := by
  rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
  · rw [reflectedCoefficient_of_neg R hR hRI A hneg]
    have hrewrite : -R (A (conj z) (R w)) - I • w =
        -R (A (conj z) (R w) - I • R w) := by
      rw [map_sub, hRI, hR]
      abel
    rw [hrewrite, norm_neg, R.norm_map]
    simpa only [R.norm_map] using hA (conj z) (Opens.mem_upperHalf.2
      ⟨hU z hz, by simpa using hneg⟩) (R w)
  · rw [twistedReflection_of_im_eq_zero hzero, add_zero]
    change ‖I • w - I • w‖ ≤ _
    simpa only [sub_self, norm_zero] using mul_nonneg δ.coe_nonneg (norm_nonneg w)
  · rw [reflectedCoefficient_of_pos _ A hpos]
    exact hA z (Opens.mem_upperHalf.2 ⟨hz, hpos⟩) w

omit [CompleteSpace F] in
private theorem ae_reflectedEquation (R : F ≃ₗᵢ[ℝ] F)
    (hR : Involutive R) (hRI : ∀ w, R (I • w) = -(I • R w)) {U : Opens ℂ}
    (hU : ∀ z ∈ U, conj z ∈ U) {A : ℂ → F →L[ℝ] F} {D : ℂ → ℂ →L[ℝ] F} {f : ℂ → F}
    (heq : ∀ᵐ z ∂volume.restrict U.upperHalf, D z 1 + A z (D z I) = f z) :
    let L := R.toContinuousLinearEquiv.toContinuousLinearMap
    let D' := twistedReflection (reflectFDerivL L) D
    let A' : ℂ → F →L[ℝ] F := fun z ↦
      mulIL + twistedReflection (reflectCoefficientL L) (fun z ↦ A z - mulIL) z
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
  · dsimp only [D', A']
    rw [twistedReflection_of_im_neg hzneg,
      reflectedCoefficient_of_neg R hR hRI A hzneg, twistedReflection_of_im_neg hzneg]
    change R (D (conj z) (conj 1)) + -R (A (conj z) (R (R (D (conj z) (conj I))))) =
      R (f (conj z))
    rw [map_one, conj_I, map_neg, hR, map_neg, map_neg, neg_neg, ← map_add]
    exact congrArg R (hn ⟨hzU, hzneg⟩)
  · dsimp only [D', A']
    rw [twistedReflection_of_im_pos hzpos, reflectedCoefficient_of_pos _ A hzpos,
      twistedReflection_of_im_pos hzpos]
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
    (hu : MemLp u p (volume.restrict U.upperHalf)) (hf : MemLp f p (volume.restrict U.upperHalf))
    (hDp : MemLp D p (volume.restrict U.upperHalf))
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
    mulIL + twistedReflection (reflectCoefficientL L) (fun z ↦ A z - mulIL) z
  have hL (w : F) : ‖L w‖ ≤ ‖w‖ := le_of_eq (R.norm_map w)
  have hLp := memLp_twistedReflection_bound hp hU L hL hu
  have hfLp := memLp_twistedReflection_bound hp hU L hL hf
  have hDLp := memLp_twistedReflection_bound hp hU (reflectFDerivL L) (norm_reflectFDerivL_le R) hDp
  have hm : AEStronglyMeasurable A' (volume.restrict U) := by
    have hμ : volume.restrict ((U : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}) =
        volume.restrict U.upperHalf := by
      rw [Measure.restrict_congr_set (inter_setOf_im_nonneg_ae_eq_interior U),
        Opens.interior_inter_setOf_im_nonneg_eq_upperHalf]
    have hc : AEStronglyMeasurable (fun z ↦ A z - mulIL)
        (volume.restrict ((U : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im})) := by
      rw [hμ]
      exact hA.sub (aestronglyMeasurable_const (b := (mulIL : F →L[ℝ] F)))
    have hm := AEStronglyMeasurable.twistedReflection hU (reflectCoefficientL L) hc
    exact aestronglyMeasurable_const.add hm
  have hleft : D =ᵐ[volume.restrict (K ∩ {z : ℂ | 0 < z.im})] D' :=
    (ae_restrict_mem (hKm.inter (measurableSet_lt measurable_const measurable_im))).mono
      fun z hz ↦ (twistedReflection_of_im_pos hz.2).symm
  rw [eLpNorm_congr_ae hleft]
  calc
    _ ≤ eLpNorm D' p (volume.restrict K) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono_set _ inter_subset_left)
    _ ≤ C * (eLpNorm (twistedReflection L f) p (volume.restrict U) +
        eLpNorm (twistedReflection L u) p (volume.restrict U)) :=
      hC _ _ _ _ hD hLp.1 hDLp.1 hm (fun z hz w ↦ reflectedCoefficient_bound R hR hRI hU hAδ hz w)
        (ae_reflectedEquation R hR hRI hU heq)
    _ ≤ _ := by
      push_cast
      rw [mul_comm (2 : ℝ≥0∞) (C : ℝ≥0∞), mul_assoc, mul_add (2 : ℝ≥0∞)]
      gcongr
      · exact hfLp.2
      · exact hLp.2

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
           (twistedReflection ((ContinuousLinearMap.compL ℝ ℂ F F L).comp
             ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip (conjCLE : ℂ →L[ℝ] ℂ))) D)) →
        MemLp u p (volume.restrict U.upperHalf) → MemLp f p (volume.restrict U.upperHalf) →
        MemLp D p (volume.restrict U.upperHalf) →
        AEStronglyMeasurable A (volume.restrict U.upperHalf) →
        (∀ z ∈ U.upperHalf, ∀ w, ‖A z w - I • w‖ ≤ δ * ‖w‖) →
        (∀ᵐ z ∂volume.restrict U.upperHalf, D z 1 + A z (D z I) = f z) →
        eLpNorm D p (volume.restrict (K ∩ {z : ℂ | 0 < z.im})) ≤
          C * (eLpNorm f p (volume.restrict U.upperHalf) +
            eLpNorm u p (volume.restrict U.upperHalf)) := by
  obtain ⟨δ, hδ, hEstimate⟩ := exists_eLpNorm_weakFDeriv_le_of_near_I_smul (F := F) hp hp_top
  refine ⟨δ, hδ, fun U K hU hK hKU ↦ ?_⟩
  obtain ⟨C, hC⟩ := hEstimate hK hKU
  exact ⟨2 * C, fun R hR hRI u f D A hD hu hf hDp hA hAδ heq ↦
    halfDiscEstimate hp.le R hR hRI hU hK.measurableSet hC hu hf hDp hA hAδ heq hD⟩

/-- Estimate on the upper half of a symmetric domain for the strong Sobolev equation
`∂ₛu + A ∂ₜu = f`. The larger half-domain includes continuous boundary values in the fixed
real subspace of the target conjugation. The coefficient is specified only on the open half,
and may have any bounded perturbation value near the flat side. Taking the larger domain to
be a disc centred on the real axis gives the estimate on a smaller half-disc. -/
theorem exists_eLpNorm_weakFDeriv_upperHalf_le_of_near_I_smul {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ ⦃U : Opens ℂ⦄ ⦃K : Set ℂ⦄, (∀ z ∈ U, conj z ∈ U) →
      IsCompact K → K ⊆ U → ∃ C : ℝ≥0,
      ∀ (R : F ≃ₗᵢ[ℝ] F), Involutive R → (∀ w, R (I • w) = -(I • R w)) →
        ∀ (u f : ℂ → F) (D : ℂ → ℂ →L[ℝ] F) (A : ℂ → F →L[ℝ] F),
        HasWeakFDerivOn volume U.upperHalf u D →
        ContinuousOn u ((U : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}) →
        (∀ x : ℝ, (x : ℂ) ∈ U → R (u x) = u x) →
        MemLp u p (volume.restrict U.upperHalf) → MemLp f p (volume.restrict U.upperHalf) →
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
  refine ⟨C, fun R hR hRI u f D A hD hc hfix hu hf hDp hA hAδ heq ↦ ?_⟩
  refine hC R hR hRI u f D A ?_ hu hf hDp hA hAδ heq
  have hμ : volume.restrict ((U : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}) =
      volume.restrict U.upperHalf := by
    rw [Measure.restrict_congr_set (inter_setOf_im_nonneg_ae_eq_interior U),
      Opens.interior_inter_setOf_im_nonneg_eq_upperHalf]
  have hD₁ : MemLpLoc 1 ((U : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}) D := by
    apply MemLpLoc.mono_exponent (p := p) _ hp.le
    exact MemLp.memLpLoc (hμ ▸ hDp)
  rw [← Opens.interior_inter_setOf_im_nonneg_eq_upperHalf] at hD
  exact hD.twistedReflection (fun z hz _ ↦ hU z hz)
    R.toContinuousLinearEquiv.toContinuousLinearMap hc hfix hD₁

end TauCeti
