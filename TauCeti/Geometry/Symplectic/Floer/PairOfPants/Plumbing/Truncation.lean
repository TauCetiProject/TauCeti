/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.MovingEnds
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Area
import TauCeti.Analysis.Complex.ThricePuncturedSphere.MovingEnds.Plumbing
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Reparametrization
import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Sphere.Halves
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Clamp
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Truncation

/-!
# Two-forms over the truncations of a plumbed sphere

Plumb the output end of a pair of pants `S'` into the input end `q ≠ ∞` of a pair of pants `S` along
a neck of length `L > 4`, through the plumbing map
`ψ = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`, and let `u` be a map of the plumbed
sphere, `C¹` there. Cutting `u` along the middle circle of the neck gives a map of `S`, the
receiving half `TauCeti.Floer.plumbedReceivingMap q L u`, and a map of `S'`, the inserted half
`TauCeti.Floer.plumbedInsertedMap q L u`. This file compares the integrals of a continuous two-form
`φ` over them and over `u`, on truncations.

Beyond the middle circle each half is constant in the height, so its pullback of `φ` vanishes there,
and before the middle circle it is `u`, or `u ∘ ψ`, up to a change of the height. So for `R ≥ L / 2`
the integral over the truncation `S_R` of a half is that of `u`, or `u ∘ ψ`, over the part of `S_R`
on its side of the middle circle (`TauCeti.Floer.setIntegral_truncation_plumbedReceivingMap`,
`TauCeti.Floer.setIntegral_truncation_plumbedInsertedMap`). These parts make up the truncation of
the plumbed sphere as a sphere with three moving input ends
(`TauCeti.ThricePuncturedSphere.Puncture.puncturedSphereTruncation_plumbed`), over which
the integral of `u^* φ` is therefore the sum of the integrals over the two halves
(`TauCeti.Floer.setIntegral_puncturedSphereTruncation_plumbed_eq_add`). Nothing is assumed about `u`
near the punctures.

## Main results

* `TauCeti.Floer.setIntegral_truncation_plumbedReceivingMap`,
  `TauCeti.Floer.setIntegral_truncation_plumbedInsertedMap`: the integrals of a two-form over the
  halves of a map of a plumbed sphere, on truncations.
* `TauCeti.Floer.setIntegral_puncturedSphereTruncation_plumbed_eq_add`: the integral of a two-form
  over the truncation of a plumbed sphere is the sum of those over the two halves.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the energy of maps of plumbed surfaces.
-/

public section

open Set Real Function MeasureTheory Manifold Filter TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Topology

namespace TauCeti.Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : RoughForm I M F 2} {q r : Puncture} {L R : ℝ}
  {u : ℝ × ℝ → M}

omit [IsManifold I 1 M] in
/-- Two densities over a truncation agree in total if they agree off the end `p`, on the part
`s ≤ 0`, and their integrals over the annulus of that end agree, where the second is only taken up
to the height `a`. -/
private theorem setIntegral_truncation_eq_setIntegral_inter {f g : ℝ × ℝ → F} {p : Puncture}
    {a : ℝ} (ha : 0 ≤ a) (haR : a ≤ R)
    (hf : IntegrableOn f (Complex.equivRealProdCLM.symm ⁻¹' truncation R))
    (hg : IntegrableOn g (Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
      {z | (positiveEndCoord p z).1 ≤ a}))
    (h₀ : ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
        {z | (positiveEndCoord p z).1 ≤ 0}, f z =
      ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
        {z | (positiveEndCoord p z).1 ≤ 0}, g z)
    (h₁ : ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
        {z | 0 < (positiveEndCoord p z).1}, f z =
      ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation a ∩
        {z | 0 < (positiveEndCoord p z).1}, g z) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, f z =
      ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
        {z | (positiveEndCoord p z).1 ≤ a}, g z := by
  have hm : MeasurableSet {z : ℝ × ℝ | (positiveEndCoord p z).1 ≤ 0} :=
    measurableSet_le (measurable_positiveEndCoord p).fst measurable_const
  have e₀ : Complex.equivRealProdCLM.symm ⁻¹' truncation R \
      {z | (positiveEndCoord p z).1 ≤ 0} = Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
        {z | 0 < (positiveEndCoord p z).1} := by
    ext z; simp
  have e₁ : (Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩ {z | (positiveEndCoord p z).1 ≤ a}) ∩
      {z | (positiveEndCoord p z).1 ≤ 0} = Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
        {z | (positiveEndCoord p z).1 ≤ 0} := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, and_assoc]
    exact and_congr_right fun _ ↦ and_iff_right_of_imp fun h ↦ h.trans ha
  -- Beyond the height `0` of the end `p`, the other ends do not cut the truncation.
  have e₂ : (Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩ {z | (positiveEndCoord p z).1 ≤ a}) \
      {z | (positiveEndCoord p z).1 ≤ 0} = Complex.equivRealProdCLM.symm ⁻¹' truncation a ∩
        {z | 0 < (positiveEndCoord p z).1} := by
    ext z
    simp only [Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, not_le, mem_preimage_truncation_iff]
    refine ⟨fun ⟨⟨⟨hz, _⟩, h⟩, h₀⟩ ↦ ⟨⟨hz, fun s ↦ ?_⟩, h₀⟩,
      fun ⟨⟨hz, h⟩, h₀⟩ ↦ ⟨⟨⟨hz, fun s ↦ (h s).trans haR⟩, h p⟩, h₀⟩⟩
    rcases eq_or_ne p s with rfl | hs
    · exact h
    · exact (fst_positiveEndCoord_nonpos_of_ne hs h₀).trans ha
  rw [← integral_inter_add_sdiff hm hf, ← integral_inter_add_sdiff hm hg, e₀, e₁, e₂, h₀, h₁]

variable (hφ : IsSmoothForm I 0 φ) (hq : q ≠ inf) (hL : 4 < L)
  (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
    Complex.equivRealProdCLM.symm z ≠ 1) ∧ Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
  (hR : L / 2 ≤ R)
include hφ hq hL hu hR

/-- **The area of the receiving half over a truncation.** For a map `u` which is `C¹` on the plumbed
sphere and `R ≥ L / 2`, the integral of a continuous two-form over the receiving half on the
truncation `S_R` is that over `u` on the part of `S_R` up to the height `L / 2` of the end `q`. -/
theorem setIntegral_truncation_plumbedReceivingMap :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, φ (plumbedReceivingMap q L u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedReceivingMap q L u) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedReceivingMap q L u) z (0, 1)] =
      ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
          {z | (positiveEndCoord q z).1 ≤ L / 2},
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  have hL2 : 0 ≤ L / 2 := by linarith
  have hR₀ : 0 ≤ R := hL2.trans hR
  have hw := contMDiffOn_plumbedReceivingMap hu hq (by linarith)
  have hmT := measurableSet_preimage_truncation R
  have hm (c : ℝ) : MeasurableSet {z : ℝ × ℝ | (positiveEndCoord q z).1 ≤ c} :=
    measurableSet_le (measurable_positiveEndCoord q).fst measurable_const
  refine setIntegral_truncation_eq_setIntegral_inter (p := q) hL2 hR
    (integrableOn_preimage_truncation_apply_mfderiv hφ hw R) ?_
    (setIntegral_apply_mfderiv_congr φ (hmT.inter (hm 0)) fun z hz ↦
      plumbedReceivingMap_eventuallyEq hq (by linarith) (mem_preimage_truncation_iff.1 hz.1).1
        hz.2) ?_
  · refine ((integrableOn_preimage_truncation_apply_mfderiv hφ
      (contMDiffOn_comp_plumbedInnerClamp hq hL hu) R).mono_set inter_subset_left).congr_fun
        (fun z hz ↦ ?_) (hmT.inter (hm _))
    exact apply_mfderiv_congr_of_eventuallyEq φ (comp_plumbedInnerClamp_eventuallyEq hq hL u
      (mem_preimage_truncation_iff.1 hz.1).1 hz.2)
  · -- Along the end `q` the receiving half is `u` with the height clamped to `[0, L / 2]`.
    have h := rectangleIntegral_comp_endChart hφ hw q le_rfl hR₀
    simp only [endSign_eq_one hq, one_mul, one_smul] at h
    rw [← h, setIntegral_receivingNeck_eq_rectangleIntegral hφ hq hL hu,
      show plumbedReceivingMap q L u ∘ endChart q = (u ∘ endChart q) ∘
        Prod.map (q.clampHeight (q.endRadius (L / 2)) (q.endRadius (L / 2 - 1))) id from
        funext fun z ↦ plumbedReceivingMap_endChart_self q L u z]
    have hg := contDiff_clampHeight (q := q) (b := q.endRadius (L / 2 - 1))
      (q.endRadius_pos (L / 2)) (n := 1)
    rw [rectangleIntegral_comp_prodMap_of_contMDiffOn hφ
      ((isOpen_plumbedSphere q L).preimage (contDiff_endChart q 0).continuous)
      (contMDiffOn_comp_endChart hu) (c := 0) (d := L / 2)
      (fun s _ ↦ (hg.differentiable one_ne_zero s).hasDerivAt)
      (hg.continuous_deriv le_rfl).continuousOn (fun s hs ↦ ?_) fun z hz ↦ ?_,
      clampHeight_eq_self_of_le (by linarith) (by linarith), clampHeight_eq_of_ge (by linarith) hR]
    · rw [uIcc_of_le hR₀] at hs
      rw [uIcc_of_le hL2]
      rcases le_total s (L / 2) with h | h
      · have := clampHeight_mem_uIcc (q := q) (h := L / 2) (b := q.endRadius (L / 2 - 1)) s
        rw [uIcc_of_ge h] at this
        exact ⟨hs.1.trans this.1, this.2⟩
      · rw [clampHeight_eq_of_ge (by linarith) h]
        exact ⟨hL2, le_rfl⟩
    · rw [uIcc_of_le hL2] at hz
      exact endChart_mem_plumbedSphere hq (by linarith) ⟨hz.1.1, by linarith [hz.1.2]⟩ z.2

/-- **The area of the inserted half over a truncation.** For a map `u` which is `C¹` on the plumbed
sphere and `R ≥ L / 2`, the integral of a continuous two-form over the inserted half on the
truncation `S_R` is that over `u ∘ ψ` on the part of `S_R` up to the height `L / 2` of the output
end, for the plumbing map `ψ`. -/
theorem setIntegral_truncation_plumbedInsertedMap :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, φ (plumbedInsertedMap q L u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedInsertedMap q L u) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedInsertedMap q L u) z (0, 1)] =
      ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
          {z | (positiveEndCoord inf z).1 ≤ L / 2},
        φ ((u ∘ realChart (q.plumbingMap L)) z)
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (0, 1)] := by
  have hL2 : 0 ≤ L / 2 := by linarith
  have hR₀ : 0 ≤ R := hL2.trans hR
  have hw := contMDiffOn_plumbedInsertedMap hu hq hL
  have hmT := measurableSet_preimage_truncation R
  have hm (c : ℝ) : MeasurableSet {z : ℝ × ℝ | (positiveEndCoord inf z).1 ≤ c} :=
    measurableSet_le (measurable_positiveEndCoord inf).fst measurable_const
  refine setIntegral_truncation_eq_setIntegral_inter (p := inf) hL2 hR
    (integrableOn_preimage_truncation_apply_mfderiv hφ hw R) ?_
    (setIntegral_apply_mfderiv_congr φ (hmT.inter (hm 0)) fun z hz ↦
      plumbedInsertedMap_eventuallyEq hq (by linarith) (mem_preimage_truncation_iff.1 hz.1).1
        hz.2) ?_
  · refine ((integrableOn_preimage_truncation_apply_mfderiv hφ
      (contMDiffOn_comp_plumbedOuterClamp hq hL hu) R).mono_set inter_subset_left).congr_fun
        (fun z hz ↦ ?_) (hmT.inter (hm _))
    exact apply_mfderiv_congr_of_eventuallyEq φ (comp_plumbedOuterClamp_eventuallyEq hq hL u
      (mem_preimage_truncation_iff.1 hz.1).1 hz.2)
  · -- Along its output end the inserted half is `u` with the height `s + L` clamped to
    -- `[L / 2, L]`.
    have h := rectangleIntegral_comp_endChart hφ hw inf le_rfl hR₀
    simp only [endSign_inf, neg_one_mul, neg_zero, neg_one_smul] at h
    rw [← neg_neg (∫ z in _, _), ← h, setIntegral_insertedNeck_eq_rectangleIntegral hφ hq hL hu,
      show plumbedInsertedMap q L u ∘ endChart inf = (u ∘ endChart q) ∘ Prod.map
        (fun s ↦ q.clampHeight (q.endRadius (L / 2)) (q.endRadius (L / 2 + 1)) (L + s)) id from
        funext fun z ↦ by
          simpa [sub_neg_eq_add, Prod.map] using plumbedInsertedMap_endChart_inf q L u (-z.1, z.2)]
    have hg : ContDiff ℝ 1
        fun s ↦ q.clampHeight (q.endRadius (L / 2)) (q.endRadius (L / 2 + 1)) (L + s) :=
      (contDiff_clampHeight (q.endRadius_pos _)).comp (contDiff_const.add contDiff_id)
    rw [rectangleIntegral_comp_prodMap_of_contMDiffOn hφ
      ((isOpen_plumbedSphere q L).preimage (contDiff_endChart q 0).continuous)
      (contMDiffOn_comp_endChart hu) (c := L / 2) (d := L)
      (fun s _ ↦ (hg.differentiable one_ne_zero s).hasDerivAt)
      (hg.continuous_deriv le_rfl).continuousOn (fun s hs ↦ ?_) fun z hz ↦ ?_,
      clampHeight_eq_self_of_ge (by linarith) (by linarith),
      clampHeight_eq_of_le (by linarith) (by linarith), add_zero, rectangleIntegral_symm_fst,
      neg_neg]
    · rw [uIcc_of_ge (by linarith : -R ≤ 0)] at hs
      rw [uIcc_of_le (by linarith)]
      rcases le_total (L + s) (L / 2) with h | h
      · rw [clampHeight_eq_of_le (by linarith) h]
        exact ⟨le_rfl, by linarith⟩
      · have := clampHeight_mem_uIcc (q := q) (h := L / 2) (b := q.endRadius (L / 2 + 1)) (L + s)
        rw [uIcc_of_le h] at this
        exact ⟨this.1, this.2.trans (by linarith [hs.2])⟩
    · rw [uIcc_of_le (by linarith)] at hz
      exact endChart_mem_plumbedSphere hq (by linarith) ⟨by linarith [hz.1.1], hz.1.2⟩ z.2

/-- **The area of a truncation of a plumbed sphere is the sum of the areas of its two halves.** For
a map `u` which is `C¹` on the plumbed sphere and `R ≥ L / 2`, the integral of a continuous two-form
over `u` on the truncation of the plumbed sphere, as a sphere with three moving input ends, is the
sum of its integrals over the receiving and the inserted half on the truncations `S_R` of the two
pairs of pants. -/
theorem setIntegral_puncturedSphereTruncation_plumbed_eq_add (hrq : r ≠ q) (hr : r ≠ inf) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹'
          puncturedSphereTruncation (q.plumbedCenters r L) (q.plumbedScales r L) R,
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] =
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, φ (plumbedReceivingMap q L u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedReceivingMap q L u) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedReceivingMap q L u) z (0, 1)]) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, φ (plumbedInsertedMap q L u z)
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedInsertedMap q L u) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedInsertedMap q L u) z (0, 1)] := by
  have hL0 : 0 < L := by linarith
  set A := Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩ {z | (positiveEndCoord q z).1 ≤ L / 2}
  set B := Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
    {z | (positiveEndCoord inf z).1 ≤ L / 2}
  have hU := preimage_plumbedTruncation hq L R
  rw [← puncturedSphereTruncation_plumbed hq hrq hr hL0.le hR] at hU
  have hd := aedisjoint_inter_image_plumbingMap (L := L) hq
  simp only [← fst_positiveEndCoord] at hU hd
  have hBm : MeasurableSet B := (measurableSet_preimage_truncation R).inter
    (measurableSet_le (measurable_positiveEndCoord inf).fst measurable_const)
  -- The truncation is a compact subset of the plumbed sphere.
  have hsub := preimage_puncturedSphereTruncation_subset (c := q.plumbedCenters r L)
    (a := q.plumbedScales r L) (fun i ↦ by
      have h₀ : q.plumbingFactor L ≠ 0 := q.plumbingFactor_ne_zero L
      have h₁ : r.endScale ≠ 0 := r.endScale_ne_zero
      fin_cases i <;> simp [h₀, h₁]) R
  rw [setOf_forall_ne_endCenter_plumbingMap_endCenter hq hrq hr] at hsub
  have hint : IntegrableOn _ _ volume :=
    ((hφ.continuousOn_apply_mfderiv (isOpen_plumbedSphere q L) hu (1, 0) (0, 1)).mono
      hsub).integrableOn_compact (isCompact_preimage_puncturedSphereTruncation _ _ R)
  rw [hU] at hsub hint ⊢
  have himm : MeasurableSet (realChart (q.plumbingMap L) '' B) := by
    rw [image_eq_preimage_of_inverse (leftInverse_realChart_plumbingMap q L)
      (rightInverse_realChart_plumbingMap q L)]
    exact hBm.preimage (TauCeti.Complex.contDiff_realChart (n := 0)
      ((contDiff_id.sub contDiff_const).div_const _)).continuous.measurable
  rw [setIntegral_union₀ (hd.mono
      (inter_subset_inter_left _ (preimage_truncation_subset_thricePuncturedSphereReal R))
      (image_mono (inter_subset_inter_left _
        (preimage_truncation_subset_thricePuncturedSphereReal R)))) himm.nullMeasurableSet
      (hint.mono_set subset_union_left) (hint.mono_set subset_union_right),
    setIntegral_truncation_plumbedReceivingMap hφ hq hL hu hR,
    setIntegral_truncation_plumbedInsertedMap hφ hq hL hu hR,
    integral_apply_mfderiv_image φ hBm
      (TauCeti.Complex.realChart_injective (q.plumbingMap_injective L)).injOn
      (fun w _ ↦ (contDiff_realChart_plumbingMap q L (n := 1)).differentiable one_ne_zero w)
      (fun w _ ↦ det_fderiv_realChart_plumbingMap_nonneg q L w)
      fun w hw ↦ (hu.contMDiffAt ((isOpen_plumbedSphere q L).mem_nhds
        (hsub (Or.inr ⟨w, hw, rfl⟩)))).mdifferentiableAt one_ne_zero]

end TauCeti.Floer
