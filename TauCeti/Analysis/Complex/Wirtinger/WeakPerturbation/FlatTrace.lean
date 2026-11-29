/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.WeakPerturbation.RealBoundary
public import TauCeti.Analysis.Sobolev.LipschitzDomain.HalfDisc.Complex
public import TauCeti.Analysis.Sobolev.LipschitzDomain.HalfDisc.FlatTrace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Sobolev.Local.Reflection
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

/-!
# A first-order estimate with zero imaginary flat trace

The half-disc estimate for complex-valued maps also holds when the imaginary component has zero
native Sobolev trace on the flat segment. Localization removes the circular arc from the support
of the imaginary component. Its zero extension then supplies the odd part of the reflection.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ContDiff ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti

/-- Localizing away from the circular arc turns zero flat trace into zero full boundary trace. -/
private theorem localized_mem_w1p0_of_zeroFlatTrace {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ (∞ : ℝ≥0∞)) {r : ℝ} (hr : 0 < r)
    {ψ : WithLp 2 (ℝ × ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) {N : ℝ} (hN : 0 ≤ N)
    (hψN : ∀ y ∈ halfDisc r, |ψ y| ≤ N) (hgN : ∀ y ∈ halfDisc r, ‖∇ ψ y‖ ≤ N)
    (hψsupp : tsupport ψ ⊆ ball 0 r) (v : W1p volume (halfDisc r) p)
    (htrace : v ∈ W1p.halfDiscFlatTraceZeroSubmodule hp r) :
    W1p.contDiffSMul ψ hψ hN hψN hgN v ∈ w1p0Submodule volume (halfDisc r) p := by
  let E := WithLp 2 (ℝ × ℝ)
  obtain ⟨L, hΩ⟩ := exists_isLipschitzDomainWith_halfDisc r
  rw [W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero hp hΩ (isBounded_halfDisc r),
    Lp.eq_zero_iff_ae_eq_zero]
  have ht := (W1p.mem_halfDiscFlatTraceZeroSubmodule_iff hp hΩ).1 htrace
  have ht' := (ae_restrict_iff' (measurableSet_halfDiscFlatSegment r)).1 ht
  have hν : (μHE[Module.finrank ℝ ℝ] : Measure E) ≤ μHE[1] := by
    rw [Module.finrank_self]
  have hle : (μHE[Module.finrank ℝ ℝ] : Measure E).restrict
      (frontier (halfDisc r : Set E)) ≤ μHE[1] := Measure.restrict_le_self.trans hν
  have htF := ht'.filter_mono (ae_mono hle)
  filter_upwards [W1p.frontierTrace_contDiffSMul_ae hp hΩ (isBounded_halfDisc r)
    hψ hN hψN hgN v, htF, ae_restrict_mem isClosed_frontier.measurableSet]
    with y hmul htv hy
  rw [hmul, Pi.zero_apply]
  rw [frontier_halfDisc hr] at hy
  rcases hy with hy | hy
  · rw [htv (mem_halfDiscFlatSegment.2 ⟨mem_closedBall_zero_iff.1 hy.1, hy.2⟩), mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport (fun hs ↦
      (mem_ball_zero_iff.1 (hψsupp hs)).ne (mem_sphere_zero_iff_norm.1 hy.1)), zero_mul]

/-- Transport the zero extension back to complex coordinates. -/
private theorem exists_pullback_zeroExtension {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℝ} (x : ℂ)
    (w : W1p volume (halfDisc r) p) (hw : w ∈ w1p0Submodule volume (halfDisc r) p)
    (v : W1p volume (halfDisc r) p) {ψ : WithLp 2 (ℝ × ℝ) → ℝ} {u : ℂ → ℂ}
    (hlocal : ∀ᵐ y ∂volume.restrict (halfDisc r : Set (WithLp 2 (ℝ × ℝ))),
      W1p.value w y = ψ y • W1p.value v y)
    (hv : W1p.value v =ᵐ[volume.restrict (halfDisc r : Set (WithLp 2 (ℝ × ℝ)))]
      fun y ↦ (u ((halfDiscChart x).symm y)).im) :
    ∃ (wC : ℂ → ℝ) (DwC : ℂ → ℂ →L[ℝ] ℝ), HasWeakFDerivOn volume ⊤ wC DwC ∧
      wC =ᵐ[volume] fun z ↦ (halfDisc r : Set (WithLp 2 (ℝ × ℝ))).indicator
        (fun y ↦ ψ y * (u ((halfDiscChart x).symm y)).im) (halfDiscChart x z) := by
  let E := WithLp 2 (ℝ × ℝ)
  let e := halfDiscChart x
  have he : MeasurePreserving e volume volume := e.measurePreserving
  let w₀ : W1p0 volume (halfDisc r) p := ⟨w, hw⟩
  let wE : W1p volume (⊤ : Opens E) p := W1p0.extendByZeroL le_top w₀
  let wC := W1p.compAffineIsometryEquivL e (U := ⊤) (V := ⊤) (by simp) wE
  have hwC := W1p.value_compAffineIsometryEquivL_ae e (U := ⊤) (V := ⊤) (by simp) wE
  have hzero := W1p0.value_extendByZeroL_top_ae w₀
  have hkey : (W1p.value wE : E → ℝ) =ᵐ[volume]
      (halfDisc r : Set E).indicator (fun y ↦ ψ y * (u (e.symm y)).im) := by
    refine hzero.trans ?_
    have h₁ := (ae_restrict_iff' (halfDisc r).isOpen.measurableSet).1 hv
    have h₂ := (ae_restrict_iff' (halfDisc r).isOpen.measurableSet).1 hlocal
    filter_upwards [h₁, h₂] with y hy hy'
    by_cases hyD : y ∈ halfDisc r
    · rw [indicator_of_mem hyD, indicator_of_mem hyD]
      change W1p.value w y = _
      rw [hy' hyD, hy hyD, smul_eq_mul]
    · simp only [indicator_of_notMem hyD]
  have hwC' := (by simpa [wC] using hwC :
      (W1p.value wC : ℂ → ℝ) =ᵐ[volume] fun z ↦ W1p.value wE (e z)).trans
      (he.quasiMeasurePreserving.ae_eq_comp hkey)
  exact ⟨W1p.value wC, fun z ↦ innerSL ℝ (W1p.gradient wC z), W1p.hasWeakFDerivOn wC, hwC'⟩

/-- On an inner disc, the imaginary component with zero flat trace admits a weakly differentiable
extension equal to the original component on the upper half and zero on the lower half. -/
private theorem exists_imaginary_zeroExtension {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ (∞ : ℝ≥0∞)) {x : ℂ} (hx : x.im = 0) {ρ r : ℝ} (hρr : ρ < r) (hr : 0 < r)
    {u : ℂ → ℂ} (v : W1p volume (halfDisc r) p)
    (hv : W1p.value v =ᵐ[volume.restrict (halfDisc r : Set (WithLp 2 (ℝ × ℝ)))]
      fun y ↦ (u ((halfDiscChart x).symm y)).im)
    (htrace : v ∈ W1p.halfDiscFlatTraceZeroSubmodule hp r) :
    ∃ (v₀ : ℂ → ℝ) (D₀ : ℂ → ℂ →L[ℝ] ℝ), HasWeakFDerivOn volume ⊤ v₀ D₀ ∧
      v₀ =ᵐ[volume.restrict (ball x ρ)] {z : ℂ | 0 < z.im}.indicator (fun z ↦ (u z).im) := by
  let E := WithLp 2 (ℝ × ℝ)
  let e := halfDiscChart x
  obtain ⟨ψ, hψ, hψr, hψone, hψc, hψsupp⟩ :=
    (isCompact_closedBall (0 : E) ρ).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball hρr)
  obtain ⟨M, hM⟩ := (hψ.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
    (hψc.fderiv ℝ).norm
  let N : ℝ := max 1 M
  have hN : 0 ≤ N := zero_le_one.trans (le_max_left _ _)
  have hψN : ∀ y ∈ halfDisc r, |ψ y| ≤ N := fun y _ ↦ by
    have hy := hψr (mem_range_self y)
    rw [abs_of_nonneg hy.1]
    exact hy.2.trans (le_max_left _ _)
  have hgN : ∀ y ∈ halfDisc r, ‖∇ ψ y‖ ≤ N := fun y _ ↦ by
    rw [norm_gradient_eq_norm_fderiv]
    exact (hM (mem_range_self y)).trans (le_max_right _ _)
  let w := W1p.contDiffSMul ψ hψ hN hψN hgN v
  have hw := localized_mem_w1p0_of_zeroFlatTrace hp hr hψ hN hψN hgN hψsupp v htrace
  obtain ⟨wC, DwC, hDwC, hwC'⟩ := exists_pullback_zeroExtension x w hw v
    (W1p.value_contDiffSMul_ae hψ hN hψN hgN v) hv
  refine ⟨wC, DwC, hDwC, ?_⟩
  filter_upwards [ae_restrict_of_ae hwC', ae_restrict_mem isOpen_ball.measurableSet] with z hz hzB
  have hnorm : ‖e z‖ = dist z x := by
    rw [← dist_zero_right, ← halfDiscChart_self x]
    exact e.isometry.dist_eq _ _
  have hψz : ψ (e z) = 1 := interior_subset (hψone (mem_closedBall_zero_iff.2
    ((hnorm.trans_lt (mem_ball.1 hzB)).le)))
  have hd : e z ∈ halfDisc r ↔ 0 < z.im := by
    rw [← SetLike.mem_coe, halfDiscChart_symm_preimage hx]
    simp only [mem_preimage, e, AffineIsometryEquiv.symm_apply_apply, SetLike.mem_coe,
      upperHalfDisc, Opens.mem_upperHalf, Opens.mem_mk]
    exact and_iff_right (ball_subset_ball hρr.le hzB)
  rw [hz]
  by_cases him : 0 < z.im
  · rw [indicator_of_mem (hd.2 him), indicator_of_mem him, hψz, one_mul, e.symm_apply_apply]
  · rw [indicator_of_notMem (mt hd.1 him), indicator_of_notMem him]

/-- Conjugation preserves every disc centered on the real axis. -/
private theorem conj_mem_ball {x z : ℂ} {r : ℝ} (hx : x.im = 0) (hz : z ∈ ball x r) :
    conj z ∈ ball x r := by
  have h : conj x = x := Complex.ext (by simp) (by simp [hx])
  rw [mem_ball, ← h]
  exact (conjLIE.isometry.dist_eq z x).trans_lt (mem_ball.1 hz)

/-- Conjugation preserves volume restricted to a disc with real centre. -/
private theorem conj_measurePreserving_restrict_ball {x : ℂ} (hx : x.im = 0) (ρ : ℝ) :
    MeasurePreserving (conjLIE : ℂ → ℂ)
      (volume.restrict (ball x ρ)) (volume.restrict (ball x ρ)) := by
  have hpre : (conjLIE : ℂ → ℂ) ⁻¹' ball x ρ = ball x ρ := by
    ext z
    change conj z ∈ ball x ρ ↔ z ∈ ball x ρ
    exact ⟨fun hz ↦ by simpa using conj_mem_ball hx hz, conj_mem_ball hx⟩
  have hmp := conjLIE.measurePreserving.restrict_preimage_emb
    conjLIE.toHomeomorph.measurableEmbedding (ball x ρ)
  rwa [hpre] at hmp

/-- If the reflection is weakly differentiable, its derivative almost everywhere is determined
by the original upper derivative and the chain rule on the lower half. -/
private theorem hasWeakFDerivOn_conjReflection_of_exists {U : Opens ℂ}
    (hU : ∀ z ∈ U, conj z ∈ U) {u : ℂ → ℂ} {D G : ℂ → ℂ →L[ℝ] ℂ}
    (hu : HasWeakFDerivOn volume U.upperHalf u D)
    (hG : HasWeakFDerivOn volume U (twistedReflection (conjCLE : ℂ →L[ℝ] ℂ) u) G) :
    HasWeakFDerivOn volume U (twistedReflection (conjCLE : ℂ →L[ℝ] ℂ) u)
      (twistedReflection ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ (conjCLE : ℂ →L[ℝ] ℂ)).comp
        ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip (conjCLE : ℂ →L[ℝ] ℂ))) D) := by
  let Up := U.upperHalf
  let Lo : Opens ℂ := ⟨(U : Set ℂ) ∩ {z : ℂ | z.im < 0},
    U.isOpen.inter (isOpen_lt continuous_im continuous_const)⟩
  have hUp : Up ≤ U := fun _ hz ↦ (Opens.mem_upperHalf.1 hz).1
  have hLo : Lo ≤ U := fun _ hz ↦ hz.1
  have hup := (hG.mono hUp).ae_eq (hu.congr_ae
    ((ae_restrict_mem Up.isOpen.measurableSet).mono fun z hz ↦
      (twistedReflection_of_im_pos (Opens.mem_upperHalf.1 hz).2).symm))
  have hmap : MapsTo conjCLE Lo Up := fun z hz ↦ Opens.mem_upperHalf.2
    ⟨hU z hz.1, by simpa using hz.2⟩
  have hpres : MeasurePreserving conjCLE (volume : Measure ℂ) volume := conjLIE.measurePreserving
  have hlo₀ := (hu.comp_continuousLinearEquiv conjCLE hpres hmap).clm_comp
    (conjCLE : ℂ →L[ℝ] ℂ)
  have hlo := (hG.mono hLo).ae_eq (hlo₀.congr_ae
    ((ae_restrict_mem Lo.isOpen.measurableSet).mono fun z hz ↦
      (twistedReflection_of_im_neg hz.2).symm))
  refine hG.congr_ae_deriv ((ae_restrict_iff' U.isOpen.measurableSet).2 ?_)
  filter_upwards [Complex.ae_im_ne_zero, (ae_restrict_iff' Up.isOpen.measurableSet).1 hup,
    (ae_restrict_iff' Lo.isOpen.measurableSet).1 hlo] with z h0 hp hn hz
  rcases lt_or_gt_of_ne h0 with him | him
  · rw [twistedReflection_of_im_neg him]
    exact hn ⟨hz, him⟩
  · rw [twistedReflection_of_im_pos him]
    exact hp (Opens.mem_upperHalf.2 ⟨hz, him⟩)

/-- The conjugate reflection is weakly differentiable on every smaller disc when the imaginary
component of the original map has zero flat Sobolev trace. -/
theorem hasWeakFDerivOn_conjReflection_of_zeroFlatTrace {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ (∞ : ℝ≥0∞)) {x : ℂ} (hx : x.im = 0) {ρ r : ℝ} (hρr : ρ < r) (hr : 0 < r)
    {u : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ}
    (hD : HasWeakFDerivOn volume (upperHalfDisc x r) u D)
    (hu : MemLp u p (volume.restrict (upperHalfDisc x r)))
    (hDp : MemLp D p (volume.restrict (upperHalfDisc x r)))
    (v : W1p volume (halfDisc r) p)
    (hv : W1p.value v =ᵐ[volume.restrict (halfDisc r : Set (WithLp 2 (ℝ × ℝ)))]
      fun y ↦ (u ((halfDiscChart x).symm y)).im)
    (htrace : v ∈ W1p.halfDiscFlatTraceZeroSubmodule hp r) :
    HasWeakFDerivOn volume ⟨ball x ρ, isOpen_ball⟩
      (twistedReflection (conjCLE : ℂ →L[ℝ] ℂ) u)
      (twistedReflection ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ (conjCLE : ℂ →L[ℝ] ℂ)).comp
        ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip (conjCLE : ℂ →L[ℝ] ℂ))) D) := by
  obtain ⟨w, Dw, hDw, hw⟩ := exists_imaginary_zeroExtension hp hx hρr hr v hv htrace
  let U : Opens ℂ := ⟨ball x ρ, isOpen_ball⟩
  have hU (z : ℂ) (hz : z ∈ U) : conj z ∈ U := conj_mem_ball hx hz
  have hsub : U.upperHalf ≤ upperHalfDisc x r := Opens.upperHalf_mono
    (ball_subset_ball hρr.le)
  have hD' := hD.mono hsub
  have hμ : volume.restrict ((U : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}) =
      volume.restrict U.upperHalf := by
    rw [Measure.restrict_congr_set (inter_setOf_im_nonneg_ae_eq_interior U),
      Opens.interior_inter_setOf_im_nonneg_eq_upperHalf]
  have hle := Measure.restrict_mono_set (volume : Measure ℂ) (SetLike.coe_subset_coe.mpr hsub)
  have hu₁ : MemLpLoc 1 ((U : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}) u :=
    (MemLp.memLpLoc (hμ ▸ hu.mono_measure hle)).mono_exponent (Fact.out : 1 ≤ p)
  have hD₁ : MemLpLoc 1 ((U : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}) D :=
    (MemLp.memLpLoc (hμ ▸ hDp.mono_measure hle)).mono_exponent (Fact.out : 1 ≤ p)
  let d : Fin 1 → ℝ := fun _ ↦ 1
  have hEven := ((hD'.clm_comp reCLM).mono
    (le_of_eq (Opens.interior_inter_setOf_im_nonneg_eq_upperHalf U))).planarReflection
    (imDilation_higherReflectionNode_fin_one_mem fun z hz _ ↦ hU z hz) (hu₁.clm_comp reCLM)
    (hD₁.clm_comp (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ reCLM)) (d := d) (by simp [d])
  have hpres : MeasurePreserving conjCLE (volume : Measure ℂ) volume := conjLIE.measurePreserving
  have hOdd := (hDw.mono (le_top : U ≤ ⊤)).sub
    (hDw.comp_continuousLinearEquiv conjCLE hpres (fun _ _ ↦ trivial : MapsTo conjCLE U ⊤))
  have hSum := (hEven.clm_comp ofRealCLM).add (hOdd.clm_comp (I • ofRealCLM))
  have hwc := (conj_measurePreserving_restrict_ball hx ρ).quasiMeasurePreserving.ae_eq_comp hw
  refine hasWeakFDerivOn_conjReflection_of_exists hU hD' (hSum.congr_ae ?_)
  filter_upwards [hw, hwc, ae_restrict_of_ae Complex.ae_im_ne_zero] with z hz hzc h0
  change ↑(planarReflection d (fun z ↦ (u z).re) z) +
    I * ((w z - w (conj z) : ℝ) : ℂ) = _
  change w (conj z) =
    {z : ℂ | 0 < z.im}.indicator (fun z ↦ (u z).im) (conj z) at hzc
  rcases lt_or_gt_of_ne h0 with him | him
  · have hpos : 0 < (conj z).im := by simpa using him
    rw [indicator_of_notMem (not_lt.2 him.le)] at hz
    rw [indicator_of_mem hpos] at hzc
    rw [twistedReflection_of_im_neg him, planarReflection_of_neg _ _ him, hz, hzc, zero_sub]
    simp only [d, Fin.sum_univ_one, one_smul, imDilation_higherReflectionNode_fin_one]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  · have hneg : ¬0 < (conj z).im := by simpa using him.le
    rw [indicator_of_mem him] at hz
    rw [indicator_of_notMem hneg] at hzc
    rw [twistedReflection_of_im_pos him, planarReflection_of_nonneg _ _ him.le, hz, hzc, sub_zero]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- First-order perturbation estimate on a smaller half-disc for complex-valued maps with
zero imaginary flat trace. The weak equation and the trace have their native Sobolev meanings,
including for exponents at or below two. -/
theorem exists_eLpNorm_weakFDeriv_halfDisc_le_of_zeroFlatTrace {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (x : ℂ), x.im = 0 → ∀ {s r : ℝ}, s < r → 0 < r →
      ∃ C : ℝ≥0, ∀ (u f : ℂ → ℂ) (D A : ℂ → ℂ →L[ℝ] ℂ)
        (v : W1p volume (halfDisc r) p),
        HasWeakFDerivOn volume (upperHalfDisc x r) u D →
        MemLp u p (volume.restrict (upperHalfDisc x r)) →
        MemLp f p (volume.restrict (upperHalfDisc x r)) →
        MemLp D p (volume.restrict (upperHalfDisc x r)) →
        AEStronglyMeasurable A (volume.restrict (upperHalfDisc x r)) →
        (∀ z ∈ upperHalfDisc x r, ∀ w, ‖A z w - I • w‖ ≤ δ * ‖w‖) →
        (∀ᵐ z ∂volume.restrict (upperHalfDisc x r), D z 1 + A z (D z I) = f z) →
        (W1p.value v =ᵐ[volume.restrict (halfDisc r : Set (WithLp 2 (ℝ × ℝ)))]
          fun y ↦ (u ((halfDiscChart x).symm y)).im) →
        v ∈ W1p.halfDiscFlatTraceZeroSubmodule hp_top r →
        eLpNorm D p (volume.restrict (closedBall x s ∩ {z : ℂ | 0 < z.im})) ≤
          C * (eLpNorm f p (volume.restrict (upperHalfDisc x r)) +
            eLpNorm u p (volume.restrict (upperHalfDisc x r))) := by
  obtain ⟨δ, hδ, hEstimate⟩ :=
    exists_eLpNorm_weakFDeriv_upperHalf_le_of_twistedReflection (F := ℂ) hp hp_top
  refine ⟨δ, hδ, fun x hx s r hsr hr ↦ ?_⟩
  obtain ⟨ρ, hsρ, hρr⟩ := exists_between hsr
  let U : Opens ℂ := ⟨ball x ρ, isOpen_ball⟩
  have hU : ∀ z ∈ U, conj z ∈ U := fun _ ↦ conj_mem_ball hx
  obtain ⟨C, hC⟩ := hEstimate hU (isCompact_closedBall x s) (closedBall_subset_ball hsρ)
  refine ⟨C, fun u f D A v hD hu hf hDp hA hAδ heq hv ht ↦ ?_⟩
  have hsub : U.upperHalf ≤ upperHalfDisc x r := Opens.upperHalf_mono (ball_subset_ball hρr.le)
  have hμ := Measure.restrict_mono_set (volume : Measure ℂ) (SetLike.coe_subset_coe.mpr hsub)
  have hRI (w : ℂ) : conjLIE (I • w) = -(I • conjLIE w) := by
    change conj (I * w) = -(I * conj w)
    simp [map_mul]
  have hR := hasWeakFDerivOn_conjReflection_of_zeroFlatTrace hp_top hx hρr hr hD hu hDp v hv ht
  refine (hC conjLIE (fun _ ↦ star_star _) hRI u f D A hR
    (hu.mono_measure hμ) (hf.mono_measure hμ) (hDp.mono_measure hμ) (hA.mono_measure hμ)
    (fun z hz ↦ hAδ z (hsub hz)) (heq.filter_mono (ae_mono hμ))).trans ?_
  gcongr

end TauCeti
