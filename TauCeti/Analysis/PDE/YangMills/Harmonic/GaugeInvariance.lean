/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Harmonic.Basic
public import TauCeti.Analysis.PDE.YangMills.Rough.GaugeAction
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Critical
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Group
import TauCeti.Analysis.PDE.YangMills.StructureGroup.MatrixInclusion
import TauCeti.Analysis.Sobolev.Mollification.DivergenceForm
import TauCeti.MeasureTheory.Function.MemLpLoc

/-!
# Gauge invariance of the Yang–Mills equation

In dimension `d ≥ 4`, a gauge transformation `O ∈ G^{2,d/2}_loc(Ω)` maps harmonic Yang–Mills
potentials on `Ω` to harmonic Yang–Mills potentials
(`TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn.isHarmonicYangMills_iff`). In dimension
four this is the invariance under the gauge transformations of class `W^{2,2}_loc`.

If `A' = O·A` and `φ` is a test one-form, the equation for `A'` tested with `φ` is the equation for
`A` tested with `Ad(O⁻¹) φ`. This one-form is only bounded, with a weak derivative in
`L^{d/2}_loc`, so the weak equation is first extended to such one-forms
(`TauCeti.CompactMatrixStructureGroup.IsHarmonicYangMills.setIntegral_eq_zero_of_hasWeakFDerivOn`).

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 1.
-/

public section

open MeasureTheory Module Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace

namespace TauCeti.CompactMatrixStructureGroup

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {A A' B ψ : E → E →L[ℝ] S.NormedLieAlgebra} {F F' : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}
  {O : E → Matrix n n ℂ}

/-- **Rough test one-forms.** In dimension `d ≥ 4`, the weak Yang–Mills equation holds for bounded
one-forms `ψ` with compact support in `Ω` and a weak derivative in `L²_loc(Ω)`. -/
theorem IsHarmonicYangMills.setIntegral_eq_zero_of_hasWeakFDerivOn
    (h : S.IsHarmonicYangMills Ω A μ) (hF : S.HasCurvatureOn Ω A F μ) (hd : 4 ≤ finrank ℝ E)
    {Dψ : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} (hψ : HasWeakFDerivOn μ Ω ψ Dψ)
    (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) (hψb : MemLp ψ ∞ μ)
    (hDψ : MemLpLoc 2 Ω Dψ μ) :
    ∫ x in Ω, (F x).bilinearHilbertSchmidtInner
      (S.covariantDerivOfFDeriv (A x) (ψ x) (Dψ x)) ∂μ = 0 := by
  have hA := h.isRoughPotential
  have hF2 := hF.memLpLoc_two hA hd
  let e := stdOrthonormalBasis ℝ E
  have hJ (k) := locallyIntegrableOn_sum_lie e (hA.memLpLoc_two (by omega)) hF2
    ENNReal.inv_two_add_inv_two.le (e k)
  have hD2 := hψ.memLp_restrict_of_memLpLoc hψc hψΩ hDψ
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  have hconj : (2 : ℝ≥0∞).conjExponent = 2 := by
    rw [ENNReal.HolderConjugate.conjExponent_eq (p := 2) (q := 2)]
  have hG (l k) : MemLpLoc (2 : ℝ≥0∞).conjExponent Ω (fun x => F x (e l) (e k)) μ := by
    rw [hconj]
    exact (hF2.clm_comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] S.NormedLieAlgebra) (e l))).clm_comp
      (ContinuousLinearMap.apply ℝ S.NormedLieAlgebra (e k))
  -- The components of `ψ`.
  let L (k) : (E →L[ℝ] S.NormedLieAlgebra) →L[ℝ] S.NormedLieAlgebra :=
    ContinuousLinearMap.apply ℝ S.NormedLieAlgebra (e k)
  have hψk (k) : HasWeakFDerivOn μ Ω (fun x => ψ x (e k)) fun x => L k ∘L Dψ x :=
    hψ.clm_comp (L k)
  have hc (k) : HasCompactSupport fun x => ψ x (e k) := hψc.comp_left (g := L k) (map_zero _)
  have hs (k) : tsupport (fun x => ψ x (e k)) ⊆ Ω :=
    (tsupport_comp_subset (g := L k) (map_zero _) ψ).trans hψΩ
  have hb (k) : MemLp (fun x => ψ x (e k)) ∞ μ := hψb.continuousLinearMap_comp (L k)
  have hD2k (k) : MemLp (fun x => L k ∘L Dψ x) 2 (μ.restrict Ω) := by
    have h := (ContinuousLinearMap.compL ℝ E _ _ (L k)).comp_memLp' hD2
    simpa only [Function.comp_def, ContinuousLinearMap.compL_apply] using h
  rw [setIntegral_bilinearHilbertSchmidtInner_covariantDerivOfFDeriv_eq_sum e
    (fun k l => (hψk k).integrableOn_inner_apply (hc k) (hs k) (hD2k k) (hG l k) (e l))
    (fun k => integrableOn_inner_of_memLp_top (hc k) (hs k) (hb k) (hJ k))]
  refine Finset.sum_eq_zero fun k _ => sub_eq_zero.2 ?_
  exact (hψk k).sum_setIntegral_inner_eq_of_forall_testFunction (fun l => hG l k) (hJ k)
    ((isHarmonicYangMills_iff_forall_sum_setIntegral e (by omega) hA hF).1 h k) (hc k) (hs k) (hb k)
    (hD2k k)

namespace IsGaugeTransformOn

omit [μ.IsAddHaarMeasure] in
/-- The difference of the gauge transforms by `O` of `A + ψ` and `A` is `Ad(O) ψ`. -/
private theorem ae_exists_sub_eq_Ad (h : S.IsGaugeTransformOn Ω O (fun x => A x + ψ x) B μ)
    (h' : S.IsGaugeTransformOn Ω O A A' μ) {p : ℝ≥0∞} {k : ℕ} (hO : S.group.MemWkpLoc k p Ω O μ) :
    ∀ᵐ x ∂μ.restrict Ω, ∃ g : S.group, ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = O x ∧
      ∀ v, B x v - A' x v = S.Ad g (ψ x v) := by
  obtain ⟨D, hD, h⟩ := isGaugeTransformOn_iff.1 h
  filter_upwards [h, h'.ae_coe_apply_eq hD, hO.ae_mem] with x hx hx' ⟨g, hg, hgx⟩
  refine ⟨⟨g, hg⟩, hgx, fun v => NormedLieAlgebra.coe_injective S ?_⟩
  simp only [NormedLieAlgebra.toMatrixLieAlgebra_sub, AddSubgroupClass.coe_sub, hx, hx', ← hgx,
    Matrix.UnitaryGroup.coe_nonsing_inv, Ad_toMatrixLieAlgebra,
    ClosedSubgroup.coe_matrixAdjointRepresentation_apply, _root_.add_apply,
    NormedLieAlgebra.toMatrixLieAlgebra_add, AddMemClass.coe_add, mul_add, add_mul]
  abel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If the curvatures of `A` and `A + b` are the images under `Ad(g)` of those of `A'` and `A' + b'`
at a point, and `b = Ad(g) b'`, then the pairings of the curvatures with the covariant derivatives
of `b` and `b'` agree there. -/
private theorem bilinearHilbertSchmidtInner_eq_of_eq_Ad [FiniteDimensional ℝ E] (g : S.group)
    {F F' T T' : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} {b b' : E →L[ℝ] S.NormedLieAlgebra}
    (hF : ∀ v w, F v w = S.Ad g (F' v w)) (hb : ∀ v, b v = S.Ad g (b' v))
    (h : ∀ v w, (F + (T - T.flip) +
      (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra).bilinearComp b b) v w =
        S.Ad g ((F' + (T' - T'.flip) +
          (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra).bilinearComp b' b') v w))
    (hskew : ∀ v w, F w v = -F v w) (hskew' : ∀ v w, F' w v = -F' v w) :
    F'.bilinearHilbertSchmidtInner T' = F.bilinearHilbertSchmidtInner T := by
  have hT (v w : E) : (T - T.flip) v w = S.Ad g ((T' - T'.flip) v w) := by
    have h := h v w
    simp only [_root_.add_apply, ContinuousLinearMap.bilinearComp_apply, lieL_apply, map_add, hF,
      hb] at h
    have hlie : ⁅S.Ad g (b' v), S.Ad g (b' w)⁆ = S.Ad g ⁅b' v, b' w⁆ := by simp
    rw [hlie] at h
    exact add_left_cancel (add_right_cancel h)
  have h2 : F'.bilinearHilbertSchmidtInner (T' - T'.flip) =
      F.bilinearHilbertSchmidtInner (T - T.flip) :=
    ContinuousLinearMap.bilinearHilbertSchmidtInner_eq_of_inner_eq fun v w => by
      rw [hF, hT, LinearIsometryEquiv.inner_map_map]
  rw [ContinuousLinearMap.bilinearHilbertSchmidtInner_sub_flip_right_of_skew hskew,
    ContinuousLinearMap.bilinearHilbertSchmidtInner_sub_flip_right_of_skew hskew'] at h2
  linarith

omit [μ.IsAddHaarMeasure] in
/-- If `B - A` is almost everywhere on `Ω` the image of the test one-form `φ` under some `Ad(g)`,
then it is bounded on the support of `φ`. -/
private theorem memLp_top_indicator_sub (φ : 𝓓(Ω, E →L[ℝ] S.NormedLieAlgebra))
    (hB : S.IsRoughPotential Ω B μ) (hA : S.IsRoughPotential Ω A μ)
    (hAd : ∀ᵐ x ∂μ.restrict Ω, ∃ g : S.group, ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) =
      O x ∧ ∀ v, B x v - A x v = S.Ad g (φ x v)) :
    MemLp ((tsupport (φ : E → E →L[ℝ] S.NormedLieAlgebra)).indicator fun x => B x - A x) ∞ μ := by
  obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  refine (memLp_indicator_iff_restrict (isClosed_tsupport _).measurableSet.nullMeasurableSet).2
    (memLp_top_of_bound (((isRoughPotential_iff.1 hB).aestronglyMeasurable_restrict.sub
      (isRoughPotential_iff.1 hA).aestronglyMeasurable_restrict).mono_measure
        (Measure.restrict_mono φ.tsupport_subset le_rfl)) M ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset φ.tsupport_subset hAd] with x ⟨g, _, hx⟩
  refine le_trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (φ x)) fun v => ?_) (hM x)
  rw [Pi.sub_apply, _root_.sub_apply, hx, LinearIsometryEquiv.norm_map]
  exact (φ x).le_opNorm v

/-- **The Yang–Mills equation is gauge invariant**: in dimension `d ≥ 4`, the gauge transform `O·A`
of a harmonic potential by `O ∈ G^{2,d/2}_loc(Ω)` is harmonic. -/
theorem isHarmonicYangMills (hg : S.IsGaugeTransformOn Ω O A A' μ)
    (hO : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ) (hd : 4 ≤ finrank ℝ E)
    (h : S.IsHarmonicYangMills Ω A μ) : S.IsHarmonicYangMills Ω A' μ := by
  have hd3 : 3 ≤ finrank ℝ E := by omega
  have hA := h.isRoughPotential
  have hA' := hg.isRoughPotential hO hd3 hA
  obtain ⟨F', hF'⟩ := hA'.exists_hasCurvatureOn
  refine (isHarmonicYangMills_iff hF').2 ⟨hA', fun φ => ?_⟩
  have hO' := hO.inv
  have hinv := hg.inv_of_finrank hO hd3
  -- Transform `A' + φ` back: the result is `A + ψ` with `ψ = Ad(O⁻¹) φ`.
  obtain ⟨B, hB⟩ := exists_isGaugeTransformOn
    (ClosedSubgroup.MemWkpLoc.memWkpLoc_one_finrank one_le_two (by omega) hO') le_rfl
      fun x => A' x + φ x
  have hA'φ : S.IsRoughPotential Ω (fun x => A' x + φ x) μ :=
    isRoughPotential_iff.2 ((isRoughPotential_iff.1 hA').add
      (isRoughPotential_iff.1 (φ.contDiff.of_le (by simp)).contDiffOn.isRoughPotential))
  obtain ⟨-, DA, hDA, hDA2⟩ := memW1pLoc_iff.1 (isRoughPotential_iff.1 hA)
  have hBr := hB.isRoughPotential hO' hd3 hA'φ
  obtain ⟨-, DB, hDB, hDB2⟩ := memW1pLoc_iff.1 (isRoughPotential_iff.1 hBr)
  have hAd := hB.ae_exists_sub_eq_Ad hinv hO'
  set K := tsupport (φ : E → E →L[ℝ] S.NormedLieAlgebra)
  set ψ : E → E →L[ℝ] S.NormedLieAlgebra := K.indicator fun x => B x - A x with hψdef
  have hψB : ∀ᵐ x ∂μ.restrict Ω, B x - A x = ψ x := hAd.mono fun x ⟨g, _, hx⟩ => by
    by_cases hxK : x ∈ K
    · rw [hψdef, indicator_of_mem hxK]
    · rw [hψdef, indicator_of_notMem hxK]
      ext1 v
      rw [_root_.sub_apply, hx, image_eq_zero_of_notMem_tsupport hxK]
      simp
  have hψ : HasWeakFDerivOn μ Ω ψ fun x => DB x - DA x := (hDB.sub hDA).congr_ae hψB
  have hF := hDA.hasCurvatureOn (S := S)
  have hψK : tsupport ψ ⊆ K := closure_minimal support_indicator_subset (isClosed_tsupport _)
  have hψb : MemLp ψ ∞ μ := memLp_top_indicator_sub φ hBr hA hAd
  have h2 : (2 : ℝ≥0∞) ≤ (finrank ℝ E : ℕ) / 2 := by
    rw [ENNReal.le_div_iff_mul_le (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top)]
    exact_mod_cast (by omega : 2 * 2 ≤ finrank ℝ E)
  have hDψ : MemLpLoc 2 Ω (fun x => DB x - DA x) μ := (hDB2.sub hDA2).mono_exponent h2
  rw [← h.setIntegral_eq_zero_of_hasWeakFDerivOn hF hd hψ
    (φ.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport ψ) hψK)
    (hψK.trans φ.tsupport_subset) hψb hDψ]
  refine integral_congr_ae ?_
  filter_upwards [hAd, hψB, hF.ae_apply_swap, hF'.ae_apply_swap,
    hinv.ae_exists_curvature_eq_Ad hO' hd3 hA' hF' hF,
    hB.ae_exists_curvature_eq_Ad hO' hd3 hA'φ (hF'.add_testFunction φ)
      (hDB.hasCurvatureOn (S := S))]
    with x ⟨g, hgx, hx⟩ hψx hskew hskew' ⟨g₁, hg₁, hF₁⟩ ⟨g₂, hg₂, hF₂⟩
  obtain rfl : g₁ = g := Subtype.ext (Subtype.ext (hg₁.trans hgx.symm))
  obtain rfl : g₂ = g₁ := Subtype.ext (Subtype.ext (hg₂.trans hgx.symm))
  refine bilinearHilbertSchmidtInner_eq_of_eq_Ad (b := ψ x) (b' := φ x) g₂ hF₁
    (fun v => by rw [← hψx, _root_.sub_apply, hx]) (fun v w => ?_) hskew hskew'
  rw [← hF₂, ← S.curvatureOfFDeriv_add, ← hψx, add_sub_cancel, add_sub_cancel]

/-- **Gauge invariance of the Yang–Mills equation**, as an equivalence: in dimension `d ≥ 4`, a
rough potential is harmonic exactly when its gauge transform by `O ∈ G^{2,d/2}_loc(Ω)` is. -/
theorem isHarmonicYangMills_iff (hg : S.IsGaugeTransformOn Ω O A A' μ)
    (hO : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ) (hd : 4 ≤ finrank ℝ E) :
    S.IsHarmonicYangMills Ω A' μ ↔ S.IsHarmonicYangMills Ω A μ :=
  ⟨(hg.inv_of_finrank hO (by omega)).isHarmonicYangMills hO.inv hd, hg.isHarmonicYangMills hO hd⟩

end IsGaugeTransformOn

end TauCeti.CompactMatrixStructureGroup
