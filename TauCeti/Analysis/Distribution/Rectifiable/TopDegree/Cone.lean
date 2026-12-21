/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integer.Basic
public import TauCeti.Analysis.Distribution.TestFunction.Cone
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity

/-!
# Integrality of cones over codimension-one charts

The radial cone over a Lipschitz chart with integrable signed integer multiplicity is represented
by an integer multiplicity through the signed area formula in the ambient dimension. The chart is
Lipschitz on the whole parameter space. The set `B` of parameters over which the chart is
integrated is only assumed measurable, and the image of `B` must be bounded.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.11 (cones) and §4.1.28 (rectifiable currents).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §2–3.
-/

public noncomputable section

open AffineMap ContinuousLinearMap Filter Function MeasureTheory Metric Set TauCeti TestFunction
  TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

open EuclideanSpace (consEquivL measurePreserving_consEquivL)

namespace Distribution

variable {k : ℕ}
local notation "D[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "Cur[" j "]" => 𝓓(⊤, D[k + 1] [⋀^Fin j]→L[ℝ] ℝ) →L[ℝ] ℝ
local notation "e[" d "]" => EuclideanSpace.basisFun (Fin d) ℝ

private def radialChart (p : D[k + 1]) (f : D[k] → D[k + 1]) (x : D[k + 1]) : D[k + 1] :=
  p + x 0 • (f ((consEquivL ℝ k).symm x).2 - p)

private theorem fderiv_radialChart (p : D[k + 1]) {f : D[k] → D[k + 1]} {x : D[k + 1]}
    (hf : DifferentiableAt ℝ f ((consEquivL ℝ k).symm x).2) :
    fderiv ℝ (radialChart p f) x =
      x 0 • (fderiv ℝ f ((consEquivL ℝ k).symm x).2).comp
        (snd ℝ ℝ D[k] ∘L (consEquivL ℝ k).symm.toContinuousLinearMap) +
      (EuclideanSpace.proj 0).smulRight (f ((consEquivL ℝ k).symm x).2 - p) :=
  ((EuclideanSpace.proj 0).hasFDerivAt.smul
    ((hf.hasFDerivAt.comp x
      (snd ℝ ℝ D[k] ∘L (consEquivL ℝ k).symm.toContinuousLinearMap).hasFDerivAt).sub_const p)
        |>.const_add p).fderiv

private theorem fderiv_radialChart_basis (p : D[k + 1]) {f : D[k] → D[k + 1]} {x : D[k + 1]}
    (hf : DifferentiableAt ℝ f ((consEquivL ℝ k).symm x).2) :
    fderiv ℝ (radialChart p f) x ∘ e[k + 1] =
      Matrix.vecCons (f ((consEquivL ℝ k).symm x).2 - p)
        (x 0 • (fderiv ℝ f ((consEquivL ℝ k).symm x).2 ∘ e[k])) := by
  rw [fderiv_radialChart p hf]
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [EuclideanSpace.basisFun_apply]
  · simp [EuclideanSpace.basisFun_apply]

private def radialDomain (B : Set D[k]) : Set D[k + 1] :=
  (consEquivL ℝ k).symm ⁻¹' (Ioc (0 : ℝ) 1 ×ˢ B)

private theorem measurableSet_radialDomain {B : Set D[k]} (hB : MeasurableSet B) :
    MeasurableSet (radialDomain B) :=
  (measurableSet_Ioc.prod hB).preimage (consEquivL ℝ k).symm.continuous.measurable

/-- In the coordinates of `consEquivL`, volume on the radial domain is the product of Lebesgue
measure on `(0, 1]` and volume on `B`. -/
private theorem measurePreserving_consEquivL_radialDomain (B : Set D[k]) :
    MeasurePreserving (consEquivL ℝ k).toHomeomorph.toMeasurableEquiv
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict B))
      (volume.restrict (radialDomain B)) := by
  have hmp : MeasurePreserving (consEquivL ℝ k).toHomeomorph.toMeasurableEquiv := by
    simpa only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph] using
      measurePreserving_consEquivL k
  have h := hmp.restrict_preimage_emb (MeasurableEquiv.measurableEmbedding _) (radialDomain B)
  have hpre : (consEquivL ℝ k).toHomeomorph.toMeasurableEquiv ⁻¹' radialDomain B =
      Ioc (0 : ℝ) 1 ×ˢ B := by
    ext x
    simp only [radialDomain, Homeomorph.toMeasurableEquiv_coe,
      ContinuousLinearEquiv.coe_toHomeomorph, mem_preimage,
      ContinuousLinearEquiv.symm_apply_apply]
  rwa [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict] at h

private theorem ae_differentiableAt_radialTail (B : Set D[k]) {f : D[k] → D[k + 1]} {K : ℝ≥0}
    (hf : LipschitzWith K f) :
    ∀ᵐ x ∂volume.restrict (radialDomain B),
      DifferentiableAt ℝ f ((consEquivL ℝ k).symm x).2 :=
  ((measurePreserving_consEquivL_radialDomain B).symm _).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae hf.ae_differentiableAt))

private theorem ae_norm_det_fderiv_radialChart_le (p : D[k + 1])
    {B : Set D[k]} (hB : MeasurableSet B)
    {f : D[k] → D[k + 1]} {K : ℝ≥0} (hf : LipschitzWith K f)
    {R : ℝ} (hbound : ∀ x ∈ B, ‖f x - p‖ ≤ R) :
    ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (radialDomain B),
      ‖(fderiv ℝ (radialChart p f) x).det‖ ≤ C := by
  let head : D[k + 1] →L[ℝ] ℝ := EuclideanSpace.proj 0
  let C := (K : ℝ) * ‖(snd ℝ ℝ D[k] ∘L (consEquivL ℝ k).symm.toContinuousLinearMap)‖ + ‖head‖ * R
  refine ⟨C ^ (k + 1), ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_radialDomain hB),
    ae_differentiableAt_radialTail B hf] with x hx hdiff
  have hx' : x 0 ∈ Ioc (0 : ℝ) 1 ∧ ((consEquivL ℝ k).symm x).2 ∈ B := by
    simpa only [radialDomain, mem_preimage, mem_prod,
      EuclideanSpace.consEquivL_symm_apply_fst] using hx
  have hn : ‖fderiv ℝ (radialChart p f) x‖ ≤ C := by
    rw [fderiv_radialChart p hdiff]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_of_nonneg hx'.1.1.le]
    apply add_le_add
    · refine (mul_le_of_le_one_left (norm_nonneg _) hx'.1.2).trans ?_
      exact (opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))
    · exact (ContinuousLinearMap.norm_smulRight_apply _ _).le.trans
        (mul_le_mul_of_nonneg_left (hbound _ hx'.2) (norm_nonneg _))
  rw [Real.norm_eq_abs, ContinuousLinearMap.det, ← LinearMap.normDet_eq_abs_det]
  exact ((fderiv ℝ (radialChart p f) x).normDet_le_norm_pow.trans
    (pow_le_pow_left₀ (norm_nonneg _) hn _)).trans_eq (by simp)

private theorem integrableOn_radialDomain_comp_tail {B : Set D[k]} {w : D[k] → ℝ}
    (hw : IntegrableOn w B) :
    IntegrableOn (fun x ↦ w ((consEquivL ℝ k).symm x).2) (radialDomain B) := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 1)) :=
    isFiniteMeasure_restrict.2 (by simp)
  exact ((measurePreserving_consEquivL_radialDomain B).symm _).integrable_comp_of_integrable
    (Integrable.comp_snd hw _)

private theorem radialChart_continuous (p : D[k + 1]) {f : D[k] → D[k + 1]}
    (hf : Continuous f) : Continuous (radialChart p f) :=
  continuous_const.add ((EuclideanSpace.proj 0).continuous.smul
    ((hf.comp (continuous_snd.comp (consEquivL ℝ k).symm.continuous)).sub continuous_const))

private theorem det_fderiv_radialChart_mul (p : D[k + 1])
    {f : D[k] → D[k + 1]} {u : D[k]} (hfu : DifferentiableAt ℝ f u) (t : ℝ)
    (ω : D[k + 1] → D[k + 1] [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    (fderiv ℝ (radialChart p f) (consEquivL ℝ k (t, u))).det *
        ω (lineMap p (f u) t) e[k + 1] =
      t ^ k * ω (lineMap p (f u) t)
        (Matrix.vecCons (f u - p) (fderiv ℝ f u ∘ e[k])) := by
  let x := consEquivL ℝ k (t, u)
  have hpoly :=
    (ω (lineMap p (f u) t)).compContinuousLinearMap_apply_basis e[k + 1].toBasis
      (fderiv ℝ (radialChart p f) x)
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, OrthonormalBasis.coe_toBasis,
    ← ContinuousLinearMap.det, fderiv_radialChart_basis p (by simpa [x] using hfu)] at hpoly
  rw [← hpoly]
  simp only [x, ContinuousLinearEquiv.symm_apply_apply, EuclideanSpace.consEquivL_apply_zero,
    ← ContinuousAlternatingMap.curryLeft_apply_apply]
  simpa only [Pi.smul_def, Function.comp_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] using
      ((ω (lineMap p (f u) t)).curryLeft (f u - p)).map_smul_univ (fun _ ↦ t) (fderiv ℝ f u ∘ e[k])

private theorem integral_radialDomain_det_mul_eq_poincare (p : D[k + 1])
    {B : Set D[k]} {f : D[k] → D[k + 1]} {K : ℝ≥0}
    (hf : LipschitzWith K f) (w : D[k] → ℝ)
    (ω : 𝓓(⊤, D[k + 1] [⋀^Fin (k + 1)]→L[ℝ] ℝ))
    (hi : IntegrableOn (fun x ↦ w ((consEquivL ℝ k).symm x).2 * (fderiv ℝ (radialChart p f) x).det *
      ω (radialChart p f x) e[k + 1]) (radialDomain B)) :
    (∫ x in radialDomain B, w ((consEquivL ℝ k).symm x).2 * (fderiv ℝ (radialChart p f) x).det *
      ω (radialChart p f x) e[k + 1]) =
        ∫ u in B, w u * poincareHomotopy p ω (f u) (fderiv ℝ f u ∘ e[k]) := by
  have hFubini :
      (∫ x in radialDomain B, w ((consEquivL ℝ k).symm x).2 *
        (fderiv ℝ (radialChart p f) x).det * ω (radialChart p f x) e[k + 1]) =
      ∫ u in B, ∫ t in (0 : ℝ)..1, w u *
        (fderiv ℝ (radialChart p f) (consEquivL ℝ k (t, u))).det *
          ω (radialChart p f (consEquivL ℝ k (t, u))) e[k + 1] := by
    have he := measurePreserving_consEquivL_radialDomain B
    refine (he.integral_comp' _).symm.trans
      ((integral_prod_symm _ (he.integrable_comp_of_integrable hi)).trans ?_)
    simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
      Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply,
      intervalIntegral.integral_of_le zero_le_one]
  rw [hFubini]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hf.ae_differentiableAt] with u hu
  rw [poincareHomotopy_apply_apply ω.continuous.continuousOn]
  simp only [smul_eq_mul]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  have hH : radialChart p f (consEquivL ℝ k (t, u)) = lineMap p (f u) t := by
    simp only [radialChart, EuclideanSpace.consEquivL_apply_zero,
      ContinuousLinearEquiv.symm_apply_apply]
    rw [lineMap_apply_module']
    exact add_comm p (t • (f u - p))
  dsimp only
  rw [hH, mul_assoc, det_fderiv_radialChart_mul p hu t ω]

/-- Let `f` be a chart that is Lipschitz on the whole parameter space, let `B` be a measurable
set of parameters whose image under `f` is bounded, and let `m` be an integer multiplicity
integrable on `B`. Then there is an integer-rectifiable top-dimensional current whose value on each
test form `ω` is the integral over `B` of `m u` times the Poincaré homotopy of `ω` with centre `p`
at `f u`, evaluated on the images of the standard basis under the derivative of `f` at `u`.
`Distribution.isIntegerRectifiable_cone_of_chart_of_integrableOn_multiplicity` uses this current
to prove integer rectifiability of the cone with vertex `p` over the current of the chart. -/
theorem exists_isIntegerRectifiable_apply_eq_setIntegral_poincareHomotopy_of_integrableOn
    (p : D[k + 1])
    {B : Set D[k]} (hB : MeasurableSet B)
    {f : D[k] → D[k + 1]} {K : ℝ≥0} (hf : LipschitzWith K f) {R : ℝ}
    (hbound : ∀ u ∈ B, ‖f u - p‖ ≤ R) {m : D[k] → ℤ} (hm : Measurable m)
    (hmI : IntegrableOn (fun u ↦ (m u : ℝ)) B) :
    ∃ Q : Cur[k + 1], IsIntegerRectifiable Q ∧
      ∀ ω : 𝓓(⊤, D[k + 1] [⋀^Fin (k + 1)]→L[ℝ] ℝ),
        Q ω = ∫ u in B, (m u : ℝ) * poincareHomotopy p ω (f u) (fderiv ℝ f u ∘ e[k]) := by
  let H := radialChart p f
  let S := radialDomain B
  let M := fun x ↦ m ((consEquivL ℝ k).symm x).2
  have hS : MeasurableSet S := measurableSet_radialDomain hB
  have hH := radialChart_continuous p hf.continuous
  obtain ⟨C, hC⟩ := ae_norm_det_fderiv_radialChart_le p hB hf hbound
  have hmd : IntegrableOn (fun x ↦ (M x : ℝ) * (fderiv ℝ H x).det) S :=
    (integrableOn_radialDomain_comp_tail hmI).mul_bdd
      (measurable_det_fderiv ℝ H).aestronglyMeasurable hC
  obtain ⟨v, hvm, hv, harea⟩ :=
    exists_integrable_intCast_setIntegral_mul_det_fderiv_smul_comp_eq_integral_smul (F := ℝ)
      hS.nullMeasurableSet
      (hm.comp (continuous_snd.comp (consEquivL ℝ k).symm.continuous).measurable).aemeasurable hmd
  simp only [smul_eq_mul] at harea
  let Q : Cur[k + 1] := frameCurrent (fun y ↦ (v y : ℝ)) (fun _ ↦ e[k + 1])
  have he := (e[k + 1]).orthonormal
  have hvol := EuclideanSpace.euclideanHausdorffMeasure_eq_volume (k + 1)
  have hvi : LocallyIntegrableOn (fun y ↦ (v y : ℝ)) (⊤ : Opens D[k + 1]) μHE[k + 1] :=
    hvol.symm ▸ hv.locallyIntegrable.locallyIntegrableOn _
  refine ⟨Q, isIntegerRectifiable_frameCurrent_of_sub_mem_span he 0 hvm hvi
    (fun _ _ ↦ ?_), fun ω ↦ ?_⟩
  · rw [← OrthonormalBasis.coe_toBasis, Module.Basis.span_eq]
    exact Submodule.mem_top
  let g (y : D[k + 1]) := ω y e[k + 1]
  have hg : Continuous g := ω.continuous.eval continuous_const
  have hgb (x : D[k + 1]) : ‖g x‖ ≤ ‖ω.toBoundedContinuousFunction‖ := by
    refine ((ω x).le_opNorm_mul_prod_of_le (b := fun _ ↦ (1 : ℝ))
      (fun i ↦ (he.norm_eq_one i).le)).trans ?_
    simp only [Finset.prod_const_one, mul_one]
    exact ω.toBoundedContinuousFunction.norm_coe_le_norm x
  rw [frameCurrent_apply hvi measurable_const (fun _ _ ↦ he), hvol]
  refine (harea g _ hg.aestronglyMeasurable (.of_forall hgb)).symm.trans ?_
  exact integral_radialDomain_det_mul_eq_poincare p hf (fun u ↦ (m u : ℝ)) ω
    (hmd.mul_bdd (hg.comp hH).aestronglyMeasurable (.of_forall fun x ↦ hgb (H x)))

/-- A cone over a signed chart with integer multiplicity is integer rectifiable when the chart
is Lipschitz on the whole parameter space, the multiplicity is integrable on the measurable
integration set `B`, and the image of `B` lies in a closed ball about the vertex. -/
theorem isIntegerRectifiable_cone_of_chart_of_integrableOn_multiplicity (p : D[k + 1])
    {B : Set D[k]} (hB : MeasurableSet B)
    {f : D[k] → D[k + 1]} {K : ℝ≥0} (hf : LipschitzWith K f) {R : ℝ}
    (hbound : MapsTo f B (closedBall p R)) {m : D[k] → ℤ} (hm : Measurable m)
    (hmI : IntegrableOn (fun u ↦ (m u : ℝ)) B) {T : Cur[k]}
    (hchart : ∀ ω : 𝓓(⊤, D[k + 1] [⋀^Fin k]→L[ℝ] ℝ),
      T ω = ∫ u in B, (m u : ℝ) * ω (f u) (fderiv ℝ f u ∘ e[k])) :
    IsIntegerRectifiable (cone p T) := by
  obtain ⟨Q, hQR, hQ⟩ :=
    exists_isIntegerRectifiable_apply_eq_setIntegral_poincareHomotopy_of_integrableOn
      p hB hf (fun u hu ↦ by simpa [mem_closedBall, dist_eq_norm] using hbound hu) hm hmI
  have hvan : IsVanishingOn T (closedBall p R)ᶜ := fun ω hω ↦ by
    rw [hchart]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro u hu
    have hz : ω (f u) = 0 := image_eq_zero_of_notMem_tsupport
      (fun h ↦ hω h (hbound hu))
    simp [hz]
  have hT : dsupport T ⊆ closedBall p R :=
    disjoint_compl_left_iff_subset.1 (hvan.disjoint_dsupport isClosed_closedBall.isOpen_compl)
  obtain ⟨χ, hχ, -⟩ := exists_eventually_eq_one (n := ⊤) (Ω := (⊤ : Opens D[k + 1]))
    (isCompact_closedBall p R) (by simpa only [Opens.coe_top] using subset_univ (closedBall p R))
  have h : cone p T = Q := by
    ext ω : 1
    rw [cone_apply (hχ.filter_mono (nhdsSet_mono hT)), hchart, hQ]
    apply setIntegral_congr_fun hB
    intro u hu
    dsimp only
    rw [coneCLM_apply, ((hχ.filter_mono (nhds_le_nhdsSet (hbound hu))).self_of_nhds), one_smul]
  exact h.symm ▸ hQR

end Distribution
