/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.IntegerRectifiable
public import TauCeti.Analysis.Distribution.TestFunction.Cone
import TauCeti.MeasureTheory.Integral.IntegerSeries
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity

/-!
# Integrality of codimension-one cones

The radial cone over a Lipschitz chart with integrable signed integer multiplicity is represented
by an integer multiplicity through the signed area formula in the ambient dimension. The chart
domain is only assumed measurable with finite volume, and its image must be bounded.
-/

public noncomputable section

open AffineMap ContinuousLinearMap Filter Function MeasureTheory Metric Set TauCeti TestFunction
  TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace Distribution

variable {k : ℕ}
local notation "D[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "Cur[" j "]" => 𝓓(⊤, D[k + 1] [⋀^Fin j]→L[ℝ] ℝ) →L[ℝ] ℝ
local notation "e[" d "]" => EuclideanSpace.basisFun (Fin d) ℝ

private def radialTail : D[k + 1] →L[ℝ] D[k] :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ EuclideanSpace.proj i.succ)

@[simp] private theorem radialTail_apply (x : D[k + 1]) (i : Fin k) :
    radialTail x i = x i.succ := rfl

private theorem radialTail_basis_zero : radialTail (e[k + 1] 0) = 0 := by
  ext i
  simp [EuclideanSpace.basisFun_apply, Fin.succ_ne_zero]

private theorem radialTail_basis_succ (i : Fin k) :
    radialTail (e[k + 1] i.succ) = e[k] i := by
  ext j
  simp [EuclideanSpace.basisFun_apply]

private def radialChart (p : D[k + 1]) (f : D[k] → D[k + 1]) (x : D[k + 1]) : D[k + 1] :=
  p + x 0 • (f (radialTail x) - p)

private theorem fderiv_radialChart (p : D[k + 1]) {f : D[k] → D[k + 1]} {x : D[k + 1]}
    (hf : DifferentiableAt ℝ f (radialTail x)) :
    fderiv ℝ (radialChart p f) x = x 0 • (fderiv ℝ f (radialTail x)).comp radialTail +
      (EuclideanSpace.proj 0).smulRight (f (radialTail x) - p) :=
  ((EuclideanSpace.proj 0).hasFDerivAt.smul
    ((hf.hasFDerivAt.comp x radialTail.hasFDerivAt).sub_const p) |>.const_add p).fderiv

private theorem fderiv_radialChart_basis (p : D[k + 1]) {f : D[k] → D[k + 1]} {x : D[k + 1]}
    (hf : DifferentiableAt ℝ f (radialTail x)) :
    fderiv ℝ (radialChart p f) x ∘ e[k + 1] =
      Matrix.vecCons (f (radialTail x) - p) (x 0 • (fderiv ℝ f (radialTail x) ∘ e[k])) := by
  rw [fderiv_radialChart p hf]
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · have h : e[k + 1] 0 0 = 1 := by
      rw [EuclideanSpace.basisFun_apply]
      simp
    simp [radialTail_basis_zero, h, -EuclideanSpace.basisFun_apply]
  · have h : e[k + 1] j.succ 0 = 0 := by
      rw [EuclideanSpace.basisFun_apply]
      simp [Fin.succ_ne_zero]
    simp [radialTail_basis_succ, h, -EuclideanSpace.basisFun_apply]

private def radialCoordinates (k : ℕ) : D[k + 1] ≃ᵐ ℝ × D[k] :=
  (euclideanSpaceEquivProd 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin k → ℝ)))

@[simp] private theorem radialCoordinates_fst (x : D[k + 1]) :
    (radialCoordinates k x).1 = x 0 := by
  rw [radialCoordinates, MeasurableEquiv.trans_apply, euclideanSpaceEquivProd_apply]
  rfl

@[simp] private theorem radialCoordinates_snd (x : D[k + 1]) :
    (radialCoordinates k x).2 = radialTail x := by
  rw [radialCoordinates, MeasurableEquiv.trans_apply, euclideanSpaceEquivProd_apply]
  rfl

private theorem measurePreserving_radialCoordinates (k : ℕ) :
    MeasurePreserving (radialCoordinates k) := by
  change MeasurePreserving (Prod.map id (MeasurableEquiv.toLp 2 (Fin k → ℝ)) ∘
    euclideanSpaceEquivProd 0) _ _
  rw [show (volume : Measure (ℝ × D[k])) = volume.prod volume from Measure.volume_eq_prod _ _]
  exact ((MeasurePreserving.id volume).prod
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)).symm).comp
    (measurePreserving_euclideanSpaceEquivProd 0)

private def radialDomain (B : Set D[k]) : Set D[k + 1] :=
  radialCoordinates k ⁻¹' (Ioc (0 : ℝ) 1 ×ˢ B)

private theorem measurableSet_radialDomain {B : Set D[k]} (hB : MeasurableSet B) :
    MeasurableSet (radialDomain B) :=
  (measurableSet_Ioc.prod hB).preimage (radialCoordinates k).measurable

private theorem volume_radialDomain {B : Set D[k]} (hB : MeasurableSet B) :
    volume (radialDomain B) = volume B := by
  rw [radialDomain, (measurePreserving_radialCoordinates k).measure_preimage
    (measurableSet_Ioc.prod hB).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod]
  simp

private theorem ae_differentiableAt_radialTail {f : D[k] → D[k + 1]} {K : ℝ≥0}
    (hf : LipschitzWith K f) : ∀ᵐ x ∂volume, DifferentiableAt ℝ f (radialTail x) := by
  have h : ∀ᵐ y : ℝ × D[k] ∂volume, DifferentiableAt ℝ f y.2 := by
    rw [Measure.volume_eq_prod]
    exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
      (ν := (volume : Measure D[k]))).ae hf.ae_differentiableAt
  simpa only [radialCoordinates_snd] using
    (measurePreserving_radialCoordinates k).quasiMeasurePreserving.ae h

private theorem ae_norm_det_fderiv_radialChart_le (p : D[k + 1])
    {B : Set D[k]} (hB : MeasurableSet B)
    {f : D[k] → D[k + 1]} {K : ℝ≥0} (hf : LipschitzWith K f)
    {R : ℝ} (hbound : ∀ x ∈ B, ‖f x - p‖ ≤ R) :
    ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (radialDomain B),
      ‖(fderiv ℝ (radialChart p f) x).det‖ ≤ C := by
  let head : D[k + 1] →L[ℝ] ℝ := EuclideanSpace.proj 0
  let C := (K : ℝ) * ‖(radialTail : D[k + 1] →L[ℝ] D[k])‖ + ‖head‖ * R
  refine ⟨C ^ (k + 1), ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_radialDomain hB),
    ae_restrict_of_ae (ae_differentiableAt_radialTail hf)] with x hx hdiff
  have hx' : x 0 ∈ Ioc (0 : ℝ) 1 ∧ radialTail x ∈ B := by
    change (radialCoordinates k x) ∈ (Ioc (0 : ℝ) 1 ×ˢ B) at hx
    simpa only [mem_prod, radialCoordinates_fst, radialCoordinates_snd] using hx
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


private theorem integrableOn_det_fderiv_radialChart (p : D[k + 1])
    {B : Set D[k]} (hB : MeasurableSet B) (hV : volume B ≠ ∞)
    {f : D[k] → D[k + 1]} {K : ℝ≥0} (hf : LipschitzWith K f)
    {R : ℝ} (hbound : ∀ x ∈ B, ‖f x - p‖ ≤ R) :
    IntegrableOn (fun x ↦ (fderiv ℝ (radialChart p f) x).det) (radialDomain B) := by
  have : IsFiniteMeasure (volume.restrict (radialDomain B)) :=
    isFiniteMeasure_restrict.2 (by rwa [volume_radialDomain hB])
  obtain ⟨C, hC⟩ := ae_norm_det_fderiv_radialChart_le p hB hf hbound
  exact Integrable.of_bound (measurable_det_fderiv ℝ (radialChart p f)).aestronglyMeasurable C hC

private theorem integrableOn_radialDomain_comp_tail {B : Set D[k]} {w : D[k] → ℝ}
    (hw : IntegrableOn w B) : IntegrableOn (w ∘ radialTail) (radialDomain B) := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 (by simp)
  have hprod := Integrable.comp_snd hw ν
  have hp := (measurePreserving_radialCoordinates k).restrict_preimage_emb
    (radialCoordinates k).measurableEmbedding (Ioc (0 : ℝ) 1 ×ˢ B)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hp
  simpa only [IntegrableOn, radialDomain, Function.comp_def, radialCoordinates_snd] using
    (hp.integrable_comp_emb (radialCoordinates k).measurableEmbedding).2 hprod

private theorem radialChart_continuous (p : D[k + 1]) {f : D[k] → D[k + 1]}
    (hf : Continuous f) : Continuous (radialChart p f) :=
  continuous_const.add ((EuclideanSpace.proj 0).continuous.smul
    ((hf.comp radialTail.continuous).sub continuous_const))

@[simp] private theorem radialTail_radialCoordinates_symm (t : ℝ) (u : D[k]) :
    radialTail ((radialCoordinates k).symm (t, u)) = u := by
  simpa only [radialCoordinates_snd] using congrArg Prod.snd
    ((radialCoordinates k).apply_symm_apply (t, u))

@[simp] private theorem radialCoordinates_symm_zero (t : ℝ) (u : D[k]) :
    ((radialCoordinates k).symm (t, u)) 0 = t := by
  simpa only [radialCoordinates_fst] using congrArg Prod.fst
    ((radialCoordinates k).apply_symm_apply (t, u))

private theorem setIntegral_radialDomain {B : Set D[k]} (hB : MeasurableSet B)
    {g : D[k + 1] → ℝ} (hg : IntegrableOn g (radialDomain B)) :
    (∫ x in radialDomain B, g x) =
      ∫ u in B, ∫ t in (0 : ℝ)..1, g ((radialCoordinates k).symm (t, u)) := by
  let e := radialCoordinates k
  let s := Ioc (0 : ℝ) 1 ×ˢ B
  have hs : MeasurableSet s := measurableSet_Ioc.prod hB
  have hI : s.indicator (g ∘ e.symm) = (radialDomain B).indicator g ∘ e.symm := by
    ext z
    by_cases hz : z ∈ s
    · have hzs : e.symm z ∈ radialDomain B := by simpa [radialDomain, e, s] using hz
      simp [hz, hzs]
    · have hzs : e.symm z ∉ radialDomain B := by simpa [radialDomain, e, s] using hz
      simp [hz, hzs]
  have he := (measurePreserving_radialCoordinates k).symm
  have hgi := (he.integrable_comp_emb e.symm.measurableEmbedding).2
    (hg.integrable_indicator (measurableSet_radialDomain hB))
  rw [← hI, integrable_indicator_iff hs] at hgi
  rw [← integral_indicator (measurableSet_radialDomain hB),
    ← he.integral_comp' ((radialDomain B).indicator g)]
  change ∫ z, ((radialDomain B).indicator g ∘ e.symm) z = _
  rw [← hI, integral_indicator hs]
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  change IntegrableOn (g ∘ e.symm) (Ioc (0 : ℝ) 1 ×ˢ B) _ at hgi
  change (∫ z in Ioc (0 : ℝ) 1 ×ˢ B, (g ∘ e.symm) z) = _
  rw [Measure.volume_eq_prod] at hgi ⊢
  change Integrable (g ∘ e.symm) (((volume : Measure ℝ).prod volume).restrict
    (Ioc (0 : ℝ) 1 ×ˢ B)) at hgi
  rw [← Measure.prod_restrict] at hgi ⊢
  exact integral_prod_symm (g ∘ e.symm) hgi

private theorem poincareHomotopy_apply_integral (p x : D[k + 1])
    {ω : D[k + 1] → D[k + 1] [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hω : Continuous ω)
    (v : Fin k → D[k + 1]) :
    poincareHomotopy p ω x v = ∫ t in (0 : ℝ)..1,
      t ^ k * ω (lineMap p x t) (Matrix.vecCons (x - p) v) := by
  have hi : IntervalIntegrable (fun t : ℝ ↦ t ^ k • (ω (lineMap p x t)).curryLeft (x - p))
      volume 0 1 := by
    simp only [← ContinuousAlternatingMap.curryLeftFlipL_apply_apply (𝕜 := ℝ)]
    exact ((continuous_pow k).smul
      ((ContinuousAlternatingMap.curryLeftFlipL (𝕜 := ℝ) (F := ℝ) (n := k)
        (x - p)).continuous.comp (hω.comp lineMap_continuous))).intervalIntegrable _ _
  rw [poincareHomotopy_apply, ← ContinuousAlternatingMap.apply_apply (𝕜 := ℝ),
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ hi]
  simp only [ContinuousAlternatingMap.apply_apply, smul_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, smul_eq_mul]

private theorem det_fderiv_radialChart_mul (p : D[k + 1])
    {f : D[k] → D[k + 1]} {u : D[k]} (hfu : DifferentiableAt ℝ f u) (t : ℝ)
    (ω : D[k + 1] → D[k + 1] [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    (fderiv ℝ (radialChart p f) ((radialCoordinates k).symm (t, u))).det *
        ω (lineMap p (f u) t) e[k + 1] =
      t ^ k * ω (lineMap p (f u) t)
        (Matrix.vecCons (f u - p) (fderiv ℝ f u ∘ e[k])) := by
  let x := (radialCoordinates k).symm (t, u)
  have hpoly :=
    (ω (lineMap p (f u) t)).compContinuousLinearMap_apply_basis e[k + 1].toBasis
      (fderiv ℝ (radialChart p f) x)
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, OrthonormalBasis.coe_toBasis,
    ← ContinuousLinearMap.det, fderiv_radialChart_basis p (by simpa [x] using hfu)] at hpoly
  rw [← hpoly]
  simp only [x, radialTail_radialCoordinates_symm, radialCoordinates_symm_zero,
    ← ContinuousAlternatingMap.curryLeft_apply_apply]
  change ((ω (lineMap p (f u) t)).curryLeft (f u - p))
    (fun i ↦ t • fderiv ℝ f u (e[k] i)) = _
  simpa only [Function.comp_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] using ((ω (lineMap p (f u) t)).curryLeft (f u - p)).map_smul_univ (fun _ ↦ t)
      (fderiv ℝ f u ∘ e[k])


private theorem lintegral_enorm_signedFiberCount_le_abs_det
    {f : D[k + 1] → D[k + 1]} {S : Set D[k + 1]} (hS : MeasurableSet S)
    (hd : IntegrableOn (fun x ↦ (fderiv ℝ f x).det) S) :
    ∫⁻ y, ‖(signedFiberCount f S y : ℝ)‖ₑ ≤ ∫⁻ x in S, ‖(fderiv ℝ f x).det‖ₑ := by
  let d (x : D[k + 1]) := (fderiv ℝ f x).det
  let P := S ∩ {x | 0 < d x}
  let N := S ∩ {x | d x < 0}
  let n (A : Set D[k + 1]) (y : D[k + 1]) := ((A ∩ f ⁻¹' {y}).ncard : ℝ)
  have hdm : Measurable d := measurable_det_fderiv ℝ f
  have hP : MeasurableSet P := hS.inter (measurableSet_lt measurable_const hdm)
  have hN : MeasurableSet N := hS.inter (measurableSet_lt hdm measurable_const)
  have hp0 (x : D[k + 1]) (hx : x ∈ P) : d x ≠ 0 := hx.2.ne'
  have hn0 (x : D[k + 1]) (hx : x ∈ N) : d x ≠ 0 := hx.2.ne
  have hPint : IntegrableOn (fun x ↦ |d x| • (1 : ℝ)) P := by
    simpa [Real.norm_eq_abs] using IntegrableOn.mono_set hd.norm (show P ⊆ S from inter_subset_left)
  have hNint : IntegrableOn (fun x ↦ |d x| • (1 : ℝ)) N := by
    simpa [Real.norm_eq_abs] using IntegrableOn.mono_set hd.norm (show N ⊆ S from inter_subset_left)
  have hni (A : Set D[k + 1]) (hA : MeasurableSet A) (ha : ∀ x ∈ A, d x ≠ 0)
      (hi : IntegrableOn (fun x ↦ |d x| • (1 : ℝ)) A) :
      Integrable (n A) volume ∧ ∫ y, n A y = ∫ x in A, ‖d x‖ := by
    have H := ae_finite_inter_preimage_singleton_of_integrableOn_abs_det_fderiv_smul
      hA.nullMeasurableSet ha (g := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const hi
    refine ⟨?_, ?_⟩
    · simpa [n, smul_eq_mul] using
        integrable_ncard_smul_of_integrableOn_abs_det_fderiv_smul hA.nullMeasurableSet ha
          (g := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const hi
    · simpa [n, Real.norm_eq_abs, smul_eq_mul] using
        (setIntegral_abs_det_fderiv_smul_comp_eq_integral_ncard_smul hA.nullMeasurableSet ha
          (g := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const H).symm
  obtain ⟨hp, hp'⟩ := hni P hP hp0 hPint
  obtain ⟨hn, hn'⟩ := hni N hN hn0 hNint
  have hie : (fun y ↦ (signedFiberCount f S y : ℝ)) = n P - n N := by
    funext y
    simp [signedFiberCount_def, n, P, N, d]
  have hi : Integrable (fun y ↦ (signedFiberCount f S y : ℝ)) volume := hie.symm ▸ hp.sub hn
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hi,
    ← ofReal_integral_norm_eq_lintegral_eNorm hd]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∫ y, n P y + n N y := by
      refine integral_mono hi.norm (hp.add hn) fun y ↦ ?_
      have hp₀ : 0 ≤ n P y := by positivity
      have hn₀ : 0 ≤ n N y := by positivity
      have he : (signedFiberCount f S y : ℝ) = n P y - n N y := by
        simp [signedFiberCount_def, n, P, N, d]
      rw [he, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    _ = ∫ x in P ∪ N, ‖d x‖ := by
      rw [integral_add hp hn, hp', hn']
      have hPN : Disjoint P N := disjoint_left.2 fun x hx hx' ↦
        (not_lt_of_ge (le_of_lt (show 0 < d x from hx.2))) (show d x < 0 from hx'.2)
      exact (setIntegral_union hPN hN (IntegrableOn.mono_set hd.norm inter_subset_left)
        (IntegrableOn.mono_set hd.norm inter_subset_left)).symm
    _ = _ := by
      symm
      apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hS.nullMeasurableSet
        (union_subset inter_subset_left inter_subset_left)
      exact ae_of_all _ fun x hx ↦ by
        have he : d x = 0 := by
          rcases lt_trichotomy (d x) 0 with h | h | h
          · exact False.elim (hx.2 (Or.inr ⟨hx.1, h⟩))
          · exact h
          · exact False.elim (hx.2 (Or.inl ⟨hx.1, h⟩))
        change ‖d x‖ = 0
        simp [he]


private theorem exists_integrable_signedFiberCount_weighted
    {f : D[k + 1] → D[k + 1]} (hf : Continuous f) {S : Set D[k + 1]}
    (hS : MeasurableSet S) {m : D[k + 1] → ℤ} (hm : Measurable m)
    (hd : IntegrableOn (fun x ↦ (fderiv ℝ f x).det) S)
    (hmd : IntegrableOn (fun x ↦ (m x : ℝ) * (fderiv ℝ f x).det) S) :
    ∃ v : D[k + 1] → ℤ, Measurable v ∧ Integrable (fun y ↦ (v y : ℝ)) volume ∧
      ∀ (g : D[k + 1] → ℝ) (C : ℝ), Continuous g → (∀ y, ‖g y‖ ≤ C) →
        (∫ x in S, (m x : ℝ) * (fderiv ℝ f x).det * g (f x)) =
          ∫ y, (v y : ℝ) * g y := by
  let d (x : D[k + 1]) := (fderiv ℝ f x).det
  let B (i : ℤ) := S ∩ m ⁻¹' {i}
  let w (i : ℤ) (y : D[k + 1]) := i * signedFiberCount f (B i) y
  have hB (i : ℤ) : MeasurableSet (B i) := hS.inter (hm (measurableSet_singleton i))
  have hBs (i : ℤ) : B i ⊆ S := inter_subset_left
  have hBd : Pairwise (Disjoint on B) := fun i j hij ↦ disjoint_left.2 fun x hi hj ↦
    hij ((mem_singleton_iff.mp hi.2).symm.trans (mem_singleton_iff.mp hj.2))
  have hBu : ⋃ i, B i = S := by
    ext x
    exact ⟨fun h ↦ (mem_iUnion.mp h).choose_spec.1,
      fun hx ↦ mem_iUnion.mpr ⟨m x, hx, rfl⟩⟩
  have hw (i : ℤ) : Measurable (w i) :=
    measurable_const.mul (measurable_signedFiberCount (hB i))
  have hmass : (∑' i : ℤ, ∫⁻ y, ‖(w i y : ℝ)‖ₑ) ≠ ∞ := by
    apply ne_top_of_le_ne_top hmd.hasFiniteIntegral.ne
    rw [← hBu, lintegral_iUnion hB hBd]
    refine tsum_le_tsum fun i ↦ ?_
    have hdi := hd.mono_set (hBs i)
    have he (x : D[k + 1]) (hx : x ∈ B i) : m x = i := mem_singleton_iff.mp hx.2
    calc
      _ = ‖(i : ℝ)‖ₑ * ∫⁻ y, ‖(signedFiberCount f (B i) y : ℝ)‖ₑ := by
        simp only [w, Int.cast_mul, eNorm_mul]
        exact lintegral_const_mul' _ _ eNorm_ne_top
      _ ≤ ‖(i : ℝ)‖ₑ * ∫⁻ x in B i, ‖d x‖ₑ :=
        mul_le_mul_of_nonneg_left (lintegral_enorm_signedFiberCount_le_abs_det (hB i) hdi)
          zero_le
      _ = _ := by
        rw [← lintegral_const_mul' _ _ eNorm_ne_top]
        apply setLIntegral_congr_fun (hB i)
        intro x hx
        change _ = ‖(m x : ℝ) * d x‖ₑ
        rw [he x hx, eNorm_mul]
  obtain ⟨v, hvm, hv, hva⟩ :=
    exists_integrable_intCast_hasSum_of_tsum_lintegral_ne_top (fun i ↦ (hw i).aemeasurable) hmass
  refine ⟨v, hvm, hv, fun g C hg hCb ↦ ?_⟩
  have hgi : IntegrableOn (fun x ↦ (m x : ℝ) * d x * g (f x)) S :=
    hmd.mul_bdd (hg.comp hf).aestronglyMeasurable (.of_forall fun x ↦ hCb (f x))
  have hleft := hasSum_integral_iUnion hB hBd (hBu.symm ▸ hgi)
  rw [hBu] at hleft
  have hright (i : ℤ) : Integrable (fun y ↦ (w i y : ℝ) * g y) volume :=
    (show Integrable (fun y ↦ (w i y : ℝ)) volume from
      ⟨((measurable_of_countable (Int.cast : ℤ → ℝ)).comp (hw i)).aestronglyMeasurable,
       (le_tsum _ i).trans_lt hmass.lt_top⟩).mul_bdd
       hg.aestronglyMeasurable (.of_forall hCb)
  have hmass' : (∑' i : ℤ, ∫⁻ y, ‖(w i y : ℝ) * g y‖ₑ) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (b := ‖C‖ₑ) hmass eNorm_ne_top) ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun i ↦ ?_
    rw [mul_comm, ← lintegral_const_mul' _ _ eNorm_ne_top]
    refine lintegral_mono fun x ↦ ?_
    rw [eNorm_mul, mul_comm]
    gcongr
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hCb x).trans (Real.le_norm_self C))
  have habs : Summable (fun i : ℤ ↦ ∫ y, ‖(w i y : ℝ) * g y‖) := by
    have he : Summable (fun i : ℤ ↦ ‖∫ y, ‖(w i y : ℝ) * g y‖‖) :=
      tsum_eNorm_ne_top_iff_summable_norm.mp (by
        simpa only [eNorm_integral_norm_eq_lintegral_eNorm (hright _)] using hmass')
    simpa only [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))] using he
  have hright' : HasSum (fun i : ℤ ↦ ∫ y, (w i y : ℝ) * g y) (∫ y, (v y : ℝ) * g y) := by
    convert hasSum_integral_of_summable_integral_norm hright habs using 1
    exact integral_congr_ae (hva.mono fun y hy ↦ (hy.mul_right (g y)).tsum_eq.symm)
  have hterms (i : ℤ) : (∫ x in B i, (m x : ℝ) * d x * g (f x)) =
      ∫ y, (w i y : ℝ) * g y := by
    have hj : IntegrableOn (fun x ↦ d x • g (f x)) (B i) := by
      simpa only [d, smul_eq_mul, IntegrableOn, Function.comp_apply] using
        (hd.mono_set (hBs i)).mul_bdd (hg.comp hf).aestronglyMeasurable
          (.of_forall fun x ↦ hCb (f x))
    have he := setIntegral_det_fderiv_smul_comp_eq_integral_signedFiberCount_smul
      (hB i).nullMeasurableSet hg.aestronglyMeasurable hj
    simp only [smul_eq_mul] at he
    calc
      _ = ∫ x in B i, (i : ℝ) * (d x * g (f x)) := by
        apply setIntegral_congr_fun (hB i)
        intro x hx
        change (m x : ℝ) * d x * g (f x) = _
        rw [show m x = i from hx.2, mul_assoc]
      _ = (i : ℝ) * ∫ x in B i, d x * g (f x) := integral_const_mul _ _
      _ = (i : ℝ) * ∫ y, (signedFiberCount f (B i) y : ℝ) * g y := congrArg _ he
      _ = _ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun y ↦ by simp [w, mul_assoc])
  exact hleft.unique (hright'.congr_fun hterms)


private theorem integral_radialDomain_det_mul_eq_poincare (p : D[k + 1])
    {B : Set D[k]} (hB : MeasurableSet B) {f : D[k] → D[k + 1]} {K : ℝ≥0}
    (hf : LipschitzWith K f) (w : D[k] → ℝ)
    (ω : 𝓓(⊤, D[k + 1] [⋀^Fin (k + 1)]→L[ℝ] ℝ))
    (hi : IntegrableOn (fun x ↦ w (radialTail x) * (fderiv ℝ (radialChart p f) x).det *
      ω (radialChart p f x) e[k + 1]) (radialDomain B)) :
    (∫ x in radialDomain B, w (radialTail x) * (fderiv ℝ (radialChart p f) x).det *
      ω (radialChart p f x) e[k + 1]) =
        ∫ u in B, w u * poincareHomotopy p ω (f u) (fderiv ℝ f u ∘ e[k]) := by
  rw [setIntegral_radialDomain hB hi]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hf.ae_differentiableAt] with u hu
  rw [poincareHomotopy_apply_integral p _ ω.continuous, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  have hH : radialChart p f ((radialCoordinates k).symm (t, u)) = lineMap p (f u) t := by
    simp only [radialChart, radialCoordinates_symm_zero, radialTail_radialCoordinates_symm]
    rw [lineMap_apply_module']
    exact add_comm p (t • (f u - p))
  dsimp only
  rw [radialTail_radialCoordinates_symm, hH, mul_assoc, det_fderiv_radialChart_mul p hu t ω]

/-- Coning a Lipschitz chart of signed integer multiplicity produces an integer-rectifiable
top-dimensional current. The parameter set has finite volume, the chart image is bounded,
and the multiplicity is integrable on the parameter set. -/
theorem exists_isIntegerRectifiable_radialChartCurrent_of_integrable_intWeight (p : D[k + 1])
    {B : Set D[k]} (hB : MeasurableSet B) (hV : volume B ≠ ∞)
    {f : D[k] → D[k + 1]} {K : ℝ≥0} (hf : LipschitzWith K f) {R : ℝ}
    (hbound : ∀ u ∈ B, ‖f u - p‖ ≤ R) {m : D[k] → ℤ} (hm : Measurable m)
    (hmI : IntegrableOn (fun u ↦ (m u : ℝ)) B) :
    ∃ Q : Cur[k + 1], IsIntegerRectifiable Q ∧
      ∀ ω : 𝓓(⊤, D[k + 1] [⋀^Fin (k + 1)]→L[ℝ] ℝ),
        Q ω = ∫ u in B, (m u : ℝ) * poincareHomotopy p ω (f u) (fderiv ℝ f u ∘ e[k]) := by
  let H := radialChart p f
  let S := radialDomain B
  let M := m ∘ radialTail
  have hS : MeasurableSet S := measurableSet_radialDomain hB
  have hH := radialChart_continuous p hf.continuous
  have hd : IntegrableOn (fun x ↦ (fderiv ℝ H x).det) S :=
    integrableOn_det_fderiv_radialChart p hB hV hf hbound
  obtain ⟨C, hC⟩ := ae_norm_det_fderiv_radialChart_le p hB hf hbound
  have hmd : IntegrableOn (fun x ↦ (M x : ℝ) * (fderiv ℝ H x).det) S :=
    (integrableOn_radialDomain_comp_tail hmI).mul_bdd
      (measurable_det_fderiv ℝ H).aestronglyMeasurable hC
  obtain ⟨v, hvm, hv, harea⟩ := exists_integrable_signedFiberCount_weighted hH hS
    (hm.comp radialTail.continuous.measurable) hd hmd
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
  change ∫ y, (v y : ℝ) * g y = _
  rw [← harea g _ hg hgb]
  exact integral_radialDomain_det_mul_eq_poincare p hB hf (fun u ↦ (m u : ℝ)) ω
    (hmd.mul_bdd (hg.comp hH).aestronglyMeasurable (.of_forall fun x ↦ hgb (H x)))

/-- A cone over a signed chart with integrable integer multiplicity is integer rectifiable
when the chart and the current support lie in a common closed ball about the vertex. -/
theorem isIntegerRectifiable_cone_of_integrable_intWeight_chart (p : D[k + 1])
    {B : Set D[k]} (hB : MeasurableSet B) (hV : volume B ≠ ∞)
    {f : D[k] → D[k + 1]} {K : ℝ≥0} (hf : LipschitzWith K f) {R : ℝ}
    (hbound : MapsTo f B (closedBall p R)) {m : D[k] → ℤ} (hm : Measurable m)
    (hmI : IntegrableOn (fun u ↦ (m u : ℝ)) B) {T : Cur[k]}
    (hT : dsupport T ⊆ closedBall p R)
    (hchart : ∀ ω : 𝓓(⊤, D[k + 1] [⋀^Fin k]→L[ℝ] ℝ),
      T ω = ∫ u in B, (m u : ℝ) * ω (f u) (fderiv ℝ f u ∘ e[k])) :
    IsIntegerRectifiable (cone p T) := by
  obtain ⟨Q, hQR, hQ⟩ := exists_isIntegerRectifiable_radialChartCurrent_of_integrable_intWeight
    p hB hV hf (fun u hu ↦ by simpa [mem_closedBall, dist_eq_norm] using hbound hu) hm hmI
  obtain ⟨χ, hχ, -⟩ := exists_eventually_eq_one (n := ⊤) (isCompact_closedBall p R)
    (show closedBall p R ⊆ (⊤ : Opens D[k + 1]) by simp)
  have h : cone p T = Q := by
    ext ω : 1
    rw [cone_apply (hχ.filter_mono (nhdsSet_mono hT)), hchart, hQ]
    apply setIntegral_congr_fun hB
    intro u hu
    change (m u : ℝ) * coneCLM p χ ω (f u) _ = (m u : ℝ) * poincareHomotopy p ω (f u) _
    rw [coneCLM_apply, ((hχ.filter_mono (nhds_le_nhdsSet (hbound hu))).self_of_nhds), one_smul]
  exact h.symm ▸ hQR

/-- The radial cone of a multiplicity-one Lipschitz chart with finite parameter volume and bounded
image defines an integer-rectifiable top-dimensional current. -/
theorem exists_isIntegerRectifiable_radialChartCurrent (p : D[k + 1])
    {B : Set D[k]} (hB : MeasurableSet B) (hV : volume B ≠ ∞)
    {f : D[k] → D[k + 1]} {K : ℝ≥0} (hf : LipschitzWith K f) {R : ℝ}
    (hbound : ∀ u ∈ B, ‖f u - p‖ ≤ R) :
    ∃ Q : Cur[k + 1], IsIntegerRectifiable Q ∧
      ∀ ω : 𝓓(⊤, D[k + 1] [⋀^Fin (k + 1)]→L[ℝ] ℝ),
        Q ω = ∫ u in B, poincareHomotopy p ω (f u) (fderiv ℝ f u ∘ e[k]) := by
  simpa only [Int.cast_one, one_mul] using
    exists_isIntegerRectifiable_radialChartCurrent_of_integrable_intWeight p hB hV hf hbound
      (m := fun _ ↦ 1) measurable_const (by simpa using integrableOn_const (C := (1 : ℝ)) hV)

/-- The cone over a current represented by a multiplicity-one Lipschitz chart is integer
rectifiable when the chart and the current support lie in a common closed ball about the vertex. -/
theorem isIntegerRectifiable_cone_of_chart (p : D[k + 1])
    {B : Set D[k]} (hB : MeasurableSet B) (hV : volume B ≠ ∞)
    {f : D[k] → D[k + 1]} {K : ℝ≥0} (hf : LipschitzWith K f) {R : ℝ}
    (hbound : MapsTo f B (closedBall p R)) {T : Cur[k]}
    (hT : dsupport T ⊆ closedBall p R)
    (hchart : ∀ ω : 𝓓(⊤, D[k + 1] [⋀^Fin k]→L[ℝ] ℝ),
      T ω = ∫ u in B, ω (f u) (fderiv ℝ f u ∘ e[k])) :
    IsIntegerRectifiable (cone p T) :=
  isIntegerRectifiable_cone_of_integrable_intWeight_chart p hB hV hf hbound
    (m := fun _ ↦ 1) measurable_const (by simpa using integrableOn_const (C := (1 : ℝ)) hV)
    hT (by simpa only [Int.cast_one, one_mul] using hchart)

end Distribution
