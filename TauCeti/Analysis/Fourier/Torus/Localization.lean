/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.Averaging
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Localizing measurable periodic functions

Multiplying a periodic Bochner `Lᵖ` function by an expanding continuous compactly supported
window gives an asymptotic product formula for its norm. Unlike
`tendsto_lpNorm_window_smul_periodic`, the periodic input need not be continuous.
The normalized version uses the factor `ε^(d/p)` for the window `w(ε ·)`.

The local cube pushforward bound from `map_dilate_coe_restrict_pi_Ioc_le` controls the
localization uniformly in the oscillation rate. This allows approximation of the periodic
norm power in `L¹` by continuous scalar functions. The continuous-input averaging theorem
then gives the limit. The argument works for all finite positive exponents, without
completeness or separability assumptions on the fibre.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2 and 5.7 (periodic averaging for transference).
-/

public noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace TauCeti.UnitAddTorus

variable {d : Type*} [Fintype d]

private theorem integrable_norm_integral_periodic_le
    {k : (d → ℝ) → ℝ} {g : UnitAddTorus d → ℝ}
    {A : ℕ} {K : ℝ} (hk : AEStronglyMeasurable k volume) (hK : 0 ≤ K)
    (hkb : ∀ x, ‖k x‖ ≤ K)
    (hks : support k ⊆ univ.pi fun _ ↦ Ioc (-(A : ℝ)) A)
    (hg : Integrable g volume) {R : ℝ} (hR : 1 ≤ R) :
    Integrable (fun x ↦ k x * g (fun i ↦ ((R * x i : ℝ) : UnitAddCircle))) volume ∧
      ‖∫ x, k x * g (fun i ↦ ((R * x i : ℝ) : UnitAddCircle))‖ ≤
        K * (4 * (A : ℝ)) ^ Fintype.card d * ∫ z, ‖g z‖ := by
  let S := univ.pi fun _ : d ↦ Ioc (-(A : ℝ)) A
  let q : (d → ℝ) → UnitAddTorus d := fun x i ↦ ((R * x i : ℝ) : UnitAddCircle)
  let C := (4 * (A : ℝ)) ^ Fintype.card d
  have hq : Measurable q := by fun_prop
  have hmap := map_dilate_coe_restrict_pi_Ioc_le (d := d) A hR
  have hgm : Integrable g ((volume.restrict S).map q) :=
    (hg.smul_measure ENNReal.ofReal_ne_top).mono_measure hmap
  have hgc : Integrable (g ∘ q) (volume.restrict S) :=
    (integrable_map_measure hgm.aestronglyMeasurable hq.aemeasurable).mp hgm
  have hi : IntegrableOn (fun x ↦ k x * g (q x)) S :=
    hgc.bdd_mul hk.restrict (.of_forall hkb)
  have heq : S.indicator (fun x ↦ k x * g (q x)) = fun x ↦ k x * g (q x) := by
    ext x
    by_cases hx : x ∈ S
    · simp [hx]
    · have hzero : k x = 0 := notMem_support.mp fun hxk ↦ hx (hks hxk)
      simp [hx, hzero]
  have hi' : Integrable (fun x ↦ k x * g (q x)) := by
    simpa only [heq] using hi.integrable_indicator
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
  refine ⟨hi', ?_⟩
  rw [← heq, integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)]
  calc
    _ ≤ ∫ x in S, K * ‖g (q x)‖ := norm_integral_le_of_norm_le
      (hgc.norm.const_mul K) (.of_forall fun x ↦ by rw [norm_mul]; gcongr; exact hkb x)
    _ = K * ∫ x in S, ‖g (q x)‖ := integral_const_mul _ _
    _ ≤ K * (C * ∫ z, ‖g z‖) := by
      apply mul_le_mul_of_nonneg_left _ hK
      rw [← integral_map hq.aemeasurable hgm.norm.aestronglyMeasurable]
      have hb := integral_mono_measure hmap (.of_forall fun z ↦ norm_nonneg (g z))
        (hg.norm.smul_measure ENNReal.ofReal_ne_top)
      simpa only [integral_smul_measure, ENNReal.toReal_ofReal
        (show 0 ≤ (4 * (A : ℝ)) ^ Fintype.card d by positivity), smul_eq_mul] using hb
    _ = _ := by ring

private theorem tendsto_integral_periodic_mul_on_cube
    {k : (d → ℝ) → ℝ} {g : UnitAddTorus d → ℝ}
    {A : ℕ} {K : ℝ} (hki : Integrable k)
    (hK : 0 ≤ K) (hkb : ∀ x, ‖k x‖ ≤ K)
    (hks : support k ⊆ univ.pi fun _ ↦ Ioc (-(A : ℝ)) A) (hg : Integrable g volume) :
    Tendsto (fun R : ℝ ↦ ∫ x, k x * g (fun i ↦ ((R * x i : ℝ) : UnitAddCircle))) atTop
      (𝓝 ((∫ x, k x) * ∫ z, g z)) := by
  let B := K * (4 * (A : ℝ)) ^ Fintype.card d
  have hB : 0 ≤ B := by positivity
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let δ := ε / (3 * (B + ‖∫ x, k x‖ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨f, hf, hfi⟩ := hg.exists_boundedContinuous_integral_sub_le hδ
  -- Transfer the continuous-input limit to coordinates on the product space.
  have hlim : Tendsto (fun R : ℝ ↦ ∫ x, k x * f (fun i ↦ ((R * x i : ℝ) : UnitAddCircle)))
      atTop (𝓝 ((∫ x, k x) * ∫ z, f z)) := by
    have h := tendsto_integral_periodic_mul
      (((PiLp.volume_preserving_ofLp d).integrable_comp_emb
        (MeasurableEquiv.toLp 2 _).symm.measurableEmbedding).mpr hki) f.toContinuousMap
    simp only [Function.comp_def] at h
    rw [(PiLp.volume_preserving_ofLp d).integral_comp
      (MeasurableEquiv.toLp 2 _).symm.measurableEmbedding k,
      mul_comm (∫ z, f.toContinuousMap z)] at h
    convert h using 1
    ext R
    rw [← (PiLp.volume_preserving_toLp d).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
    simp [mul_comm]
  -- The cube bound controls the two approximation errors uniformly in R.
  filter_upwards [eventually_ge_atTop (1 : ℝ), Metric.tendsto_nhds.mp hlim (ε / 3) (by positivity)]
      with R hR hfR
  have hb := (integrable_norm_integral_periodic_le hki.aestronglyMeasurable
    hK hkb hks (hg.sub hfi) hR).2
  have hi := (integrable_norm_integral_periodic_le hki.aestronglyMeasurable hK hkb hks hg hR).1
  have hi' := (integrable_norm_integral_periodic_le hki.aestronglyMeasurable hK hkb hks hfi hR).1
  simp only [Pi.sub_apply, mul_sub] at hb
  rw [integral_sub hi hi'] at hb
  have hdiff : ‖(∫ z, g z) - ∫ z, f z‖ ≤ δ := by
    rw [← integral_sub hg hfi]
    exact (norm_integral_le_integral_norm _).trans hf
  have hb' : ‖(∫ x, k x * g (fun i ↦ ((R * x i : ℝ) : UnitAddCircle))) -
      ∫ x, k x * f (fun i ↦ ((R * x i : ℝ) : UnitAddCircle))‖ ≤ B * δ :=
    hb.trans (mul_le_mul_of_nonneg_left hf hB)
  rw [dist_eq_norm] at hfR ⊢
  have hend : ‖(∫ x, k x) * ((∫ z, f z) - ∫ z, g z)‖ ≤ ‖∫ x, k x‖ * δ := by
    rw [norm_mul, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)
  have hδeq : (3 * (B + ‖∫ x, k x‖ + 1)) * δ = ε := by dsimp [δ]; field_simp
  have hsum : B * δ + ε / 3 + ‖∫ x, k x‖ * δ < ε := by nlinarith [hδeq]
  have ht := dist_triangle4
    (∫ x, k x * g (fun i ↦ ((R * x i : ℝ) : UnitAddCircle)))
    (∫ x, k x * f (fun i ↦ ((R * x i : ℝ) : UnitAddCircle)))
    ((∫ x, k x) * ∫ z, f z) ((∫ x, k x) * ∫ z, g z)
  simp only [dist_eq_norm, ← mul_sub] at ht
  exact ht.trans_lt (lt_of_le_of_lt (add_le_add (add_le_add hb' hfR.le) hend) hsum)

private theorem memLp_window_smul_periodic_on_cube
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {p : ℝ≥0∞} {w : (d → ℝ) → 𝕜} {f : UnitAddTorus d → X}
    {A : ℕ} {K : ℝ} (hw : AEStronglyMeasurable w volume) (hwb : ∀ x, ‖w x‖ ≤ K)
    (hws : support w ⊆ univ.pi fun _ ↦ Ioc (-(A : ℝ)) A)
    (hf : MemLp f p volume) {R : ℝ} (hR : 1 ≤ R) :
    MemLp (fun x ↦ w x • f (fun i ↦ ((R * x i : ℝ) : UnitAddCircle))) p volume := by
  let S := univ.pi fun _ : d ↦ Ioc (-(A : ℝ)) A
  let q : (d → ℝ) → UnitAddTorus d := fun x i ↦ ((R * x i : ℝ) : UnitAddCircle)
  have hs : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hq : Measurable q := by fun_prop
  have hfm : MemLp f p ((volume.restrict S).map q) :=
    hf.of_measure_le_smul ENNReal.ofReal_ne_top (map_dilate_coe_restrict_pi_Ioc_le A hR)
  have hfc := (memLp_map_measure_iff hfm.aestronglyMeasurable hq.aemeasurable).mp hfm
  have hprod : MemLp (fun x ↦ w x • f (q x)) p (volume.restrict S) :=
    (memLp_top_of_bound hw.restrict K (.of_forall hwb)).smul hfc
  have heq : S.indicator (fun x ↦ w x • f (q x)) = fun x ↦ w x • f (q x) := by
    ext x
    by_cases hx : x ∈ S
    · simp [hx]
    · have hzero : w x = 0 := notMem_support.mp fun hxw ↦ hx (hws hxw)
      simp [hx, hzero]
  simpa only [heq] using (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr hprod

private theorem tendsto_lpNorm_window_smul_periodic_on_cube
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {w : (d → ℝ) → 𝕜} (hw : Continuous w) {A : ℕ} {K : ℝ}
    (hK : 0 ≤ K) (hwb : ∀ x, ‖w x‖ ≤ K)
    (hws : support w ⊆ univ.pi fun _ ↦ Ioc (-(A : ℝ)) A)
    (hwp : MemLp w p volume) {f : UnitAddTorus d → X} (hf : MemLp f p volume) :
    Tendsto (fun R : ℝ ↦ lpNorm
      (fun x ↦ w x • f (fun i ↦ ((R * x i : ℝ) : UnitAddCircle))) p volume) atTop
      (𝓝 (lpNorm w p volume * lpNorm f p volume)) := by
  have hpp : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hkb (x : d → ℝ) : ‖‖w x‖ ^ p.toReal‖ ≤ K ^ p.toReal := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hwb x) ENNReal.toReal_nonneg
  have hks : support (fun x ↦ ‖w x‖ ^ p.toReal) ⊆ univ.pi fun _ ↦ Ioc (-(A : ℝ)) A := by
    intro x hx
    apply hws
    intro hxw
    exact hx (by simp [hxw, Real.zero_rpow hpp.ne'])
  have h := tendsto_integral_periodic_mul_on_cube (hwp.integrable_norm_rpow hp0 hp)
    (by positivity : 0 ≤ K ^ p.toReal) hkb hks (hf.integrable_norm_rpow hp0 hp)
  have hroot := (Real.continuous_rpow_const (q := p.toReal⁻¹) (by positivity)).tendsto
    ((∫ x, ‖w x‖ ^ p.toReal) * ∫ z, ‖f z‖ ^ p.toReal) |>.comp h
  have heq : (fun R : ℝ ↦ ((∫ x, ‖w x‖ ^ p.toReal *
      ‖f (fun i ↦ ((R * x i : ℝ) : UnitAddCircle))‖ ^ p.toReal)) ^ p.toReal⁻¹) =ᶠ[atTop]
      fun R ↦ lpNorm (fun x ↦ w x • f (fun i ↦ ((R * x i : ℝ) : UnitAddCircle))) p volume := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hp
      (memLp_window_smul_periodic_on_cube
        hw.aestronglyMeasurable hwb hws hf hR).aestronglyMeasurable]
    simp only [norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  convert hroot.congr' heq using 1
  rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hp hwp.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal hp0 hp hf.aestronglyMeasurable]
  congr 1
  exact (Real.mul_rpow (integral_nonneg fun x ↦ by positivity)
    (integral_nonneg fun x ↦ by positivity)).symm

/-- A continuous compactly supported window times a rapidly oscillating periodic `Lᵖ`
function has norm tending to the product of the two norms. The periodic input may be merely
measurable, and every finite positive exponent is allowed. -/
theorem tendsto_lpNorm_window_smul_periodic_of_memLp
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {w : EuclideanSpace ℝ d → 𝕜} (hw : Continuous w) (hwc : HasCompactSupport w)
    {f : UnitAddTorus d → X} (hf : MemLp f p volume) :
    Tendsto (fun R : ℝ ↦ lpNorm
      (fun x ↦ w x • f (fun i ↦ ((R • x) i : UnitAddCircle))) p volume) atTop
      (𝓝 (lpNorm w p volume * lpNorm f p volume)) := by
  let v : (d → ℝ) → 𝕜 := fun x ↦ w (WithLp.toLp 2 x)
  have hv : Continuous v := hw.comp (PiLp.continuous_toLp 2 _)
  have hvc : HasCompactSupport v := hwc.comp_homeomorph (PiLp.homeomorph 2 (fun _ : d ↦ ℝ)).symm
  obtain ⟨K, hKb⟩ := hvc.exists_bound_of_continuous hv
  have hK : 0 ≤ K := (norm_nonneg (v 0)).trans (hKb 0)
  obtain ⟨r, hr⟩ := hvc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨A, hA⟩ := exists_nat_gt r
  have hvs : support v ⊆ univ.pi fun _ : d ↦ Ioc (-(A : ℝ)) A := by
    intro x hx
    have hxn : ‖x‖ ≤ r := by simpa using hr (subset_tsupport v hx)
    simp only [mem_univ_pi, mem_Ioc]
    intro i
    have hi : ‖x i‖ ≤ r := (norm_le_pi_norm x i).trans hxn
    rw [Real.norm_eq_abs] at hi
    constructor <;> linarith [(abs_le.mp hi).1, (abs_le.mp hi).2]
  have h := tendsto_lpNorm_window_smul_periodic_on_cube hp0 hp hv hK hKb hvs
    (hv.memLp_of_hasCompactSupport hvc) hf
  have he (R : ℝ) : lpNorm
      (fun x : d → ℝ ↦ v x • f (fun i ↦ ((R * x i : ℝ) : UnitAddCircle))) p volume =
      lpNorm (fun x : EuclideanSpace ℝ d ↦
        w x • f (fun i ↦ ((R • x) i : UnitAddCircle))) p volume := by
    simp only [← toReal_eLpNorm]
    rw [← (PiLp.volume_preserving_toLp d).map_eq]
    apply congrArg ENNReal.toReal
    simpa only [v, Function.comp_def, PiLp.smul_apply, smul_eq_mul,
      MeasurableEquiv.coe_toLp, WithLp.ofLp_toLp] using
      ((MeasurableEquiv.toLp 2 (d → ℝ)).measurableEmbedding.eLpNorm_map_measure
        (g := fun x : EuclideanSpace ℝ d ↦ w x • f (fun i ↦ ((R • x) i : UnitAddCircle)))
        (μ := volume) (p := p)).symm
  have hev : lpNorm v p volume = lpNorm w p volume := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving
      hw.aestronglyMeasurable (PiLp.volume_preserving_toLp d))
  simpa only [he, hev] using h

/-- For an arbitrary periodic `Lᵖ` input and a continuous compactly supported window,
the factor `ε^(d/p)` normalizes the expanding window `w(ε ·)`. This includes arbitrary
real or complex normed fibres and every finite positive exponent. -/
theorem tendsto_rpow_mul_lpNorm_window_smul_periodic_of_memLp
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {w : EuclideanSpace ℝ d → 𝕜} (hw : Continuous w) (hwc : HasCompactSupport w)
    {f : UnitAddTorus d → X} (hf : MemLp f p volume) :
    Tendsto (fun ε : ℝ ↦ ε ^ ((Fintype.card d : ℝ) / p.toReal) * lpNorm
      (fun x ↦ w (ε • x) • f (fun i ↦ (x i : UnitAddCircle))) p volume) (𝓝[>] 0)
      (𝓝 (lpNorm w p volume * lpNorm f p volume)) := by
  have h := (tendsto_lpNorm_window_smul_periodic_of_memLp hp0 hp hw hwc hf).comp
    tendsto_inv_nhdsGT_zero
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεpos : 0 < ε := hε
  let F : EuclideanSpace ℝ d → X :=
    fun x ↦ w (ε • x) • f (fun i ↦ (x i : UnitAddCircle))
  have heq : (fun x ↦ F (ε⁻¹ • x)) =
      (fun x ↦ w x • f (fun i ↦ ((ε⁻¹ • x) i : UnitAddCircle))) := by
    ext x
    simp only [F, smul_smul, mul_inv_cancel₀ hεpos.ne', one_smul]
  have hs := congrArg ENNReal.toReal (Measure.eLpNorm_comp_inv_smul volume F hεpos.ne' p)
  rw [heq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    toReal_eLpNorm, toReal_eLpNorm, abs_of_pos hεpos, finrank_euclideanSpace] at hs
  exact hs

end TauCeti.UnitAddTorus
