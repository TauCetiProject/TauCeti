/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.Complex.JensenFormula
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.MeasureTheory.Integral.Lebesgue.ReProdIm
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Hardy spaces of the upper half-plane

For `0 < p < ∞`, the **Hardy space** `H^p(ℂ₊)` consists of the holomorphic functions `F` on the
upper half-plane `ℂ₊` with
`‖F‖_p = sup_{y > 0} ‖F(· + iy)‖_{L^p(ℝ)} < ∞`
(`TauCeti.upperHalfPlaneHardyNorm`, `TauCeti.MemUpperHalfPlaneHardy`); `H²(ℂ₊)` is the case
`p = 2`.

## Main results

* `TauCeti.lintegral_rpow_eNorm_le_upperHalfPlaneHardyNorm_rpow`: on every horizontal line
  `Im z = y > 0`, `∫ |F(x + iy)|^p dx ≤ ‖F‖_p^p`.
* `TauCeti.upperHalfPlaneHardyNorm_le_of_tendsto`: **Fatou's lemma**, a bound on the Hardy norms
  of a sequence passes to its pointwise limit.
* `TauCeti.MemUpperHalfPlaneHardy.rpow_norm_le`: the **point bound**
  `|F(z)|^p ≤ 2 ‖F‖_p^p / (π Im z)` for `F ∈ H^p(ℂ₊)`, `0 < p < ∞` and `z ∈ ℂ₊`.
* `TauCeti.MemUpperHalfPlaneHardy.differentiableOn_add_mul_I`,
  `TauCeti.MemUpperHalfPlaneHardy.norm_add_mul_I_le`: a positive vertical translate of an `H^p`
  function is holomorphic and bounded on the closed upper half-plane.
* `TauCeti.not_memUpperHalfPlaneHardy_const`: a nonzero constant is in no `H^p(ℂ₊)`, `0 < p < ∞`.

The point bound: for `0 < r < Im z`, the sub-mean-value inequality for `|F|^p` on the disc
`D(z, r)` (`AnalyticOnNhd.norm_rpow_le_setAverage_ball`, valid for every `0 < p` since
`log |F|` is subharmonic) bounds `|F(z)|^p` by the mean of `|F|^p` over the disc. The disc lies in
the strip `|Im w - Im z| < r`, on which Tonelli's theorem bounds the integral of `|F|^p` by
`2r ‖F‖_p^p` (`TauCeti.setLIntegral_reProdIm_le`). So `|F(z)|^p ≤ 2 ‖F‖_p^p / (π r)`; let
`r → Im z`.

## References

* L. Mauth, *On pointwise convergence of the non-linear Fourier transform*, arXiv:2210.12286,
  Lemma 2.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Metric Set Topology
open scoped Real ENNReal
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

/-! ### The Hardy norm -/

/-- The **Hardy norm** `‖F‖_p = sup_{y > 0} ‖F(· + iy)‖_{L^p(ℝ)}` of `F : ℂ → ℂ` on the upper
half-plane, with values in `[0, ∞]`. -/
def upperHalfPlaneHardyNorm (p : ℝ≥0∞) (F : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ (y : ℝ) (_ : 0 < y), eLpNorm (fun x : ℝ ↦ F (x + y * I)) p

/-- The defining formula of `TauCeti.upperHalfPlaneHardyNorm`. -/
theorem upperHalfPlaneHardyNorm_def (p : ℝ≥0∞) (F : ℂ → ℂ) :
    upperHalfPlaneHardyNorm p F = ⨆ (y : ℝ) (_ : 0 < y), eLpNorm (fun x : ℝ ↦ F (x + y * I)) p :=
  (rfl)

/-- The **Hardy space** `H^p(ℂ₊)`: `F` is holomorphic on the upper half-plane and its Hardy norm
`sup_{y > 0} ‖F(· + iy)‖_{L^p(ℝ)}` is finite. -/
def MemUpperHalfPlaneHardy (p : ℝ≥0∞) (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F upperHalfPlaneSet ∧ upperHalfPlaneHardyNorm p F < ∞

/-- The defining formula of `TauCeti.MemUpperHalfPlaneHardy`. -/
theorem memUpperHalfPlaneHardy_iff (p : ℝ≥0∞) (F : ℂ → ℂ) :
    MemUpperHalfPlaneHardy p F ↔
      DifferentiableOn ℂ F upperHalfPlaneSet ∧ upperHalfPlaneHardyNorm p F < ∞ :=
  Iff.rfl

variable {p : ℝ≥0∞} {F : ℂ → ℂ}

/-- A function in `H^p(ℂ₊)` is holomorphic on the upper half-plane. -/
theorem MemUpperHalfPlaneHardy.differentiableOn (hF : MemUpperHalfPlaneHardy p F) :
    DifferentiableOn ℂ F upperHalfPlaneSet :=
  hF.1

/-- A function in `H^p(ℂ₊)` has finite Hardy norm. -/
theorem MemUpperHalfPlaneHardy.upperHalfPlaneHardyNorm_lt_top (hF : MemUpperHalfPlaneHardy p F) :
    upperHalfPlaneHardyNorm p F < ∞ :=
  hF.2

/-- The `L^p` norm of `F` on each horizontal line in `ℂ₊` is at most the Hardy norm. -/
theorem eLpNorm_le_upperHalfPlaneHardyNorm (p : ℝ≥0∞) {y : ℝ} (hy : 0 < y) :
    eLpNorm (fun x : ℝ ↦ F (x + y * I)) p ≤ upperHalfPlaneHardyNorm p F :=
  le_iSup₂ (f := fun (y : ℝ) (_ : 0 < y) ↦ eLpNorm (fun x : ℝ ↦ F (x + y * I)) p) y hy

/-- Each positive-height slice of a Hardy function is continuous. -/
theorem MemUpperHalfPlaneHardy.continuous_slice (hF : MemUpperHalfPlaneHardy p F)
    {y : ℝ} (hy : 0 < y) : Continuous (fun x : ℝ ↦ F (x + y * I)) :=
  hF.differentiableOn.continuousOn.comp_ofReal_add_mul_I_upperHalfPlane hy

/-- Each positive-height slice belongs to the same Lebesgue space as the Hardy exponent, for a
nonzero exponent. -/
theorem MemUpperHalfPlaneHardy.memLp_slice (hF : MemUpperHalfPlaneHardy p F) (hp : p ≠ 0)
    {y : ℝ} (hy : 0 < y) : MemLp (fun x : ℝ ↦ F (x + y * I)) p volume :=
  (memLp_iff_eLpNorm_of_ne_zero hp).mpr ((eLpNorm_le_upperHalfPlaneHardyNorm p hy).trans_lt
    hF.upperHalfPlaneHardyNorm_lt_top)

/-- The Hardy norm is at most `C` iff the `L^p` norm of `F` on every horizontal line in `ℂ₊` is. -/
theorem upperHalfPlaneHardyNorm_le_iff {C : ℝ≥0∞} :
    upperHalfPlaneHardyNorm p F ≤ C ↔ ∀ y : ℝ, 0 < y → eLpNorm (fun x : ℝ ↦ F (x + y * I)) p ≤ C :=
  iSup₂_le_iff

/-- A function holomorphic on `ℂ₊` whose `L^p` norms on the horizontal lines in `ℂ₊` are bounded
by a finite `C` is in `H^p(ℂ₊)`. -/
theorem MemUpperHalfPlaneHardy.of_eLpNorm_le (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    {C : ℝ≥0∞} (hC : C < ∞) (h : ∀ y : ℝ, 0 < y → eLpNorm (fun x : ℝ ↦ F (x + y * I)) p ≤ C) :
    MemUpperHalfPlaneHardy p F :=
  ⟨hF, (upperHalfPlaneHardyNorm_le_iff.2 h).trans_lt hC⟩

/-- **Fatou's lemma for Hardy norms**: a pointwise limit on `ℂ₊` of functions whose Hardy norms are
frequently at most `C` has Hardy norm at most `C`. -/
theorem upperHalfPlaneHardyNorm_le_of_tendsto {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {G : ι → ℂ → ℂ} {C : ℝ≥0∞}
    (hlim : ∀ z ∈ upperHalfPlaneSet, Tendsto (fun i ↦ G i z) l (𝓝 (F z)))
    (hC : ∃ᶠ i in l, upperHalfPlaneHardyNorm p (G i) ≤ C) :
    upperHalfPlaneHardyNorm p F ≤ C := by
  rcases eq_or_ne C ∞ with rfl | hC'
  · exact le_top
  obtain ⟨v, hv, hvC⟩ := exists_seq_forall_of_frequently hC
  refine upperHalfPlaneHardyNorm_le_iff.2 fun y hy ↦ ?_
  have hle (n : ℕ) : eLpNorm (fun x : ℝ ↦ G (v n) (x + y * I)) p ≤ C :=
    (eLpNorm_le_upperHalfPlaneHardyNorm p hy).trans (hvC n)
  -- A finite seminorm includes almost everywhere strong measurability.
  have hm (n : ℕ) : AEStronglyMeasurable fun x : ℝ ↦ G (v n) (x + y * I) :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top hC' (hle n))
  have ht : ∀ᵐ x : ℝ, Tendsto (fun n ↦ G (v n) (x + y * I)) atTop (𝓝 (F (x + y * I))) :=
    .of_forall fun x ↦ (hlim _ (by simpa [upperHalfPlaneSet] using hy)).comp hv
  exact Lp.eLpNorm_le_of_ae_tendsto (.of_forall hle) hm
    (aestronglyMeasurable_of_tendsto_ae atTop hm ht) ht

/-- The Hardy norm depends only on the values of `F` on the upper half-plane. -/
theorem upperHalfPlaneHardyNorm_congr {G : ℂ → ℂ} (h : EqOn F G upperHalfPlaneSet) :
    upperHalfPlaneHardyNorm p F = upperHalfPlaneHardyNorm p G := by
  simp only [upperHalfPlaneHardyNorm_def]
  refine iSup_congr fun y ↦ iSup_congr fun hy ↦
    congrArg (fun g : ℝ → ℂ ↦ eLpNorm g p) (funext fun x ↦ h ?_)
  simpa using hy

/-- Membership in `H^p(ℂ₊)` depends only on the values of `F` on the upper half-plane. -/
theorem MemUpperHalfPlaneHardy.congr {G : ℂ → ℂ} (hF : MemUpperHalfPlaneHardy p F)
    (h : EqOn F G upperHalfPlaneSet) : MemUpperHalfPlaneHardy p G :=
  ⟨hF.differentiableOn.congr fun _ hz ↦ (h hz).symm,
    upperHalfPlaneHardyNorm_congr h ▸ hF.upperHalfPlaneHardyNorm_lt_top⟩

/-- Functions agreeing on the upper half-plane are in `H^p(ℂ₊)` together. -/
theorem memUpperHalfPlaneHardy_congr {G : ℂ → ℂ} (h : EqOn F G upperHalfPlaneSet) :
    MemUpperHalfPlaneHardy p F ↔ MemUpperHalfPlaneHardy p G :=
  ⟨fun hF ↦ hF.congr h, fun hG ↦ hG.congr h.symm⟩

/-- The Hardy norm of the zero function is zero. -/
@[simp]
theorem upperHalfPlaneHardyNorm_zero (p : ℝ≥0∞) : upperHalfPlaneHardyNorm p 0 = 0 :=
  le_antisymm (upperHalfPlaneHardyNorm_le_iff.2 fun _ _ ↦ by simp) bot_le

/-- The zero function is in `H^p(ℂ₊)`. -/
theorem memUpperHalfPlaneHardy_zero (p : ℝ≥0∞) : MemUpperHalfPlaneHardy p 0 :=
  ⟨differentiableOn_const 0, by simp⟩

/-- On every horizontal line `Im z = y > 0`, `∫ |F(x + iy)|^p dx ≤ ‖F‖_p^p`. -/
theorem lintegral_rpow_eNorm_le_upperHalfPlaneHardyNorm_rpow {p : ℝ} (hp : 0 < p) {y : ℝ}
    (hy : 0 < y) :
    ∫⁻ x : ℝ, ‖F (x + y * I)‖ₑ ^ p ≤ upperHalfPlaneHardyNorm (ENNReal.ofReal p) F ^ p := by
  have h := eLpNorm_le_upperHalfPlaneHardyNorm (F := F) (ENNReal.ofReal p) hy
  by_cases hm : AEStronglyMeasurable fun x : ℝ ↦ F (x + y * I)
  · rw [eLpNorm_eq_eLpNorm' (by simpa using hp) ENNReal.ofReal_ne_top hm,
      ENNReal.toReal_ofReal hp.le] at h
    rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp]
    exact ENNReal.rpow_le_rpow h hp.le
  · -- off the measurable functions, the `L^p` norm and hence the Hardy norm are infinite
    rw [eLpNorm_of_not_aestronglyMeasurable hm, top_le_iff] at h
    simp [h, ENNReal.top_rpow_of_pos hp]

/-! ### The point bound -/

/-- The point bound at a radius: for `0 < r < Im z`, `|F(z)|^p ≤ 2 ‖F‖_p^p / (π r)`. -/
private theorem rpow_norm_le_of_lt {p : ℝ} (hp : 0 < p)
    (hF : MemUpperHalfPlaneHardy (ENNReal.ofReal p) F) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hrz : r < z.im) :
    ‖F z‖ ^ p ≤
      2 * (upperHalfPlaneHardyNorm (ENNReal.ofReal p) F).toReal ^ p / (π * r) := by
  set H := upperHalfPlaneHardyNorm (ENNReal.ofReal p) F
  -- the closed disc lies in the half-plane, and the open disc in the strip `|Im w - Im z| < r`
  have hball : closedBall z r ⊆ upperHalfPlaneSet := fun w hw ↦ by
    have : |w.im - z.im| ≤ r := (abs_im_le_norm (w - z)).trans (by simpa [dist_eq_norm] using hw)
    rw [UpperHalfPlane.upperHalfPlaneSet, mem_ofPred_eq]
    linarith [abs_le.1 this]
  have hballS : ball z r ⊆ univ ×ℂ Ioo (z.im - r) (z.im + r) := fun w hw ↦ by
    have : |w.im - z.im| < r := (abs_im_le_norm (w - z)).trans_lt (by simpa [dist_eq_norm] using hw)
    exact ⟨trivial, by linarith [abs_lt.1 this], by linarith [abs_lt.1 this]⟩
  have han : AnalyticOnNhd ℂ F (closedBall z r) := fun w hw ↦
    hF.differentiableOn.analyticAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hball hw))
  -- Tonelli on the strip bounds the integral of `|F|^p` over the disc
  have hint : ∫ w in ball z r, ‖F w‖ ^ p ≤ 2 * r * H.toReal ^ p := by
    have hl : ∫⁻ w in ball z r, ‖F w‖ₑ ^ p ≤ ENNReal.ofReal (2 * r) * H ^ p := calc
      _ ≤ ∫⁻ w in univ ×ℂ Ioo (z.im - r) (z.im + r), ‖F w‖ₑ ^ p := lintegral_mono_set hballS
      _ ≤ ENNReal.ofReal (2 * r) * H ^ p := by
        refine (setLIntegral_reProdIm_le (C := H ^ p) fun y hy ↦ ?_).trans_eq ?_
        · rw [Measure.restrict_univ]
          exact lintegral_rpow_eNorm_le_upperHalfPlaneHardyNorm_rpow hp (by linarith [hy.1])
        · rw [Real.volume_Ioo]
          ring_nf
    have hfin : ENNReal.ofReal (2 * r) * H ^ p ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hp.le hF.upperHalfPlaneHardyNorm_lt_top.ne)
    have hm : AEStronglyMeasurable (fun w ↦ ‖F w‖ ^ p) (volume.restrict (ball z r)) :=
      ((han.continuousOn.mono ball_subset_closedBall).norm.rpow_const
        fun _ _ ↦ Or.inr hp.le).aestronglyMeasurable measurableSet_ball
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity) hm]
    calc _ = (∫⁻ w in ball z r, ‖F w‖ₑ ^ p).toReal := by
          simp_rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
      _ ≤ (ENNReal.ofReal (2 * r) * H ^ p).toReal := ENNReal.toReal_mono hfin hl
      _ = 2 * r * H.toReal ^ p := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity)]
  -- the sub-mean-value inequality for `|F|^p` on the disc
  have h := han.norm_rpow_le_setAverage_ball hr hp.le
  rw [setAverage_eq, smul_eq_mul, Complex.volume_real_ball z hr.le] at h
  calc ‖F z‖ ^ p ≤ (π * r ^ 2)⁻¹ * ∫ w in ball z r, ‖F w‖ ^ p := h
    _ ≤ (π * r ^ 2)⁻¹ * (2 * r * H.toReal ^ p) := by gcongr
    _ = 2 * H.toReal ^ p / (π * r) := by field_simp

/-- **The point bound in `H^p(ℂ₊)`.** For `0 < p < ∞`, `F ∈ H^p(ℂ₊)` and `z ∈ ℂ₊`,
`|F(z)|^p ≤ 2 ‖F‖_p^p / (π Im z)`. -/
theorem MemUpperHalfPlaneHardy.rpow_norm_le {p : ℝ} (hp : 0 < p)
    (hF : MemUpperHalfPlaneHardy (ENNReal.ofReal p) F) {z : ℂ} (hz : 0 < z.im) :
    ‖F z‖ ^ p ≤
      2 * (upperHalfPlaneHardyNorm (ENNReal.ofReal p) F).toReal ^ p / (π * z.im) := by
  set c := 2 * (upperHalfPlaneHardyNorm (ENNReal.ofReal p) F).toReal ^ p
  have hlim : Tendsto (fun r ↦ c / (π * r)) (𝓝[<] z.im) (𝓝 (c / (π * z.im))) :=
    ((continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (mul_pos Real.pi_pos hz).ne').tendsto).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hz] with r hr
  exact rpow_norm_le_of_lt hp hF hr.1 hr.2

/-- A positive vertical translate of a Hardy function is holomorphic on the closed upper
half-plane. -/
theorem MemUpperHalfPlaneHardy.differentiableOn_add_mul_I (hF : MemUpperHalfPlaneHardy p F) {s : ℝ}
    (hs : 0 < s) : DifferentiableOn ℂ (fun w ↦ F (w + s * I)) {w | 0 ≤ w.im} :=
  hF.differentiableOn.comp (differentiableOn_id.add_const _) fun w (hw : 0 ≤ w.im) ↦ by
    simpa [upperHalfPlaneSet] using add_pos_of_nonneg_of_pos hw hs

/-- A positive vertical translate of a Hardy function is bounded on the closed upper half-plane:
`|F(w + is)| ≤ (2 ‖F‖_p^p / (π s))^{1/p}` for `0 < p < ∞`. -/
theorem MemUpperHalfPlaneHardy.norm_add_mul_I_le (hF : MemUpperHalfPlaneHardy p F) (hp : 0 < p)
    (hp_top : p ≠ ∞) {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : 0 ≤ w.im) :
    ‖F (w + s * I)‖ ≤
      (2 * (upperHalfPlaneHardyNorm p F).toReal ^ p.toReal / (π * s)) ^ p.toReal⁻¹ := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
  have him : (w + s * I).im = w.im + s := by simp
  have hb := MemUpperHalfPlaneHardy.rpow_norm_le (p := p.toReal) hr
    (by rwa [ENNReal.ofReal_toReal hp_top]) (z := w + s * I) (by rw [him]; positivity)
  rw [ENNReal.ofReal_toReal hp_top, him] at hb
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hr,
    Real.rpow_inv_rpow (by positivity) hr.ne']
  refine hb.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  gcongr
  exact le_add_of_nonneg_left hw

/-! ### Checks -/

/-- **A nonzero constant is not in `H^p(ℂ₊)`** for `0 < p < ∞`: its `L^p` norm on every horizontal
line is infinite. -/
theorem not_memUpperHalfPlaneHardy_const {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {c : ℂ}
    (hc : c ≠ 0) : ¬ MemUpperHalfPlaneHardy p (fun _ ↦ c) := by
  rintro ⟨-, hlt⟩
  have h := eLpNorm_le_upperHalfPlaneHardyNorm (F := fun _ ↦ c) p one_pos
  rw [eLpNorm_const c hp0 (Measure.measure_univ_pos.1 (by simp)), Real.volume_univ,
    ENNReal.top_rpow_of_pos (by simpa using ENNReal.toReal_pos hp0 hp),
    ENNReal.mul_top (by simpa using hc)] at h
  exact (top_le_iff.1 h ▸ hlt).ne rfl

end TauCeti
