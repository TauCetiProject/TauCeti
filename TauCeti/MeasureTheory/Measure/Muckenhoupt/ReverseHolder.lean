/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Doubling
public import TauCeti.MeasureTheory.Integral.Average

/-!
# Stopping-ball estimates for the reverse Hölder inequality

Stopping-ball and `A_∞` level-set estimates for the reverse Hölder inequality on doubling spaces.

## Main results

* `TauCeti.setLAverage_ball_quarter_le`: for `D`-doubling `μ`, `s ≤ R`, and `t` above the
  doubling threshold on `B(x₀, R)`, every `B(y, (s - r) / 4)` (`y ∈ B(x₀, r)`) has average `≤ t`.
* `TauCeti.mul_measure_ball_le_inter_lt_of_aInfty`: on `B` with `t * μ B < ν B < ∞`, the
  `(α, β)` `A_∞` condition with `β + c < 1` forces `α * μ B ≤ μ (B ∩ {c * t < w})`.
* `TauCeti.measure_four_ball_le_of_stopping_ball`: for doubling `μ` (`D`) and `ν = μ.withDensity w`
  (`Dw`), bounds `ν (4B)` by `Dw * D * α⁻¹ * t * μ (B ∩ {((1 - β) / 2) * t < w})`.

## References

* R. R. Coifman and C. Fefferman, Studia Math. **51** (1974), 241–250.
* F. W. Gehring, Acta Math. **130** (1973), 265–277 (Lemma 3).
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
variable {μ : Measure X} {D Dw : ℝ≥0} {w : X → ℝ≥0∞}

/-- For a `D`-doubling measure `μ`, `s ≤ R`, and a height `t` above the doubling threshold on
`B(x₀, R)`, the average of `w` over `B(y, (s - r) / 4)` is at most `t` for every `y ∈ B(x₀, r)`. -/
theorem setLAverage_ball_quarter_le (hD : IsDoubling μ D) {x₀ y : X} {R r s : ℝ} (hsR : s ≤ R)
    {t : ℝ≥0∞} (ht_ge : ENNReal.ofReal (D * (8 * R / (s - r)) ^ Real.logb 2 D) *
      (⨍⁻ z in ball x₀ R, w z ∂μ) ≤ t) (hy : y ∈ ball x₀ r) :
    ⨍⁻ z in ball y ((s - r) / 4), w z ∂μ ≤ t := by
  rcases le_or_gt s r with hsr | hrs
  · simp [ball_eq_empty.2 (by linarith : (s - r) / 4 ≤ 0), laverage]
  let ρ₁ : ℝ := (s - r) / 4
  have hr0 : 0 < r := dist_nonneg.trans_lt (mem_ball.1 hy)
  have hρ₁ : 0 < ρ₁ := by dsimp only [ρ₁]; linarith
  have hsub : ball y ρ₁ ⊆ ball x₀ R := fun z hz ↦
    (dist_triangle z y x₀).trans_lt (by rw [mem_ball] at hz hy; dsimp only [ρ₁] at hz; linarith)
  have hsub' : ball x₀ R ⊆ ball y (2 * R) := fun z hz ↦
    (dist_triangle z x₀ y).trans_lt (by rw [mem_ball] at hz hy; rw [dist_comm x₀ y]; linarith)
  have hratio := (measure_mono hsub').trans
    (hD.measure_ball_le_mul_div_rpow_logb_mul y hρ₁ (by dsimp only [ρ₁]; linarith))
  rw [show 2 * R / ρ₁ = 8 * R / (s - r) by dsimp only [ρ₁]; field_simp; ring] at hratio
  rcases eq_or_ne (μ (ball x₀ R)) ∞ with htop | hfin
  · simp [ρ₁, laverage, by_contra fun h ↦
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h) (top_unique (htop ▸ hratio))]
  · simpa only [ENNReal.rpow_one] using (rpow_setLAverage_le_mul_rpow_setLAverage_of_subset
      (g := w) zero_le_one hsub hfin hratio).trans (by simpa only [ENNReal.rpow_one] using ht_ge)

/-- On a ball `B(y, ρ)` with `t * μ B < ν B < ∞` (where `ν = μ.withDensity w` for an
a.e.-measurable weight `w`), the `(α, β)` `A_∞` condition with `β + c < 1` forces
`α * μ B ≤ μ (B ∩ {c * t < w})`. -/
theorem mul_measure_ball_le_inter_lt_of_aInfty [OpensMeasurableSpace X] (hw : AEMeasurable w μ)
    {α β c t : ℝ≥0∞} (hβc_lt : β + c < 1) {y : X} {ρ : ℝ}
    (hνB_fin : (μ.withDensity w) (ball y ρ) ≠ ∞)
    (hνB_gt : t * μ (ball y ρ) < (μ.withDensity w) (ball y ρ))
    (hαβ : ∀ E : Set X, MeasurableSet E → E ⊆ ball y ρ →
      μ E ≤ α * μ (ball y ρ) → (μ.withDensity w) E ≤ β * (μ.withDensity w) (ball y ρ)) :
    α * μ (ball y ρ) ≤ μ (ball y ρ ∩ {z | c * t < w z}) := by
  set w' : X → ℝ≥0∞ := hw.mk w
  have hμ_eq : μ (ball y ρ ∩ {z | c * t < w z}) = μ (ball y ρ ∩ {z | c * t < w' z}) :=
    measure_congr (hw.ae_eq_mk.mono fun _ h ↦ by simp only [mem_inter_iff, mem_ofPred_eq, h, w'])
  rw [hμ_eq]; rw [withDensity_congr_ae hw.ae_eq_mk] at hνB_fin hνB_gt hαβ
  set ν : Measure X := μ.withDensity w'
  by_contra hlt; push Not at hlt
  have h1 := hαβ _ (measurableSet_ball.inter (measurableSet_lt measurable_const hw.measurable_mk))
    inter_subset_left hlt.le
  have h2 : ν (ball y ρ ∩ {z | w' z ≤ c * t}) ≤ c * ν (ball y ρ) := calc
    ν (ball y ρ ∩ {z | w' z ≤ c * t}) = ∫⁻ z in ball y ρ ∩ {z | w' z ≤ c * t}, w' z ∂μ :=
      withDensity_apply _ (measurableSet_ball.inter
        (measurableSet_le hw.measurable_mk measurable_const))
    _ ≤ ∫⁻ _ in ball y ρ ∩ {z | w' z ≤ c * t}, c * t ∂μ :=
      setLIntegral_mono_ae measurable_const.aemeasurable (.of_forall fun _ hz ↦ hz.2)
    _ = c * t * μ (ball y ρ ∩ {z | w' z ≤ c * t}) := by rw [setLIntegral_const]
    _ ≤ c * (t * μ (ball y ρ)) :=
      (mul_le_mul_right (measure_mono inter_subset_left) _).trans_eq (by ring)
    _ ≤ c * ν (ball y ρ) := mul_le_mul_right hνB_gt.le c
  have hcov : ball y ρ ⊆ (ball y ρ ∩ {z | c * t < w' z}) ∪ (ball y ρ ∩ {z | w' z ≤ c * t}) :=
    fun z hz ↦ (lt_or_ge (c * t) (w' z)).imp (fun h ↦ ⟨hz, h⟩) (fun h ↦ ⟨hz, h⟩)
  exact lt_irrefl (ν (ball y ρ)) <| calc
    ν (ball y ρ) ≤ ν (ball y ρ ∩ {z | c * t < w' z}) + ν (ball y ρ ∩ {z | w' z ≤ c * t}) :=
      (measure_mono hcov).trans (measure_union_le _ _)
    _ ≤ (β + c) * ν (ball y ρ) := by rw [add_mul]; exact add_le_add h1 h2
    _ < 1 * ν (ball y ρ) := ENNReal.mul_lt_mul_left (zero_le.trans_lt hνB_gt).ne' hνB_fin hβc_lt
    _ = ν (ball y ρ) := one_mul _

/-- Single stopping-ball estimate: for a `D`-doubling measure `μ`, an a.e.-measurable weight `w`
with `Dw`-doubling `ν = μ.withDensity w`, and a ball `B = B(y, ρ)` with `⨍⁻_B w > t ≥ ⨍⁻_{2B} w`,
the `(α, β)` `A_∞` bound yields `ν (4B) ≤ Dw * D * α⁻¹ * t * μ (B ∩ {((1 - β) / 2) * t < w})`. -/
theorem measure_four_ball_le_of_stopping_ball [OpensMeasurableSpace X]
    (hD : IsDoubling μ D) (hw : AEMeasurable w μ) {α β t : ℝ≥0∞} (hβ1 : β < 1)
    (hDw : IsDoubling (μ.withDensity w) Dw) {y : X} {ρ : ℝ}
    (hαβ : ∀ E : Set X, MeasurableSet E → E ⊆ ball y ρ →
      μ E ≤ α * μ (ball y ρ) → (μ.withDensity w) E ≤ β * (μ.withDensity w) (ball y ρ))
    (hgt : t < ⨍⁻ z in ball y ρ, w z ∂μ) (hle : ⨍⁻ z in ball y (2 * ρ), w z ∂μ ≤ t) :
    (μ.withDensity w) (ball y (4 * ρ)) ≤
      (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * t * μ (ball y ρ ∩ {z | ((1 - β) / 2) * t < w z}) := by
  set ν : Measure X := μ.withDensity w; set c : ℝ≥0∞ := (1 - β) / 2
  have hβc_lt : β + c < 1 := (ENNReal.add_lt_add_left (hβ1.trans ENNReal.one_lt_top).ne
    (ENNReal.half_lt_self (tsub_pos_of_lt hβ1).ne'
      (tsub_le_self.trans_lt ENNReal.one_lt_top).ne)).trans_eq (add_tsub_cancel_of_le hβ1.le)
  have hμB_ne : μ (ball y ρ) ≠ 0 ∧ μ (ball y ρ) ≠ ∞ :=
    ⟨fun h0 ↦ by simp [laverage, Measure.restrict_eq_zero.2 h0] at hgt,
     fun htop ↦ by simp [laverage, htop] at hgt⟩
  have hμ2B_fin : μ (ball y (2 * ρ)) ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hμB_ne.2) (hD.measure_ball_two_mul_le y ρ)
  have hν2 : ν (ball y (2 * ρ)) ≤ t * μ (ball y (2 * ρ)) := by
    rw [withDensity_apply _ measurableSet_ball, ← measure_mul_setLAverage _ hμ2B_fin, mul_comm]
    exact mul_le_mul_left hle _
  have hνB_gt : t * μ (ball y ρ) < ν (ball y ρ) := by
    rw [withDensity_apply _ measurableSet_ball, ← measure_mul_setLAverage _ hμB_ne.2, mul_comm]
    exact ENNReal.mul_lt_mul_right hμB_ne.1 hμB_ne.2 hgt
  have hρ : 0 < ρ := not_le.1 fun h ↦ hμB_ne.1 (by rw [ball_eq_empty.2 h, measure_empty])
  have hνB_fin : ν (ball y ρ) ≠ ∞ := (((measure_mono (ball_subset_ball (by linarith))).trans
    hν2).trans_lt (ENNReal.mul_lt_top hgt.ne_top.lt_top hμ2B_fin.lt_top)).ne
  have hbig := mul_measure_ball_le_inter_lt_of_aInfty hw hβc_lt hνB_fin hνB_gt hαβ
  have hμB_le : μ (ball y ρ) ≤ α⁻¹ * μ (ball y ρ ∩ {z | c * t < w z}) := by
    rcases eq_or_ne α 0 with rfl | hα0
    · refine ENNReal.inv_zero ▸ (ENNReal.top_mul fun h0 ↦ hνB_gt.not_ge ?_).symm ▸ le_top
      rw [withDensity_apply _ measurableSet_ball, ← setLIntegral_const (ball y ρ) t]
      refine setLIntegral_mono_ae measurable_const.aemeasurable
        (measure_mono_null (fun z hz ↦ ?_) h0)
      simp only [mem_compl_iff, mem_ofPred_eq, not_imp, not_le] at hz
      exact ⟨hz.1, (mul_le_of_le_one_left' (le_add_self.trans hβc_lt.le)).trans_lt hz.2⟩
    rcases eq_or_ne α ∞ with rfl | hαfin
    · rw [ENNReal.top_mul hμB_ne.1] at hbig
      exact absurd (top_unique (hbig.trans (measure_mono inter_subset_left))) hμB_ne.2
    · rwa [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl hα0) (.inl hαfin), mul_comm]
  calc ν (ball y (4 * ρ)) ≤ (Dw : ℝ≥0∞) * ν (ball y (2 * ρ)) := by
        simpa [show (2 : ℝ) * (2 * ρ) = 4 * ρ by ring] using hDw.measure_ball_two_mul_le y (2 * ρ)
    _ ≤ (Dw : ℝ≥0∞) * (t * ((D : ℝ≥0∞) * (α⁻¹ * μ (ball y ρ ∩ {z | c * t < w z})))) := by
      gcongr; exact hν2.trans (by gcongr; exact (hD.measure_ball_two_mul_le y ρ).trans (by gcongr))
    _ = (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * t * μ (ball y ρ ∩ {z | c * t < w z}) := by ring

end TauCeti
