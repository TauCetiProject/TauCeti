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

* `TauCeti.mul_measure_le_inter_lt_of_aInfty`: on a measurable set `B` with `t * μ B < ν B < ∞`,
  the `(α, β)` `A_∞` condition with `β + c < 1` forces `α * μ B ≤ μ (B ∩ {c * t < w})`.
* `TauCeti.setLAverage_ball_le_of_subset_ball`: for a `D`-doubling measure `μ` and nested balls
  with `dist y x₀ + ρ ≤ R`, bounds `⨍⁻_{B(y, ρ)} w` by `D * (2 * R / ρ) ^ log₂ D * ⨍⁻_{B(x₀, R)} w`.
* `TauCeti.measure_ball_four_mul_le_of_stopping_ball`: for doubling `μ` (`D`) and
  `μ.withDensity w` (`Dw`), bounds `(μ.withDensity w) (4B)` by
  `Dw * D * α⁻¹ * t * μ (B ∩ {((1 - β) / 2) * t < w})`.

## References

* R. R. Coifman and C. Fefferman, Studia Math. **51** (1974), 241–250.
* F. W. Gehring, Acta Math. **130** (1973), 265–277 (Lemma 3).
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti

section LevelSet

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {w : X → ℝ≥0∞}

/-- On a measurable set `B` with `t * μ B < ν B < ∞` (where `ν = μ.withDensity w`), the `(α, β)`
`A_∞` condition with `β + c < 1` forces `α * μ B ≤ μ (B ∩ {c * t < w})`. -/
theorem mul_measure_le_inter_lt_of_aInfty {B : Set X} (hB : MeasurableSet B)
    {α β c t : ℝ≥0∞} (hβc_lt : β + c < 1)
    (hνB_fin : (μ.withDensity w) B ≠ ∞)
    (hνB_gt : t * μ B < (μ.withDensity w) B)
    (hαβ : ∀ E : Set X, MeasurableSet E → E ⊆ B →
      μ E ≤ α * μ B → (μ.withDensity w) E ≤ β * (μ.withDensity w) B) :
    α * μ B ≤ μ (B ∩ {z | c * t < w z}) := by
  set ν : Measure X := μ.withDensity w
  by_contra hlt; push Not at hlt
  have hle : ν B ≤ (β + c) * ν B := by
    conv_lhs => rw [withDensity_apply _ hB, ← iSup_lintegral_measurable_le_eq_lintegral]
    refine iSup₂_le fun g hg ↦ iSup_le fun hgw ↦ ?_
    have hE : MeasurableSet (B ∩ {z | c * t < g z}) :=
      hB.inter (measurableSet_lt measurable_const hg)
    have hsub : B ∩ {z | c * t < g z} ⊆ B ∩ {z | c * t < w z} :=
      fun z hz ↦ ⟨hz.1, hz.2.trans_le (hgw z)⟩
    have h1 : ∫⁻ z in B ∩ {z | c * t < g z}, g z ∂μ ≤ β * ν B := calc
      ∫⁻ z in B ∩ {z | c * t < g z}, g z ∂μ ≤ ∫⁻ z in B ∩ {z | c * t < g z}, w z ∂μ :=
        lintegral_mono hgw
      _ = ν (B ∩ {z | c * t < g z}) := (withDensity_apply _ hE).symm
      _ ≤ β * ν B := hαβ _ hE inter_subset_left ((measure_mono hsub).trans hlt.le)
    have h2 : ∫⁻ z in B ∩ {z | g z ≤ c * t}, g z ∂μ ≤ c * ν B := calc
      ∫⁻ z in B ∩ {z | g z ≤ c * t}, g z ∂μ ≤ ∫⁻ _ in B ∩ {z | g z ≤ c * t}, c * t ∂μ :=
        setLIntegral_mono_ae measurable_const.aemeasurable (.of_forall fun _ hz ↦ hz.2)
      _ = c * t * μ (B ∩ {z | g z ≤ c * t}) := setLIntegral_const _ _
      _ ≤ c * (t * μ B) := (mul_le_mul_right (measure_mono inter_subset_left) _).trans_eq (by ring)
      _ ≤ c * ν B := mul_le_mul_right hνB_gt.le c
    have hcov : B ⊆ (B ∩ {z | c * t < g z}) ∪ (B ∩ {z | g z ≤ c * t}) :=
      fun z hz ↦ (lt_or_ge (c * t) (g z)).imp (fun h ↦ ⟨hz, h⟩) (fun h ↦ ⟨hz, h⟩)
    calc ∫⁻ z in B, g z ∂μ
        ≤ ∫⁻ z in (B ∩ {z | c * t < g z}) ∪ (B ∩ {z | g z ≤ c * t}), g z ∂μ :=
          lintegral_mono_set hcov
      _ ≤ ∫⁻ z in B ∩ {z | c * t < g z}, g z ∂μ + ∫⁻ z in B ∩ {z | g z ≤ c * t}, g z ∂μ :=
          lintegral_union_le _ _ _
      _ ≤ (β + c) * ν B := by rw [add_mul]; exact add_le_add h1 h2
  exact lt_irrefl (ν B) <| calc
    ν B ≤ (β + c) * ν B := hle
    _ < 1 * ν B := ENNReal.mul_lt_mul_left (zero_le.trans_lt hνB_gt).ne' hνB_fin hβc_lt
    _ = ν B := one_mul _

end LevelSet

section Doubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
variable {μ : Measure X} {D Dw : ℝ≥0} {w : X → ℝ≥0∞}

/-- For a `D`-doubling measure `μ` and nested balls with `dist y x₀ + ρ ≤ R`, the average of `w`
over `B(y, ρ)` is at most `D * (2 * R / ρ) ^ log₂ D` times its average over `B(x₀, R)`. -/
theorem setLAverage_ball_le_of_subset_ball (hD : IsDoubling μ D) {x₀ y : X} {ρ R : ℝ}
    (hy : dist y x₀ + ρ ≤ R) :
    ⨍⁻ z in ball y ρ, w z ∂μ ≤
      ENNReal.ofReal (D * (2 * R / ρ) ^ Real.logb 2 D) * ⨍⁻ z in ball x₀ R, w z ∂μ := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [ball_eq_empty.2 hρ, Measure.restrict_empty, laverage_zero_measure]
    exact zero_le
  have hsub : ball y ρ ⊆ ball x₀ R := fun z hz ↦
    (dist_triangle z y x₀).trans_lt (by rw [mem_ball] at hz; linarith)
  have hsub' : ball x₀ R ⊆ ball y (2 * R) := fun z hz ↦
    (dist_triangle z x₀ y).trans_lt (by rw [mem_ball] at hz; rw [dist_comm x₀ y]; linarith)
  have hρR : ρ ≤ 2 * R := by have := dist_nonneg (x := y) (y := x₀); linarith
  have hratio := (measure_mono hsub').trans (hD.measure_ball_le_mul_div_rpow_logb_mul y hρ hρR)
  rcases eq_or_ne (μ (ball x₀ R)) ∞ with htop | hfin
  · have hμy : μ (ball y ρ) = ∞ := by_contra fun h ↦
      (by finiteness : _ ≠ ∞) (top_unique (htop ▸ hratio))
    rw [setLAverage_eq, hμy, ENNReal.div_top]
    exact zero_le
  · simpa only [ENNReal.rpow_one] using
      rpow_setLAverage_le_mul_rpow_setLAverage_of_subset (g := w) zero_le_one hsub hfin hratio

/-- Single stopping-ball estimate: for a `D`-doubling measure `μ`, a weight `w` with
`Dw`-doubling `ν = μ.withDensity w`, and a ball `B = B(y, ρ)` with `⨍⁻_B w > t ≥ ⨍⁻_{2B} w`,
the `(α, β)` `A_∞` bound yields `ν (4B) ≤ Dw * D * α⁻¹ * t * μ (B ∩ {((1 - β) / 2) * t < w})`
(including `α = 0`, where `0⁻¹ = ∞`). -/
theorem measure_ball_four_mul_le_of_stopping_ball [OpensMeasurableSpace X]
    (hD : IsDoubling μ D) {α β t : ℝ≥0∞} (hβ1 : β < 1)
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
  -- Translate the average bounds on `B` and `2B` into measure inequalities for `ν`.
  have hμB_ne : μ (ball y ρ) ≠ 0 ∧ μ (ball y ρ) ≠ ∞ :=
    ⟨fun h0 ↦ by
      rw [Measure.restrict_eq_zero.2 h0, laverage_zero_measure] at hgt
      exact hgt.not_ge zero_le,
     fun htop ↦ by
      rw [setLAverage_eq, htop, ENNReal.div_top] at hgt
      exact hgt.not_ge zero_le⟩
  have hμ2B_fin : μ (ball y (2 * ρ)) ≠ ∞ :=
    ((hD.measure_ball_two_mul_le y ρ).trans_lt (by have := hμB_ne.2; finiteness)).ne
  have hν2 : ν (ball y (2 * ρ)) ≤ t * μ (ball y (2 * ρ)) := by
    rw [withDensity_apply _ measurableSet_ball, ← measure_mul_setLAverage _ hμ2B_fin, mul_comm]
    exact mul_le_mul_left hle _
  have hνB_gt : t * μ (ball y ρ) < ν (ball y ρ) := by
    rw [withDensity_apply _ measurableSet_ball, ← measure_mul_setLAverage _ hμB_ne.2, mul_comm]
    exact ENNReal.mul_lt_mul_right hμB_ne.1 hμB_ne.2 hgt
  have hρ : 0 < ρ := not_le.1 fun h ↦ hμB_ne.1 (by rw [ball_eq_empty.2 h, measure_empty])
  have hνB_fin : ν (ball y ρ) ≠ ∞ := (((measure_mono (ball_subset_ball (by linarith))).trans
    hν2).trans_lt (ENNReal.mul_lt_top hgt.ne_top.lt_top hμ2B_fin.lt_top)).ne
  -- Apply the `A_∞` level-set bound and divide by `α` (handling `α = 0` and `α = ∞`).
  have hbig := mul_measure_le_inter_lt_of_aInfty measurableSet_ball hβc_lt hνB_fin hνB_gt hαβ
  have hμB_le : μ (ball y ρ) ≤ α⁻¹ * μ (ball y ρ ∩ {z | c * t < w z}) := by
    rcases eq_or_ne α 0 with rfl | hα0
    · have hpos : μ (ball y ρ ∩ {z | c * t < w z}) ≠ 0 := by
        intro h0
        refine hνB_gt.not_ge ?_
        rw [withDensity_apply _ measurableSet_ball, ← setLIntegral_const (ball y ρ) t]
        refine setLIntegral_mono_ae measurable_const.aemeasurable
          (measure_mono_null (fun z hz ↦ ?_) h0)
        simp only [mem_compl_iff, mem_ofPred_eq, not_imp, not_le] at hz
        exact ⟨hz.1, (mul_le_of_le_one_left' (le_add_self.trans hβc_lt.le)).trans_lt hz.2⟩
      rw [ENNReal.inv_zero, ENNReal.top_mul hpos]
      exact le_top
    rcases eq_or_ne α ∞ with rfl | hαfin
    · rw [ENNReal.top_mul hμB_ne.1] at hbig
      exact absurd (top_unique (hbig.trans (measure_mono inter_subset_left))) hμB_ne.2
    · rwa [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl hα0) (.inl hαfin), mul_comm]
  calc ν (ball y (4 * ρ)) ≤ (Dw : ℝ≥0∞) * ν (ball y (2 * ρ)) := by
        simpa [show (2 : ℝ) * (2 * ρ) = 4 * ρ by ring] using hDw.measure_ball_two_mul_le y (2 * ρ)
    _ ≤ (Dw : ℝ≥0∞) * (t * ((D : ℝ≥0∞) * (α⁻¹ * μ (ball y ρ ∩ {z | c * t < w z})))) := by
      gcongr; exact hν2.trans (by gcongr; exact (hD.measure_ball_two_mul_le y ρ).trans (by gcongr))
    _ = (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * t * μ (ball y ρ ∩ {z | c * t < w z}) := by ring

end Doubling

end TauCeti
