/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.MeasureTheory.Measure.Muckenhoupt.Basic
import TauCeti.Analysis.SpecificLimits.Absorption
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Covering.Vitali
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.InfiniteEndpoint

/-!
# Reverse Hölder inequality and Muckenhoupt's theorem

This file proves the reverse Hölder inequality, the self-improvement (openness) property
`A_p ⊆ A_q` for some `1 < q < p`, and **Muckenhoupt's theorem** characterizing the weighted
strong-type `(p, p)` boundedness of the uncentred Hardy–Littlewood maximal operator on a
metric space `(X, μ)` with a doubling measure `μ`.

## Main results

* `TauCeti.IsMuckenhouptAp.exists_aInfty_measure_le`: every `A_p` weight satisfies the
  small-measure `A_∞` condition: there exist `α, β ∈ (0, 1)` such that whenever `E ⊆ B(y, r)`
  is measurable and `μ(E) ≤ α μ(B(y, r))`, we have
  `(μ.withDensity w)(E) ≤ β (μ.withDensity w)(B(y, r))`.
* `TauCeti.exists_reverseHolder_of_aInfty`: any measurable weight `w` whose weighted measure
  `μ.withDensity w` is doubling and satisfies the small-measure `A_∞` condition satisfies a
  **reverse Hölder inequality** with an explicit exponent `1 + ε > 1` and constant `C < ∞`
  depending only on `(D, Dw, α, β)`: for every ball `B(x₀, R)` with `R > 0`,
  `(⨍⁻_{B(x₀, R)} w ^ (1 + ε) ∂μ) ^ (1 / (1 + ε)) ≤ C * ⨍⁻_{B(x₀, R)} w ∂μ`.
* `TauCeti.IsMuckenhouptAp.exists_reverseHolder`: every `A_p` weight satisfies a reverse Hölder
  inequality.
* `TauCeti.IsMuckenhouptAp.exists_lt_isMuckenhouptAp`: **openness (self-improvement)** of `A_p`:
  if `w ∈ A_p` (`1 < p`), there exists `1 < q < p` such that `w ∈ A_q`.
* `TauCeti.IsMuckenhouptAp.exists_lintegral_rpow_uncenteredMaximalFunction_le`:
  **Muckenhoupt's theorem (sufficiency)**: if `w ∈ A_p` (`1 < p`), then the uncentred maximal
  operator `uncenteredMaximalFunction μ` is strong-type `(p, p)` with respect to
  `μ.withDensity w`.
* `TauCeti.muckenhouptApConst_le_of_strongType`: **Muckenhoupt's theorem (necessity)**:
  if `uncenteredMaximalFunction μ` is strong-type `(p, p)` with constant `C` for
  `μ.withDensity w`, then `[w]_{A_p} ≤ C`.

## Proof overview

The reverse Hölder inequality is proved directly on spaces of homogeneous type without dyadic
cubes, following the stopping-ball Vitali, truncated layer-cake, and absorption scheme:

1. For `0 < r < s ≤ R` and a height `t` above a threshold
   `t₀ ~ ((R / (s - r)) ^ log₂ D) ⨍_{B(x₀, R)} w`, Lebesgue differentiation along balls
   (`IsUnifLocDoublingMeasure.ae_tendsto_setLAverage_ball`) produces at a.e.
   `y ∈ B(x₀, r) ∩ {w > t}` a largest dyadic radius `ρ = (s - r) / (4 · 2ⁿ)` with
   `⨍_{B(y, ρ)} w > t ≥ ⨍_{B(y, 2ρ)} w`.
2. Extracting a Vitali 4-covering subfamily
   (`Vitali.exists_disjoint_subfamily_covering_enlargement`)
   and applying the `(α, β)` condition on each stopping ball gives the level-set inequality
   `ν(B(x₀, r) ∩ {w > t}) ≤ A · t · μ(B(x₀, s) ∩ {w > c t})`.
3. Integrating against `ε t ^ (ε - 1)` on `(0, k)` via `Measure.lintegral_min_rpow_eq` produces
   an absorption inequality on `r < s ≤ R` for `φ(r) = ∫_{B(x₀, r)} w · min(w, k) ^ ε ∂μ`.
4. For `ε > 0` small enough that the coefficient on `φ(s)` is `≤ 1 / 2`, the absorption lemma
   (`TauCeti.exists_le_mul_mul_rpow_add_of_le_mul_add`) eliminates `φ(s)`, monotone convergence
   (`Measure.tendsto_lintegral_mul_min_rpow`) sends `k → ∞`, and doubling passes from `R / 2`
   to `R`.

## References

* B. Muckenhoupt, *Weighted norm inequalities for the Hardy maximal function*,
  Trans. Amer. Math. Soc. **165** (1972), 207–226.
* R. R. Coifman and C. Fefferman, *Weighted norm inequalities for maximal functions and
  singular integrals*, Studia Math. **51** (1974), 241–250.
* J. Duoandikoetxea, *Fourier Analysis*, Grad. Stud. Math. **29**, AMS (2001), Chapter 7.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

section AInftyFromAp

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} {D : ℝ≥0} {w : X → ℝ≥0∞}

omit [MetricSpace X] [BorelSpace X] in
private lemma complement_measure_ge_of_le_half {m : Measure X} {B E : Set X}
    (hBm : MeasurableSet B) (hEm : MeasurableSet E) (hEB : E ⊆ B) (hBfin : m B ≠ ∞)
    (hmE : m E ≤ (2 : ℝ≥0∞)⁻¹ * m B) :
    (2 : ℝ≥0∞)⁻¹ * m B ≤ m (B \ E) := by
  have hadd : m E + m (B \ E) = m B := by
    rw [← measure_union disjoint_sdiff_self_right (hBm.diff hEm), union_sdiff_cancel hEB]
  have hhalf : (2 : ℝ≥0∞)⁻¹ * m B + (2 : ℝ≥0∞)⁻¹ * m B = m B := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  by_contra hlt
  push Not at hlt
  have hsum : m E + m (B \ E) < m B := by
    rw [← hhalf]
    exact ENNReal.add_lt_add_of_le_of_lt
      (ne_top_of_le_ne_top hBfin (measure_mono hEB)) hmE hlt
  exact hsum.ne hadd

omit [MetricSpace X] [BorelSpace X] in
private lemma measure_le_one_sub_of_sdiff_ge {m : Measure X} {B E : Set X} {c : ℝ≥0∞}
    (hBm : MeasurableSet B) (hEm : MeasurableSet E) (hEB : E ⊆ B) (hBfin : m B ≠ ∞)
    (hc1 : c ≤ 1) (hcompl : c * m B ≤ m (B \ E)) :
    m E ≤ (1 - c) * m B := by
  have hadd : m E + m (B \ E) = m B := by
    rw [← measure_union disjoint_sdiff_self_right (hBm.diff hEm), union_sdiff_cancel hEB]
  have hsub : (1 - c) * m B + c * m B = m B := by
    rw [← add_mul, tsub_add_cancel_of_le hc1, one_mul]
  have hle : m E + c * m B ≤ (1 - c) * m B + c * m B :=
    calc m E + c * m B ≤ m E + m (B \ E) := add_le_add_right hcompl _
      _ = m B := hadd
      _ = _ := hsub.symm
  exact ENNReal.le_of_add_le_add_right
    (ENNReal.mul_ne_top (hc1.trans_lt ENNReal.one_lt_top).ne hBfin) hle

/-- Every `A_p` weight (`1 < p`) satisfies the small-measure `A_∞` condition: if `E ⊆ B(y, r)`
is measurable and `μ(E) ≤ (1 / 2) μ(B(y, r))`, then
`(μ.withDensity w)(E) ≤ β * (μ.withDensity w)(B(y, r))` with
`β = 1 - (2 ^ p * max [w]_{A_p} 1)⁻¹ < 1`. -/
theorem IsMuckenhouptAp.exists_aInfty_measure_le [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) {p : ℝ} (hw : IsMuckenhouptAp μ p w) :
    ∃ (α β : ℝ≥0∞), 0 < α ∧ α < 1 ∧ β < 1 ∧
      ∀ (y : X) (r : ℝ) (E : Set X), MeasurableSet E → E ⊆ ball y r →
        μ E ≤ α * μ (ball y r) →
        (μ.withDensity w) E ≤ β * (μ.withDensity w) (ball y r) := by
  have hp0 : 0 < p := one_pos.trans hw.one_lt
  set K : ℝ≥0∞ := (2 : ℝ≥0∞) ^ p * max (muckenhouptApConst μ p w) 1
  have hKfin : K ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp))
    (max_lt hw.const_lt_top ENNReal.one_lt_top).ne
  have hKinv_lt : K⁻¹ < 1 := ENNReal.inv_lt_one.2 <|
    (ENNReal.one_lt_rpow (by norm_num) hp0).trans_le
      (le_mul_of_one_le_right zero_le (le_max_right _ _))
  refine ⟨(2 : ℝ≥0∞)⁻¹, 1 - K⁻¹, by simp, ENNReal.inv_lt_one.2 (by norm_num),
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.inv_ne_zero.2 hKfin),
    fun y r E hEm hEB hμE ↦ ?_⟩
  rcases le_or_gt r 0 with hr | hr
  · simp [subset_empty_iff.1 (hEB.trans (ball_eq_empty.2 hr).subset), ball_eq_empty.2 hr]
  have hfin : μ (ball y r) ≠ ∞ := hD.measure_ball_ne_top y r
  have hpos : μ (ball y r) ≠ 0 := (measure_ball_pos μ y hr).ne'
  have hwBfin : (μ.withDensity w) (ball y r) ≠ ∞ := hw.withDensity_ball_ne_top y hr hpos hfin
  have hrat : (2 : ℝ≥0∞)⁻¹ ≤ μ (ball y r \ E) / μ (ball y r) :=
    (ENNReal.le_div_iff_mul_le (.inl hpos) (.inl hfin)).2
      (complement_measure_ge_of_le_half measurableSet_ball hEm hEB hfin hμE)
  have hAp := hw.measure_mul_div_rpow_le y hr hfin (measurableSet_ball.diff hEm) sdiff_subset
  have hcompl_w : K⁻¹ * (μ.withDensity w) (ball y r) ≤ (μ.withDensity w) (ball y r \ E) := by
    have h1 : (μ.withDensity w) (ball y r) * ((2 : ℝ≥0∞) ^ p)⁻¹ ≤
        max (muckenhouptApConst μ p w) 1 * (μ.withDensity w) (ball y r \ E) := by
      calc (μ.withDensity w) (ball y r) * ((2 : ℝ≥0∞) ^ p)⁻¹
          = (μ.withDensity w) (ball y r) * ((2 : ℝ≥0∞)⁻¹) ^ p := by rw [ENNReal.inv_rpow]
        _ ≤ (μ.withDensity w) (ball y r) * (μ (ball y r \ E) / μ (ball y r)) ^ p := by gcongr
        _ ≤ muckenhouptApConst μ p w * (μ.withDensity w) (ball y r \ E) := hAp
        _ ≤ max (muckenhouptApConst μ p w) 1 * (μ.withDensity w) (ball y r \ E) := by
            gcongr; exact le_max_left _ _
    have hKinv : K⁻¹ = ((2 : ℝ≥0∞) ^ p)⁻¹ * (max (muckenhouptApConst μ p w) 1)⁻¹ :=
      ENNReal.mul_inv (.inl (ENNReal.rpow_pos_of_nonneg (by norm_num) hp0.le).ne')
        (.inl (ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp)))
    rw [hKinv, mul_comm _ ((μ.withDensity w) (ball y r)), ← mul_assoc,
      ENNReal.mul_inv_le_iff (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne'
        (max_lt hw.const_lt_top ENNReal.one_lt_top).ne]
    simpa only [mul_comm] using h1
  -- Subtract the lower bound on `B \ E` from the total weighted measure of `B`.
  exact measure_le_one_sub_of_sdiff_ge measurableSet_ball hEm hEB hwBfin hKinv_lt.le hcompl_w

end AInftyFromAp

section ReverseHolder

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} {D Dw : ℝ≥0} {w : X → ℝ≥0∞}

omit [BorelSpace X] in
private lemma isLocallyFiniteMeasure_of_isDoubling_ball_ne_top
    {ν : Measure X} (hDν : IsDoubling ν Dw) {x₀ : X} {R : ℝ} (hR : 0 < R)
    (hfin : ν (ball x₀ R) ≠ ∞) : IsLocallyFiniteMeasure ν := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((dist x x₀ + 1) / R)
  refine ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩
  have hsub : ball x 1 ⊆ ball x₀ ((2 : ℝ) ^ k * R) := fun z hz ↦ by
    rw [mem_ball] at hz ⊢
    have h1 : dist x x₀ + 1 < (k : ℝ) * R := (div_lt_iff₀ hR).1 hk
    have h2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
    calc dist z x₀ ≤ dist z x + dist x x₀ := dist_triangle z x x₀
      _ < 1 + dist x x₀ := by linarith
      _ < (k : ℝ) * R := by linarith
      _ ≤ (2 : ℝ) ^ k * R := by gcongr
  exact (measure_mono hsub).trans_lt ((hDν.measure_ball_two_pow_mul_le x₀ R k).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hfin.lt_top))

omit [MetricSpace X] [BorelSpace X] in
private lemma setLAverage_mul_measure_eq {s : Set X} (hpos : μ s ≠ 0) (hfin : μ s ≠ ∞) :
    (⨍⁻ z in s, w z ∂μ) * μ s = ∫⁻ z in s, w z ∂μ := by
  rw [setLAverage_eq, ENNReal.div_mul_cancel hpos hfin]

omit [BorelSpace X] in
/-- Quantitative doubling ratio for nested balls: if `y ∈ B(x₀, R)` and `0 < ρ ≤ R`, then
`μ(B(x₀, R)) ≤ max D 2 * (2 * R / ρ) ^ log₂(max D 2) * μ(B(y, ρ))`. -/
private lemma measure_ball_le_rpow_mul_of_mem_ball (hD : IsDoubling μ D)
    {x₀ y : X} {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) (hy : y ∈ ball x₀ R) :
    μ (ball x₀ R) ≤
      ENNReal.ofReal (max (D : ℝ) 2 * (2 * R / ρ) ^ Real.logb 2 (max (D : ℝ) 2)) *
        μ (ball y ρ) := by
  have hR : 0 < R := hρ.trans_le hρR
  set C : ℝ := max (D : ℝ) 2
  have hC2 : 2 ≤ C := le_max_right _ _
  have hC1 : 1 < C := by linarith
  have hDC : (D : ℝ) ≤ C := le_max_left _ _
  have hq : 2 ≤ 2 * R / ρ := by rw [le_div_iff₀ hρ]; linarith
  -- Iterate the doubling bound `k = ⌈log₂(2R / ρ)⌉` times around `y`.
  set k : ℕ := Nat.ceil (Real.logb 2 (2 * R / ρ))
  have hk_ge : Real.logb 2 (2 * R / ρ) ≤ k := Nat.le_ceil _
  have h2R_le : 2 * R ≤ (2 : ℝ) ^ k * ρ := by
    have h1 : 2 * R / ρ ≤ (2 : ℝ) ^ k := by
      calc 2 * R / ρ = (2 : ℝ) ^ Real.logb 2 (2 * R / ρ) :=
            (Real.rpow_logb zero_lt_two (by norm_num) (by positivity)).symm
        _ ≤ (2 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_ge
        _ = (2 : ℝ) ^ k := Real.rpow_natCast 2 k
    exact (div_le_iff₀ hρ).1 h1
  have hsub : ball x₀ R ⊆ ball y ((2 : ℝ) ^ k * ρ) := fun z hz ↦ by
    rw [mem_ball] at hz hy ⊢
    calc dist z y ≤ dist z x₀ + dist x₀ y := dist_triangle z x₀ y
      _ = dist z x₀ + dist y x₀ := by rw [dist_comm x₀ y]
      _ < R + R := add_lt_add hz hy
      _ ≤ (2 : ℝ) ^ k * ρ := by linarith
  have hlog_nonneg : 0 ≤ Real.logb 2 (2 * R / ρ) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hk_lt : (k : ℝ) < Real.logb 2 (2 * R / ρ) + 1 := Nat.ceil_lt_add_one hlog_nonneg
  have hDk_le : (D : ℝ≥0∞) ^ k ≤ ENNReal.ofReal (C * (2 * R / ρ) ^ Real.logb 2 C) := by
    have hreal : (D : ℝ) ^ k ≤ C * (2 * R / ρ) ^ Real.logb 2 C := by
      calc (D : ℝ) ^ k ≤ C ^ k := pow_le_pow_left₀ D.coe_nonneg hDC k
        _ = C ^ (k : ℝ) := (Real.rpow_natCast C k).symm
        _ ≤ C ^ (Real.logb 2 (2 * R / ρ) + 1) :=
            Real.rpow_le_rpow_of_exponent_le hC1.le hk_lt.le
        _ = C * C ^ Real.logb 2 (2 * R / ρ) := by
            rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm]
        _ = C * (2 * R / ρ) ^ Real.logb 2 C := by
            congr 1
            have hCpos : 0 < C := by linarith
            have hqpos : 0 < 2 * R / ρ := by positivity
            rw [Real.rpow_def_of_pos hCpos, Real.rpow_def_of_pos hqpos, Real.logb, Real.logb]
            congr 1; ring
    have hcoe : ((D : ℝ≥0∞) ^ k) = ENNReal.ofReal ((D : ℝ) ^ k) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow D.coe_nonneg]
    rw [hcoe]
    exact ENNReal.ofReal_le_ofReal hreal
  calc μ (ball x₀ R) ≤ μ (ball y ((2 : ℝ) ^ k * ρ)) := measure_mono hsub
    _ ≤ (D : ℝ≥0∞) ^ k * μ (ball y ρ) := hD.measure_ball_two_pow_mul_le y ρ k
    _ ≤ ENNReal.ofReal (C * (2 * R / ρ) ^ Real.logb 2 C) * μ (ball y ρ) := by gcongr

omit [BorelSpace X] in
private lemma setLAverage_ball_quarter_le [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D)
    {x₀ y : X} {R r s : ℝ} (hr0 : 0 < r) (hrs : r < s) (hsR : s ≤ R) {t : ℝ≥0∞}
    (ht_ge : ENNReal.ofReal
      (max (D : ℝ) 2 * (8 * R / (s - r)) ^ Real.logb 2 (max (D : ℝ) 2)) *
      (⨍⁻ z in ball x₀ R, w z ∂μ) ≤ t)
    (hy : y ∈ ball x₀ r) :
    ⨍⁻ z in ball y ((s - r) / 4), w z ∂μ ≤ t := by
  let ρ₁ : ℝ := (s - r) / 4
  have hρ₁ : 0 < ρ₁ := by dsimp only [ρ₁]; linarith
  have hR_pos : 0 < R := by linarith
  have hyR : y ∈ ball x₀ R := ball_subset_ball (hrs.le.trans hsR) hy
  have hsub : ball y ρ₁ ⊆ ball x₀ R := fun z hz ↦ by
    rw [mem_ball] at hz hy ⊢
    calc dist z x₀ ≤ dist z y + dist y x₀ := dist_triangle z y x₀
      _ < ρ₁ + r := add_lt_add hz hy
      _ ≤ R := by dsimp only [ρ₁]; linarith
  have hratio := measure_ball_le_rpow_mul_of_mem_ball hD hρ₁ (by dsimp only [ρ₁]; linarith) hyR
  have hratio_eq : 2 * R / ρ₁ = 8 * R / (s - r) := by dsimp only [ρ₁]; field_simp; ring
  rw [hratio_eq] at hratio
  have hB_pos : μ (ball y ρ₁) ≠ 0 := (measure_ball_pos μ y hρ₁).ne'
  have hB_fin : μ (ball y ρ₁) ≠ ∞ := hD.measure_ball_ne_top y ρ₁
  have hR_mpos : μ (ball x₀ R) ≠ 0 := (measure_ball_pos μ x₀ hR_pos).ne'
  have hR_mfin : μ (ball x₀ R) ≠ ∞ := hD.measure_ball_ne_top x₀ R
  calc ⨍⁻ z in ball y ρ₁, w z ∂μ
      = (∫⁻ z in ball y ρ₁, w z ∂μ) / μ (ball y ρ₁) := setLAverage_eq _ _ _
    _ ≤ (∫⁻ z in ball x₀ R, w z ∂μ) / μ (ball y ρ₁) :=
        ENNReal.div_le_div_right (lintegral_mono_set hsub) _
    _ = ((⨍⁻ z in ball x₀ R, w z ∂μ) * μ (ball x₀ R)) / μ (ball y ρ₁) := by
        rw [setLAverage_mul_measure_eq hR_mpos hR_mfin]
    _ ≤ ((⨍⁻ z in ball x₀ R, w z ∂μ) *
          (ENNReal.ofReal (max (D : ℝ) 2 * (8 * R / (s - r)) ^ Real.logb 2 (max (D : ℝ) 2)) *
            μ (ball y ρ₁))) / μ (ball y ρ₁) := by gcongr
    _ = ENNReal.ofReal (max (D : ℝ) 2 * (8 * R / (s - r)) ^ Real.logb 2 (max (D : ℝ) 2)) *
          (⨍⁻ z in ball x₀ R, w z ∂μ) := by
        rw [← mul_assoc, mul_comm (⨍⁻ z in ball x₀ R, w z ∂μ),
          ENNReal.mul_div_cancel_right hB_pos hB_fin]
    _ ≤ t := ht_ge

/-- **Stopping-ball existence:** for a height `t` above the doubling threshold on `B(x₀, R)`,
almost every `y ∈ B(x₀, r) ∩ {w > t}` is the centre of a dyadic stopping ball
`B(y, ρ₁ / 2 ^ n)` with `1 ≤ n`, average `> t`, and doubled average `≤ t`. -/
private lemma exists_stopping_ball_ae [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) (hw : Measurable w) {x₀ : X} {R r s : ℝ}
    (hr0 : 0 < r) (hrs : r < s) (hsR : s ≤ R) {t : ℝ≥0∞}
    (ht_ge : ENNReal.ofReal
      (max (D : ℝ) 2 * (8 * R / (s - r)) ^ Real.logb 2 (max (D : ℝ) 2)) *
      (⨍⁻ z in ball x₀ R, w z ∂μ) ≤ t)
    (hDw : IsDoubling (μ.withDensity w) Dw) (hνR_fin : (μ.withDensity w) (ball x₀ R) ≠ ∞) :
    ∀ᵐ y ∂μ, y ∈ ball x₀ r ∩ {z | t < w z} →
      ∃ n : ℕ, 1 ≤ n ∧
        t < ⨍⁻ z in ball y (((s - r) / 4) / 2 ^ n), w z ∂μ ∧
        ⨍⁻ z in ball y (2 * (((s - r) / 4) / 2 ^ n)), w z ∂μ ≤ t := by
  have : IsUnifLocDoublingMeasure μ := isUnifLocDoublingMeasure_of_isDoubling hD
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have : IsLocallyFiniteMeasure (μ.withDensity w) :=
    isLocallyFiniteMeasure_of_isDoubling_ball_ne_top hDw (by linarith) hνR_fin
  let ρ₁ : ℝ := (s - r) / 4
  -- At the top dyadic scale `ρ₁ = (s - r) / 4`, every ball average is `≤ t`.
  have havg_ρ₁ : ∀ y ∈ ball x₀ r, ⨍⁻ z in ball y ρ₁, w z ∂μ ≤ t :=
    fun y hy ↦ setLAverage_ball_quarter_le hD hr0 hrs hsR ht_ge hy
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_setLAverage_ball μ hw.aemeasurable]
    with y hy ⟨hyr, hyt⟩
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), t < ⨍⁻ z in ball y ρ, w z ∂μ :=
    hy.eventually (Ioi_mem_nhds hyt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨δ, hδ, hδ'⟩ := h1
  obtain ⟨m, hm⟩ := exists_nat_gt (ρ₁ / δ)
  have hm_lt : ρ₁ / 2 ^ m < δ := by
    have h2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
    exact (div_lt_iff₀ (by positivity)).2 <|
      ((div_lt_iff₀ hδ).1 hm).trans_le
        (by rw [mul_comm δ]; exact mul_le_mul_of_nonneg_right h2 hδ.le)
  have hex : ∃ n : ℕ, t < ⨍⁻ z in ball y (ρ₁ / 2 ^ n), w z ∂μ :=
    ⟨m, hδ' (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; exact hm_lt)
      (mem_Ioi.2 (by positivity))⟩
  classical
  set n₀ : ℕ := Nat.find hex
  have hn₀_gt : t < ⨍⁻ z in ball y (ρ₁ / 2 ^ n₀), w z ∂μ := Nat.find_spec hex
  have hn₀_pos : 1 ≤ n₀ := by
    rcases Nat.eq_zero_or_pos n₀ with h0 | hpos
    · exfalso; rw [h0, pow_zero, div_one] at hn₀_gt
      exact hn₀_gt.not_ge (havg_ρ₁ y hyr)
    · exact hpos
  have hn₀_prev : ⨍⁻ z in ball y (ρ₁ / 2 ^ (n₀ - 1)), w z ∂μ ≤ t :=
    not_lt.1 (Nat.find_min hex (Nat.sub_lt hn₀_pos one_pos))
  refine ⟨n₀, hn₀_pos, hn₀_gt, ?_⟩
  have h2ρ : 2 * (ρ₁ / 2 ^ n₀) = ρ₁ / 2 ^ (n₀ - 1) := by
    have hn0 : n₀ ≠ 0 := Nat.pos_iff_ne_zero.1 hn₀_pos
    cases h : n₀ with
    | zero => exact absurd h hn0
    | succ k => simp [pow_succ]; ring
  rwa [h2ρ]

private lemma mul_measure_ball_le_inter_lt_of_aInfty (hw : Measurable w)
    {α β c t : ℝ≥0∞} (hβc_lt : β + c < 1) {y : X} {ρ : ℝ}
    (hνB_pos : 0 < (μ.withDensity w) (ball y ρ))
    (hνB_fin : (μ.withDensity w) (ball y ρ) ≠ ∞)
    (hνB_gt : t * μ (ball y ρ) < (μ.withDensity w) (ball y ρ))
    (hαβ : ∀ (y : X) (ρ : ℝ) (E : Set X), MeasurableSet E → E ⊆ ball y ρ →
      μ E ≤ α * μ (ball y ρ) → (μ.withDensity w) E ≤ β * (μ.withDensity w) (ball y ρ)) :
    α * μ (ball y ρ) ≤ μ (ball y ρ ∩ {z | c * t < w z}) := by
  set ν : Measure X := μ.withDensity w
  by_contra hlt
  push Not at hlt
  have h1 : ν (ball y ρ ∩ {z | c * t < w z}) ≤ β * ν (ball y ρ) :=
    hαβ y ρ _ (measurableSet_ball.inter (measurableSet_lt measurable_const hw))
      inter_subset_left hlt.le
  have h2 : ν (ball y ρ ∩ {z | w z ≤ c * t}) ≤ c * ν (ball y ρ) := by
    calc ν (ball y ρ ∩ {z | w z ≤ c * t})
        = ∫⁻ z in ball y ρ ∩ {z | w z ≤ c * t}, w z ∂μ :=
          withDensity_apply _ (measurableSet_ball.inter (measurableSet_le hw measurable_const))
      _ ≤ ∫⁻ _ in ball y ρ ∩ {z | w z ≤ c * t}, c * t ∂μ :=
          setLIntegral_mono_ae measurable_const.aemeasurable (.of_forall fun _ hz ↦ hz.2)
      _ = c * t * μ (ball y ρ ∩ {z | w z ≤ c * t}) := by rw [setLIntegral_const]
      _ ≤ c * t * μ (ball y ρ) := mul_le_mul_right (measure_mono inter_subset_left) _
      _ = c * (t * μ (ball y ρ)) := mul_assoc _ _ _
      _ ≤ c * ν (ball y ρ) := mul_le_mul_right hνB_gt.le c
  have hcovB : ball y ρ ⊆ (ball y ρ ∩ {z | c * t < w z}) ∪ (ball y ρ ∩ {z | w z ≤ c * t}) :=
    fun z hz ↦ (lt_or_ge (c * t) (w z)).imp (fun h ↦ ⟨hz, h⟩) (fun h ↦ ⟨hz, h⟩)
  have hcontr : ν (ball y ρ) < ν (ball y ρ) :=
    calc ν (ball y ρ)
        ≤ ν (ball y ρ ∩ {z | c * t < w z}) + ν (ball y ρ ∩ {z | w z ≤ c * t}) :=
          (measure_mono hcovB).trans (measure_union_le _ _)
      _ ≤ β * ν (ball y ρ) + c * ν (ball y ρ) := add_le_add h1 h2
      _ = (β + c) * ν (ball y ρ) := (add_mul _ _ _).symm
      _ < 1 * ν (ball y ρ) := ENNReal.mul_lt_mul_left hνB_pos.ne' hνB_fin hβc_lt
      _ = ν (ball y ρ) := one_mul _
  exact lt_irrefl _ hcontr

/-- Single stopping-ball estimate: on a ball `B = B(y, ρ)` with `⨍_{B} w > t ≥ ⨍_{2B} w`,
the `(α, β)` condition forces `μ(B ∩ {c * t < w}) ≥ α μ(B)` for `c = (1 - β) / 2`, whence
`ν(4B) ≤ Dw * D * α⁻¹ * t * μ(B ∩ {c * t < w})`. -/
private lemma measure_four_ball_le_of_stopping_ball [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) (hw : Measurable w)
    {α β : ℝ≥0∞} (hα0 : 0 < α) (hβ1 : β < 1)
    {t : ℝ≥0∞} (ht0 : 0 < t) (ht_top : t ≠ ∞)
    (hDw : IsDoubling (μ.withDensity w) Dw)
    (hαβ : ∀ (y : X) (ρ : ℝ) (E : Set X), MeasurableSet E → E ⊆ ball y ρ →
      μ E ≤ α * μ (ball y ρ) → (μ.withDensity w) E ≤ β * (μ.withDensity w) (ball y ρ))
    {y : X} {ρ : ℝ} (hρ : 0 < ρ)
    (hgt : t < ⨍⁻ z in ball y ρ, w z ∂μ) (hle : ⨍⁻ z in ball y (2 * ρ), w z ∂μ ≤ t) :
    (μ.withDensity w) (ball y (4 * ρ)) ≤
      (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * t *
        μ (ball y ρ ∩ {z | ((1 - β) / 2) * t < w z}) := by
  set ν : Measure X := μ.withDensity w
  set c : ℝ≥0∞ := (1 - β) / 2
  have h1β_pos : (0 : ℝ≥0∞) < 1 - β := tsub_pos_of_lt hβ1
  have h1β_fin : (1 - β) ≠ ∞ := (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
  have hβc_lt : β + c < 1 := by
    have hlt : c < 1 - β := ENNReal.half_lt_self h1β_pos.ne' h1β_fin
    calc β + c < β + (1 - β) := ENNReal.add_lt_add_left (hβ1.trans ENNReal.one_lt_top).ne hlt
      _ = 1 := add_tsub_cancel_of_le hβ1.le
  have hμB_pos : 0 < μ (ball y ρ) := measure_ball_pos μ y hρ
  have hμB_fin : μ (ball y ρ) ≠ ∞ := hD.measure_ball_ne_top y ρ
  have hμ2B_pos : 0 < μ (ball y (2 * ρ)) := measure_ball_pos μ y (by linarith)
  have hμ2B_fin : μ (ball y (2 * ρ)) ≠ ∞ := hD.measure_ball_ne_top y (2 * ρ)
  have hν2 : ν (ball y (2 * ρ)) ≤ t * μ (ball y (2 * ρ)) := by
    rw [withDensity_apply _ measurableSet_ball, ← setLAverage_mul_measure_eq hμ2B_pos.ne' hμ2B_fin]
    exact mul_le_mul_left hle _
  have hν4 : ν (ball y (4 * ρ)) ≤ (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * t * μ (ball y ρ) :=
    calc ν (ball y (4 * ρ)) = ν (ball y (2 * (2 * ρ))) := by ring_nf
      _ ≤ (Dw : ℝ≥0∞) * ν (ball y (2 * ρ)) := hDw.measure_ball_two_mul_le y (2 * ρ)
      _ ≤ (Dw : ℝ≥0∞) * (t * μ (ball y (2 * ρ))) := by gcongr
      _ ≤ (Dw : ℝ≥0∞) * (t * ((D : ℝ≥0∞) * μ (ball y ρ))) := by
          gcongr; exact hD.measure_ball_two_mul_le y ρ
      _ = (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * t * μ (ball y ρ) := by ring
  have hνB_gt : t * μ (ball y ρ) < ν (ball y ρ) := by
    rw [withDensity_apply _ measurableSet_ball, ← setLAverage_mul_measure_eq hμB_pos.ne' hμB_fin]
    exact ENNReal.mul_lt_mul_left hμB_pos.ne' hμB_fin hgt
  have hνB_pos : 0 < ν (ball y ρ) := (ENNReal.mul_pos ht0.ne' hμB_pos.ne').trans hνB_gt
  have hνB_fin : ν (ball y ρ) ≠ ∞ :=
    (((measure_mono (ball_subset_ball (by linarith))).trans hν2).trans_lt
      (ENNReal.mul_lt_top ht_top.lt_top hμ2B_fin.lt_top)).ne
  -- The `(α, β)` condition forces `{c * t < w}` to occupy at least fraction `α` of `B(y, ρ)`.
  have hbig : α * μ (ball y ρ) ≤ μ (ball y ρ ∩ {z | c * t < w z}) :=
    mul_measure_ball_le_inter_lt_of_aInfty hw hβc_lt hνB_pos hνB_fin hνB_gt hαβ
  have hμB_le : μ (ball y ρ) ≤ α⁻¹ * μ (ball y ρ ∩ {z | c * t < w z}) := by
    rcases eq_or_ne α ∞ with rfl | hαfin
    · exfalso
      have : μ (ball y ρ ∩ {z | c * t < w z}) ≤ μ (ball y ρ) := measure_mono inter_subset_left
      rw [ENNReal.top_mul hμB_pos.ne'] at hbig
      exact hμB_fin (top_unique (hbig.trans this))
    · rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl hα0.ne') (.inl hαfin),
        mul_comm]
      exact hbig
  calc ν (ball y (4 * ρ))
      ≤ (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * t * μ (ball y ρ) := hν4
    _ ≤ (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * t * (α⁻¹ * μ (ball y ρ ∩ {z | c * t < w z})) := by gcongr
    _ = (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * t * μ (ball y ρ ∩ {z | c * t < w z}) := by ring

/-- **Level-set estimate:** under doubling of `μ` and `ν = μ.withDensity w` and the `(α, β)`
`A_∞` condition, for `0 < r < s ≤ R` and `t` above the doubling threshold,
`ν(B(x₀, r) ∩ {w > t}) ≤ Dw * D * α⁻¹ * t * μ(B(x₀, s) ∩ {w > ((1 - β) / 2) * t})`. -/
private lemma setLIntegral_inter_lt_le_of_aInfty [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) (hw : Measurable w)
    {α β : ℝ≥0∞} (hα0 : 0 < α) (hβ1 : β < 1)
    {x₀ : X} {R r s : ℝ} (hr0 : 0 < r) (hrs : r < s) (hsR : s ≤ R)
    {t : ℝ≥0∞} (ht0 : 0 < t) (ht_top : t ≠ ∞)
    (ht_ge : ENNReal.ofReal
      (max (D : ℝ) 2 * (8 * R / (s - r)) ^ Real.logb 2 (max (D : ℝ) 2)) *
      (⨍⁻ z in ball x₀ R, w z ∂μ) ≤ t)
    (hDw : IsDoubling (μ.withDensity w) Dw) (hνR_fin : (μ.withDensity w) (ball x₀ R) ≠ ∞)
    (hαβ : ∀ (y : X) (ρ : ℝ) (E : Set X), MeasurableSet E → E ⊆ ball y ρ →
      μ E ≤ α * μ (ball y ρ) → (μ.withDensity w) E ≤ β * (μ.withDensity w) (ball y ρ)) :
    (μ.withDensity w) (ball x₀ r ∩ {z | t < w z}) ≤
      (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * t *
        μ (ball x₀ s ∩ {z | ((1 - β) / 2) * t < w z}) := by
  set ν : Measure X := μ.withDensity w
  let ρ₁ : ℝ := (s - r) / 4
  have hρ₁ : 0 < ρ₁ := by dsimp only [ρ₁]; linarith
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have hstop := exists_stopping_ball_ae hD hw hr0 hrs hsR ht_ge hDw hνR_fin
  set T : Set (X × ℝ) := {p | p.1 ∈ ball x₀ r ∧ ∃ n : ℕ, 1 ≤ n ∧ p.2 = ρ₁ / 2 ^ n ∧
    t < ⨍⁻ z in ball p.1 p.2, w z ∂μ ∧ ⨍⁻ z in ball p.1 (2 * p.2), w z ∂μ ≤ t}
  have hT_pos : ∀ p ∈ T, 0 < p.2 := fun p ⟨_, _, _, hρ, _, _⟩ ↦ by rw [hρ]; positivity
  obtain ⟨u, huT, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun p : X × ℝ ↦ ball p.1 p.2) T (fun p ↦ p.2) (3 / 2) (by norm_num)
    (fun p hp ↦ (hT_pos p hp).le) ρ₁
    (fun p ⟨_, _, _, hρ, _, _⟩ ↦ hρ ▸ div_le_self hρ₁.le (one_le_pow₀ (by norm_num)))
    (fun p hp ↦ ⟨p.1, mem_ball_self (hT_pos p hp)⟩)
  have : Countable u := (hdisj.countable_of_nonempty_interior fun p hp ↦
    ⟨p.1, by rw [isOpen_ball.interior_eq]; exact mem_ball_self (hT_pos p (huT hp))⟩).to_subtype
  -- Cover `B(x₀, r) ∩ {w > t}` a.e. by the 4-fold enlargements of the Vitali subfamily `u`.
  have hle_sum : ν (ball x₀ r ∩ {z | t < w z}) ≤ ∑' b : u, ν (ball b.val.1 (4 * b.val.2)) := by
    have h1 : ν (ball x₀ r ∩ {z | t < w z}) ≤ ν (⋃ b ∈ u, ball b.1 (4 * b.2)) := by
      refine measure_mono_ae ?_
      filter_upwards [withDensity_absolutelyContinuous μ w hstop] with y hy hmem
      obtain ⟨n, hn1, hgt, hle⟩ := hy hmem
      obtain ⟨b, hbu, ⟨z, hza, hzb⟩, hrad⟩ := hcov (y, ρ₁ / 2 ^ n) ⟨hmem.1, n, hn1, rfl, hgt, hle⟩
      refine mem_biUnion hbu ?_
      simp only [mem_ball] at hza hzb ⊢
      linarith [dist_triangle y z b.1, dist_comm y z, hT_pos b (huT hbu)]
    rw [biUnion_eq_iUnion] at h1
    exact h1.trans (measure_iUnion_le _)
  have hb_sub : ∀ b : u, ball b.val.1 b.val.2 ⊆ ball x₀ s := fun b z hz ↦ by
    obtain ⟨hbr, _, _, hρ, _, _⟩ := huT b.property
    have hle1 : b.val.2 ≤ (s - r) / 4 := hρ ▸ div_le_self hρ₁.le (one_le_pow₀ (by norm_num))
    rw [mem_ball] at hbr hz ⊢; linarith [dist_triangle z b.val.1 x₀]
  have hdisj_sub : Pairwise (Function.onFun Disjoint fun b : u ↦
      ball b.val.1 b.val.2 ∩ {z | ((1 - β) / 2) * t < w z}) := fun b c hbc ↦
    (hdisj b.property c.property (Subtype.coe_ne_coe.2 hbc)).mono inter_subset_left
      inter_subset_left
  -- Sum the single-ball estimate over the disjoint stopping balls inside `B(x₀, s)`.
  calc ν (ball x₀ r ∩ {z | t < w z})
      ≤ ∑' b : u, ν (ball b.val.1 (4 * b.val.2)) := hle_sum
    _ ≤ ∑' b : u, (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * t *
          μ (ball b.val.1 b.val.2 ∩ {z | ((1 - β) / 2) * t < w z}) :=
        tsum_le_tsum fun b ↦ measure_four_ball_le_of_stopping_ball hD hw hα0 hβ1 ht0 ht_top
          hDw hαβ (hT_pos b.val (huT b.property)) (huT b.property).2.choose_spec.2.2.1
          (huT b.property).2.choose_spec.2.2.2
    _ = (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * t *
          μ (⋃ b : u, ball b.val.1 b.val.2 ∩ {z | ((1 - β) / 2) * t < w z}) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion hdisj_sub fun _ ↦
          measurableSet_ball.inter (measurableSet_lt measurable_const hw)]
    _ ≤ (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * t * μ (ball x₀ s ∩ {z | ((1 - β) / 2) * t < w z}) := by
        gcongr; exact iUnion_subset fun b ↦ inter_subset_inter_left _ (hb_sub b)

/-- Integrating `ε t ^ (ε - 1)` against `M * 1_{t < t₀}` on `(0, k)` yields at most
`t₀ ^ ε * M`. -/
private lemma ofReal_mul_setLIntegral_lt_const_le (M t₀ : ℝ≥0∞) (k : ℝ≥0) {ε : ℝ} (hε0 : 0 < ε) :
    ENNReal.ofReal ε *
      ∫⁻ t in Ioo (0 : ℝ) (k : ℝ),
        (if ENNReal.ofReal t < t₀ then M else 0) * ENNReal.ofReal (t ^ (ε - 1)) ≤
      t₀ ^ ε * M := by
  rcases eq_or_ne t₀ ∞ with rfl | _
  · rcases eq_or_ne M 0 with rfl | hM0
    · simp
    · simp [ENNReal.top_rpow_of_pos hε0, ENNReal.top_mul hM0]
  have h1 := Measure.lintegral_min_rpow_eq (M • Measure.dirac (0 : ℝ))
    (f := fun _ ↦ t₀) aemeasurable_const k hε0
  have heq : ∫⁻ t in Ioo (0 : ℝ) (k : ℝ),
        (if ENNReal.ofReal t < t₀ then M else 0) * ENNReal.ofReal (t ^ (ε - 1)) =
      ∫⁻ t in Ioo (0 : ℝ) (k : ℝ),
        (M • Measure.dirac (0 : ℝ)) {_x : ℝ | ENNReal.ofReal t < t₀} *
          ENNReal.ofReal (t ^ (ε - 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    by_cases h : ENNReal.ofReal t < t₀ <;> simp [h]
  rw [heq, ← h1]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [mul_comm]
  exact mul_le_mul_left (ENNReal.rpow_le_rpow (min_le_left _ _) hε0.le) M

omit [MetricSpace X] [BorelSpace X] in
/-- Integrating `ε t ^ ε * m({c * t < g})` on `(0, k)` yields at most
`(ε / (1 + ε)) * c⁻¹ ^ (1 + ε) * ∫ g * min(g, k) ^ ε ∂m` for `0 < c ≤ 1`. -/
private lemma ofReal_mul_setLIntegral_mul_lt_le {m : Measure X} {g : X → ℝ≥0∞} (hg : Measurable g)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc1 : c ≤ 1) (k : ℝ≥0) {ε : ℝ} (hε0 : 0 < ε) :
    ENNReal.ofReal ε *
      ∫⁻ t in Ioo (0 : ℝ) (k : ℝ),
        m {z | c * ENNReal.ofReal t < g z} * ENNReal.ofReal (t ^ ε) ≤
      ENNReal.ofReal (ε / (1 + ε)) * c⁻¹ ^ (1 + ε) *
        ∫⁻ z, g z * min (g z) k ^ ε ∂m := by
  have hp : 0 < 1 + ε := by linarith
  have hcfin : c ≠ ∞ := (hc1.trans_lt ENNReal.one_lt_top).ne
  have hgc : Measurable fun z ↦ g z * c⁻¹ := hg.mul_const _
  have hset : ∀ t : ℝ, {z | c * ENNReal.ofReal t < g z} = {z | ENNReal.ofReal t < g z * c⁻¹} :=
    fun t ↦ by
      ext z; simp only [mem_ofPred_eq]
      rw [mul_comm (g z), ← ENNReal.div_eq_inv_mul,
        ENNReal.lt_div_iff_mul_lt (.inl hc0) (.inl hcfin), mul_comm]
  have hsplit : ENNReal.ofReal ε = ENNReal.ofReal (ε / (1 + ε)) * ENNReal.ofReal (1 + ε) := by
    rw [← ENNReal.ofReal_mul (div_nonneg hε0.le hp.le), div_mul_cancel₀ _ hp.ne']
  have hcongr : ∫⁻ t in Ioo (0 : ℝ) (k : ℝ),
        m {z | c * ENNReal.ofReal t < g z} * ENNReal.ofReal (t ^ ε) =
      ∫⁻ t in Ioo (0 : ℝ) (k : ℝ),
        m {z | ENNReal.ofReal t < g z * c⁻¹} * ENNReal.ofReal (t ^ (1 + ε - 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [hset t, add_sub_cancel_left]
  rw [hcongr, hsplit, mul_assoc, ← Measure.lintegral_min_rpow_eq m hgc.aemeasurable k hp,
    mul_assoc]
  gcongr
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.inv_ne_top.2 hc0))]
  refine lintegral_mono fun z ↦ ?_
  have hmin : min (g z * c⁻¹) k ^ (1 + ε) ≤ c⁻¹ ^ (1 + ε) * min (g z) k ^ (1 + ε) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    refine ENNReal.rpow_le_rpow ?_ hp.le
    rcases le_total (g z) k with h | h
    · rw [min_eq_left h, mul_comm]; exact min_le_left _ _
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (le_mul_of_one_le_left zero_le (ENNReal.one_le_inv.2 hc1))
  calc min (g z * c⁻¹) k ^ (1 + ε)
      ≤ c⁻¹ ^ (1 + ε) * min (g z) k ^ (1 + ε) := hmin
    _ = c⁻¹ ^ (1 + ε) * (min (g z) k * min (g z) k ^ ε) := by
        congr 1
        rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hε0.le, ENNReal.rpow_one]
    _ ≤ c⁻¹ ^ (1 + ε) * (g z * min (g z) k ^ ε) := by
        gcongr; exact min_le_left _ _

private lemma level_set_integrand_le_of_aInfty [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) (hw : Measurable w)
    {α β : ℝ≥0∞} (hα0 : 0 < α) (hβ1 : β < 1)
    {x₀ : X} {R r s : ℝ} (hr0 : 0 < r) (hrs : r < s) (hsR : s ≤ R)
    {ε t : ℝ} (hε0 : 0 < ε) (ht0 : 0 < t)
    (hDw : IsDoubling (μ.withDensity w) Dw) (hνR_fin : (μ.withDensity w) (ball x₀ R) ≠ ∞)
    (hαβ : ∀ (y : X) (ρ : ℝ) (E : Set X), MeasurableSet E → E ⊆ ball y ρ →
      μ E ≤ α * μ (ball y ρ) → (μ.withDensity w) E ≤ β * (μ.withDensity w) (ball y ρ)) :
    (μ.withDensity w) (ball x₀ r ∩ {z | ENNReal.ofReal t < w z}) * ENNReal.ofReal (t ^ (ε - 1)) ≤
      (if ENNReal.ofReal t <
          ENNReal.ofReal (max (D : ℝ) 2 * (8 * R / (s - r)) ^ Real.logb 2 (max (D : ℝ) 2)) *
            (⨍⁻ z in ball x₀ R, w z ∂μ)
        then (μ.withDensity w) (ball x₀ R) else 0) * ENNReal.ofReal (t ^ (ε - 1)) +
      ((Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹) *
        (μ.restrict (ball x₀ s) {z | ((1 - β) / 2) * ENNReal.ofReal t < w z} *
          ENNReal.ofReal (t ^ ε)) := by
  set t₀ : ℝ≥0∞ :=
    ENNReal.ofReal (max (D : ℝ) 2 * (8 * R / (s - r)) ^ Real.logb 2 (max (D : ℝ) 2)) *
      (⨍⁻ z in ball x₀ R, w z ∂μ)
  by_cases hlt : ENNReal.ofReal t < t₀
  · rw [ite_eq_left hlt]
    exact le_add_right <| mul_le_mul_left
      (measure_mono (inter_subset_left.trans (ball_subset_ball (hrs.le.trans hsR)))) _
  · rw [ite_eq_right hlt, zero_mul, zero_add]
    have hlv := setLIntegral_inter_lt_le_of_aInfty hD hw hα0 hβ1 hr0 hrs hsR
      (ENNReal.ofReal_pos.2 ht0) ENNReal.ofReal_ne_top (not_lt.1 hlt) hDw hνR_fin hαβ
    have hpow : ENNReal.ofReal t * ENNReal.ofReal (t ^ (ε - 1)) = ENNReal.ofReal (t ^ ε) := by
      rw [← ENNReal.ofReal_mul ht0.le, ← Real.rpow_one_add' ht0.le (by linarith)]
      ring_nf
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hw),
      inter_comm {z | ((1 - β) / 2) * ENNReal.ofReal t < w z}]
    calc (μ.withDensity w) (ball x₀ r ∩ {z | ENNReal.ofReal t < w z}) * ENNReal.ofReal (t ^ (ε - 1))
        ≤ ((Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * ENNReal.ofReal t *
            μ (ball x₀ s ∩ {z | ((1 - β) / 2) * ENNReal.ofReal t < w z})) *
            ENNReal.ofReal (t ^ (ε - 1)) := mul_le_mul_left hlv _
      _ = ((Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹) *
            (μ (ball x₀ s ∩ {z | ((1 - β) / 2) * ENNReal.ofReal t < w z}) *
              (ENNReal.ofReal t * ENNReal.ofReal (t ^ (ε - 1)))) := by ring
      _ = ((Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹) *
            (μ (ball x₀ s ∩ {z | ((1 - β) / 2) * ENNReal.ofReal t < w z}) *
              ENNReal.ofReal (t ^ ε)) := by rw [hpow]

/-- **Truncated layer-cake absorption step:** for `0 < r < s ≤ R`, `0 < ε`, and `k : ℝ≥0`,
integrating the level-set inequality against `ε t ^ (ε - 1)` on `(0, k)` yields the
absorption inequality for `φ(r) = ∫_{B(x₀, r)} w * min(w, k) ^ ε ∂μ`. -/
private lemma setLIntegral_mul_min_rpow_le_of_aInfty [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) (hw : Measurable w)
    {α β : ℝ≥0∞} (hα0 : 0 < α) (hβ1 : β < 1)
    {x₀ : X} {R r s : ℝ} (hr0 : 0 < r) (hrs : r < s) (hsR : s ≤ R)
    {ε : ℝ} (hε0 : 0 < ε) (k : ℝ≥0)
    (hDw : IsDoubling (μ.withDensity w) Dw) (hνR_fin : (μ.withDensity w) (ball x₀ R) ≠ ∞)
    (hαβ : ∀ (y : X) (ρ : ℝ) (E : Set X), MeasurableSet E → E ⊆ ball y ρ →
      μ E ≤ α * μ (ball y ρ) → (μ.withDensity w) E ≤ β * (μ.withDensity w) (ball y ρ)) :
    ∫⁻ z in ball x₀ r, w z * min (w z) k ^ ε ∂μ ≤
      (ENNReal.ofReal (max (D : ℝ) 2 * (8 * R / (s - r)) ^ Real.logb 2 (max (D : ℝ) 2)) *
        (⨍⁻ z in ball x₀ R, w z ∂μ)) ^ ε * (μ.withDensity w) (ball x₀ R) +
      ((Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * ENNReal.ofReal (ε / (1 + ε)) *
        (((1 - β) / 2)⁻¹) ^ (1 + ε)) *
        ∫⁻ z in ball x₀ s, w z * min (w z) k ^ ε ∂μ := by
  set ν : Measure X := μ.withDensity w
  set A : ℝ≥0∞ := (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹
  set c : ℝ≥0∞ := (1 - β) / 2
  set t₀ : ℝ≥0∞ :=
    ENNReal.ofReal (max (D : ℝ) 2 * (8 * R / (s - r)) ^ Real.logb 2 (max (D : ℝ) 2)) *
      (⨍⁻ z in ball x₀ R, w z ∂μ)
  have h1β_pos : (0 : ℝ≥0∞) < 1 - β := tsub_pos_of_lt hβ1
  have hc0 : c ≠ 0 := (ENNReal.div_pos h1β_pos.ne' (by norm_num)).ne'
  have hc1 : c ≤ 1 := (ENNReal.half_lt_self h1β_pos.ne'
    (tsub_le_self.trans_lt ENNReal.one_lt_top).ne).le.trans tsub_le_self
  have hlhs : ∫⁻ z in ball x₀ r, w z * min (w z) k ^ ε ∂μ =
      ENNReal.ofReal ε * ∫⁻ t in Ioo (0 : ℝ) (k : ℝ),
        ν (ball x₀ r ∩ {z | ENNReal.ofReal t < w z}) * ENNReal.ofReal (t ^ (ε - 1)) := by
    have h1 := Measure.lintegral_min_rpow_eq (ν.restrict (ball x₀ r)) hw.aemeasurable k hε0
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hw ((hw.min measurable_const).pow_const ε)
      measurableSet_ball] at h1
    convert h1 using 2
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hw), inter_comm]
  -- Split the layer-cake integrand at the threshold `t₀` using the level-set estimate.
  set f₁ : ℝ → ℝ≥0∞ := fun t ↦
    (if ENNReal.ofReal t < t₀ then ν (ball x₀ R) else 0) * ENNReal.ofReal (t ^ (ε - 1))
  set f₂ : ℝ → ℝ≥0∞ := fun t ↦
    μ.restrict (ball x₀ s) {z | c * ENNReal.ofReal t < w z} * ENNReal.ofReal (t ^ ε)
  have hm1 : Measurable f₁ :=
    (Measurable.ite (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
      measurable_const measurable_const).mul
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
  have hm2 : Measurable f₂ :=
    (Antitone.measurable fun _ _ h ↦ measure_mono fun _ hz ↦
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal h) c).trans_lt hz).mul
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
  calc ∫⁻ z in ball x₀ r, w z * min (w z) k ^ ε ∂μ
      = ENNReal.ofReal ε * ∫⁻ t in Ioo (0 : ℝ) (k : ℝ),
          ν (ball x₀ r ∩ {z | ENNReal.ofReal t < w z}) * ENNReal.ofReal (t ^ (ε - 1)) := hlhs
    _ ≤ ENNReal.ofReal ε * ∫⁻ t in Ioo (0 : ℝ) (k : ℝ), (f₁ t + A * f₂ t) :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun _ ht ↦
          level_set_integrand_le_of_aInfty hD hw hα0 hβ1 hr0 hrs hsR hε0 ht.1 hDw hνR_fin hαβ) _
    _ = ENNReal.ofReal ε * (∫⁻ t in Ioo (0 : ℝ) (k : ℝ), f₁ t) +
          A * (ENNReal.ofReal ε * ∫⁻ t in Ioo (0 : ℝ) (k : ℝ), f₂ t) := by
        rw [lintegral_add_left hm1, mul_add, lintegral_const_mul _ hm2]; ring
    _ ≤ t₀ ^ ε * ν (ball x₀ R) +
          A * (ENNReal.ofReal (ε / (1 + ε)) * c⁻¹ ^ (1 + ε) *
            ∫⁻ z in ball x₀ s, w z * min (w z) k ^ ε ∂μ) :=
        add_le_add (ofReal_mul_setLIntegral_lt_const_le (ν (ball x₀ R)) t₀ k hε0)
          (mul_le_mul_right (ofReal_mul_setLIntegral_mul_lt_le (m := μ.restrict (ball x₀ s))
            hw hc0 hc1 k hε0) A)
    _ = t₀ ^ ε * ν (ball x₀ R) +
          (A * ENNReal.ofReal (ε / (1 + ε)) * c⁻¹ ^ (1 + ε)) *
            ∫⁻ z in ball x₀ s, w z * min (w z) k ^ ε ∂μ := by ring

/-- Choice of reverse Hölder gain `ε ∈ (0, 1]` making the absorption coefficient `≤ 1 / 2`. -/
private lemma exists_reverseHolder_gain (D Dw : ℝ≥0) {α β : ℝ≥0∞} (hα0 : 0 < α) (hβ1 : β < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * ENNReal.ofReal (ε / (1 + ε)) *
        (((1 - β) / 2)⁻¹) ^ (1 + ε) ≤ 2⁻¹ := by
  set A : ℝ≥0∞ := (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹
  set c : ℝ≥0∞ := (1 - β) / 2
  have h1β_pos : (0 : ℝ≥0∞) < 1 - β := tsub_pos_of_lt hβ1
  have hc0 : c ≠ 0 := (ENNReal.div_pos h1β_pos.ne' (by norm_num)).ne'
  have hc1 : c ≤ 1 := (ENNReal.half_lt_self h1β_pos.ne'
    (tsub_le_self.trans_lt ENNReal.one_lt_top).ne).le.trans tsub_le_self
  have hAfin : A ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) (ENNReal.inv_ne_top.2 hα0.ne')
  have hcinv_fin : c⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hc0
  set M : ℝ := A.toReal * (c⁻¹.toReal) ^ (2 : ℕ) + 1
  have hMpos : 0 < M := by positivity
  set ε : ℝ := min 1 (1 / (2 * M))
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  refine ⟨ε, hε0, hε1, ?_⟩
  have hcinv_le : c⁻¹ ^ (1 + ε) ≤ c⁻¹ ^ (2 : ℝ) :=
    ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_inv.2 hc1) (by linarith)
  have hε_bound : A * ENNReal.ofReal (ε / (1 + ε)) * c⁻¹ ^ (1 + ε) ≤
      A * c⁻¹ ^ (2 : ℝ) * ENNReal.ofReal ε := by
    have hdiv : ε / (1 + ε) ≤ ε := div_le_self hε0.le (by linarith)
    calc A * ENNReal.ofReal (ε / (1 + ε)) * c⁻¹ ^ (1 + ε)
        ≤ A * ENNReal.ofReal ε * c⁻¹ ^ (2 : ℝ) := by gcongr
      _ = A * c⁻¹ ^ (2 : ℝ) * ENNReal.ofReal ε := by ring
  have hAM : A * c⁻¹ ^ (2 : ℝ) ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hAfin, ← ENNReal.ofReal_toReal hcinv_fin,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by rw [Real.rpow_two]; dsimp only [M]; linarith)
  calc A * ENNReal.ofReal (ε / (1 + ε)) * c⁻¹ ^ (1 + ε)
      ≤ A * c⁻¹ ^ (2 : ℝ) * ENNReal.ofReal ε := hε_bound
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (1 / (2 * M)) := by
        gcongr; exact min_le_right _ _
    _ = ENNReal.ofReal (M * (1 / (2 * M))) := (ENNReal.ofReal_mul hMpos.le).symm
    _ = ENNReal.ofReal (2⁻¹ : ℝ) := by congr 1; field_simp [hMpos.ne']
    _ = 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

private lemma toReal_setLIntegral_mul_min_rpow_le_half_add [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) (hw : Measurable w)
    {α β : ℝ≥0∞} (hα0 : 0 < α) (hβ1 : β < 1) {ε : ℝ} (hε0 : 0 < ε) (k : ℝ≥0)
    (hsmall : (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * ENNReal.ofReal (ε / (1 + ε)) *
      (((1 - β) / 2)⁻¹) ^ (1 + ε) ≤ 2⁻¹)
    (hDw : IsDoubling (μ.withDensity w) Dw)
    (hαβ : ∀ (y : X) (ρ : ℝ) (E : Set X), MeasurableSet E → E ⊆ ball y ρ →
      μ E ≤ α * μ (ball y ρ) → (μ.withDensity w) E ≤ β * (μ.withDensity w) (ball y ρ))
    {x₀ : X} {R r s : ℝ} (hr0 : 0 < r) (hrs : r < s) (hsR : s ≤ R)
    (hνR_fin : (μ.withDensity w) (ball x₀ R) ≠ ∞)
    (hB_fin : ((⨍⁻ z in ball x₀ R, w z ∂μ) ^ ε * (μ.withDensity w) (ball x₀ R)) ≠ ∞)
    (hφs_fin : (∫⁻ z in ball x₀ s, w z * min (w z) k ^ ε ∂μ) ≠ ∞) :
    (∫⁻ z in ball x₀ r, w z * min (w z) k ^ ε ∂μ).toReal ≤
      (1 / 2) * (∫⁻ z in ball x₀ s, w z * min (w z) k ^ ε ∂μ).toReal +
        (((max (D : ℝ) 2 * (8 * R) ^ Real.logb 2 (max (D : ℝ) 2)) ^ ε) *
          ((⨍⁻ z in ball x₀ R, w z ∂μ) ^ ε * (μ.withDensity w) (ball x₀ R)).toReal) *
          (s - r) ^ (-(ε * Real.logb 2 (max (D : ℝ) 2))) + 0 := by
  simp only [add_zero]
  set C₀ : ℝ := max (D : ℝ) 2
  set γ : ℝ := ε * Real.logb 2 C₀
  have hR : 0 < R := by linarith
  have hsr : 0 < s - r := sub_pos.2 hrs
  have hstep := setLIntegral_mul_min_rpow_le_of_aInfty hD hw hα0 hβ1 hr0 hrs hsR
    hε0 k hDw hνR_fin hαβ
  have hfac : (C₀ * (8 * R / (s - r)) ^ Real.logb 2 C₀) ^ ε =
      (C₀ * (8 * R) ^ Real.logb 2 C₀) ^ ε * (s - r) ^ (-γ) := by
    rw [Real.div_rpow (by positivity) hsr.le, ← mul_div_assoc,
      Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hsr.le,
      div_eq_mul_inv, ← Real.rpow_neg hsr.le, mul_comm (Real.logb 2 C₀) ε]
  have hstep' : ∫⁻ z in ball x₀ r, w z * min (w z) k ^ ε ∂μ ≤
      ENNReal.ofReal ((((C₀ * (8 * R) ^ Real.logb 2 C₀) ^ ε) *
        ((⨍⁻ z in ball x₀ R, w z ∂μ) ^ ε * (μ.withDensity w) (ball x₀ R)).toReal) *
        (s - r) ^ (-γ)) + (2 : ℝ≥0∞)⁻¹ * ∫⁻ z in ball x₀ s, w z * min (w z) k ^ ε ∂μ := by
    refine hstep.trans (add_le_add ?_ (mul_le_mul_left hsmall _))
    rw [ENNReal.mul_rpow_of_nonneg _ _ hε0.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hε0.le, hfac, mul_assoc]
    conv_lhs => rw [← ENNReal.ofReal_toReal hB_fin]
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by norm_num)) hφs_fin⟩) hstep'
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by norm_num)) hφs_fin),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul (a := (2 : ℝ≥0∞)⁻¹),
    ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h1
  linarith

private lemma rpow_eight_mul_half_neg_eq {C₀ R ε : ℝ} (hC₀ : 0 ≤ C₀) (hR : 0 < R) :
    (C₀ * (8 * R) ^ Real.logb 2 C₀) ^ ε * (R / 2) ^ (-(ε * Real.logb 2 C₀)) =
      (C₀ * (16 : ℝ) ^ Real.logb 2 C₀) ^ ε := by
  have h16 : (8 * R) ^ Real.logb 2 C₀ * (R / 2) ^ (-Real.logb 2 C₀) =
      (16 : ℝ) ^ Real.logb 2 C₀ := by
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      ← Real.div_rpow (by positivity) (by positivity)]
    congr 1; field_simp; ring
  have hγpow : (R / 2) ^ (-(ε * Real.logb 2 C₀)) = ((R / 2) ^ (-Real.logb 2 C₀)) ^ ε := by
    rw [← Real.rpow_mul (by positivity)]; congr 1; ring
  rw [hγpow, ← Real.mul_rpow (by positivity) (by positivity), mul_assoc, h16]

/-- **Half-ball reverse Hölder estimate:** absorbing the `s`-ball term via
`exists_le_mul_mul_rpow_add_of_le_mul_add` and sending `k → ∞` bounds
`∫_{B(x₀, R / 2)} w ^ (1 + ε) ∂μ` in terms of `(⨍_{B(x₀, R)} w) ^ ε * ν(B(x₀, R))`. -/
private lemma setLIntegral_rpow_half_ball_le_of_aInfty [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) (hw : Measurable w)
    {α β : ℝ≥0∞} (hα0 : 0 < α) (hβ1 : β < 1)
    {ε c_abs : ℝ} (hε0 : 0 < ε) (hc_abs_pos : 0 < c_abs)
    (habs : ∀ {f : ℝ → ℝ} {r₀ r₁ A B : ℝ}, r₀ < r₁ → 0 ≤ A → 0 ≤ B →
      BddAbove (f '' Icc r₀ r₁) →
      (∀ s t, r₀ ≤ s → s < t → t ≤ r₁ →
        f s ≤ (1 / 2) * f t + A * (t - s) ^ (-(ε * Real.logb 2 (max (D : ℝ) 2))) + B) →
      f r₀ ≤ c_abs * (A * (r₁ - r₀) ^ (-(ε * Real.logb 2 (max (D : ℝ) 2))) + B))
    (hsmall : (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * ENNReal.ofReal (ε / (1 + ε)) *
      (((1 - β) / 2)⁻¹) ^ (1 + ε) ≤ 2⁻¹)
    (hDw : IsDoubling (μ.withDensity w) Dw)
    (hαβ : ∀ (y : X) (ρ : ℝ) (E : Set X), MeasurableSet E → E ⊆ ball y ρ →
      μ E ≤ α * μ (ball y ρ) → (μ.withDensity w) E ≤ β * (μ.withDensity w) (ball y ρ))
    {x₀ : X} {R : ℝ} (hR : 0 < R) (hνR_fin : (μ.withDensity w) (ball x₀ R) ≠ ∞) :
    ∫⁻ z in ball x₀ (R / 2), w z ^ (1 + ε) ∂μ ≤
      ENNReal.ofReal (c_abs * (max (D : ℝ) 2 * (16 : ℝ) ^ Real.logb 2 (max (D : ℝ) 2)) ^ ε) *
        (⨍⁻ z in ball x₀ R, w z ∂μ) ^ ε * (μ.withDensity w) (ball x₀ R) := by
  set C₀ : ℝ := max (D : ℝ) 2
  set γ : ℝ := ε * Real.logb 2 C₀
  have htrunc : ∀ k : ℝ≥0, ∫⁻ z in ball x₀ (R / 2), w z * min (w z) k ^ ε ∂μ ≤
      ENNReal.ofReal (c_abs * (C₀ * (16 : ℝ) ^ Real.logb 2 C₀) ^ ε) *
        (⨍⁻ z in ball x₀ R, w z ∂μ) ^ ε * (μ.withDensity w) (ball x₀ R) := fun k ↦ by
    set φ : ℝ → ℝ := fun r ↦ (∫⁻ z in ball x₀ r, w z * min (w z) k ^ ε ∂μ).toReal
    have hφ_le : ∀ r ≤ R, ∫⁻ z in ball x₀ r, w z * min (w z) k ^ ε ∂μ ≤
        (k : ℝ≥0∞) ^ ε * (μ.withDensity w) (ball x₀ R) := fun r hr ↦
      calc ∫⁻ z in ball x₀ r, w z * min (w z) k ^ ε ∂μ
          ≤ ∫⁻ z in ball x₀ R, w z * (k : ℝ≥0∞) ^ ε ∂μ :=
            (lintegral_mono_set (ball_subset_ball hr)).trans
              (setLIntegral_mono_ae (hw.mul_const _).aemeasurable
                (.of_forall fun z _ ↦ mul_le_mul_right
                  (ENNReal.rpow_le_rpow (min_le_right _ _) hε0.le) _))
        _ = (k : ℝ≥0∞) ^ ε * (μ.withDensity w) (ball x₀ R) := by
            rw [withDensity_apply _ measurableSet_ball, ← lintegral_const_mul _ hw]
            congr 1; ext z; ring
    have htop_fin : ((k : ℝ≥0∞) ^ ε * (μ.withDensity w) (ball x₀ R)) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hε0.le ENNReal.coe_ne_top) hνR_fin
    have hφ_fin : ∀ r ≤ R, (∫⁻ z in ball x₀ r, w z * min (w z) k ^ ε ∂μ) ≠ ∞ :=
      fun r hr ↦ ne_top_of_le_ne_top htop_fin (hφ_le r hr)
    have hbdd : BddAbove (φ '' Icc (R / 2) R) :=
      ⟨((k : ℝ≥0∞) ^ ε * (μ.withDensity w) (ball x₀ R)).toReal, by
        rintro _ ⟨r, hr, rfl⟩; exact ENNReal.toReal_mono htop_fin (hφ_le r hr.2)⟩
    have hB_fin : ((⨍⁻ z in ball x₀ R, w z ∂μ) ^ ε * (μ.withDensity w) (ball x₀ R)) ≠ ∞ := by
      have ha_fin : ⨍⁻ z in ball x₀ R, w z ∂μ ≠ ∞ := by
        rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball]
        exact ENNReal.div_ne_top hνR_fin (measure_ball_pos μ x₀ hR).ne'
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hε0.le ha_fin) hνR_fin
    set B : ℝ := ((C₀ * (8 * R) ^ Real.logb 2 C₀) ^ ε) *
      ((⨍⁻ z in ball x₀ R, w z ∂μ) ^ ε * (μ.withDensity w) (ball x₀ R)).toReal
    -- Apply the absorption lemma on `[R / 2, R]` and simplify `(8 R) / (R / 2) = 16`.
    have hbound := habs (by linarith) (by positivity) le_rfl hbdd fun r s hr hrs hsR ↦
      toReal_setLIntegral_mul_min_rpow_le_half_add hD hw hα0 hβ1 hε0 k hsmall hDw hαβ
        (by linarith) hrs hsR hνR_fin hB_fin (hφ_fin s hsR)
    have hsub : R - R / 2 = R / 2 := by ring
    rw [add_zero, hsub] at hbound
    have hsimp : B * (R / 2) ^ (-γ) =
        (C₀ * (16 : ℝ) ^ Real.logb 2 C₀) ^ ε *
          ((⨍⁻ z in ball x₀ R, w z ∂μ) ^ ε * (μ.withDensity w) (ball x₀ R)).toReal := by
      dsimp only [B, γ]
      rw [mul_right_comm, rpow_eight_mul_half_neg_eq (by positivity) hR]
    rw [hsimp] at hbound
    rw [← ENNReal.ofReal_toReal (hφ_fin (R / 2) (by linarith)), mul_assoc,
      ← ENNReal.ofReal_toReal hB_fin, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have htend := Measure.tendsto_lintegral_mul_min_rpow (μ.restrict (ball x₀ (R / 2))) hw
    zero_le_one hε0
  simp only [ENNReal.rpow_one] at htend
  exact le_of_tendsto htend (Eventually.of_forall fun k ↦ htrunc k)

private lemma doubling_const_ne_zero_of_setLAverage_eq_top
    (hDw : IsDoubling (μ.withDensity w) Dw) {x₀ : X} {R : ℝ} (hR : 0 < R)
    (ha_top : ⨍⁻ z in ball x₀ R, w z ∂μ = ∞) : (Dw : ℝ≥0∞) ≠ 0 := by
  intro h0
  have hν2 : (μ.withDensity w) (ball x₀ (2 * R)) ≤ 0 := by
    simpa [h0] using hDw.measure_ball_two_mul_le x₀ R
  have hνR0 : (μ.withDensity w) (ball x₀ R) = 0 :=
    le_antisymm ((measure_mono (ball_subset_ball (by linarith))).trans hν2) zero_le
  have : ⨍⁻ z in ball x₀ R, w z ∂μ = 0 := by
    rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball, hνR0, ENNReal.zero_div]
  exact ENNReal.top_ne_zero (ha_top.symm.trans this)

private lemma setLAverage_rpow_le_of_double_ball_bound [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) (hDw : IsDoubling (μ.withDensity w) Dw)
    {x₀ : X} {R ε : ℝ} (hR : 0 < R) (hε0 : 0 < ε) {C₁ : ℝ≥0∞}
    (hhalf : ∫⁻ z in ball x₀ R, w z ^ (1 + ε) ∂μ ≤
      C₁ * (⨍⁻ z in ball x₀ (2 * R), w z ∂μ) ^ ε * (μ.withDensity w) (ball x₀ (2 * R))) :
    (⨍⁻ z in ball x₀ R, w z ^ (1 + ε) ∂μ) ^ (1 / (1 + ε)) ≤
      (C₁ * (Dw : ℝ≥0∞) ^ (1 + ε)) ^ (1 / (1 + ε)) * ⨍⁻ z in ball x₀ R, w z ∂μ := by
  have h1ε : 0 < 1 + ε := by linarith
  set ν : Measure X := μ.withDensity w
  set a : ℝ≥0∞ := ⨍⁻ z in ball x₀ R, w z ∂μ
  have hμR_pos : μ (ball x₀ R) ≠ 0 := (measure_ball_pos μ x₀ hR).ne'
  have hμR_fin : μ (ball x₀ R) ≠ ∞ := hD.measure_ball_ne_top x₀ R
  have havg2 : ⨍⁻ z in ball x₀ (2 * R), w z ∂μ ≤ (Dw : ℝ≥0∞) * a := by
    have ha_eq : a = ν (ball x₀ R) / μ (ball x₀ R) := by
      dsimp only [a]; rw [setLAverage_eq, withDensity_apply _ measurableSet_ball]
    rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball, ha_eq,
      mul_comm (Dw : ℝ≥0∞), ← ENNReal.mul_div_right_comm, mul_comm _ (Dw : ℝ≥0∞)]
    exact ENNReal.div_le_div (hDw.measure_ball_two_mul_le x₀ R)
      (measure_mono (ball_subset_ball (by linarith)))
  have havg_pow : ⨍⁻ z in ball x₀ R, w z ^ (1 + ε) ∂μ ≤
      C₁ * (Dw : ℝ≥0∞) ^ (1 + ε) * a ^ (1 + ε) := by
    rw [setLAverage_eq, ENNReal.div_le_iff_le_mul (.inl hμR_pos) (.inl hμR_fin)]
    calc ∫⁻ z in ball x₀ R, w z ^ (1 + ε) ∂μ
        ≤ C₁ * (⨍⁻ z in ball x₀ (2 * R), w z ∂μ) ^ ε * ν (ball x₀ (2 * R)) := hhalf
      _ ≤ C₁ * ((Dw : ℝ≥0∞) * a) ^ ε * ((Dw : ℝ≥0∞) * ν (ball x₀ R)) := by
          gcongr; exact hDw.measure_ball_two_mul_le x₀ R
      _ = C₁ * ((Dw : ℝ≥0∞) * (Dw : ℝ≥0∞) ^ ε) * (a * a ^ ε) * μ (ball x₀ R) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hε0.le, withDensity_apply _ measurableSet_ball,
            ← setLAverage_mul_measure_eq hμR_pos hμR_fin]; ring
      _ = C₁ * (Dw : ℝ≥0∞) ^ (1 + ε) * a ^ (1 + ε) * μ (ball x₀ R) := by
          rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hε0.le, ENNReal.rpow_one,
            ENNReal.rpow_add_of_nonneg _ _ zero_le_one hε0.le, ENNReal.rpow_one]
  calc (⨍⁻ z in ball x₀ R, w z ^ (1 + ε) ∂μ) ^ (1 / (1 + ε))
      ≤ (C₁ * (Dw : ℝ≥0∞) ^ (1 + ε) * a ^ (1 + ε)) ^ (1 / (1 + ε)) :=
        ENNReal.rpow_le_rpow havg_pow (by positivity)
    _ = (C₁ * (Dw : ℝ≥0∞) ^ (1 + ε)) ^ (1 / (1 + ε)) * (a ^ (1 + ε)) ^ (1 / (1 + ε)) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = (C₁ * (Dw : ℝ≥0∞) ^ (1 + ε)) ^ (1 / (1 + ε)) * a := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel h1ε.ne', ENNReal.rpow_one]

/-- **Reverse Hölder inequality from the `A_∞` condition:** if `μ` is `D`-doubling, `w` is
measurable, `μ.withDensity w` is `Dw`-doubling, and `w` satisfies the small-measure `A_∞`
condition with parameters `α > 0` and `β < 1`, then there exist `ε > 0` and `C < ∞`
(depending only on `D, Dw, α, β`) such that for every ball `B(x₀, R)` with `R > 0`,
`(⨍⁻_{B(x₀, R)} w ^ (1 + ε) ∂μ) ^ (1 / (1 + ε)) ≤ C * ⨍⁻_{B(x₀, R)} w ∂μ`. -/
theorem exists_reverseHolder_of_aInfty [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) (hw : Measurable w)
    (hDw : IsDoubling (μ.withDensity w) Dw)
    {α β : ℝ≥0∞} (hα0 : 0 < α) (hβ1 : β < 1)
    (hαβ : ∀ (y : X) (r : ℝ) (E : Set X), MeasurableSet E → E ⊆ ball y r →
      μ E ≤ α * μ (ball y r) → (μ.withDensity w) E ≤ β * (μ.withDensity w) (ball y r)) :
    ∃ (ε : ℝ) (C : ℝ≥0∞), 0 < ε ∧ C < ∞ ∧
      ∀ (x₀ : X) (R : ℝ), 0 < R →
        (⨍⁻ z in ball x₀ R, w z ^ (1 + ε) ∂μ) ^ (1 / (1 + ε)) ≤
          C * ⨍⁻ z in ball x₀ R, w z ∂μ := by
  obtain ⟨ε, hε0, _, hsmall⟩ := exists_reverseHolder_gain D Dw hα0 hβ1
  have h1ε : 0 < 1 + ε := by linarith
  set C₀ : ℝ := max (D : ℝ) 2
  obtain ⟨c_abs, hc_abs_pos, habs⟩ := exists_le_mul_mul_rpow_add_of_le_mul_add
    (θ := 1 / 2) (by norm_num) (by norm_num) (ε * Real.logb 2 C₀)
  set C₁ : ℝ≥0∞ := ENNReal.ofReal (c_abs * (C₀ * (16 : ℝ) ^ Real.logb 2 C₀) ^ ε)
  set C₂ : ℝ≥0∞ := C₁ * ((Dw : ℝ≥0∞) ^ (1 + ε))
  set C : ℝ≥0∞ := C₂ ^ (1 / (1 + ε))
  have hC₂_fin : C₂ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg h1ε.le ENNReal.coe_ne_top)
  refine ⟨ε, C, hε0, ENNReal.rpow_lt_top_of_nonneg (by positivity) hC₂_fin.ne,
    fun x₀ R hR ↦ ?_⟩
  set ν : Measure X := μ.withDensity w
  set a : ℝ≥0∞ := ⨍⁻ z in ball x₀ R, w z ∂μ
  have hμR_pos : μ (ball x₀ R) ≠ 0 := (measure_ball_pos μ x₀ hR).ne'
  have hμR_fin : μ (ball x₀ R) ≠ ∞ := hD.measure_ball_ne_top x₀ R
  -- Handle the degenerate case `⨍_{B(x₀, R)} w = ∞` (where `Dw > 0`, so `C * ∞ = ∞`).
  rcases eq_or_ne a ∞ with ha_top | ha_fin
  · rw [ha_top]
    have hC₁_pos : 0 < C₁ := ENNReal.ofReal_pos.2 (by have : 2 ≤ C₀ := le_max_right _ _; positivity)
    have hDw_pos := doubling_const_ne_zero_of_setLAverage_eq_top hDw hR ha_top
    have hC₂_pos : 0 < C₂ := ENNReal.mul_pos hC₁_pos.ne'
      (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hDw_pos) h1ε.le).ne'
    rw [ENNReal.mul_top (ENNReal.rpow_pos_of_nonneg hC₂_pos (by positivity)).ne']
    exact le_top
  -- Pass from `B(x₀, R)` to `B(x₀, 2R)` via the half-ball estimate and doubling of `ν`.
  have hνR_fin : ν (ball x₀ R) ≠ ∞ := by
    rw [withDensity_apply _ measurableSet_ball, ← setLAverage_mul_measure_eq hμR_pos hμR_fin]
    exact ENNReal.mul_ne_top ha_fin hμR_fin
  have hν2R_fin : ν (ball x₀ (2 * R)) ≠ ∞ :=
    ((hDw.measure_ball_two_mul_le x₀ R).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hνR_fin.lt_top)).ne
  have hhalf := setLIntegral_rpow_half_ball_le_of_aInfty hD hw hα0 hβ1 hε0 hc_abs_pos habs
    hsmall hDw hαβ (x₀ := x₀) (R := 2 * R) (by linarith) hν2R_fin
  rw [mul_div_cancel_left₀ R two_ne_zero] at hhalf
  exact setLAverage_rpow_le_of_double_ball_bound hD hDw hR hε0 hhalf

/-- Every `A_p` weight (`1 < p`) satisfies a reverse Hölder inequality. -/
theorem IsMuckenhouptAp.exists_reverseHolder [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) {p : ℝ} (hw : IsMuckenhouptAp μ p w) :
    ∃ (ε : ℝ) (C : ℝ≥0∞), 0 < ε ∧ C < ∞ ∧
      ∀ (x₀ : X) (R : ℝ), 0 < R →
        (⨍⁻ z in ball x₀ R, w z ^ (1 + ε) ∂μ) ^ (1 / (1 + ε)) ≤
          C * ⨍⁻ z in ball x₀ R, w z ∂μ := by
  have hDw := hw.isDoubling hD
  obtain ⟨α, β, hα0, _, hβ1, hαβ⟩ := hw.exists_aInfty_measure_le hD
  have hEq : μ.withDensity (hw.aemeasurable.mk w) = μ.withDensity w :=
    withDensity_congr_ae hw.aemeasurable.ae_eq_mk.symm
  rw [← hEq] at hDw hαβ
  obtain ⟨ε, C, hε0, hC, hRH⟩ :=
    exists_reverseHolder_of_aInfty hD hw.aemeasurable.measurable_mk hDw hα0 hβ1 hαβ
  refine ⟨ε, C, hε0, hC, fun x₀ R hR ↦ ?_⟩
  have h1 : ⨍⁻ z in ball x₀ R, w z ^ (1 + ε) ∂μ =
      ⨍⁻ z in ball x₀ R, (hw.aemeasurable.mk w z) ^ (1 + ε) ∂μ := by
    simp only [setLAverage_eq]
    congr 1
    exact setLIntegral_congr_fun_ae measurableSet_ball
      (hw.aemeasurable.ae_eq_mk.mono fun _ h _ ↦ by rw [h])
  have h2 : ⨍⁻ z in ball x₀ R, w z ∂μ = ⨍⁻ z in ball x₀ R, hw.aemeasurable.mk w z ∂μ := by
    simp only [setLAverage_eq]
    congr 1
    exact setLIntegral_congr_fun_ae measurableSet_ball
      (hw.aemeasurable.ae_eq_mk.mono fun _ h _ ↦ h)
  rw [h1, h2]
  exact hRH x₀ R hR

end ReverseHolder

section OpennessAndMuckenhoupt

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} {D : ℝ≥0} {p : ℝ} {w : X → ℝ≥0∞}

/-- **Openness (self-improvement) of `A_p`:** if `w ∈ A_p` (`1 < p`), then there exists
`1 < q < p` such that `w ∈ A_q`. -/
theorem IsMuckenhouptAp.exists_lt_isMuckenhouptAp [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) (hw : IsMuckenhouptAp μ p w) :
    ∃ q : ℝ, 1 < q ∧ q < p ∧ IsMuckenhouptAp μ q w := by
  have hp1 : 0 < p - 1 := sub_pos.2 hw.one_lt
  obtain ⟨ε, C, hε0, hC, hRH⟩ := (hw.dual).exists_reverseHolder hD
  have h1ε : 1 < 1 + ε := lt_add_of_pos_right 1 hε0
  set q : ℝ := 1 + (p - 1) / (1 + ε)
  have h1q : 1 < q := lt_add_of_pos_right 1 (div_pos hp1 (by linarith))
  have hqp : q < p := by
    have : (p - 1) / (1 + ε) < p - 1 := div_lt_self hp1 h1ε
    linarith
  have hexp : (-(q - 1)⁻¹) = (-(p - 1)⁻¹) * (1 + ε) := by
    have hq1 : q - 1 = (p - 1) / (1 + ε) := by ring
    rw [hq1, inv_div]; ring
  refine ⟨q, h1q, hqp, h1q, hw.aemeasurable, hw.ae_pos, hw.ae_lt_top, ?_⟩
  -- Apply the reverse Hölder inequality for the dual weight `w^{-(p-1)⁻¹}` on each ball.
  have hle : muckenhouptApConst μ q w ≤ C ^ (p - 1) * muckenhouptApConst μ p w := by
    refine muckenhouptApConst_le fun x r hr ↦ ?_
    have hrh := hRH x r hr
    have hpow : (⨍⁻ z in ball x r, w z ^ (-(q - 1)⁻¹) ∂μ) ^ (q - 1) ≤
        C ^ (p - 1) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) := by
      have hcongr : ⨍⁻ z in ball x r, w z ^ (-(q - 1)⁻¹) ∂μ =
          ⨍⁻ z in ball x r, (w z ^ (-(p - 1)⁻¹)) ^ (1 + ε) ∂μ := by
        congr 1; ext z; rw [← ENNReal.rpow_mul, ← hexp]
      rw [hcongr]
      have hq1_eq : q - 1 = (1 / (1 + ε)) * (p - 1) := by
        have hq1 : q - 1 = (p - 1) / (1 + ε) := by ring
        rw [hq1]; ring
      calc (⨍⁻ z in ball x r, (w z ^ (-(p - 1)⁻¹)) ^ (1 + ε) ∂μ) ^ (q - 1)
          = ((⨍⁻ z in ball x r, (w z ^ (-(p - 1)⁻¹)) ^ (1 + ε) ∂μ) ^ (1 / (1 + ε))) ^
              (p - 1) := by rw [← ENNReal.rpow_mul, ← hq1_eq]
        _ ≤ (C * ⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) :=
            ENNReal.rpow_le_rpow hrh hp1.le
        _ = C ^ (p - 1) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) :=
            ENNReal.mul_rpow_of_nonneg _ _ hp1.le
    calc (⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ z in ball x r, w z ^ (-(q - 1)⁻¹) ∂μ) ^ (q - 1)
        ≤ (⨍⁻ z in ball x r, w z ∂μ) *
            (C ^ (p - 1) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1)) := by gcongr
      _ = C ^ (p - 1) *
            ((⨍⁻ z in ball x r, w z ∂μ) *
              (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1)) := by ring
      _ ≤ C ^ (p - 1) * muckenhouptApConst μ p w := by
          gcongr; exact setLAverage_mul_setLAverage_rpow_le_muckenhouptApConst μ p w x hr
  exact hle.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hp1.le hC.ne) hw.const_lt_top)

/-- **Muckenhoupt's theorem (sufficiency):** if `w ∈ A_p` (`1 < p`), then there exists a finite
constant `C < ∞` such that the uncentred Hardy–Littlewood maximal operator satisfies the
weighted strong-type `(p, p)` bound
`∫⁻ x, M_u f x ^ p ∂(μ.withDensity w) ≤ C * ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w)`
for every `f : X → E` that is a.e. measurable with respect to `μ.withDensity w`. -/
theorem IsMuckenhouptAp.exists_lintegral_rpow_uncenteredMaximalFunction_le
    {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E] [ESeminormedAddMonoid E]
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) (hw : IsMuckenhouptAp μ p w) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (f : X → E), AEMeasurable f (μ.withDensity w) →
      ∫⁻ x, uncenteredMaximalFunction μ f x ^ p ∂(μ.withDensity w) ≤
        C * ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w) := by
  have hp0 : 0 < p := one_pos.trans hw.one_lt
  obtain ⟨q, h1q, hqp, hwq⟩ := hw.exists_lt_isMuckenhouptAp hD
  have hq0 : 0 < q := one_pos.trans h1q
  set ν := μ.withDensity w
  have hac : μ ≪ ν := withDensity_absolutelyContinuous' hw.aemeasurable
    (hw.ae_pos.mono fun _ hx ↦ hx.ne')
  set θ : ℝ := 1 - q / p
  have hθ0 : 0 < θ := sub_pos.2 ((div_lt_one hp0).2 hqp)
  have hθ1 : θ < 1 := sub_lt_self _ (div_pos hq0 hp0)
  have hp_eq : p⁻¹ = (1 - θ) / q := by simp only [θ]; field_simp [hp0.ne', hq0.ne']; ring
  set A₀ : ℝ≥0∞ := (D : ℝ≥0∞) ^ (2 * q) * muckenhouptApConst μ q w
  set C : ℝ≥0∞ := ENNReal.ofReal (p / (p - q)) *
    (A₀ * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-q))) *
    ENNReal.ofReal ((1 / (1 / 2 : ℝ)) ^ (p - q))
  have hCfin : C < ∞ := by
    have hA₀ : A₀ < ∞ := ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top) hwq.const_lt_top
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top hA₀ ENNReal.ofReal_lt_top)) ENNReal.ofReal_lt_top
  refine ⟨C, hCfin, fun f hf ↦ ?_⟩
  -- Interpolate between weighted weak-type `(q, q)` and strong-type `(∞, ∞)` via Marcinkiewicz.
  have hM := lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow_of_le_eLpNormEssSup
    (T := uncenteredMaximalFunction μ) (μ := ν) (ν := ν) (p₀ := q) (q₀ := q) (p := p) (q := p)
    (b := 1) (d := 1 / 2) (e := 1 / 2) (A₀ := A₀)
    hf (measurable_uncenteredMaximalFunction μ f).aemeasurable hq0 le_rfl hθ0 hθ1 hp_eq hp_eq
    zero_le_one (by norm_num) (by norm_num) (by norm_num)
    (fun g h hg _ ↦ .of_forall fun x ↦
      uncenteredMaximalFunction_add_le (hg.mono_ac hac).eNorm x)
    (fun g hg r ↦ by
      rw [div_self hq0.ne', ENNReal.rpow_one]
      have hweak := hwq.rpow_mul_meas_lt_uncenteredMaximalFunction_le hD
        ((hg.mono_ac hac).eNorm) r
      refine hweak.trans_eq ?_
      congr 1
      rw [show ν = μ.withDensity w from rfl,
        lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable
          ((hg.mono_ac hac).eNorm.pow_const q)]
      refine lintegral_congr fun x ↦ mul_comm _ _)
    (fun g _ ↦ .of_forall fun x ↦ by
      rw [ENNReal.ofReal_one, one_mul]
      dsimp only
      exact (uncenteredMaximalFunction_le_eLpNormEssSup μ g x).trans
        (eLpNormEssSup_mono_measure g hac))
  simpa only [div_self hp0.ne', ENNReal.rpow_one] using hM

/-- **Muckenhoupt's theorem (necessity):** if `M_u` satisfies the weighted strong-type `(p, p)`
bound with constant `C` for all a.e. measurable nonnegative functions, then `[w]_{A_p} ≤ C`. -/
theorem muckenhouptApConst_le_of_strongType (hp : 1 < p) (hw : AEMeasurable w μ)
    (hfin : ∀ (x : X) (r : ℝ), 0 < r → μ (ball x r) ≠ ∞) {C : ℝ≥0∞}
    (hstrong : ∀ (f : X → ℝ≥0∞), AEMeasurable f μ →
      ∫⁻ x, uncenteredMaximalFunction μ f x ^ p ∂(μ.withDensity w) ≤
        C * ∫⁻ x, f x ^ p * w x ∂μ) :
    muckenhouptApConst μ p w ≤ C := by
  have hp0 : 0 < p := one_pos.trans hp
  refine muckenhouptApConst_le_of_weakType hp hw hfin fun f hf t ↦ ?_
  calc t ^ p * (μ.withDensity w) {x | t < uncenteredMaximalFunction μ f x}
      ≤ t ^ p * (μ.withDensity w) {x | t ^ p ≤ uncenteredMaximalFunction μ f x ^ p} := by
        gcongr
        exact fun hx ↦ ENNReal.rpow_le_rpow hx.le hp0.le
    _ ≤ ∫⁻ x, uncenteredMaximalFunction μ f x ^ p ∂(μ.withDensity w) :=
        mul_meas_ge_le_lintegral₀
          ((measurable_uncenteredMaximalFunction μ f).pow_const p).aemeasurable _
    _ ≤ C * ∫⁻ x, f x ^ p * w x ∂μ := hstrong f hf

end OpennessAndMuckenhoupt

end TauCeti
