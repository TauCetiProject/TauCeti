/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Doubling
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import TauCeti.MeasureTheory.Covering.Vitali

/-!
# Doubling measures

A measure `μ` on a pseudometric space is **doubling** with constant `D` (`TauCeti.IsDoubling`) if
`μ(B(x, 2r)) ≤ D μ(B(x, r))` for every open ball. Together with local finiteness and positivity on
open sets, this is the defining property of a space of homogeneous type.

## Main results

* `TauCeti.IsDoubling.measure_ball_two_pow_mul_le`: `μ(B(x, 2ᵏ r)) ≤ Dᵏ μ(B(x, r))`.
* `TauCeti.IsDoubling.measure_ball_ne_top`: a locally finite doubling measure is finite on balls.
* `TauCeti.isUnifLocDoublingMeasure_of_isDoubling`: a doubling measure is uniformly locally
  doubling in Mathlib's sense (`IsUnifLocDoublingMeasure`).
* `TauCeti.secondCountableTopology_of_isDoubling`: a space of homogeneous type is second
  countable, by `TauCeti.secondCountableTopology_of_measure_ball_ne_top`.
* `TauCeti.measure_univ_lt_top_iff_isBounded`: on a space of homogeneous type, `μ(X) < ∞` exactly
  when `X` is bounded. If `X` is unbounded, a point `y` far from `x` has a ball `B(y, d(x, y)/2)`
  outside `B(x, R)` whose measure is at least `D⁻² μ(B(x, 1))`.

## References

* R. R. Coifman and G. Weiss, *Analyse harmonique non-commutative sur certains espaces
  homogènes*, Lecture Notes in Math. 242, Springer, 1971, Chapter III.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Springer GTM 250, 2014, §1.4.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {D : ℝ≥0}

/-- A measure `μ` is **doubling** with constant `D` if `μ(B(x, 2r)) ≤ D μ(B(x, r))` for every open
ball `B(x, r)`. -/
def IsDoubling (μ : Measure X) (D : ℝ≥0) : Prop :=
  ∀ (x : X) (r : ℝ), μ (ball x (2 * r)) ≤ D * μ (ball x r)

/-- The defining property of `TauCeti.IsDoubling`. -/
theorem isDoubling_iff :
    IsDoubling μ D ↔ ∀ (x : X) (r : ℝ), μ (ball x (2 * r)) ≤ D * μ (ball x r) :=
  Iff.rfl

namespace IsDoubling

/-- The doubling inequality `μ(B(x, 2r)) ≤ D μ(B(x, r))`. -/
theorem measure_ball_two_mul_le (hD : IsDoubling μ D) (x : X) (r : ℝ) :
    μ (ball x (2 * r)) ≤ D * μ (ball x r) :=
  hD x r

/-- A doubling measure is doubling with every larger constant. -/
theorem mono (hD : IsDoubling μ D) {D' : ℝ≥0} (h : D ≤ D') : IsDoubling μ D' := fun x r ↦
  (hD x r).trans (by gcongr)

/-- Iterated doubling: `μ(B(x, 2ᵏ r)) ≤ Dᵏ μ(B(x, r))`. -/
theorem measure_ball_two_pow_mul_le (hD : IsDoubling μ D) (x : X) (r : ℝ) (k : ℕ) :
    μ (ball x (2 ^ k * r)) ≤ D ^ k * μ (ball x r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc μ (ball x (2 ^ (k + 1) * r)) = μ (ball x (2 * (2 ^ k * r))) := by rw [pow_succ']; ring_nf
      _ ≤ D * μ (ball x (2 ^ k * r)) := hD x _
      _ ≤ D * (D ^ k * μ (ball x r)) := by gcongr
      _ = D ^ (k + 1) * μ (ball x r) := by rw [pow_succ']; ring

/-- A locally finite doubling measure is finite on every ball. -/
theorem measure_ball_ne_top [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D) (x : X) (r : ℝ) :
    μ (ball x r) ≠ ∞ := by
  obtain ⟨s, hs, hμs⟩ := μ.finiteAt_nhds x
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r / ε) one_lt_two
  have hr : r ≤ 2 ^ k * ε := by rw [div_lt_iff₀ hε] at hk; exact hk.le
  refine ne_top_of_le_ne_top ?_ ((measure_mono (ball_subset_ball hr)).trans
    (hD.measure_ball_two_pow_mul_le x ε k))
  exact ENNReal.mul_ne_top (by simp) (measure_mono hεs |>.trans_lt hμs).ne


/-- On a locally finite open-positive doubling space, `0 < D` and
`D⁻¹ ≤ μ (B(x, r)) / μ (B(x, 2r))` for every `r > 0`. -/
theorem inv_le_measure_ball_div_two_mul [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) (x : X) {r : ℝ} (hr : 0 < r) :
    (0 : ℝ≥0∞) < D ∧ (D : ℝ≥0∞)⁻¹ ≤ μ (ball x r) / μ (ball x (2 * r)) := by
  have h2r : 0 < 2 * r := mul_pos two_pos hr
  have hfin2 : μ (ball x (2 * r)) ≠ ∞ := hD.measure_ball_ne_top x (2 * r)
  have hpos2 : μ (ball x (2 * r)) ≠ 0 := (measure_ball_pos μ x h2r).ne'
  have hD_pos : (0 : ℝ≥0∞) < D := by
    by_contra hD0
    simp only [not_lt, nonpos_iff_eq_zero] at hD0
    have h2 := hD.measure_ball_two_mul_le x r
    rw [hD0, zero_mul, nonpos_iff_eq_zero] at h2
    exact hpos2 h2
  refine ⟨hD_pos, ?_⟩
  rw [ENNReal.le_div_iff_mul_le (.inl hpos2) (.inl hfin2),
    ENNReal.inv_mul_le_iff hD_pos.ne' ENNReal.coe_ne_top]
  exact hD.measure_ball_two_mul_le x r

/-- A doubling measure that is finite on a single positive-radius ball is locally finite. -/
theorem isLocallyFiniteMeasure_of_ball_ne_top (hD : IsDoubling μ D) {x₀ : X} {R : ℝ} (hR : 0 < R)
    (hfin : μ (ball x₀ R) ≠ ∞) : IsLocallyFiniteMeasure μ := by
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
  exact (measure_mono hsub).trans_lt ((hD.measure_ball_two_pow_mul_le x₀ R k).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hfin.lt_top))

/-- **Quantitative doubling dimension bound:** if `y ∈ B(x₀, R)` and `0 < ρ ≤ R`, then
`μ(B(x₀, R)) ≤ max D 2 * (2 * R / ρ) ^ log₂(max D 2) * μ(B(y, ρ))`. -/
theorem measure_ball_le_rpow_mul_of_mem_ball (hD : IsDoubling μ D)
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
  have hCk : (D : ℝ≥0∞) ^ k ≤ ENNReal.ofReal (C * (2 * R / ρ) ^ Real.logb 2 C) := by
    have h1 : (D : ℝ) ^ k ≤ C ^ (Real.logb 2 (2 * R / ρ) + 1) := by
      calc (D : ℝ) ^ k ≤ C ^ k := pow_le_pow_left₀ (NNReal.coe_nonneg D) hDC k
        _ = C ^ (k : ℝ) := (Real.rpow_natCast C k).symm
        _ ≤ C ^ (Real.logb 2 (2 * R / ρ) + 1) :=
            Real.rpow_le_rpow_of_exponent_le hC1.le hk_lt.le
    have h2 : C ^ (Real.logb 2 (2 * R / ρ) + 1) = C * (2 * R / ρ) ^ Real.logb 2 C := by
      rw [Real.rpow_add (by positivity), Real.rpow_one, mul_comm]
      congr 1
      have hCeq : C = (2 : ℝ) ^ Real.logb 2 C :=
        (Real.rpow_logb zero_lt_two (by norm_num) (by positivity)).symm
      have hqeq : 2 * R / ρ = (2 : ℝ) ^ Real.logb 2 (2 * R / ρ) :=
        (Real.rpow_logb zero_lt_two (by norm_num) (by positivity)).symm
      conv_lhs => rw [hCeq]
      conv_rhs => rw [hqeq]
      rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, mul_comm]
    rw [← h2]
    calc (D : ℝ≥0∞) ^ k = ENNReal.ofReal ((D : ℝ) ^ k) := by
          rw [ENNReal.ofReal_pow (NNReal.coe_nonneg D), ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal (C ^ (Real.logb 2 (2 * R / ρ) + 1)) := ENNReal.ofReal_le_ofReal h1
  calc μ (ball x₀ R) ≤ μ (ball y ((2 : ℝ) ^ k * ρ)) := measure_mono hsub
    _ ≤ (D : ℝ≥0∞) ^ k * μ (ball y ρ) := by
        exact_mod_cast hD.measure_ball_two_pow_mul_le y ρ k
    _ ≤ ENNReal.ofReal (C * (2 * R / ρ) ^ Real.logb 2 C) * μ (ball y ρ) := by gcongr

end IsDoubling

/-- **Local doubling.** A doubling measure is uniformly locally doubling
(`IsUnifLocDoublingMeasure`). -/
theorem isUnifLocDoublingMeasure_of_isDoubling (hD : IsDoubling μ D) :
    IsUnifLocDoublingMeasure μ := by
  refine ⟨⟨D ^ 2, eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) x ↦ ?_⟩⟩
  calc μ (closedBall x (2 * ε)) ≤ μ (ball x (2 ^ 2 * ε)) :=
        measure_mono (closedBall_subset_ball (by nlinarith))
    _ ≤ D ^ 2 * μ (ball x ε) := by
        simpa using hD.measure_ball_two_pow_mul_le x ε 2
    _ ≤ D ^ 2 * μ (closedBall x ε) := by gcongr; exact ball_subset_closedBall

/-- **Separability.** A space of homogeneous type is second countable. -/
theorem secondCountableTopology_of_isDoubling [OpensMeasurableSpace X] (hD : IsDoubling μ D)
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] : SecondCountableTopology X :=
  secondCountableTopology_of_measure_ball_ne_top (μ := μ) hD.measure_ball_ne_top

/-- **Bounded and unbounded spaces.** On a space of homogeneous type, `μ(X) < ∞` exactly when `X`
is bounded. -/
theorem measure_univ_lt_top_iff_isBounded [OpensMeasurableSpace X] (hD : IsDoubling μ D)
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    μ univ < ⊤ ↔ Bornology.IsBounded (univ : Set X) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · simp [univ_eq_empty_iff.2 hX]
  constructor
  · intro hfin
    by_contra hunb
    -- every complement of a ball carries at least `D⁻² μ(B(x, 1))`
    have key (R : ℝ) : μ (ball x 1) ≤ D ^ 2 * μ (ball x R)ᶜ := by
      obtain ⟨y, hy⟩ : ∃ y, max (2 * R) 1 < dist y x := by
        by_contra! hle
        exact hunb ((isBounded_iff_subset_closedBall x).2 ⟨_, fun y _ ↦ hle y⟩)
      set ρ := dist y x
      have h1 : 1 < ρ := (le_max_right _ _).trans_lt hy
      have h2 : 2 * R < ρ := (le_max_left _ _).trans_lt hy
      calc μ (ball x 1) ≤ μ (ball y (2 ^ 2 * (ρ / 2))) := measure_mono fun z hz ↦ by
            rw [mem_ball] at hz ⊢
            linarith [dist_triangle z x y, dist_comm x y]
        _ ≤ D ^ 2 * μ (ball y (ρ / 2)) := by simpa using hD.measure_ball_two_pow_mul_le y _ 2
        _ ≤ D ^ 2 * μ (ball x R)ᶜ := by
            gcongr
            intro z hz hzx
            rw [mem_ball] at hz hzx
            linarith [dist_triangle y z x, dist_comm y z]
    have hlim : Tendsto (fun n : ℕ ↦ μ (ball x n)ᶜ) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ ↦ (ball x n)ᶜ)
        (fun _ ↦ measurableSet_ball.compl.nullMeasurableSet)
        (fun m n hmn ↦ compl_subset_compl.2 (ball_subset_ball (by exact_mod_cast hmn)))
        ⟨0, ne_top_of_le_ne_top hfin.ne (measure_mono (subset_univ _))⟩
      rwa [← compl_iUnion, iUnion_ball_nat, compl_univ, measure_empty] at h
    have hlim' := ENNReal.Tendsto.const_mul (a := (D : ℝ≥0∞) ^ 2) hlim
      (Or.inr (ENNReal.pow_ne_top ENNReal.coe_ne_top))
    rw [mul_zero] at hlim'
    exact (measure_ball_pos μ x one_pos).ne'
      (le_antisymm (ge_of_tendsto' hlim' fun n ↦ key n) zero_le)
  · intro hb
    obtain ⟨R, hR⟩ := (isBounded_iff_subset_ball x).1 hb
    exact (measure_mono hR).trans_lt (hD.measure_ball_ne_top x R).lt_top

end TauCeti
