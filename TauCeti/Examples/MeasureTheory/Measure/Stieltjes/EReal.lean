/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Stieltjes.EReal.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Measure.Stieltjes.EReal.Linear

/-!
# Examples of extended-real Stieltjes measures

Three functions with infinite values, and their measures.

* The logarithm, extended by `⊥` to `(-∞, 0]`, has measure `dx / x` on `(0, ∞)`. The mass of every
  interval `(0, ε)` is infinite, and `0` is not an atom.
* The function equal to `⊥` on `(-∞, 0)`, to `0` on `[0, 1)` and to `⊤` on `[1, ∞)` has measure
  `∞ • δ₀ + ∞ • δ₁`.
* The function equal to `-1 / x` on `(-∞, 0)` and to `⊤` on `[0, ∞)` is continuous, but its measure
  has an infinite atom at `0`: the mass of a point is the limit of the masses of the intervals on
  its left, and not a function of the jump `F 0 - F(0-)`.
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ENNReal

namespace TauCeti.Examples.ERealStieltjes

/-! ### The logarithm -/

/-- The logarithm on `(0, ∞)`, extended by `⊥` to `(-∞, 0]`. -/
def log : ERealStieltjes where
  toFun x := ENNReal.log (ENNReal.ofReal x)
  mono' _ _ hxy := ENNReal.log_monotone (ENNReal.ofReal_le_ofReal hxy)
  right_continuous' _ :=
    (ENNReal.continuous_log.comp ENNReal.continuous_ofReal).continuousWithinAt

theorem log_apply (x : ℝ) : log x = ENNReal.log (ENNReal.ofReal x) :=
  (rfl)

theorem log_of_pos {x : ℝ} (hx : 0 < x) : log x = Real.log x :=
  ENNReal.log_ofReal_of_pos hx

theorem log_of_nonpos {x : ℝ} (hx : x ≤ 0) : log x = ⊥ := by
  simp [log_apply, ENNReal.ofReal_of_nonpos hx]

theorem log_ne_top (x : ℝ) : log x ≠ ⊤ := by
  simp [log_apply, ENNReal.log_ofReal, ite_eq_iff]

/-- The mass of `(a, b]` for `0 < a` is the integral of `1 / x`. -/
theorem measure_log_Ioc {a b : ℝ} (ha : 0 < a) :
    log.measure (Ioc a b) = ∫⁻ x in Ioc a b, ENNReal.ofReal x⁻¹ := by
  rcases le_total b a with hba | hab
  · simp [Ioc_eq_empty_of_le hba]
  have hb : 0 < b := ha.trans_le hab
  have h0 : (0 : ℝ) ∉ uIcc a b := by simp [uIcc_of_le hab, ha]
  have h_int : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
      (intervalIntegral.intervalIntegrable_inv (fun x hx h ↦ h0 (h ▸ hx)) continuousOn_id)
  have h_nonneg : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun x : ℝ ↦ x⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact inv_nonneg.2 (ha.trans hx.1).le
  calc log.measure (Ioc a b)
      = ENNReal.ofReal (Real.log b - Real.log a) := by
        simp only [ERealStieltjes.measure_Ioc, log_of_pos ha, log_of_pos hb, ← EReal.coe_sub,
          EReal.real_coe_toENNReal]
    _ = ENNReal.ofReal (∫ x in a..b, x⁻¹) := by
        rw [integral_inv h0, Real.log_div hb.ne' ha.ne']
    _ = ∫⁻ x in Ioc a b, ENNReal.ofReal x⁻¹ := by
        rw [intervalIntegral.integral_of_le hab,
          ofReal_integral_eq_lintegral_ofReal h_int h_nonneg]

/-- The measure of the logarithm is `dx / x` on `(0, ∞)`. -/
theorem measure_log :
    log.measure = (volume.restrict (Ioi 0)).withDensity fun x ↦ ENNReal.ofReal x⁻¹ := by
  have h_Ioi : {x | log x ≠ ⊥ ∧ ∀ y < x, log y ≠ ⊤} = Ioi 0 := by
    ext x
    have hx : log x ≠ ⊥ ↔ 0 < x := by simp [log_apply]
    simp only [hx, log_ne_top, ne_eq, not_false_eq_true, implies_true, and_true, mem_ofPred_eq,
      mem_Ioi]
  have h_iUnion : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc ((n + 1 : ℝ)⁻¹) (n + 1) := by
    refine Subset.antisymm (fun x (hx : 0 < x) ↦ ?_) (iUnion_subset fun n x hx ↦ ?_)
    · obtain ⟨n, hn⟩ := exists_nat_gt (max x x⁻¹)
      obtain ⟨h1, h2⟩ := max_lt_iff.1 hn
      exact mem_iUnion.2 ⟨n, inv_lt_of_inv_lt₀ hx (by linarith), by linarith⟩
    · exact (by positivity : (0 : ℝ) < (n + 1 : ℝ)⁻¹).trans hx.1
  rw [← log.restrict_measure_eq_self, h_Ioi, ← restrict_withDensity measurableSet_Ioi, h_iUnion,
    Measure.restrict_iUnion_congr]
  intro n
  have hn : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
  have : IsFiniteMeasure (log.measure.restrict (Ioc ((n + 1 : ℝ)⁻¹) (n + 1))) :=
    isFiniteMeasure_restrict.2
      (log.measure_Ioc_lt_top (by simp [log_of_pos hn]) (log_ne_top _)).ne
  refine Measure.ext_of_Ioc _ _ fun a b _ ↦ ?_
  rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
    Ioc_inter_Ioc, withDensity_apply _ measurableSet_Ioc]
  exact measure_log_Ioc (hn.trans_le le_sup_right)

/-- The measure of the logarithm gives infinite mass to every interval `(0, ε)`. -/
example {ε : ℝ} (hε : 0 < ε) : log.measure (Ioo 0 ε) = ∞ := by
  have h : leftLim log ε ≠ ⊥ := ne_bot_of_le_ne_bot
    (by simp [log_of_pos (half_pos hε)]) (log.mono.le_leftLim (half_lt_self hε))
  simp [log_of_nonpos le_rfl, EReal.sub_bot h]

/-- The measure of the logarithm has no atom at `0`. -/
example : log.measure {0} = 0 := by
  rw [measure_log]
  simp

/-! ### Two infinite jumps -/

/-- The function equal to `⊥` on `(-∞, 0)`, to `0` on `[0, 1)` and to `⊤` on `[1, ∞)`. -/
def twoJumps : ERealStieltjes where
  toFun x := if x < 0 then ⊥ else if x < 1 then 0 else ⊤
  mono' x y hxy := by
    dsimp only
    split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | (exfalso; linarith)
  right_continuous' x := by
    -- the function is constant on a right neighbourhood of every point
    rcases lt_or_ge x 0 with h0 | h0
    · refine (continuousWithinAt_const (b := (⊥ : EReal))).congr_of_eventuallyEq ?_ (by simp [h0])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h0)] with y hy using by simp_all
    rcases lt_or_ge x 1 with h1 | h1
    · refine (continuousWithinAt_const (b := (0 : EReal))).congr_of_eventuallyEq ?_
        (by simp [h0.not_gt, h1])
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds h1)] with y hy hy1
      simp [(h0.trans hy).not_gt, mem_Iio.1 hy1]
    · refine (continuousWithinAt_const (b := (⊤ : EReal))).congr (fun y hy ↦ ?_) ?_
      · simp [(h0.trans hy).not_gt, (h1.trans hy).not_gt]
      · simp [h0.not_gt, h1.not_gt]

theorem twoJumps_apply (x : ℝ) : twoJumps x = if x < 0 then ⊥ else if x < 1 then 0 else ⊤ :=
  (rfl)

/-- The measure of a function with two infinite jumps is the sum of two infinite point masses. -/
theorem measure_twoJumps :
    twoJumps.measure = ∞ • Measure.dirac 0 + ∞ • Measure.dirac 1 := by
  have h0 : twoJumps.measure {0} = ∞ := by
    refine twoJumps.measure_singleton_eq_top_iff.2 fun x hx ↦ ?_
    simp [twoJumps_apply, hx]
  have h1 : twoJumps.measure {1} = ∞ := by
    refine twoJumps.measure_singleton_eq_top_iff.2 fun x hx ↦ ?_
    rw [twoJumps_apply, twoJumps_apply]
    split_ifs <;> simp_all <;> linarith
  have h_Ioo : twoJumps.measure (Ioo 0 1) = 0 := by
    have : leftLim twoJumps 1 ≤ 0 := by
      rw [twoJumps.mono.leftLim_eq_sSup]
      refine sSup_le ?_
      rintro _ ⟨x, hx : x < 1, rfl⟩
      rw [twoJumps_apply]
      split_ifs <;> simp
    simpa [twoJumps_apply, EReal.toENNReal_eq_zero_iff] using this
  have h_ae : ∀ᵐ x ∂twoJumps.measure, x ∈ ({0} ∪ {1} : Set ℝ) := by
    refine ae_iff.2 <| measure_mono_null (fun x hx ↦ ?_) <| measure_union_null
      (measure_union_null twoJumps.measure_setOf_eq_bot twoJumps.measure_setOf_exists_lt_eq_top)
      h_Ioo
    obtain ⟨hx1, hx0⟩ : x ≠ 1 ∧ x ≠ 0 := by simpa using hx
    rcases lt_or_gt_of_ne hx0 with h | h
    · exact .inl (.inl (by simp [twoJumps_apply, h]))
    rcases lt_or_gt_of_ne hx1 with h' | h'
    · exact .inr ⟨h, h'⟩
    · exact .inl (.inr ⟨1, h', by simp [twoJumps_apply]⟩)
  rw [← Measure.restrict_eq_self_of_ae_mem h_ae, Measure.restrict_union (by simp) (by simp),
    Measure.restrict_singleton, Measure.restrict_singleton, h0, h1]

/-! ### An infinite atom without a jump -/

/-- The function equal to `-1 / x` on `(-∞, 0)` and to `⊤` on `[0, ∞)`. -/
def negInv : ERealStieltjes where
  toFun x := ((ENNReal.ofReal (-x))⁻¹ : ℝ≥0∞)
  mono' _ _ hxy := EReal.coe_ennreal_le_coe_ennreal_iff.2 <|
    ENNReal.inv_le_inv.2 <| ENNReal.ofReal_le_ofReal (neg_le_neg hxy)
  right_continuous' _ := by
    refine Continuous.continuousWithinAt ?_
    exact continuous_coe_ennreal_ereal.comp
      (continuous_inv.comp (ENNReal.continuous_ofReal.comp continuous_neg))

theorem negInv_apply (x : ℝ) : negInv x = ((ENNReal.ofReal (-x))⁻¹ : ℝ≥0∞) :=
  (rfl)

theorem continuous_negInv : Continuous negInv :=
  continuous_coe_ennreal_ereal.comp
    (continuous_inv.comp (ENNReal.continuous_ofReal.comp continuous_neg))

/-- The function `negInv` is continuous, but its measure has an infinite atom at `0`. -/
theorem measure_negInv_singleton : negInv.measure {0} = ∞ := by
  refine negInv.measure_singleton_eq_top_iff.2 fun x hx ↦ ?_
  have h : negInv x ≠ ⊤ := by simp [negInv_apply, hx]
  have h0 : negInv 0 = ⊤ := by simp [negInv_apply]
  rw [h0, EReal.top_sub h]

end TauCeti.Examples.ERealStieltjes
