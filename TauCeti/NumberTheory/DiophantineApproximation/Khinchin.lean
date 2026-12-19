/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Unrestricted rational approximation on the unit interval

At each positive denominator `q`, the unrestricted approximation set in the unit interval
has Lebesgue measure `ENNReal.ofReal (min 1 (2 * ψ q))`. The zero-denominator
level is the singleton at zero. If the positive parts of the signed radii have finite sum,
the level measures are summable and the limsup has measure zero.

## References

* D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*,
  Annals of Mathematics **192** (2020), §1, equation (1.2).
-/

public section

open MeasureTheory Set Filter Metric
open scoped ENNReal

namespace TauCeti.DuffinSchaeffer

/-- Points of `[0, 1]` within `ψ n / n` of some `a / n` with `0 ≤ a ≤ n`.
The numerator need not be coprime to the denominator. -/
def khinchinSet (ψ : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  Icc 0 1 ∩ {x | ∃ a : ℕ, a ≤ n ∧ |x - (a : ℝ) / n| ≤ ψ n / n}

/-- Points in infinitely many of the unrestricted approximation sets. -/
def khinchinLimsup (ψ : ℕ → ℝ) : Set ℝ := limsup (khinchinSet ψ) atTop

theorem khinchinSet_def (ψ : ℕ → ℝ) (n : ℕ) :
    khinchinSet ψ n = Icc 0 1 ∩ {x | ∃ a : ℕ, a ≤ n ∧ |x - (a : ℝ) / n| ≤ ψ n / n} := (rfl)

theorem khinchinLimsup_def (ψ : ℕ → ℝ) :
    khinchinLimsup ψ = limsup (khinchinSet ψ) atTop := (rfl)

@[simp] theorem mem_khinchinSet {ψ : ℕ → ℝ} {n : ℕ} {x : ℝ} :
    x ∈ khinchinSet ψ n ↔ x ∈ Icc 0 1 ∧ ∃ a : ℕ, a ≤ n ∧ |x - (a : ℝ) / n| ≤ ψ n / n :=
  Iff.rfl

theorem mem_khinchinLimsup {ψ : ℕ → ℝ} {x : ℝ} :
    x ∈ khinchinLimsup ψ ↔ ∃ᶠ n in atTop, x ∈ khinchinSet ψ n := by
  rw [khinchinLimsup_def, mem_limsup_iff_frequently_mem]

/-- At denominator zero, real division by zero leaves only the point zero. -/
@[simp] theorem khinchinSet_zero (ψ : ℕ → ℝ) : khinchinSet ψ 0 = {0} := by
  ext x
  simp only [mem_khinchinSet, mem_Icc, nonpos_iff_eq_zero, CharP.cast_eq_zero, div_zero,
    sub_zero, abs_nonpos_iff, exists_eq_left, mem_singleton_iff, and_iff_right_iff_imp]
  rintro rfl
  norm_num

/-- Each level is a finite union of closed balls clipped to the unit interval. -/
@[measurability] theorem measurableSet_khinchinSet (ψ : ℕ → ℝ) (q : ℕ) :
    MeasurableSet (khinchinSet ψ q) := by
  have he : khinchinSet ψ q = Icc 0 1 ∩
      ⋃ a ∈ Finset.Iic q, closedBall ((a : ℝ) / q) (ψ q / q) := by
    ext x
    simp only [mem_khinchinSet, mem_inter_iff, mem_iUnion, Finset.mem_Iic,
      mem_closedBall, Real.dist_eq, exists_prop]
  rw [he]
  exact measurableSet_Icc.inter ((Finset.Iic q).measurableSet_biUnion fun _ _ ↦
    isClosed_closedBall.measurableSet)

@[measurability] theorem measurableSet_khinchinLimsup (ψ : ℕ → ℝ) :
    MeasurableSet (khinchinLimsup ψ) := by
  rw [khinchinLimsup_def]
  exact MeasurableSet.measurableSet_limsup (measurableSet_khinchinSet ψ)

private theorem mem_khinchinSet_iff_mul_bounds {ψ : ℕ → ℝ} {q : ℕ} (hq : 0 < q) (x : ℝ) :
    x ∈ khinchinSet ψ q ↔ x ∈ Icc 0 1 ∧
      ∃ a : ℕ, a ≤ q ∧ (a : ℝ) - ψ q ≤ x * q ∧ x * q ≤ a + ψ q := by
  have h : (0 : ℝ) < q := by exact_mod_cast hq
  have he (a : ℕ) : |x - (a : ℝ) / q| ≤ ψ q / q ↔
      (a : ℝ) - ψ q ≤ x * q ∧ x * q ≤ a + ψ q := by
    rw [sub_div' h.ne', abs_div, abs_of_pos h, div_le_div_iff_of_pos_right h, abs_le]
    constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith
  simp only [mem_khinchinSet, he]

/-- Negative radii give empty positive-denominator levels. -/
@[simp] theorem khinchinSet_eq_empty_of_neg {ψ : ℕ → ℝ} {q : ℕ} (hq : 0 < q)
    (hψ : ψ q < 0) : khinchinSet ψ q = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨_, a, _, hl, hu⟩ := (mem_khinchinSet_iff_mul_bounds hq x).mp hx
  linarith

/-- Periodization on the circle allows all integer centers. When `0 ≤ qx ≤ q`,
a center outside `[0,q]` can be replaced by its nearer endpoint. -/
private theorem khinchinSet_eq_preimage {ψ : ℕ → ℝ} {q : ℕ} (hq : 0 < q) :
    khinchinSet ψ q = Icc 0 1 ∩
      (fun x : ℝ ↦ (q : ℤ) • (x : UnitAddCircle)) ⁻¹' closedBall 0 (ψ q) := by
  ext x
  rw [mem_khinchinSet_iff_mul_bounds hq, mem_inter_iff, and_congr_right_iff]
  intro hx
  have hcoe : (q : ℤ) • (x : UnitAddCircle) = ((x * q : ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_zsmul]
    simp [zsmul_eq_mul, mul_comm]
  have hc : ((x * q : ℝ) : UnitAddCircle) ∈ closedBall 0 (ψ q) ↔
      ∃ z : ℤ, |x * q - (z : ℝ)| ≤ ψ q := by
    have he := AddCircle.coe_real_preimage_closedBall_eq_iUnion 1 0 (ψ q)
    have hh := Set.ext_iff.mp he (x * q)
    simpa only [mem_preimage, AddCircle.coe_zero, mem_iUnion, mem_closedBall, zsmul_eq_mul,
      mul_one, zero_add, Real.dist_eq] using hh
  rw [mem_preimage, hcoe, hc]
  constructor
  · rintro ⟨a, _, hl, hu⟩
    refine ⟨a, abs_le.mpr ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith
  · rintro ⟨z, hz⟩
    obtain ⟨hl, hu⟩ := abs_le.mp hz
    have hrad := (abs_nonneg _).trans hz
    have h0 := mul_nonneg hx.1 (Nat.cast_nonneg q : 0 ≤ (q : ℝ))
    have h1 : x * q ≤ (q : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg q : 0 ≤ (q : ℝ))
    by_cases hneg : z < 0
    · have hzr : (z : ℝ) ≤ 0 := by exact_mod_cast hneg.le
      exact ⟨0, Nat.zero_le _, by push_cast; linarith, by push_cast; linarith⟩
    by_cases hbig : (q : ℤ) < z
    · have hzr : (q : ℝ) ≤ z := by exact_mod_cast hbig.le
      exact ⟨q, le_rfl, by linarith, by linarith⟩
    have he : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (le_of_not_gt hneg)
    exact ⟨z.toNat, by omega, by rw [he]; linarith, by rw [he]; linarith⟩

/-- Once the radius reaches half the grid spacing, the closed intervals cover the unit interval. -/
theorem khinchinSet_eq_Icc_of_one_half_le {ψ : ℕ → ℝ} {q : ℕ} (hq : 0 < q)
    (hψ : 1 / 2 ≤ ψ q) : khinchinSet ψ q = Icc 0 1 := by
  rw [khinchinSet_eq_preimage hq, AddCircle.closedBall_eq_univ_of_half_period_le 1
    one_ne_zero 0 (by simpa using hψ), preimage_univ, inter_univ]

/-- Exact Lebesgue measure of a positive-denominator level, including signed radii. -/
theorem volume_khinchinSet (ψ : ℕ → ℝ) {q : ℕ} (hq : 0 < q) :
    volume (khinchinSet ψ q) = ENNReal.ofReal (min 1 (2 * ψ q)) := by
  let F (x : ℝ) := (q : ℤ) • (x : UnitAddCircle)
  let B := closedBall (0 : UnitAddCircle) (ψ q)
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hF : MeasurePreserving F (volume.restrict (Ioc 0 1)) volume := by
    simpa only [zero_add, F, Function.comp_def] using
      (Measure.measurePreserving_zsmul (volume : Measure UnitAddCircle) hq').comp
        (UnitAddCircle.measurePreserving_mk 0)
  have hinterval : Ioc (0 : ℝ) 1 =ᵐ[volume] Icc 0 1 := Ioc_ae_eq_Icc
  calc
    volume (khinchinSet ψ q) = volume.restrict (Icc 0 1) (F ⁻¹' B) := by
      rw [khinchinSet_eq_preimage hq, Measure.restrict_apply' measurableSet_Icc, inter_comm]
    _ = volume.restrict (Ioc 0 1) (F ⁻¹' B) := by rw [Measure.restrict_congr_set hinterval]
    _ = volume B := hF.measure_preimage isClosed_closedBall.measurableSet.nullMeasurableSet
    _ = _ := AddCircle.volume_closedBall 1 (ψ q)

/-- An upper bound valid at every denominator, including zero. -/
theorem volume_khinchinSet_le (ψ : ℕ → ℝ) (q : ℕ) :
    volume (khinchinSet ψ q) ≤ ENNReal.ofReal (2 * ψ q) := by
  obtain rfl | hq := Nat.eq_zero_or_pos q
  · simp
  rw [volume_khinchinSet _ hq]
  exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

/-- Finite sum of the positive parts of the approximation parameters gives a null limsup. -/
theorem volume_khinchinLimsup_eq_zero {ψ : ℕ → ℝ} (hs : (∑' q, ENNReal.ofReal (ψ q)) ≠ ∞) :
    volume (khinchinLimsup ψ) = 0 := by
  rw [khinchinLimsup_def]
  apply measure_limsup_atTop_eq_zero
  have h : (∑' q, ENNReal.ofReal (2 * ψ q)) ≠ ∞ := by
    simp only [ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs
  exact ne_top_of_le_ne_top h (tsum_le_tsum (volume_khinchinSet_le ψ))

end TauCeti.DuffinSchaeffer
