/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Lévy–Khintchine triplets

We define `LevyTriplet` on the real line, using Mathlib's measures and Lebesgue integral.

For `c : ℝ≥0` and a triplet `T = (b, σ², ν)`, the triplet `c • T = (c b, c σ², c ν)` is again a
triplet: `c ν` has no atom at `0`, and `∫ min 1 x² d(c ν) = c ∫ min 1 x² dν` is finite. This is
the triplet of the law at time `c` of a Lévy process whose law at time `1` has triplet `T`.

## Main definitions

* `TauCeti.LevyTriplet`: a real Lévy–Khintchine triplet `(b, σ², ν)`.
* `TauCeti.LevyTriplet.instMulAction`: the componentwise action of `ℝ≥0` on triplets.
* `TauCeti.LevyTriplet.restrict T s`: the triplet `(b, σ², ν|_s)`.

## Main results

* `TauCeti.LevyTriplet.measure_abs_ge_lt_top`: `ν {x | r ≤ |x|} < ∞` for `r > 0`, so that
  `T.restrict {x | r ≤ |x|}` has a finite Lévy measure
  (`TauCeti.LevyTriplet.isFiniteMeasure_restrict_levyMeasure`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- A real Lévy–Khintchine triplet with truncation `x * 1_{|x| ≤ 1}`
(Kallenberg, *Foundations of Modern Probability*, Corollary 7.6). The Lévy-measure
conditions are those of Klenke, *Probability Theory*, Definition 16.16. -/
@[ext]
structure LevyTriplet where
  /-- The drift coefficient for the chosen truncation. -/
  drift : ℝ
  /-- The Gaussian variance. -/
  gaussVar : ℝ≥0
  /-- The jump measure on `ℝ`. -/
  levyMeasure : Measure ℝ
  /-- The jump measure has no atom at `0`. This is independent of the moment bound:
`δ₀` satisfies the bound but not this field. -/
  measure_zero : levyMeasure {0} = 0
  /-- The jump measure integrates `min 1 (x ^ 2)`. Counting measure on the positive
integers has no atom at `0` but violates this bound. -/
  lintegral_min_lt_top : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂levyMeasure < ∞

/-- The truncation sets for Lévy measures increase as the cutoff decreases. -/
theorem monotone_setOf_inv_add_one_le_abs :
    Monotone fun n : ℕ ↦ {x : ℝ | ((n : ℝ) + 1)⁻¹ ≤ |x|} :=
  fun m n hmn x hx ↦ le_trans (by gcongr) (Set.mem_ofPred_eq ▸ hx)

/-- The truncation sets for Lévy measures exhaust the punctured real line. -/
theorem iUnion_setOf_inv_add_one_le_abs :
    ⋃ n : ℕ, {x : ℝ | ((n : ℝ) + 1)⁻¹ ≤ |x|} = {0}ᶜ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨n, hn⟩ h₀ ↦ ?_, fun hx ↦ ?_⟩
  · rw [h₀, abs_zero] at hn
    exact hn.not_gt (by positivity)
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hx)
    exact ⟨n, by simpa using hn.le⟩

namespace LevyTriplet

/-- The triplet `c • T = (c b, c σ², c ν)` of a nonnegative multiple. -/
instance : SMul ℝ≥0 LevyTriplet where
  smul c T :=
    { drift := c * T.drift
      gaussVar := c * T.gaussVar
      levyMeasure := c • T.levyMeasure
      measure_zero := by simp [T.measure_zero]
      lintegral_min_lt_top := by
        rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top T.lintegral_min_lt_top }

variable (c : ℝ≥0) (T : LevyTriplet)

/-- The drift of `c • T` is `c` times the drift of `T`. -/
@[simp]
theorem smul_drift : (c • T).drift = c * T.drift :=
  (rfl)

/-- The Gaussian variance of `c • T` is `c` times the Gaussian variance of `T`. -/
@[simp]
theorem smul_gaussVar : (c • T).gaussVar = c * T.gaussVar :=
  (rfl)

/-- The Lévy measure of `c • T` is `c` times the Lévy measure of `T`. -/
@[simp]
theorem smul_levyMeasure : (c • T).levyMeasure = c • T.levyMeasure :=
  (rfl)

/-- Nonnegative reals act on triplets componentwise. -/
instance instMulAction : MulAction ℝ≥0 LevyTriplet where
  one_smul T := by ext <;> simp
  mul_smul c d T := by ext <;> simp [mul_assoc, mul_smul]

/-- A Lévy measure gives finite mass to `{x | r ≤ |x|}` for every `r > 0`, since `min 1 x²` is
at least `min 1 r² > 0` there. -/
theorem measure_abs_ge_lt_top (T : LevyTriplet) {r : ℝ} (hr : 0 < r) :
    T.levyMeasure {x | r ≤ |x|} < ∞ := by
  have hpos : ENNReal.ofReal (min 1 (r ^ 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (lt_min one_pos (by positivity))).ne'
  have hsub : {x : ℝ | r ≤ |x|} ⊆
      {x | ENNReal.ofReal (min 1 (r ^ 2)) ≤ ENNReal.ofReal (min 1 (x ^ 2))} := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx ⊢
    rw [← sq_abs x]
    gcongr
  refine ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top T.lintegral_min_lt_top.ne
    ((mul_le_mul_right (measure_mono hsub) _).trans
      (mul_meas_ge_le_lintegral₀ (by fun_prop) _))) hpos

open Filter Set in
/-- If the Lévy measure is infinite, the masses of the sets `{|x| ≥ (n + 1)⁻¹}` tend to `∞`. -/
theorem tendsto_measureReal_setOf_le_abs (T : LevyTriplet)
    (hν : T.levyMeasure univ = ∞) :
    Tendsto (fun n : ℕ ↦ T.levyMeasure.real {x | ((n : ℝ) + 1)⁻¹ ≤ |x|}) atTop atTop := by
  have hlim := tendsto_measure_iUnion_atTop (μ := T.levyMeasure)
    monotone_setOf_inv_add_one_le_abs
  rw [iUnion_setOf_inv_add_one_le_abs, measure_compl (measurableSet_singleton 0)
    (by simp [T.measure_zero]), hν, T.measure_zero, tsub_zero] at hlim
  refine tendsto_atTop.2 fun r ↦ ?_
  filter_upwards [hlim.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := r)))] with n hn
  exact (ENNReal.ofReal_le_iff_le_toReal (T.measure_abs_ge_lt_top (by positivity)).ne).1 hn.le

/-- Every Lévy measure is σ-finite, since it is finite away from zero and has no atom there. -/
instance : SigmaFinite T.levyMeasure := by
  refine ⟨⟨⟨fun n ↦ {0} ∪ {x | 1 / (n + 1 : ℝ) ≤ |x|}, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · exact measure_union_lt_top (by simp [T.measure_zero]) (T.measure_abs_ge_lt_top (by positivity))
  · refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
    by_cases hx : x = 0
    · exact ⟨0, Or.inl hx⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hx)
    exact ⟨n, Or.inr hn.le⟩

/-- The triplet `(b, σ², ν|_s)`: the Lévy measure of `T` restricted to `s`, with the same drift
and Gaussian variance. -/
def restrict (T : LevyTriplet) (s : Set ℝ) : LevyTriplet where
  drift := T.drift
  gaussVar := T.gaussVar
  levyMeasure := T.levyMeasure.restrict s
  measure_zero := nonpos_iff_eq_zero.1 (T.measure_zero ▸ Measure.restrict_apply_le s {0})
  lintegral_min_lt_top :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt T.lintegral_min_lt_top

variable (s : Set ℝ)

/-- The drift of `T.restrict s` is the drift of `T`. -/
@[simp]
theorem restrict_drift : (T.restrict s).drift = T.drift :=
  (rfl)

/-- The Gaussian variance of `T.restrict s` is the Gaussian variance of `T`. -/
@[simp]
theorem restrict_gaussVar : (T.restrict s).gaussVar = T.gaussVar :=
  (rfl)

/-- The Lévy measure of `T.restrict s` is the restriction of the Lévy measure of `T`. -/
@[simp]
theorem restrict_levyMeasure : (T.restrict s).levyMeasure = T.levyMeasure.restrict s :=
  (rfl)

/-- Restricting a triplet to `{x | r ≤ |x|}`, `r > 0`, leaves a finite Lévy measure. -/
theorem isFiniteMeasure_restrict_levyMeasure {r : ℝ} (hr : 0 < r) :
    IsFiniteMeasure (T.restrict {x | r ≤ |x|}).levyMeasure :=
  ⟨by
    rw [restrict_levyMeasure, Measure.restrict_apply_univ]
    exact T.measure_abs_ge_lt_top hr⟩

end LevyTriplet

end TauCeti
