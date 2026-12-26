/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# `Lᵖ` seminorms of different exponents are not comparable for a Haar measure

On a finite measure space the `Lᵖ` seminorms decrease in strength as `p` decreases:
`‖f‖_p ≤ c ‖f‖_q` for `p ≤ q` (`MeasureTheory.exists_eLpNorm_le_mul_eLpNorm_of_le`). For an
additive Haar measure `μ` on a nontrivial finite-dimensional real normed space, for instance
Lebesgue measure on `ℝᵈ`, `d ≥ 1`, there is no comparison in either direction: for exponents
`p ≠ r` with `r ≠ 0`, no inequality `‖f‖_r ≤ C ‖f‖_p` holds for all `f` in any `L^q(μ)`
(`MeasureTheory.Measure.not_exists_eLpNorm_le_mul_eLpNorm`).

The witnesses are the indicators of balls
(`MeasureTheory.Measure.exists_mul_eLpNorm_indicator_ball_lt`). A ball `B` of measure `m` has
`‖1_B‖_p = m^{1/p}`, so the ratio `‖1_B‖_r / ‖1_B‖_p = m^{1/r - 1/p}` is unbounded as `m` tends to
`0` or to `∞`, whichever makes the exponent negative. Since `μ (B(0, ε)) = εᵈ μ (B(0, 1))` with
`d ≥ 1`, every value `m > 0` is the measure of a ball, and the ball of measure
`m = (C + 1) ^ (1 / (1/r - 1/p))` has `m^{1/r} = (C + 1) m^{1/p}`.

The class `Lᵖ(μ)` itself does not depend on which additive Haar measure `μ` is used
(`MeasureTheory.MemLp.of_isAddHaarMeasure`, `MeasureTheory.memLp_iff_of_isAddHaarMeasure`): on a
second countable locally compact group two of them differ by a finite factor
(`MeasureTheory.Measure.isAddLeftInvariant_eq_smul`). The seminorms over any set are then
proportional (`MeasureTheory.eLpNorm_restrict_eq_addHaarScalarFactor_rpow_smul`), so an estimate
between `Lᵖ` seminorms proved for one Haar measure holds for every other, with another constant.
-/

public section

open MeasureTheory Metric
open scoped ENNReal NNReal

namespace MeasureTheory

variable {G ε : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace ε] [ENorm ε] {p : ℝ≥0∞} {f : G → ε}

/-- **`Lᵖ` membership does not depend on the choice of Haar measure.** On a second countable
locally compact group, a function in `Lᵖ` for one additive Haar measure is in `Lᵖ` for every other,
since the two differ by a finite factor. -/
theorem MemLp.of_isAddHaarMeasure {μ : Measure G} [μ.IsAddHaarMeasure] (ν : Measure G)
    [ν.IsAddHaarMeasure] (hf : MemLp f p μ) : MemLp f p ν := by
  rw [Measure.isAddLeftInvariant_eq_smul ν μ]
  exact hf.smul_measure_nnreal

/-- On a second countable locally compact group, all additive Haar measures define the same `Lᵖ`
class. -/
theorem memLp_iff_of_isAddHaarMeasure (μ ν : Measure G) [μ.IsAddHaarMeasure]
    [ν.IsAddHaarMeasure] : MemLp f p μ ↔ MemLp f p ν :=
  ⟨fun h => h.of_isAddHaarMeasure ν, fun h => h.of_isAddHaarMeasure μ⟩

/-- `Lᵖ` membership on a set `s` does not depend on the choice of additive Haar measure. -/
theorem MemLp.restrict_of_isAddHaarMeasure {μ : Measure G} [μ.IsAddHaarMeasure] {s : Set G}
    (ν : Measure G) [ν.IsAddHaarMeasure] (hf : MemLp f p (μ.restrict s)) :
    MemLp f p (ν.restrict s) := by
  rw [Measure.isAddLeftInvariant_eq_smul ν μ, Measure.restrict_smul]
  exact hf.smul_measure_nnreal

/-- **The `Lᵖ` seminorms on a set for two Haar measures are proportional.** On a second countable
locally compact group, the `Lᵖ` seminorm over a set `s` for the additive Haar measure `μ` is
`c ^ (1 / p)` times the one for the additive Haar measure `ν`, where `μ = c • ν`. The factor depends
neither on the function nor on `s`. -/
theorem eLpNorm_restrict_eq_addHaarScalarFactor_rpow_smul (μ ν : Measure G) [μ.IsAddHaarMeasure]
    [ν.IsAddHaarMeasure] (f : G → ε) (p : ℝ≥0∞) (s : Set G) :
    eLpNorm f p (μ.restrict s) =
      μ.addHaarScalarFactor ν ^ p.toReal⁻¹ • eLpNorm f p (ν.restrict s) := by
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul μ ν]
  rw [Measure.restrict_smul]
  exact eLpNorm_smul_measure_of_ne_zero'
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν).ne' f p _

end MeasureTheory

namespace MeasureTheory.Measure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F]

/-- **Indicators of balls separate two `Lᵖ` norms.** Let `μ` be an additive Haar measure on a
nontrivial finite-dimensional real normed space and let `p ≠ r` be exponents with `r ≠ 0`. For
every constant `C` and every `c ≠ 0` there is a ball `B` centred at `0` with
`C ‖c 1_B‖_p < ‖c 1_B‖_r`. -/
theorem exists_mul_eLpNorm_indicator_ball_lt {p r : ℝ≥0∞} (hr : r ≠ 0) (hpr : p ≠ r) (C : ℝ≥0)
    {c : F} (hc : c ≠ 0) :
    ∃ ε > 0, C * eLpNorm ((ball (0 : E) ε).indicator fun _ ↦ c) p μ <
      eLpNorm ((ball (0 : E) ε).indicator fun _ ↦ c) r μ := by
  rcases eq_or_ne p 0 with rfl | hp
  · -- At `p = 0` the left side vanishes and the right side is positive.
    refine ⟨1, one_pos, ?_⟩
    rw [eLpNorm_exponent_zero, mul_zero, eLpNorm_indicator_const'
      measurableSet_ball.nullMeasurableSet (measure_ball_pos μ 0 one_pos).ne' hr]
    · exact ENNReal.mul_pos (eNorm_ne_zero.2 hc)
        (ENNReal.rpow_pos (measure_ball_pos μ 0 one_pos) measure_ball_lt_top.ne).ne'
    · exact aestronglyMeasurable_const.indicator measurableSet_ball
  set a : ℝ := 1 / r.toReal
  set b : ℝ := 1 / p.toReal
  have hab : a - b ≠ 0 := fun h ↦ hpr <| by
    have h' : (r⁻¹).toReal = (p⁻¹).toReal := by
      simpa only [a, b, one_div, ENNReal.toReal_inv] using sub_eq_zero.1 h
    exact (inv_inj.1 ((ENNReal.toReal_eq_toReal_iff' (ENNReal.inv_ne_top.2 hr)
      (ENNReal.inv_ne_top.2 hp)).1 h')).symm
  -- A ball of measure `t = (C + 1) ^ (1 / (a - b))`, so that `t ^ a = (C + 1) t ^ b`.
  set t : ℝ := ((C : ℝ) + 1) ^ (a - b)⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have hta : t ^ a = ((C : ℝ) + 1) * t ^ b := by
    rw [show a = (a - b) + b by ring, Real.rpow_add ht, ← Real.rpow_mul (by positivity),
      inv_mul_cancel₀ hab, Real.rpow_one]
  obtain ⟨ε, hε₀, hball⟩ :=
    μ.exists_nonneg_addHaar_ball_eq (m := ENNReal.ofReal t) ENNReal.ofReal_ne_top
  -- The radius is positive, since the ball of radius `0` is empty and `t > 0`.
  have hε : 0 < ε := hε₀.lt_of_ne fun h ↦ by
    subst h
    exact ht.not_ge (by simpa using hball)
  have hs : NullMeasurableSet (ball (0 : E) ε) μ := measurableSet_ball.nullMeasurableSet
  have hμs : μ (ball (0 : E) ε) ≠ 0 := (measure_ball_pos μ 0 hε).ne'
  have hC₁ : ENNReal.ofReal ((C : ℝ) + 1) = (C : ℝ≥0∞) + 1 := by
    rw [ENNReal.ofReal_add C.coe_nonneg zero_le_one, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_one]
  have hK₀ : ‖c‖ₑ * ENNReal.ofReal (t ^ b) ≠ 0 :=
    mul_ne_zero (eNorm_ne_zero.2 hc) (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ht b)).ne'
  have hK : ‖c‖ₑ * ENNReal.ofReal (t ^ b) ≠ ∞ :=
    ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top
  refine ⟨ε, hε, ?_⟩
  rw [eLpNorm_indicator_const' hs hμs hp, eLpNorm_indicator_const' hs hμs hr, hball,
    ENNReal.ofReal_rpow_of_pos ht, ENNReal.ofReal_rpow_of_pos ht, hta,
    ENNReal.ofReal_mul (by positivity), hC₁, mul_left_comm ‖c‖ₑ]
  exact ENNReal.mul_lt_mul_left hK₀ hK (ENNReal.lt_add_right ENNReal.coe_ne_top one_ne_zero)

/-- **No two `Lᵖ` norms are comparable for a Haar measure.** Let `μ` be an additive Haar measure on
a nontrivial finite-dimensional real normed space, let `p ≠ r` be exponents with `r ≠ 0` and let
`q` be any exponent. There is no constant `C` with `‖f‖_r ≤ C ‖f‖_p` for every `f ∈ L^q(μ)`. -/
theorem not_exists_eLpNorm_le_mul_eLpNorm [Nontrivial F] (q : ℝ≥0∞) {p r : ℝ≥0∞} (hr : r ≠ 0)
    (hpr : p ≠ r) :
    ¬ ∃ C : ℝ≥0, ∀ f : Lp F q μ, eLpNorm f r μ ≤ C * eLpNorm f p μ := by
  rintro ⟨C, hC⟩
  obtain ⟨c, hc⟩ := exists_ne (0 : F)
  obtain ⟨ε, -, hε⟩ := exists_mul_eLpNorm_indicator_ball_lt μ hr hpr C hc
  have h := hC (indicatorConstLp q (s := ball (0 : E) ε) measurableSet_ball.nullMeasurableSet
    (measure_ball_lt_top (μ := μ)).ne c)
  rw [eLpNorm_congr_ae indicatorConstLp_coeFn, eLpNorm_congr_ae indicatorConstLp_coeFn] at h
  exact hε.not_ge h

end MeasureTheory.Measure
