/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
public import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.Average.Tendsto
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Lower semicontinuity of Riesz potentials and the punctured lower limit

The Riesz potential `I_α f (x) = ∫⁻ ‖x - y‖ ^ (α - n) ‖f y‖ dμ(y)` of a function whose extended
norm is a.e.-measurable with respect to an arbitrary measure is a lower semicontinuous function
of `x`; for `f = 1` this is the lower semicontinuity of the potential `U^μ_α` of a positive
measure `μ`.

For `0 < α < n`, where `n` is the dimension, the potential of a function with a.e.-measurable
extended norm at every point `x` moreover equals its lower limit at points `y → x` with `y ≠ x`.
The inequality `≤` is the lower semicontinuity; for `≥`, the means of the potential over small
balls around `x` tend to its value at `x` (lower semicontinuity at an infinite value, and dominated
convergence at a finite value with a uniform bound on the ball means of the kernel), and a mean
over a ball bounds the infimum over the ball minus its centre.

## Main declarations

* `TauCeti.lowerSemicontinuous_rieszPotential`: the Riesz potential is lower semicontinuous.
* `TauCeti.exists_setLAverage_enorm_sub_rpow_le_ofReal_mul`: for `0 < α < n`, ball means of the
  Riesz kernel are bounded by a fixed constant multiple of its value at the centre.
* `TauCeti.tendsto_setLAverage_rieszPotential`: for `0 < α < n`, ball means of a potential
  converge to its value.
* `TauCeti.rieszPotential_eq_liminf_nhdsNE`: the potential equals its punctured lower limit.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Chapter I, §3, (1.3.7), p. 59.
-/

public section

namespace TauCeti

open MeasureTheory Filter Topology Module
open scoped ENNReal

section Semicontinuity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [ENorm F]

/-- **Lower semicontinuity of Riesz potentials.** For every measure `μ`, every order `α` and every
`f` whose extended norm is almost everywhere measurable, the Riesz potential `I_α f` is a lower
semicontinuous function, with values in `ℝ≥0∞`. With `f = 1` this is the lower semicontinuity of
the potential of the measure `μ` (Landkof, (1.3.7), p. 59). -/
theorem lowerSemicontinuous_rieszPotential (μ : Measure E) (α : ℝ) {f : E → F}
    (hf : AEMeasurable (fun y => ‖f y‖ₑ) μ) : LowerSemicontinuous (rieszPotential μ α f) := by
  intro x
  have h_def : rieszPotential μ α f =
      fun z => ∫⁻ y, ‖z - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ :=
    funext fun z => rieszPotential_def μ α f z
  rw [h_def]
  apply lowerSemicontinuousAt_lintegral
  · intro z
    exact (by fun_prop : Continuous fun y : E =>
      ‖z - y‖ₑ ^ (α - finrank ℝ E)).measurable.aemeasurable.mul hf
  · exact ae_of_all μ fun y => by
      rw [lowerSemicontinuousAt_iff_le_liminf]
      calc
        _ ≤ Filter.liminf (fun z : E => ‖z - y‖ₑ ^ (α - finrank ℝ E)) (𝓝 x) * ‖f y‖ₑ :=
          mul_le_mul_left (by fun_prop : Continuous fun z : E =>
            ‖z - y‖ₑ ^ (α - finrank ℝ E)).continuousAt.lowerSemicontinuousAt.le_liminf _
        _ ≤ Filter.liminf
            (fun z : E => ‖z - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ) (𝓝 x) := by
          -- The second factor may be `∞`, so continuity of the product is not available.
          have h := ENNReal.le_liminf_mul (f := 𝓝 x)
            (u := fun z : E => ‖z - y‖ₑ ^ (α - finrank ℝ E)) (v := fun _ => ‖f y‖ₑ)
          -- Normalize pointwise multiplication of functions in `ENNReal.le_liminf_mul`.
          change Filter.liminf (fun z : E => ‖z - y‖ₑ ^ (α - finrank ℝ E)) (𝓝 x) *
            Filter.liminf (fun _ : E => ‖f y‖ₑ) (𝓝 x) ≤ Filter.liminf
              (fun z : E => ‖z - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ) (𝓝 x) at h
          simpa using h

end Semicontinuity

section SigmaFinite

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- A measure against which a nonpositive power of the distance to some point has finite integral
is σ-finite. -/
theorem sigmaFinite_of_lintegral_enorm_sub_rpow_ne_top {μ : Measure E} {s : ℝ} (hs : s ≤ 0)
    {x : E} (hU : ∫⁻ z, ‖x - z‖ₑ ^ s ∂μ ≠ ∞) : SigmaFinite μ := by
  have hpos : {z : E | 0 < ‖x - z‖ₑ ^ s} = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro z
    by_cases hz : x - z = 0
    · rcases hs.eq_or_lt with rfl | hs
      · simp
      · simp [hz, ENNReal.zero_rpow_of_neg hs]
    · exact ENNReal.rpow_pos (eNorm_pos.2 hz) eNorm_ne_top
  have hσ := sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top (μ := μ)
    (f := fun z ↦ ‖x - z‖ₑ ^ s) (p := 1)
    (by fun_prop : Continuous fun z : E ↦ ‖x - z‖ₑ ^ s).measurable.aemeasurable
    zero_lt_one (by simpa using hU)
  rwa [hpos, Measure.restrict_univ] at hσ

end SigmaFinite

section PuncturedLiminf

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [ENorm F]

/-- A Riesz potential weighted by `‖f‖ₑ` is the unweighted potential for the measure with density
`‖f‖ₑ`. -/
private lemma rieszPotential_eq_rieszPotential_withDensity (μ : Measure E) (α : ℝ) {f : E → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) :
    rieszPotential μ α f =
      rieszPotential (μ.withDensity fun y ↦ ‖f y‖ₑ) α (fun _ : E ↦ (1 : ℝ)) := by
  funext x
  rw [rieszPotential_def, rieszPotential_def]
  simp only [eNorm_one, mul_one]
  rw [lintegral_withDensity_eq_lintegral_mul₀ hf (by fun_prop)]
  apply lintegral_congr
  intro y
  rw [Pi.mul_apply, mul_comm]

/-- For `SFinite` measures `μ` and `ν`, the mean over any set `s` of a Riesz potential is the
integral over `μ.withDensity (fun y ↦ ‖f y‖ₑ)` of the means of its kernel. -/
theorem setLAverage_rieszPotential {ν : Measure E} [SFinite ν] (μ : Measure E) [SFinite μ]
    (α : ℝ) {f : E → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) (s : Set E) :
    (⨍⁻ y in s, rieszPotential μ α f y ∂ν) =
      ∫⁻ z, ⨍⁻ y in s, ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ∂ν
        ∂(μ.withDensity fun y ↦ ‖f y‖ₑ) := by
  rw [rieszPotential_eq_rieszPotential_withDensity μ α hf]
  have hm : Measurable (Function.uncurry fun z y : E ↦
      ‖y - z‖ₑ ^ (α - Module.finrank ℝ E)) := by fun_prop
  simp only [rieszPotential_def, eNorm_one, mul_one, setLAverage_eq, div_eq_mul_inv]
  rw [← lintegral_lintegral_swap (μ := μ.withDensity fun y ↦ ‖f y‖ₑ)
    (ν := ν.restrict s) hm.aemeasurable]
  have hmr : Measurable (fun z : E ↦ ∫⁻ y in s,
      ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ∂ν) :=
    hm.lintegral_prod_right' (ν := ν.restrict s)
  rw [lintegral_mul_const _ hmr]

/-- For `α < finrank ℝ E` and `2 * r ≤ ‖x - z‖`, the Riesz-kernel ball mean is bounded by
`2 ^ (finrank ℝ E - α)` times its value at `x`. -/
private lemma setLAverage_enorm_sub_rpow_le_of_two_mul_le_norm {ν : Measure E}
    [ν.IsAddHaarMeasure] {α : ℝ} (hαn : α < Module.finrank ℝ E) {x z : E} {r : ℝ}
    (hr : 0 < r) (h : 2 * r ≤ ‖x - z‖) :
    (⨍⁻ y in Metric.ball x r, ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ∂ν) ≤
      ENNReal.ofReal (2 ^ ((Module.finrank ℝ E : ℝ) - α)) *
        ‖x - z‖ₑ ^ (α - Module.finrank ℝ E) := by
  have hs : α - (Module.finrank ℝ E : ℝ) < 0 := sub_neg.2 hαn
  have hnorm : 0 < ‖x - z‖ := (mul_pos (by norm_num) hr).trans_le h
  have hpt : ∀ y ∈ Metric.ball x r, ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ≤
      ENNReal.ofReal (2 ^ ((Module.finrank ℝ E : ℝ) - α)) *
        ‖x - z‖ₑ ^ (α - Module.finrank ℝ E) := by
    intro y hy
    have hxy : ‖x - y‖ < r := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
    have htri : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
      calc
        ‖x - z‖ = ‖(x - y) + (y - z)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have hbase : ‖x - z‖ / 2 ≤ ‖y - z‖ := by linarith
    have hnormy : 0 < ‖y - z‖ := (div_pos hnorm (by norm_num)).trans_le hbase
    calc
      ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) =
          ENNReal.ofReal (‖y - z‖ ^ (α - Module.finrank ℝ E)) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_pos hnormy]
      _ ≤ ENNReal.ofReal ((‖x - z‖ / 2) ^ (α - Module.finrank ℝ E)) :=
        ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos (by positivity) hbase hs.le)
      _ = _ := by
        rw [Real.div_rpow (norm_nonneg _) (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
          show α - (Module.finrank ℝ E : ℝ) = -((Module.finrank ℝ E : ℝ) - α) by ring,
          neg_neg, ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
          ENNReal.ofReal_rpow_of_pos hnorm]
  calc
    (⨍⁻ y in Metric.ball x r, ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ∂ν) ≤
        ⨍⁻ _y in Metric.ball x r, ENNReal.ofReal (2 ^ ((Module.finrank ℝ E : ℝ) - α)) *
          ‖x - z‖ₑ ^ (α - Module.finrank ℝ E) ∂ν :=
      laverage_mono_ae ((ae_restrict_mem measurableSet_ball).mono hpt)
    _ = _ := setLAverage_const (Metric.measure_ball_pos ν x hr).ne' measure_ball_lt_top.ne _

/-- For `0 < α` and `‖x - z‖ ≤ 2 * r`, the Riesz-kernel integral over `Metric.ball x r` is at most
`ENNReal.ofReal (finrank ℝ E * ν.real (Metric.ball 0 1) * ((3 * r) ^ α / α))`. -/
private lemma setLIntegral_ball_enorm_sub_rpow_le_of_norm_le_two_mul {ν : Measure E}
    [ν.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) {x z : E} {r : ℝ}
    (hr : 0 < r) (h : ‖x - z‖ ≤ 2 * r) :
    (∫⁻ y in Metric.ball x r, ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ∂ν) ≤
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * ν.real (Metric.ball 0 1) *
        ((3 * r) ^ α / α)) := by
  have hsub : Metric.ball x r ⊆ Metric.closedBall z (3 * r) := by
    intro y hy
    rw [Metric.mem_closedBall]
    calc
      dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
      _ ≤ r + 2 * r := add_le_add hy.le (by simpa [dist_eq_norm] using h)
      _ = 3 * r := by ring
  calc
    _ ≤ ∫⁻ y in Metric.closedBall z (3 * r), ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ∂ν :=
      lintegral_mono_set hsub
    _ = ∫⁻ y in Metric.closedBall z (3 * r), ‖z - y‖ₑ ^ (α - Module.finrank ℝ E) ∂ν := by
      simp only [eNorm_sub_rev]
    _ = _ := by
      have hna : (Module.finrank ℝ E : ℝ) + (α - Module.finrank ℝ E) = α := by ring
      simpa only [hna] using setLIntegral_closedBall_enorm_sub_rpow (mu := ν)
        (s := α - (Module.finrank ℝ E : ℝ)) (by linarith) (by positivity : 0 ≤ 3 * r) z

/-- For `0 < α` and `‖x - z‖ ≤ 2 * r`, the Riesz-kernel ball mean is at most an explicit constant
times `r ^ (α - finrank ℝ E)`. -/
private lemma setLAverage_enorm_sub_rpow_le_ofReal_rpow_of_norm_le_two_mul {ν : Measure E}
    [ν.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) {x z : E} {r : ℝ}
    (hr : 0 < r) (h : ‖x - z‖ ≤ 2 * r) :
    (⨍⁻ y in Metric.ball x r, ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ∂ν) ≤
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / α * 3 ^ α *
        r ^ (α - Module.finrank ℝ E)) := by
  have hω : 0 < ν.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos ν 0 one_pos).ne' measure_ball_lt_top.ne
  have hvol : ν (Metric.ball x r) = ENNReal.ofReal (r ^ Module.finrank ℝ E *
      ν.real (Metric.ball (0 : E) 1)) := by
    rw [Measure.addHaar_ball_of_pos ν x hr, ENNReal.ofReal_mul (by positivity), measureReal_def,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hreal : (Module.finrank ℝ E : ℝ) * ν.real (Metric.ball (0 : E) 1) *
      ((3 * r) ^ α / α) / (r ^ Module.finrank ℝ E * ν.real (Metric.ball (0 : E) 1)) =
      (Module.finrank ℝ E : ℝ) / α * 3 ^ α * r ^ (α - Module.finrank ℝ E) := by
    rw [Real.mul_rpow (by norm_num) hr.le, ← Real.rpow_natCast, Real.rpow_sub hr]
    field_simp
  have hint := setLIntegral_ball_enorm_sub_rpow_le_of_norm_le_two_mul (ν := ν) hα hr h
  rw [setLAverage_eq, hvol]
  exact (ENNReal.div_le_div_right hint _).trans_eq (by rw [← ENNReal.ofReal_div_of_pos
    (by positivity), hreal])

/-- For `0 < α < finrank ℝ E` and `‖x - z‖ ≤ 2 * r`, the Riesz-kernel ball mean is bounded by an
explicit constant times its value at `x`. -/
private lemma setLAverage_enorm_sub_rpow_le_of_norm_le_two_mul {ν : Measure E}
    [ν.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hαn : α < Module.finrank ℝ E) {x z : E}
    {r : ℝ} (hr : 0 < r) (h : ‖x - z‖ ≤ 2 * r) :
    (⨍⁻ y in Metric.ball x r, ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ∂ν) ≤
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / α * 3 ^ α *
        2 ^ ((Module.finrank ℝ E : ℝ) - α)) * ‖x - z‖ₑ ^ (α - Module.finrank ℝ E) := by
  have hn : 0 < (Module.finrank ℝ E : ℝ) := hα.trans hαn
  have hs : α - (Module.finrank ℝ E : ℝ) < 0 := sub_neg.2 hαn
  have hC : 0 < (Module.finrank ℝ E : ℝ) / α * 3 ^ α *
      2 ^ ((Module.finrank ℝ E : ℝ) - α) := by positivity
  by_cases hx : x = z
  · subst z
    rw [sub_self, eNorm_zero, ENNReal.zero_rpow_of_neg hs,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hC).ne']
    exact le_top
  have hnorm : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hpow : r ^ (α - Module.finrank ℝ E) ≤
      2 ^ (-(α - Module.finrank ℝ E)) * ‖x - z‖ ^ (α - Module.finrank ℝ E) := by
    calc
      _ ≤ (‖x - z‖ / 2) ^ (α - Module.finrank ℝ E) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hs.le
      _ = _ := by
        rw [Real.div_rpow (norm_nonneg _) (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        ring
  calc
    (⨍⁻ y in Metric.ball x r, ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ∂ν) ≤
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / α * 3 ^ α *
          r ^ (α - Module.finrank ℝ E)) :=
      setLAverage_enorm_sub_rpow_le_ofReal_rpow_of_norm_le_two_mul hα hr h
    _ ≤ ENNReal.ofReal (((Module.finrank ℝ E : ℝ) / α * 3 ^ α *
          2 ^ ((Module.finrank ℝ E : ℝ) - α)) * ‖x - z‖ ^ (α - Module.finrank ℝ E)) := by
      apply ENNReal.ofReal_le_ofReal
      have hm := mul_le_mul_of_nonneg_left hpow
        (show 0 ≤ (Module.finrank ℝ E : ℝ) / α * 3 ^ α by positivity)
      rw [show -(α - (Module.finrank ℝ E : ℝ)) = (Module.finrank ℝ E : ℝ) - α by ring] at hm
      simpa only [mul_assoc] using hm
    _ = _ := by
      rw [ENNReal.ofReal_mul hC.le, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hnorm]

omit [FiniteDimensional ℝ E] in
/-- **Uniform mean bound for the Riesz kernel.** For `0 < α < n`, where `n = finrank ℝ E`, and an
additive Haar measure `ν`, there is a finite constant `C` such that every mean of
`y ↦ ‖y - z‖ₑ ^ (α - n)` over a ball of positive radius centred at `x` is at most `C` times the
value at `x`. -/
theorem exists_setLAverage_enorm_sub_rpow_le_ofReal_mul {ν : Measure E} [ν.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hαn : α < Module.finrank ℝ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x z : E) {r : ℝ}, 0 < r →
      (⨍⁻ y in Metric.ball x r, ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ∂ν) ≤
        ENNReal.ofReal C * ‖x - z‖ₑ ^ (α - Module.finrank ℝ E) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by exact_mod_cast hα.trans hαn)
  let C₀ : ℝ := 2 ^ ((Module.finrank ℝ E : ℝ) - α)
  let C₁ : ℝ := (Module.finrank ℝ E : ℝ) / α * 3 ^ α * C₀
  refine ⟨C₀ + C₁, add_nonneg (by positivity) (by positivity), fun x z r hr ↦ ?_⟩
  rcases le_or_gt (2 * r) ‖x - z‖ with h | h
  · calc
      _ ≤ ENNReal.ofReal C₀ * ‖x - z‖ₑ ^ (α - Module.finrank ℝ E) :=
        setLAverage_enorm_sub_rpow_le_of_two_mul_le_norm hαn hr h
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_right (by dsimp [C₁, C₀]; positivity))) _
  · calc
      _ ≤ ENNReal.ofReal C₁ * ‖x - z‖ₑ ^ (α - Module.finrank ℝ E) :=
        setLAverage_enorm_sub_rpow_le_of_norm_le_two_mul hα hαn hr h.le
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_left (by dsimp [C₁, C₀]; positivity))) _

omit [FiniteDimensional ℝ E] in
/-- **Convergence of ball means of a Riesz potential.** For `0 < α < n`, where
`n = finrank ℝ E`, its means over balls centred at a point converge to its value there as the
radius tends to zero from the right, also when that value is infinite. -/
theorem tendsto_setLAverage_rieszPotential {ν : Measure E} [ν.IsAddHaarMeasure]
    {μ : Measure E} {α : ℝ} (hα : 0 < α) (hαn : α < Module.finrank ℝ E) (x : E) {f : E → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) :
    Tendsto (fun r ↦ ⨍⁻ y in Metric.ball x r, rieszPotential μ α f y ∂ν)
      (𝓝[>] 0) (𝓝 (rieszPotential μ α f x)) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by exact_mod_cast hα.trans hαn)
  by_cases hU : rieszPotential μ α f x = ∞
  · rw [hU]
    refine tendsto_of_le_liminf_of_limsup_le ?_ le_top
    simpa [hU] using LowerSemicontinuousAt.le_liminf_setLAverage_ball
      (lowerSemicontinuous_rieszPotential μ α hf x) ν
  rw [rieszPotential_eq_rieszPotential_withDensity μ α hf] at hU ⊢
  rw [rieszPotential_def] at hU
  simp only [eNorm_one, mul_one] at hU
  have := sigmaFinite_of_lintegral_enorm_sub_rpow_ne_top (sub_neg.2 hαn).le hU
  obtain ⟨C, -, hbound⟩ := exists_setLAverage_enorm_sub_rpow_le_ofReal_mul (ν := ν) hα hαn
  have hm : Measurable (Function.uncurry fun z y : E ↦
      ‖y - z‖ₑ ^ (α - Module.finrank ℝ E)) := by fun_prop
  have hmeas : ∀ᶠ r in 𝓝[>] (0 : ℝ), AEMeasurable
      (fun z ↦ ⨍⁻ y in Metric.ball x r, ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ∂ν)
      (μ.withDensity fun y ↦ ‖f y‖ₑ) := by
    filter_upwards [self_mem_nhdsWithin] with r _
    have hmr : Measurable (fun z ↦ ∫⁻ y in Metric.ball x r,
        ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ∂ν) :=
      hm.lintegral_prod_right' (ν := ν.restrict (Metric.ball x r))
    simpa only [setLAverage_eq, div_eq_mul_inv] using
      (hmr.mul_const (ν (Metric.ball x r))⁻¹).aemeasurable
  have hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂(μ.withDensity fun y ↦ ‖f y‖ₑ),
      (⨍⁻ y in Metric.ball x r, ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ∂ν) ≤
        ENNReal.ofReal C * ‖x - z‖ₑ ^ (α - Module.finrank ℝ E) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ae_of_all _ fun z ↦ hbound x z hr
  have hfin : (∫⁻ z, ENNReal.ofReal C * ‖x - z‖ₑ ^ (α - Module.finrank ℝ E)
      ∂(μ.withDensity fun y ↦ ‖f y‖ₑ)) ≠ ∞ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU
  have hlim : ∀ᵐ z ∂(μ.withDensity fun y ↦ ‖f y‖ₑ), Tendsto
      (fun r ↦ ⨍⁻ y in Metric.ball x r, ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ∂ν) (𝓝[>] 0)
      (𝓝 (‖x - z‖ₑ ^ (α - Module.finrank ℝ E))) := .of_forall fun z ↦
    ContinuousAt.tendsto_setLAverage_ball (by fun_prop)
  have hD := tendsto_lintegral_filter_of_dominated_convergence'
    (μ := μ.withDensity fun y ↦ ‖f y‖ₑ) (l := 𝓝[>] (0 : ℝ))
    (fun z ↦ ENNReal.ofReal C * ‖x - z‖ₑ ^ (α - Module.finrank ℝ E)) hmeas hb hfin hlim
  rw [rieszPotential_def]
  simp only [eNorm_one, mul_one]
  apply hD.congr'
  filter_upwards [self_mem_nhdsWithin] with r _
  simpa using (setLAverage_rieszPotential (ν := ν)
    (μ := μ.withDensity fun y ↦ ‖f y‖ₑ) α (f := fun _ : E ↦ (1 : ℝ)) aemeasurable_const
    (Metric.ball x r)).symm

omit [FiniteDimensional ℝ E] in
/-- **The potential is its punctured lower limit** (Landkof, (1.3.7), p. 59). For `0 < α < n`,
where `n = finrank ℝ E`, and `f` with a.e.-measurable extended norm, the Riesz potential of `f`
with respect to `μ` at `x` is its lower limit at points `y → x` with `y ≠ x`. -/
theorem rieszPotential_eq_liminf_nhdsNE {α : ℝ} (hα : 0 < α) (hαn : α < Module.finrank ℝ E)
    (μ : Measure E) (x : E) {f : E → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) :
    rieszPotential μ α f x = liminf (rieszPotential μ α f) (𝓝[≠] x) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by exact_mod_cast hα.trans hαn)
  rw [rieszPotential_eq_rieszPotential_withDensity μ α hf]
  set U := rieszPotential (μ.withDensity fun y ↦ ‖f y‖ₑ) α (fun _ : E ↦ (1 : ℝ))
  refine le_antisymm ((lowerSemicontinuousAt_iff_le_liminf.1
    (lowerSemicontinuous_rieszPotential (μ.withDensity fun y ↦ ‖f y‖ₑ) α
      (f := fun _ : E ↦ (1 : ℝ)) aemeasurable_const x)).trans
    (liminf_le_liminf_of_le nhdsWithin_le_nhds)) ?_
  -- Below the punctured `liminf`, `U` is eventually larger; so are its means over small balls,
  -- which tend to `U x`.
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (eventually_lt_of_lt_liminf hb)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by exact_mod_cast hα.trans hαn)
  refine ge_of_tendsto
    (tendsto_setLAverage_rieszPotential (ν := Measure.addHaar) hα hαn x aemeasurable_const) ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  have hne : ∀ᵐ y ∂(Measure.addHaar : Measure E).restrict (Metric.ball x r), b ≤ U y := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton x))] with y hy hyx
    exact (hsub ⟨Metric.ball_subset_ball hr.2.le hy, hyx⟩).le
  calc
    b = ⨍⁻ _y in Metric.ball x r, b ∂Measure.addHaar :=
      (setLAverage_const (Metric.measure_ball_pos _ x hr.1).ne' measure_ball_lt_top.ne b).symm
    _ ≤ _ := laverage_mono_ae hne

end PuncturedLiminf

end TauCeti
