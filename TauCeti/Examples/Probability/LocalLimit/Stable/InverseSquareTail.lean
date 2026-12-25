/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.Stable.InverseSquareTail
public import Mathlib.Probability.Distributions.Pareto
public import TauCeti.Probability.LocalLimit.MaximalSpan.One
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Example: a local limit theorem at the scale `√(n log n)`

Let `Y` have the Pareto law with `P(Y > x) = x⁻²` for `x ≥ 1`. The integer law of `⌈Y⌉` has
`P(⌈Y⌉ > k) = k⁻²` for the integers `k ≥ 1`, so it is one-sided, has infinite variance, and
`x² P(⌈Y⌉ > x) → 1`. It has maximal span one, since it charges `2` and `3`. The sums `S n` of
independent variables with this law and mean `m` satisfy
`√(n log n) P(S n = k) - g((k - n m) / √(n log n)) → 0` uniformly in the integer `k`, with `g` the
standard normal density.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace TauCeti.Examples.InverseSquareTailLocalLimit

/-- The law of `⌈Y⌉`, for `Y` with the Pareto law of threshold `1` and shape `2`. -/
noncomputable def ceilPareto : Measure ℤ :=
  (paretoMeasure 1 2).map Int.ceil

/-- Unfolding `ceilPareto`. -/
theorem ceilPareto_def : ceilPareto = (paretoMeasure 1 2).map Int.ceil :=
  (rfl)

instance : IsProbabilityMeasure ceilPareto := by
  have := isProbabilityMeasure_paretoMeasure one_pos two_pos
  rw [ceilPareto_def]
  exact (Measure.isProbabilityMeasure_map_iff Int.measurable_ceil.aemeasurable).2 inferInstance

/-- The tail at an integer `k ≥ 1` is `k⁻²`. -/
theorem ceilPareto_real_Ioi {k : ℤ} (hk : 1 ≤ k) :
    ceilPareto.real (Ioi k) = ((k : ℝ) ^ 2)⁻¹ := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpre : (Int.ceil : ℝ → ℤ) ⁻¹' Ioi k = Ioi (k : ℝ) := by
    ext y
    simp [Int.lt_ceil]
  rw [ceilPareto_def, map_measureReal_apply Int.measurable_ceil measurableSet_Ioi, hpre,
    Probability.measureReal_paretoMeasure_Ioi zero_le_one two_pos hk']
  simp

/-- The integers `k + 1 ≥ 2` have positive mass. -/
theorem ceilPareto_singleton_ne_zero {k : ℤ} (hk : 1 ≤ k) : ceilPareto {k + 1} ≠ 0 := by
  intro h0
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have hsub : Ioi k ⊆ {k + 1} ∪ Ioi (k + 1) := fun j (hj : k < j) ↦
    (Int.add_one_le_iff.2 hj).eq_or_lt.imp Eq.symm id
  have hle := (measureReal_mono (μ := ceilPareto) hsub).trans (measureReal_union_le _ _)
  rw [(measureReal_eq_zero_iff (by finiteness)).2 h0, zero_add, ceilPareto_real_Ioi hk,
    ceilPareto_real_Ioi (by omega)] at hle
  refine hle.not_gt (inv_strictAnti₀ (by positivity) ?_)
  push_cast
  gcongr
  exact lt_add_one _

/-- The law has maximal span one. -/
theorem hasMaximalSpanOne_ceilPareto : ceilPareto.HasMaximalSpanOne :=
  Measure.hasMaximalSpanOne_of_measure_singleton_ne_zero_of_measure_singleton_add_one_ne_zero
    (ceilPareto_singleton_ne_zero le_rfl) (ceilPareto_singleton_ne_zero (by norm_num))

/-- The tail is asymptotic to `x⁻²`: `x² P(|⌈Y⌉| > x) = (x / ⌊x⌋)² → 1`. -/
theorem tendsto_sq_mul_ceilPareto_real :
    Tendsto (fun x : ℝ ↦ x ^ 2 * ceilPareto.real {k | x < |(k : ℝ)|}) atTop (𝓝 1) := by
  have hlim := ((tendsto_nat_floor_div_atTop (R := ℝ)).inv₀ one_ne_zero).pow 2
  rw [inv_one, one_pow] at hlim
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun x hx ↦ ?_)
  have hae : {k : ℤ | x < |(k : ℝ)|} =ᵐ[ceilPareto] Ioi ⌊x⌋ := by
    have hpos : ∀ᵐ k ∂ceilPareto, 0 ≤ k := by
      rw [ceilPareto_def]
      refine (ae_map_iff Int.measurable_ceil.aemeasurable (measurableSet_Ici (a := (0 : ℤ)))).2 ?_
      filter_upwards [Probability.ae_paretoMeasure_mem_Ici 1 2] with y hy
      exact Int.ceil_nonneg (zero_le_one.trans hy)
    filter_upwards [hpos] with k hk
    simp only [mem_Ioi, abs_of_nonneg (Int.cast_nonneg hk : (0 : ℝ) ≤ k), Int.floor_lt]
  dsimp only
  rw [measureReal_congr hae, ceilPareto_real_Ioi (Int.le_floor.2 (by simpa using hx)),
    ← natCast_floor_eq_intCast_floor (zero_le_one.trans hx), inv_div, div_pow, div_eq_mul_inv]

/-- **The local limit theorem for `⌈Y⌉`**, at the scale `√(n log n)`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) ceilPareto P) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      |√(n * Real.log n) * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        gaussianPDFReal 0 1 ((k - n * ∫ j, (j : ℝ) ∂ceilPareto) / √(n * Real.log n))| ≤ ε := by
  have hspan : (P.map (X 0)).HasMaximalSpan 0 1 := by
    rw [(hX 0).map_eq, Measure.hasMaximalSpan_one_iff]
    exact hasMaximalSpanOne_ceilPareto
  have htail : Tendsto (fun x : ℝ ↦ x ^ 2 * P.real {ω | x < |(X 0 ω : ℝ)|}) atTop
      (𝓝 (1 : ℝ≥0)) := by
    refine tendsto_sq_mul_ceilPareto_real.congr fun x ↦ ?_
    rw [(hX 0).measureReal_eq (p := fun k : ℤ ↦ x < |(k : ℝ)|) .of_discrete]
  have hmean : ∫ ω, (X 0 ω : ℝ) ∂P = ∫ j, (j : ℝ) ∂ceilPareto :=
    (hX 0).integral_comp (f := fun j : ℤ ↦ (j : ℝ)) (by fun_prop)
  simpa [hmean] using hindep.localLimit_lattice_of_tendsto_sq_mul_tail
    (fun i ↦ (hX i).identDistrib (hX 0)) hspan one_ne_zero htail

end TauCeti.Examples.InverseSquareTailLocalLimit
