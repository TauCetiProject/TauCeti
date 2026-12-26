/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.Stable.PowerTail
public import TauCeti.Probability.Distributions.Pareto.Basic
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Pareto.Support
import TauCeti.Probability.Distributions.Stable.Levy

/-!
# Local limit theorems for laws with a power-law tail

## Integer laws of any span

Let `Y` have the Pareto law on `[1, ∞)` with `P(Y > y) = y ^ (-α)` for `y ≥ 1`. For integers `c` and
`d > 0` the integer variable `c + d ⌊Y⌋` has maximal span `d` on `c + dℤ`, and its right tail
satisfies `x ^ α P(c + d ⌊Y⌋ > x) → d ^ α`, while its left tail vanishes from some point on. So the
local limit theorems for power-law tails apply with skewness `β = 1` and the scale `s` given by
`2 C_α s ^ α = d ^ α`, where `C_α = stableTailConstant α`. Below, `Sₙ` is the sum of the first `n`
summands and `f` is the density of the stable law `stableMeasure α 1 s (s tan (π α / 2))`.

* For `0 < α < 1`, `n ^ (1 / α) / d · P(Sₙ = k)` is uniformly close to `f (k / n ^ (1 / α))` over
  the `k` in `n c + dℤ`, without centering.
* For `1 < α < 2` the same holds with `k - n E[X 0]` in place of `k`.

For `d = 1`, `c = 0` the law is that of `⌊Y⌋`, with `x ^ α P(⌊Y⌋ > x) → 1`.

## Laws with a density

The law of `Y` has a density, so it is not a lattice law, and `x ^ α P(Y > x) → 1`. For summands
with this law, Stone's theorem applies with skewness `β = 1` and the scale `s` given by
`2 C_α s ^ α = 1`, the one of the case `d = 1` above, for `0 < α < 1` and for `1 < α < 2`. In the
last case the mean is `α / (α - 1)`. Two limits are explicit:

* for `α = 1 / 2` the limit is the Lévy law of scale `π / 2`, and
  `n² P(n² ≤ Sₙ ≤ n² + 1) → exp (-π / 4) / 2`;
* for the symmetric law with `P(X > x) = 1 / (2 x)` for `x ≥ 1`, that is with density
  `1 / (2 x²)` on `|x| ≥ 1`, where `α = 1`, the limit is the Cauchy law of scale `π / 2`, and
  `n P(0 ≤ Sₙ ≤ 1) → 2 / π²`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti.Examples.LocalLimitPowerTail

variable {α : ℝ} {c : ℤ} {d : ℕ}

/-- The law of `c + d ⌊Y⌋`, where `Y` has the Pareto law on `[1, ∞)` with `P(Y > x) = x ^ (-α)`. -/
noncomputable def latticePareto (α : ℝ) (c : ℤ) (d : ℕ) : Measure ℤ :=
  (paretoMeasure 1 α).map fun y ↦ c + d * ⌊y⌋

/-- The defining formula of `latticePareto`. -/
theorem latticePareto_def (α : ℝ) (c : ℤ) (d : ℕ) :
    latticePareto α c d = (paretoMeasure 1 α).map fun y ↦ c + d * ⌊y⌋ :=
  (rfl)

/-- For `α > 0`, `latticePareto α c d` is a probability measure. -/
theorem isProbabilityMeasure_latticePareto (hα : 0 < α) :
    IsProbabilityMeasure (latticePareto α c d) := by
  have := isProbabilityMeasure_paretoMeasure one_pos hα
  rw [latticePareto_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- For `α > 0` and `d > 0`, the right tail of the law of `c + d ⌊Y⌋` at a real number `x` is
`(m + 1) ^ (-α)`, where `m` is the integer part of `(x - c) / d` if `x ≥ c`, and `m = 0` if
`x < c`. -/
theorem latticePareto_real_setOf_lt (hα : 0 < α) (hd : 0 < d) (x : ℝ) :
    (latticePareto α c d).real {k | x < k} = (⌊(x - c) / d⌋₊ + 1 : ℝ) ^ (-α) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have := isProbabilityMeasure_paretoMeasure one_pos hα
  rcases lt_or_ge x c with hx | hx
  · have := isProbabilityMeasure_latticePareto (c := c) (d := d) hα
    have hae : ∀ᵐ k : ℤ ∂latticePareto α c d, x < k := by
      rw [latticePareto_def, ae_map_iff (by fun_prop) .of_discrete]
      filter_upwards [ae_paretoMeasure_mem_Ici 1 α] with y hy
      have := Int.floor_nonneg.2 (zero_le_one.trans hy)
      have : (0 : ℝ) ≤ d * ⌊y⌋ := by positivity
      push_cast
      linarith
    have h1 : latticePareto α c d {k : ℤ | x < k} = 1 :=
      (mem_ae_iff_prob_eq_one .of_discrete).1 hae
    have h0 : (x - c) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx.le) hd'.le
    simp [measureReal_def, h1, Nat.floor_of_nonpos h0]
  have hx' : 0 ≤ (x - c) / d := div_nonneg (sub_nonneg.2 hx) hd'.le
  have hset : (fun y : ℝ ↦ c + d * ⌊y⌋) ⁻¹' {k : ℤ | x < k} = Ici (⌊(x - c) / d⌋₊ + 1 : ℝ) := by
    ext y
    have hiff : x < ((c + d * ⌊y⌋ : ℤ) : ℝ) ↔ (x - c) / d < ⌊y⌋ := by
      rw [div_lt_iff₀ hd']
      push_cast
      constructor <;> intro h <;> linarith
    rw [mem_preimage, mem_ofPred_eq, hiff, ← Int.floor_lt, mem_Ici, ← Int.add_one_le_iff,
      Int.le_floor, natCast_floor_eq_intCast_floor hx', Int.cast_add, Int.cast_one]
  -- The Pareto tail formula `P(Y ≥ y) = y ^ (-α)` for `y ≥ 1`.
  have htail {y : ℝ} (hy : 1 ≤ y) : (paretoMeasure 1 α).real (Ici y) = y ^ (-α) := by
    rw [← measureReal_congr Ioi_ae_eq_Ici, Measure.measureReal_Ioi_eq_one_sub_cdf,
      cdf_paretoMeasure_eq one_pos hα, ite_eq_right hy.not_gt, sub_sub_cancel, one_div,
      inv_rpow (zero_le_one.trans hy), rpow_neg (zero_le_one.trans hy)]
  rw [latticePareto_def, map_measureReal_apply (by fun_prop) .of_discrete, hset]
  exact htail (by simp)

/-- For `α > 0`, the right tail of the law of `c + d ⌊Y⌋` at `x`, multiplied by `x ^ α`, tends to
`d ^ α`. For `d = 0` the law is a point mass and the limit is zero. -/
theorem tendsto_rpow_mul_latticePareto_real (hα : 0 < α) :
    Tendsto (fun x : ℝ ↦ x ^ α * (latticePareto α c d).real {k | x < k}) atTop
      (𝓝 ((d : ℝ) ^ α)) := by
  rcases d.eq_zero_or_pos with rfl | hd
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (c : ℝ)] with x hx
    have hc : c ∉ {k : ℤ | x < k} := not_lt.2 hx
    simp [latticePareto_def, measureReal_def, hc, hα.ne']
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hfloor : Tendsto (fun y : ℝ ↦ (⌊y⌋₊ + 1 : ℝ) / y) atTop (𝓝 1) := by
    simpa [add_div] using (tendsto_nat_floor_div_atTop (R := ℝ)).add tendsto_inv_atTop_zero
  -- The case `c = 0`, `d = 1`, to be rescaled and translated.
  have h1 : Tendsto (fun y : ℝ ↦ y ^ α * (⌊y⌋₊ + 1 : ℝ) ^ (-α)) atTop (𝓝 1) := by
    have h := hfloor.rpow_const (p := -α) (.inl one_ne_zero)
    rw [one_rpow] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [div_rpow (by positivity) hy.le, rpow_neg hy.le, div_inv_eq_mul, mul_comm]
  have h2 := (Filter.Tendsto.rpow_mul_comp_const_mul (f := fun y ↦ (⌊y⌋₊ + 1 : ℝ) ^ (-α)) h1
    (inv_pos.2 hd')).rpow_mul_comp_add (-c : ℝ)
  rw [inv_rpow hd'.le, one_div, inv_inv] at h2
  refine h2.congr fun x ↦ ?_
  rw [latticePareto_real_setOf_lt hα hd, ← sub_eq_add_neg, inv_mul_eq_div]

/-- The left tail of the law of `c + d ⌊Y⌋`, multiplied by `x ^ α`, tends to zero: it vanishes for
`x ≥ -c`. -/
theorem tendsto_rpow_mul_latticePareto_real_neg :
    Tendsto (fun x : ℝ ↦ x ^ α * (latticePareto α c d).real {k | (k : ℝ) < -x}) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (-c : ℝ)] with x hx
  have h : (latticePareto α c d) {k | (k : ℝ) < -x} = 0 := by
    rw [latticePareto_def, Measure.map_apply (by fun_prop) .of_discrete]
    refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 (ae_paretoMeasure_mem_Ici 1 α))
    rw [mem_preimage, mem_ofPred_eq] at hy
    rw [mem_ofPred_eq]
    intro hy1
    have h1 : (0 : ℝ) ≤ d * ⌊y⌋ := by
      have := Int.floor_nonneg.2 (zero_le_one.trans hy1)
      positivity
    push_cast at hy
    linarith
  simp [measureReal_def, h]

/-- For `α > 0` and `d > 0`, the law of `c + d ⌊Y⌋` has maximal span `d` on `c + dℤ`: it is carried
by `c + dℤ`, and `c + d` and `c + 2 d` are atoms. -/
theorem hasMaximalSpan_latticePareto (hα : 0 < α) (hd : 0 < d) :
    (latticePareto α c d).HasMaximalSpan c d := by
  have hatom (j : ℕ) (hj : 1 ≤ j) : latticePareto α c d {c + d * j} ≠ 0 := by
    have hset : (fun y : ℝ ↦ c + d * ⌊y⌋) ⁻¹' {c + d * j} = Ico (j : ℝ) (j + 1) := by
      ext y
      simp [hd.ne', Int.floor_eq_iff]
    rw [latticePareto_def, Measure.map_apply (by fun_prop) (measurableSet_singleton _), hset]
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hmem : (j + 1 / 2 : ℝ) ∈ (paretoMeasure 1 α).support := by
      rw [support_paretoMeasure one_pos hα, mem_Ici]
      linarith
    exact ((Measure.mem_support_iff_forall _).1 hmem _
      (Ico_mem_nhds (by linarith) (by linarith))).ne'
  refine Measure.hasMaximalSpan_of_measure_singleton_ne_zero_of_measure_singleton_add_ne_zero hd ?_
    (hatom 1 le_rfl) (by convert hatom 2 one_le_two using 3; push_cast; ring)
  rw [latticePareto_def, ae_map_iff (by fun_prop) .of_discrete]
  exact .of_forall fun y ↦ by simp

/-- For `α ∈ (0, 2)`, the scale `s` of the stable limit of sums of law `latticePareto α c d`, which
solves `2 C_α s ^ α = d ^ α` with `C_α = stableTailConstant α`. -/
noncomputable def latticeParetoScale (α : ℝ) (d : ℕ) : ℝ≥0 :=
  (d * (2 * stableTailConstant α) ^ (-α⁻¹)).toNNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}

/-- The formula for the scale as a real number, for `α > 0`. For `α ≥ 2`, where the scale has no
meaning for the limit theorems, the right-hand side is still nonnegative. -/
theorem coe_latticeParetoScale (hα : 0 < α) (d : ℕ) :
    (latticeParetoScale α d : ℝ) = d * (2 * stableTailConstant α) ^ (-α⁻¹) := by
  rw [latticeParetoScale, coe_toNNReal _ (mul_nonneg d.cast_nonneg ?_)]
  rcases le_or_gt 0 (2 * stableTailConstant α) with hC | hC
  · exact rpow_nonneg hC _
  -- A negative base occurs only for `α > 2`, and then the cosine in its real power is nonnegative.
  have hα2 : 2 ≤ α := by
    by_contra! h
    linarith [stableTailConstant_pos ⟨hα, h⟩]
  have hinv : α⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hα2
  rw [rpow_def_of_neg hC, neg_mul, cos_neg]
  refine mul_nonneg (exp_pos _).le (cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
  · linarith [pi_pos, mul_pos (inv_pos.2 hα) pi_pos]
  · linarith [mul_le_mul_of_nonneg_right hinv pi_pos.le]

/-- The scale of the stable limit is positive for `α ∈ (0, 2)` and `d > 0`. -/
theorem latticeParetoScale_pos (hα : α ∈ Ioo 0 2) (hd : 0 < d) : 0 < latticeParetoScale α d := by
  have := stableTailConstant_pos hα
  exact toNNReal_pos.2 (by positivity)

/-- The equation `C_α s ^ α (1 + 1) = d ^ α` for the scale `s`, for `α ∈ (0, 2)`. -/
theorem stableTailConstant_mul_latticeParetoScale_rpow (hα : α ∈ Ioo 0 2) (d : ℕ) :
    stableTailConstant α * (latticeParetoScale α d : ℝ) ^ α * (1 + 1) = (d : ℝ) ^ α := by
  have hC := stableTailConstant_pos hα
  rw [coe_latticeParetoScale hα.1, mul_rpow (by positivity) (by positivity),
    ← rpow_mul (by positivity), neg_mul, inv_mul_cancel₀ hα.1.ne', rpow_neg_one]
  field_simp
  norm_num

/-- For `α ∈ (0, 2)`, the two tail limits of a random variable of law
`latticePareto α c d`, in terms of the constants of the stable law of skewness `1` and scale
`latticeParetoScale α d`. -/
private theorem tendsto_tails_of_hasLaw {Y : Ω → ℤ} (hY : HasLaw Y (latticePareto α c d) P)
    (hα : α ∈ Ioo 0 2) :
    Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < Y ω}) atTop
        (𝓝 (stableTailConstant α * (latticeParetoScale α d : ℝ) ^ α * (1 + 1))) ∧
      Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | (Y ω : ℝ) < -x}) atTop
        (𝓝 (stableTailConstant α * (latticeParetoScale α d : ℝ) ^ α * (1 - 1))) := by
  rw [stableTailConstant_mul_latticeParetoScale_rpow hα, sub_self, mul_zero]
  constructor
  · refine (tendsto_rpow_mul_latticePareto_real hα.1 (c := c) (d := d)).congr fun x ↦ ?_
    rw [hY.measureReal_eq (p := fun k : ℤ ↦ x < k) .of_discrete]
  · refine (tendsto_rpow_mul_latticePareto_real_neg (α := α) (c := c) (d := d)).congr fun x ↦ ?_
    rw [hY.measureReal_eq (p := fun k : ℤ ↦ (k : ℝ) < -x) .of_discrete]

/-- **Summands `c + d ⌊Y⌋` with a tail of index `0 < α < 1`.** No centering is needed. -/
example (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hlaw : HasLaw (X 0) (latticePareto α c d) P) (hα0 : 0 < α) (hα : α < 1) (hd : 0 < d) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      |(n : ℝ) ^ α⁻¹ / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        stablePDFReal α 1 (latticeParetoScale α d) (latticeParetoScale α d * tan (π * α / 2))
          (k / (n : ℝ) ^ α⁻¹)| ≤ ε := by
  have hα2 : α ∈ Ioo 0 2 := ⟨hα0, by linarith⟩
  have h := tendsto_tails_of_hasLaw hlaw hα2
  simpa using hindep.localLimit_lattice_of_tendsto_tails_of_lt_one hident
    (hlaw.map_eq ▸ hasMaximalSpan_latticePareto hα0 hd) (latticeParetoScale_pos hα2 hd) hα0 hα
    h.1 h.2

/-- **Summands `c + d ⌊Y⌋` with a tail of index `1 < α < 2`.** The sums are centred at their
mean. -/
example (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hlaw : HasLaw (X 0) (latticePareto α c d) P) (hα1 : 1 < α) (hα : α < 2) (hd : 0 < d) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      |(n : ℝ) ^ α⁻¹ / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        stablePDFReal α 1 (latticeParetoScale α d) (latticeParetoScale α d * tan (π * α / 2))
          ((k - n * ∫ ω, (X 0 ω : ℝ) ∂P) / (n : ℝ) ^ α⁻¹)| ≤ ε := by
  have hα2 : α ∈ Ioo 0 2 := ⟨by linarith, hα⟩
  have h := tendsto_tails_of_hasLaw hlaw hα2
  simpa using hindep.localLimit_lattice_of_tendsto_tails_of_one_lt hident
    (hlaw.map_eq ▸ hasMaximalSpan_latticePareto hα2.1 hd) (latticeParetoScale_pos hα2 hd) hα1 hα
    h.1 h.2

/-! ### Laws with a density -/

variable {Y : ℕ → Ω → ℝ}

/-- For `α ∈ (0, 2)`, the two tail limits of a random variable with the Pareto law on `[1, ∞)`, in
terms of the constants of the stable law of skewness `1` and scale `latticeParetoScale α 1`. -/
private theorem tendsto_tails_of_hasLaw_paretoMeasure {Z : Ω → ℝ}
    (hZ : HasLaw Z (paretoMeasure 1 α) P) (hα : α ∈ Ioo 0 2) :
    Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < Z ω}) atTop
        (𝓝 (stableTailConstant α * (latticeParetoScale α 1 : ℝ) ^ α * (1 + 1))) ∧
      Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | Z ω < -x}) atTop
        (𝓝 (stableTailConstant α * (latticeParetoScale α 1 : ℝ) ^ α * (1 - 1))) := by
  rw [stableTailConstant_mul_latticeParetoScale_rpow hα, sub_self, mul_zero, Nat.cast_one, one_rpow]
  constructor
  · refine (one_rpow α ▸ tendsto_rpow_mul_paretoMeasure_real_Ioi zero_le_one hα.1).congr fun x ↦ ?_
    rw [hZ.measureReal_eq (p := fun y ↦ x < y) measurableSet_Ioi, Ioi_def]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    have h0 : paretoMeasure 1 α {y | y < -x} = 0 :=
      measure_eq_zero_iff_ae_notMem.2 ((ae_paretoMeasure_mem_Ici 1 α).mono
        fun y (hy : 1 ≤ y) (hyx : y < -x) ↦ by linarith)
    rw [hZ.measureReal_eq (p := fun y ↦ y < -x) measurableSet_Iio, measureReal_def, h0,
      ENNReal.toReal_zero, mul_zero]

/-- **Pareto summands with a tail of index `0 < α < 1`.** No centering is needed. -/
example (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (paretoMeasure 1 α) P) (hα0 : 0 < α)
    (hα : α < 1) (H : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ∀ h ∈ Icc 0 H,
      |(n : ℝ) ^ α⁻¹ * P.real {ω | ∑ i ∈ Finset.range n, Y i ω ∈ Icc x (x + h)} -
        h * stablePDFReal α 1 (latticeParetoScale α 1) (latticeParetoScale α 1 * tan (π * α / 2))
          (x / (n : ℝ) ^ α⁻¹)| ≤ ε := by
  have := isProbabilityMeasure_paretoMeasure one_pos hα0
  have hα2 : α ∈ Ioo 0 2 := ⟨hα0, by linarith⟩
  have h := tendsto_tails_of_hasLaw_paretoMeasure (hlaw 0) hα2
  simpa only [one_mul] using hindep.localLimit_nonlattice_of_tendsto_tails_of_lt_one
    (fun i ↦ (hlaw i).identDistrib (hlaw 0))
    ((hlaw 0).map_eq ▸ Measure.not_isLatticeLaw (IsProbabilityMeasure.ne_zero _))
    (latticeParetoScale_pos hα2 one_pos) hα0 hα h.1 h.2 H

/-- **Pareto summands with a tail of index `1 < α < 2`.** The sums are centred at their mean
`n α / (α - 1)`, and the variance of the summands is infinite. -/
example (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (paretoMeasure 1 α) P) (hα1 : 1 < α)
    (hα : α < 2) (H : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ∀ h ∈ Icc 0 H,
      |(n : ℝ) ^ α⁻¹ * P.real {ω | ∑ i ∈ Finset.range n, Y i ω ∈ Icc x (x + h)} -
        h * stablePDFReal α 1 (latticeParetoScale α 1) (latticeParetoScale α 1 * tan (π * α / 2))
          ((x - n * (α / (α - 1))) / (n : ℝ) ^ α⁻¹)| ≤ ε := by
  have hα2 : α ∈ Ioo 0 2 := ⟨by linarith, hα⟩
  have := isProbabilityMeasure_paretoMeasure one_pos hα2.1
  have h := tendsto_tails_of_hasLaw_paretoMeasure (hlaw 0) hα2
  have hmean : P[Y 0] = α / (α - 1) := by
    rw [(hlaw 0).integral_paretoMeasure one_pos hα1, mul_one]
  simpa only [one_mul, hmean] using hindep.localLimit_nonlattice_of_tendsto_tails_of_one_lt
    (fun i ↦ (hlaw i).identDistrib (hlaw 0))
    ((hlaw 0).map_eq ▸ Measure.not_isLatticeLaw (IsProbabilityMeasure.ne_zero _))
    (latticeParetoScale_pos hα2 one_pos) hα1 hα h.1 h.2 H

/-- **Pareto summands with a tail of index `1 / 2`.** If `P(Y i > x) = x ^ (-1 / 2)` for `x ≥ 1`,
then `n² P(n² ≤ Sₙ ≤ n² + 1)` tends to `exp (-π / 4) / 2`, the value at `1` of the density of the
Lévy law of scale `π / 2`. -/
example (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (paretoMeasure 1 2⁻¹) P) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 *
      P.real {ω | ∑ i ∈ Finset.range n, Y i ω ∈ Icc ((n : ℝ) ^ 2) ((n : ℝ) ^ 2 + 1)}) atTop
      (𝓝 (exp (-π / 4) / 2)) := by
  have := isProbabilityMeasure_paretoMeasure one_pos (inv_pos.2 two_pos)
  have htan : tan (π * 2⁻¹ / 2) = 1 := by rw [show π * 2⁻¹ / 2 = π / 4 by ring, tan_pi_div_four]
  -- The scale `s = π / 2` solves `2 C s ^ (1 / 2) = 1` for `C = 1 / √(2 π)`.
  have hsq : (2 * (√(2 * π))⁻¹) ^ 2 = 2 / π := by
    rw [mul_pow, inv_pow, sq_sqrt (by positivity)]
    field_simp
  have hscale : (latticeParetoScale 2⁻¹ 1 : ℝ) = π / 2 := by
    rw [coe_latticeParetoScale (by norm_num), stableTailConstant_one_half, Nat.cast_one, one_mul,
      inv_inv, rpow_neg (by positivity), rpow_two, hsq, inv_div]
  have hdens : stablePDFReal 2⁻¹ 1 (latticeParetoScale 2⁻¹ 1) (latticeParetoScale 2⁻¹ 1) 1 =
      exp (-π / 4) / 2 := by
    have hsqrt : √(π / 2 / (2 * π)) = 1 / 2 := by
      rw [show π / 2 / (2 * π) = (1 / 2) ^ 2 by field_simp, sqrt_sq (by norm_num)]
    rw [stablePDFReal_one_half_one, sub_self, levyPDFReal_of_lt one_pos, hscale, hsqrt, sub_zero,
      one_rpow, mul_one, mul_one, show -(π / 2) / 2 = -π / 4 by ring, one_div_mul_eq_div]
  have h := tendsto_tails_of_hasLaw_paretoMeasure (hlaw 0) (by norm_num)
  have h := hindep.localLimit_nonlattice_of_tendsto_tails_of_lt_one
    (fun i ↦ (hlaw i).identDistrib (hlaw 0))
    ((hlaw 0).map_eq ▸ Measure.not_isLatticeLaw (IsProbabilityMeasure.ne_zero _))
    (latticeParetoScale_pos (by norm_num) one_pos) (by norm_num) (by norm_num) h.1 h.2 1
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε ↦ ?_
  filter_upwards [h ε hε, eventually_ne_atTop 0] with n hn hn0
  have h₁ := hn ((n : ℝ) ^ 2) 1 ⟨zero_le_one, le_rfl⟩
  rw [htan, inv_inv, rpow_two, one_mul, one_mul, mul_one, div_self (by positivity), hdens] at h₁
  rwa [Metric.mem_closedBall, Real.dist_eq]

/-- **Symmetric summands with a tail of index one.** If `P(Y i > x) = 1 / (2 x)` for `x ≥ 1`, so
that the law has density `1 / (2 x²)` on `|x| ≥ 1`, then `n P(0 ≤ Sₙ ≤ 1)` tends to `2 / π²`, the
value at `0` of the density of the Cauchy law of scale `π / 2`. -/
example (hindep : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hsymm : IdentDistrib (fun ω ↦ -Y 0 ω) (Y 0) P P)
    (htail : ∀ x ≥ 1, P.real {ω | x < Y 0 ω} = 1 / (2 * x)) :
    Tendsto (fun n : ℕ ↦ n * P.real {ω | ∑ i ∈ Finset.range n, Y i ω ∈ Icc 0 1}) atTop
      (𝓝 (2 / π ^ 2)) := by
  have hlattice : ¬ (P.map (Y 0)).IsLatticeLaw := by
    refine Measure.not_isLatticeLaw_of_strictAntiOn_real_Ioi (b := 1) fun x hx y hy hxy ↦ ?_
    have hx0 : 0 < x := one_pos.trans_le hx
    have htail' (z : ℝ) (hz : 1 ≤ z) : (P.map (Y 0)).real (Ioi z) = 1 / (2 * z) := by
      simpa only [map_measureReal_apply_of_aemeasurable hsymm.aemeasurable_snd measurableSet_Ioi,
        preimage, mem_Ioi] using htail z hz
    simp only [htail' x hx, htail' y hy]
    gcongr
  have hC : stableTailConstant 1 * (π / 2) = 1 / 2 := by
    rw [stableTailConstant_def, Gamma_one, mul_one, sin_pi_div_two]
    field_simp
  have hdens : cauchyPDFReal 0 (NNReal.pi / 2) 0 = 2 / π ^ 2 := by
    rw [cauchyPDFReal_def', sub_self, zero_div, zero_pow two_ne_zero, add_zero, inv_one, mul_one,
      NNReal.coe_inv, NNReal.coe_div, NNReal.coe_real_pi, NNReal.coe_ofNat]
    field_simp
  have h := hindep.localLimit_nonlattice_of_tendsto_tail_of_symmetric (α := 1)
    (s := NNReal.pi / 2) hident hlattice (half_pos NNReal.pi_pos) (by norm_num) hsymm ?_ 1
  · refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε ↦ ?_
    filter_upwards [h ε hε] with n hn
    have h₁ := hn 0 1 ⟨zero_le_one, le_rfl⟩
    rw [stablePDFReal_one_zero, inv_one, rpow_one, zero_add, one_mul, zero_div, hdens] at h₁
    rwa [Metric.mem_closedBall, Real.dist_eq]
  · rw [NNReal.coe_div, NNReal.coe_real_pi, NNReal.coe_ofNat, rpow_one, hC]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [htail x hx, rpow_one]
    field_simp

end TauCeti.Examples.LocalLimitPowerTail
