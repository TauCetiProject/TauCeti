/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import TauCeti.Combinatorics.Enumerative.KrikunFormula.CriticalSum
public import TauCeti.Combinatorics.Enumerative.Peeling.HarmonicFunction
import TauCeti.Analysis.SpecificLimits.CentralBinomial

/-!
# The critical step law of the peeling process and harmonicity

The peeling process of the infinite random type I triangulation, before conditioning, changes the
perimeter by a step distributed according to the measure `TauCeti.Peeling.perimeterStepLaw` on
`ℤ`. It steps up by one with probability `1 / √3`, and down by `k ≥ 0` with probability
`2 · 12⁻ᵏ · Z(k + 1)`, where `Z` is the critical Krikun sum of a disk. This is a
probability measure with mean zero, by the series
`TauCeti.hasSum_toReal_criticalKrikunSum_succ_mul_inv_twelve_pow` and
`TauCeti.hasSum_natCast_mul_toReal_criticalKrikunSum_succ_mul_inv_twelve_pow`.

The walk is killed when the perimeter becomes nonpositive. The function
`TauCeti.Peeling.harmonicFunction` is harmonic for this killed walk, which allows one to condition
the walk to stay positive by Doob's transform. Equivalently, Budzinski's constants satisfy a
recurrence in terms of the critical Krikun sum.

## Main statements

* `TauCeti.Peeling.integrable_intCast_perimeterStepLaw` and
  `TauCeti.Peeling.integral_intCast_perimeterStepLaw_eq_zero`: the step law has an integrable
  step with integral zero.
* `TauCeti.Peeling.harmonicFunction_harmonic`: `∑_q ν(q - p) h(q) = h(p)` for `p ≥ 1`.
* `TauCeti.markovConstant_eq_inv_mul_markovConstant_succ_add_sum`: the equivalent recurrence for
  Budzinski's constants.

## References

* T. Budzinski, *The hyperbolic Brownian plane*, Probab. Theory Related Fields 171 (2018),
  503–541, (12)–(15).
* J. Bertoin, N. Curien and I. Kortchemski, *Random planar maps & growth-fragmentations*, Ann.
  Probab. 46 (2018), 207–260, (12)–(13).
-/

public section

open Filter Finset MeasureTheory
open scoped ENNReal Nat Topology

namespace TauCeti

namespace Peeling

/-- **The step law of the critical peeling process**: the probability measure on `ℤ` that gives
mass `1 / √3` to `1` and mass `2 · 12⁻ᵏ · Z(k + 1)` to `-k`, for every `k ≥ 0`. The weights
are given by the closed form `Z = TauCeti.criticalKrikunSum`, the critical Krikun sum. -/
noncomputable def perimeterStepLaw : Measure ℤ :=
  ENNReal.ofReal (1 / √3) • Measure.dirac 1 +
    Measure.sum fun k : ℕ ↦
      (2 * (12 : ℝ≥0∞)⁻¹ ^ k * criticalKrikunSum (k + 1)) •
        Measure.dirac (-(k : ℤ))

/-- Unfolding formula for `TauCeti.Peeling.perimeterStepLaw`. -/
theorem perimeterStepLaw_def :
    perimeterStepLaw =
      ENNReal.ofReal (1 / √3) • Measure.dirac 1 +
        Measure.sum fun k : ℕ ↦
          (2 * (12 : ℝ≥0∞)⁻¹ ^ k * criticalKrikunSum (k + 1)) •
            Measure.dirac (-(k : ℤ)) :=
  (rfl)

/-- The step law gives mass `1 / √3` to the upward step. -/
@[simp]
theorem perimeterStepLaw_singleton_one : perimeterStepLaw {1} = ENNReal.ofReal (1 / √3) := by
  rw [perimeterStepLaw_def, add_apply, Measure.sum_apply _ (measurableSet_singleton _)]
  have h (k : ℕ) : (-(k : ℤ)) ≠ 1 := by omega
  simp [h]

/-- The step law gives mass `2 · 12⁻ᵏ · Z(k + 1)` to the step `-k`, for `k ≥ 0`. -/
@[simp]
theorem perimeterStepLaw_singleton_neg_natCast (k : ℕ) :
    perimeterStepLaw {-(k : ℤ)} =
      2 * (12 : ℝ≥0∞)⁻¹ ^ k * criticalKrikunSum (k + 1) := by
  rw [perimeterStepLaw_def, add_apply, Measure.sum_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_single k]
  · have h : (1 : ℤ) ≠ -(k : ℤ) := by omega
    simp [h]
  · intro j hj
    have h : (-(j : ℤ)) ≠ -(k : ℤ) := by omega
    simp [h]

/-- The step law gives mass `2 · Z(1)` to the holding step `0`. -/
@[simp]
theorem perimeterStepLaw_singleton_zero : perimeterStepLaw {0} = 2 * criticalKrikunSum 1 := by
  simpa using perimeterStepLaw_singleton_neg_natCast 0

/-- The step law vanishes on steps greater than one. -/
@[simp]
theorem perimeterStepLaw_singleton_eq_zero_of_one_lt {j : ℤ} (hj : 1 < j) :
    perimeterStepLaw {j} = 0 := by
  rw [perimeterStepLaw_def, add_apply, Measure.sum_apply _ (measurableSet_singleton _)]
  have h1 : (1 : ℤ) ≠ j := by omega
  have h (k : ℕ) : (-(k : ℤ)) ≠ j := by omega
  simp [h1, h]

/-! ### Normalized central binomial coefficients -/

/-- The normalized central binomial coefficient `C(2n, n) / 4 ^ n`. -/
private noncomputable def b (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4 ^ n

@[simp] private lemma b_zero : b 0 = 1 := by simp [b]

@[simp] private lemma b_one : b 1 = 1 / 2 := by norm_num [b, Nat.centralBinom]

private lemma harmonicFunction_eq_b (n : ℕ) : harmonicFunction (n + 1) =
    harmonicFunction n + b n := by
  rw [harmonicFunction_succ, b, Nat.centralBinom_eq_two_mul_choose]

/-! ### The downward steps as second differences -/

/-- The mass `2 · 12⁻ᵏ · Z(k + 1)` of the downward step `-k`, as a real number. -/
private noncomputable def w (k : ℕ) : ℝ :=
  2 * (12 : ℝ)⁻¹ ^ k * (criticalKrikunSum (k + 1)).toReal

private lemma w_nonneg (k : ℕ) : 0 ≤ w k := by
  unfold w
  exact mul_nonneg (by positivity) ENNReal.toReal_nonneg

private lemma coeff_eq (k : ℕ) :
    2 * (12 : ℝ≥0∞)⁻¹ ^ k * criticalKrikunSum (k + 1) = ENNReal.ofReal (w k) := by
  rw [w, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_toReal (criticalKrikunSum_ne_top _)]
  norm_num

private lemma w_zero : w 0 = 1 - √3 / 2 := by
  simp only [w, pow_zero, mul_one, zero_add, toReal_criticalKrikunSum_one]
  ring

private lemma w_succ (k : ℕ) :
    w (k + 1) = √3 / 3 * (b k - 2 * b (k + 1) + b (k + 2)) := by
  have h := toReal_criticalKrikunSum_add_two_mul_inv_twelve_pow k
  simp only [w, b]
  linear_combination 2 * h

/-! ### Total mass and mean -/

private lemma hasSum_w : HasSum w (1 - 1 / √3) := by
  have h3 : 1 / √(3 : ℝ) = √3 / 3 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination -Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  convert hasSum_toReal_criticalKrikunSum_succ_mul_inv_twelve_pow.mul_left 2 using 1 <;>
    first
    | (funext k; simp only [w]; ring)
    | (rw [h3]; ring)

private lemma hasSum_w_moment : HasSum (fun k : ℕ => (k : ℝ) * w k) (1 / √3) := by
  have h3 : 1 / √(3 : ℝ) = √3 / 3 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination -Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  convert
    hasSum_natCast_mul_toReal_criticalKrikunSum_succ_mul_inv_twelve_pow.mul_left 2 using 1 <;>
    first
    | (funext k; simp only [w]; ring)
    | (rw [h3]; ring)

private lemma perimeterStepLaw_eq_w :
    perimeterStepLaw =
      ENNReal.ofReal (1 / √3) • Measure.dirac 1 +
        Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac (-(k : ℤ)) := by
  simp only [perimeterStepLaw_def, coeff_eq]

/-- The critical step law is a probability measure. -/
instance : IsProbabilityMeasure perimeterStepLaw := by
  constructor
  rw [perimeterStepLaw_eq_w, add_apply, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg w_nonneg hasSum_w.summable, hasSum_w.tsum_eq]
  have hle : (1 : ℝ) / √3 ≤ 1 := by
    have : (1 : ℝ) ≤ √3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    exact (div_le_one (by positivity)).mpr this
  rw [← ENNReal.ofReal_add (by positivity) (by linarith)]
  simp

private lemma integrable_id_down :
    Integrable (fun j : ℤ => (j : ℝ))
      (Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac (-(k : ℤ))) := by
  refine integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top) ?_
  refine hasSum_w_moment.summable.congr fun k => ?_
  rw [ENNReal.toReal_ofReal (w_nonneg k)]
  simp [mul_comm]

private lemma integrable_id_up :
    Integrable (fun j : ℤ => (j : ℝ)) (ENNReal.ofReal (1 / √3) • Measure.dirac (1 : ℤ)) :=
  (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- The step under the critical step law is integrable. -/
theorem integrable_intCast_perimeterStepLaw :
    Integrable (fun j : ℤ => (j : ℝ)) perimeterStepLaw := by
  rw [perimeterStepLaw_eq_w]
  exact integrable_id_up.add_measure integrable_id_down

/-- **The critical step law is centred** (Bertoin–Curien–Kortchemski, (12)–(13)): the step has
mean zero. -/
@[simp]
theorem integral_intCast_perimeterStepLaw_eq_zero :
    ∫ j, (j : ℝ) ∂perimeterStepLaw = 0 := by
  rw [perimeterStepLaw_eq_w, integral_add_measure integrable_id_up integrable_id_down,
    integral_smul_measure, integral_dirac,
    integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  have h : (fun k : ℕ => (ENNReal.ofReal (w k)).toReal • ((-(k : ℤ) : ℤ) : ℝ)) =
      fun k : ℕ => -((k : ℝ) * w k) := by
    funext k
    rw [ENNReal.toReal_ofReal (w_nonneg k)]
    simp [mul_comm]
  rw [h, tsum_neg, hasSum_w_moment.tsum_eq]
  simp

/-! ### Harmonicity -/

private noncomputable def T (p : ℕ) : ℝ :=
  ∑ j ∈ range p, (b j - 2 * b (j + 1) + b (j + 2)) * harmonicFunction (p - j - 1)

private lemma T_succ_sub (p : ℕ) :
    T (p + 1) - T p =
      ∑ j ∈ range p, (b j - 2 * b (j + 1) + b (j + 2)) * b (p - j - 1) := by
  unfold T
  rw [sum_range_succ (n := p)]
  rw [show p + 1 - p - 1 = 0 by omega]
  simp only [harmonicFunction_zero, mul_zero, add_zero]
  -- The last term of the new sum vanishes; compare the remaining terms.
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < p := mem_range.mp hj
  have e : p + 1 - j - 1 = (p - j - 1) + 1 := by omega
  rw [e, harmonicFunction_eq_b]
  ring

private lemma sum_second_difference_mul_b (m : ℕ) :
    ∑ j ∈ range (m + 1), (b j - 2 * b (j + 1) + b (j + 2)) * b (m - j) =
      3 / 2 * b (m + 1) - b (m + 2) := by
  have h0 : ∑ j ∈ range (m + 1), b j * b (m - j) = 1 :=
    sum_range_centralBinom_div_four_pow_mul_centralBinom_div_four_pow m
  have h1 : ∑ j ∈ range (m + 1), b (j + 1) * b (m - j) = 1 - b (m + 1) := by
    have h : ∑ j ∈ range (m + 1 + 1), b j * b (m + 1 - j) = 1 :=
      sum_range_centralBinom_div_four_pow_mul_centralBinom_div_four_pow (m + 1)
    rw [sum_range_succ'] at h
    simp only [b_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub] at h
    linarith
  have h2 : ∑ j ∈ range (m + 1), b (j + 2) * b (m - j) =
      1 - b (m + 2) - 1 / 2 * b (m + 1) := by
    have h : ∑ j ∈ range (m + 2 + 1), b j * b (m + 2 - j) = 1 :=
      sum_range_centralBinom_div_four_pow_mul_centralBinom_div_four_pow (m + 2)
    rw [sum_range_succ', sum_range_succ'] at h
    have he : m + 2 - 1 = m + 1 := by omega
    simp only [b_zero, one_mul, Nat.sub_zero, he] at h
    have hs : ∑ j ∈ range (m + 1), b (j + 1 + 1) * b (m + 2 - (j + 1 + 1)) =
        ∑ j ∈ range (m + 1), b (j + 2) * b (m - j) := by
      refine sum_congr rfl fun j _ => ?_
      rw [show m + 2 - (j + 1 + 1) = m - j by omega]
    rw [hs, b_one] at h
    linarith
  simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum]
  rw [h0, h1, h2]
  ring

private lemma T_eq (m : ℕ) :
    T (m + 1) = harmonicFunction (m + 1) / 2 - b (m + 1) := by
  induction m with
  | zero => norm_num [T, harmonicFunction_succ]
  | succ m ih =>
    have h := T_succ_sub (m + 1)
    have he : ∑ j ∈ range (m + 1),
        (b j - 2 * b (j + 1) + b (j + 2)) * b (m + 1 - j - 1) =
        ∑ j ∈ range (m + 1),
        (b j - 2 * b (j + 1) + b (j + 2)) * b (m - j) := by
      refine sum_congr rfl fun j _ => ?_
      rw [show m + 1 - j - 1 = m - j by omega]
    rw [he, sum_second_difference_mul_b, ih] at h
    rw [show m + 1 + 1 = m + 2 by omega] at h ⊢
    have hh := harmonicFunction_eq_b (m + 1)
    rw [show m + 1 + 1 = m + 2 by omega] at hh
    linarith

/-- The real-valued finite form of the harmonicity relation. -/
private lemma harmonic_finite (m : ℕ) :
    1 / √3 * harmonicFunction (m + 1 + 1) +
      ∑ k ∈ range (m + 1 + 1), w k * harmonicFunction (m + 1 - k) =
        harmonicFunction (m + 1) := by
  have h3 : 1 / √(3 : ℝ) = √3 / 3 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination -Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [sum_range_succ']
  simp only [Nat.sub_zero, w_zero, w_succ]
  have hT : ∑ k ∈ range (m + 1),
      √3 / 3 * (b k - 2 * b (k + 1) + b (k + 2)) * harmonicFunction (m + 1 - (k + 1)) =
        √3 / 3 * T (m + 1) := by
    unfold T
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [show m + 1 - (k + 1) = m + 1 - k - 1 by omega]
    ring
  rw [hT, T_eq, harmonicFunction_eq_b (m + 1), h3]
  ring

/-- **Harmonicity for the killed peeling walk** (Budzinski, (12)–(14)): for every perimeter
`p ≥ 1`, averaging `h` over one step of the critical peeling walk, with the walk killed at
nonpositive perimeters, returns `h(p)`. -/
theorem harmonicFunction_harmonic {p : ℕ} (hp : 1 ≤ p) :
    ∑' q : ℕ, perimeterStepLaw {(q : ℤ) - p} * ENNReal.ofReal (harmonicFunction q) =
      ENNReal.ofReal (harmonicFunction p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hdown (q : ℕ) (hq : q ≤ m + 1) :
      perimeterStepLaw {(q : ℤ) - (m + 1 : ℕ)} = ENNReal.ofReal (w (m + 1 - q)) := by
    have e : (q : ℤ) - (m + 1 : ℕ) = -((m + 1 - q : ℕ) : ℤ) := by omega
    rw [e, perimeterStepLaw_singleton_neg_natCast, coeff_eq]
  have hup : perimeterStepLaw {((m + 1 + 1 : ℕ) : ℤ) - (m + 1 : ℕ)} =
      ENNReal.ofReal (1 / √3) := by
    have e : ((m + 1 + 1 : ℕ) : ℤ) - (m + 1 : ℕ) = 1 := by omega
    rw [e, perimeterStepLaw_singleton_one]
  rw [tsum_eq_sum (s := range (m + 1 + 1 + 1))]
  · have hterm (q : ℕ) (hq : q ∈ range (m + 1 + 1)) :
        perimeterStepLaw {(q : ℤ) - (m + 1 : ℕ)} * ENNReal.ofReal (harmonicFunction q) =
          ENNReal.ofReal (w (m + 1 - q) * harmonicFunction q) := by
      rw [hdown q (Nat.lt_succ_iff.mp (mem_range.mp hq)), ENNReal.ofReal_mul (w_nonneg _)]
    rw [sum_range_succ, sum_congr rfl hterm, hup,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_sum_of_nonneg
        (fun q _ => mul_nonneg (w_nonneg _) (harmonicFunction_nonneg q)),
      ← ENNReal.ofReal_add
        (sum_nonneg fun q _ => mul_nonneg (w_nonneg _) (harmonicFunction_nonneg q))
        (mul_nonneg (by positivity) (harmonicFunction_nonneg _))]
    congr 1
    have href : ∑ q ∈ range (m + 1 + 1), w (m + 1 - q) * harmonicFunction q =
        ∑ k ∈ range (m + 1 + 1), w k * harmonicFunction (m + 1 - k) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ m + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [show m + 1 + 1 - 1 - k = m + 1 - k by omega, Nat.sub_sub_self hk']
    rw [href, add_comm]
    exact harmonic_finite m
  · intro q hq
    have hq' : m + 1 + 1 < q := by
      simp only [mem_range] at hq
      omega
    rw [perimeterStepLaw_singleton_eq_zero_of_one_lt (by omega), zero_mul]

end Peeling

open Peeling

/-- **Budzinski's recurrence for the Markov constants** at the critical weight:
`C_p = (12√3)⁻¹ C_{p+1} + 2 ∑_{i < p} C_{p-i} Z(i + 1)` for `p ≥ 1`. -/
theorem markovConstant_eq_inv_mul_markovConstant_succ_add_sum {p : ℕ} (hp : 1 ≤ p) :
    markovConstant p =
      (12 * √3)⁻¹ * markovConstant (p + 1) +
        2 * ∑ i ∈ range p, markovConstant (p - i) * (criticalKrikunSum (i + 1)).toReal := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have h := harmonic_finite m
  rw [sum_range_succ] at h
  simp only [Nat.sub_self, harmonicFunction_zero, mul_zero, add_zero] at h
  have hterm : ∀ i ∈ range (m + 1),
      markovConstant (m + 1 - i) * (criticalKrikunSum (i + 1)).toReal * 2 =
        √3 * 12 ^ (m + 1) * (w i * harmonicFunction (m + 1 - i)) := by
    intro i hi
    have hi' : i ≤ m + 1 := (mem_range.mp hi).le
    rw [markovConstant_eq]
    unfold w
    have hp12 : (12 : ℝ) ^ (m + 1) = 12 ^ (m + 1 - i) * 12 ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi']
    rw [hp12, inv_pow]
    field_simp
  have hsum :
      2 * ∑ i ∈ range (m + 1), markovConstant (m + 1 - i) *
          (criticalKrikunSum (i + 1)).toReal =
        √3 * 12 ^ (m + 1) *
          ∑ i ∈ range (m + 1), w i * harmonicFunction (m + 1 - i) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_comm (2 : ℝ), hterm i hi]
  rw [hsum]
  have hfirst : (12 * √3)⁻¹ * markovConstant (m + 1 + 1) =
      √3 * 12 ^ (m + 1) * (1 / √3 * harmonicFunction (m + 1 + 1)) := by
    rw [markovConstant_eq, pow_succ]
    field_simp
  rw [hfirst, ← mul_add, h, markovConstant_eq]

end TauCeti
