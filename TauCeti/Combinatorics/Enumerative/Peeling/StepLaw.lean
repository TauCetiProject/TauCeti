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
import TauCeti.Data.Nat.Choose.Central
import TauCeti.Data.Nat.Factorial.DoubleFactorial

/-!
# The critical step law of the peeling process and harmonicity

The peeling process of the infinite random type I triangulation, before conditioning, changes the
perimeter by a step distributed according to the measure `TauCeti.Peeling.perimeterStepLaw` on
`ℤ`. It steps up by one with probability `1 / √3`, and down by `k ≥ 0` with probability
`2 · 12⁻ᵏ · Z(k + 1)`, where `Z` is the critical partition function of a disk. This is a
probability measure with mean zero.

The walk is killed when the perimeter becomes nonpositive. The function
`TauCeti.Peeling.harmonicFunction` is harmonic for this killed walk, which allows one to condition
the walk to stay positive by Doob's transform. Equivalently, Budzinski's constants satisfy a
recurrence in terms of the critical partition function.

## Main statements

* `TauCeti.Peeling.integrable_intCast_perimeterStepLaw` and
  `TauCeti.Peeling.integral_intCast_perimeterStepLaw_eq_zero`: the step law has an integrable
  step with integral zero.
* `TauCeti.Peeling.harmonicFunction_harmonic`: `∑_q ν(q - p) h(q) = h(p)` for `p ≥ 1`.
* `TauCeti.markovConstant_eq_criticalDiskPartition`: the equivalent recurrence for Budzinski's
  constants.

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
mass `1 / √3` to `1` and mass `2 · 12⁻ᵏ · Z(k + 1)` to `-k`, for every `k ≥ 0`, where
`Z = TauCeti.criticalDiskPartition`. -/
noncomputable def perimeterStepLaw : Measure ℤ :=
  ENNReal.ofReal (1 / √3) • Measure.dirac 1 +
    Measure.sum fun k : ℕ ↦
      (2 * (12 : ℝ≥0∞)⁻¹ ^ k * criticalDiskPartition (k + 1)) •
        Measure.dirac (-(k : ℤ))

/-- Unfolding formula for `TauCeti.Peeling.perimeterStepLaw`. -/
theorem perimeterStepLaw_def :
    perimeterStepLaw =
      ENNReal.ofReal (1 / √3) • Measure.dirac 1 +
        Measure.sum fun k : ℕ ↦
          (2 * (12 : ℝ≥0∞)⁻¹ ^ k * criticalDiskPartition (k + 1)) •
            Measure.dirac (-(k : ℤ)) :=
  (rfl)

/-- The step law gives mass `1 / √3` to the upward step. -/
@[simp]
theorem perimeterStepLaw_one : perimeterStepLaw {1} = ENNReal.ofReal (1 / √3) := by
  rw [perimeterStepLaw_def, add_apply, Measure.sum_apply _ (measurableSet_singleton _)]
  have h (k : ℕ) : (-(k : ℤ)) ≠ 1 := by omega
  simp [h]

/-- The step law gives mass `2 · 12⁻ᵏ · Z(k + 1)` to the step `-k`, for `k ≥ 0`. -/
@[simp]
theorem perimeterStepLaw_neg_natCast (k : ℕ) :
    perimeterStepLaw {-(k : ℤ)} =
      2 * (12 : ℝ≥0∞)⁻¹ ^ k * criticalDiskPartition (k + 1) := by
  rw [perimeterStepLaw_def, add_apply, Measure.sum_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_single k]
  · have h : (1 : ℤ) ≠ -(k : ℤ) := by omega
    simp [h]
  · intro j hj
    have h : (-(j : ℤ)) ≠ -(k : ℤ) := by omega
    simp [h]

/-- The step law vanishes on steps greater than one. -/
theorem perimeterStepLaw_of_one_lt {j : ℤ} (hj : 1 < j) : perimeterStepLaw {j} = 0 := by
  rw [perimeterStepLaw_def, add_apply, Measure.sum_apply _ (measurableSet_singleton _)]
  have h1 : (1 : ℤ) ≠ j := by omega
  have h (k : ℕ) : (-(k : ℤ)) ≠ j := by omega
  simp [h1, h]

/-! ### Normalized central binomial coefficients -/

private noncomputable def b (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4 ^ n

private lemma b_nonneg (n : ℕ) : 0 ≤ b n := by
  unfold b
  positivity

@[simp] private lemma b_zero : b 0 = 1 := by simp [b]

@[simp] private lemma b_one : b 1 = 1 / 2 := by norm_num [b, Nat.centralBinom]

private lemma b_succ (n : ℕ) : 2 * ((n : ℝ) + 1) * b (n + 1) = (2 * n + 1) * b n := by
  have h : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) =
      2 * (2 * n + 1) * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold b
  rw [pow_succ]
  field_simp
  linear_combination 2 * h

private lemma b_succ_le (n : ℕ) : b (n + 1) ≤ b n := by
  have h := b_succ n
  have hb := b_nonneg n
  nlinarith [show (0 : ℝ) ≤ n by positivity]

private lemma tendsto_b : Tendsto b atTop (𝓝 0) := tendsto_centralBinom_div_four_pow

private lemma conv_b (n : ℕ) : ∑ i ∈ range (n + 1), b i * b (n - i) = 1 := by
  have h : ∑ i ∈ range (n + 1),
      (i.centralBinom : ℝ) * ((n - i).centralBinom : ℝ) = 4 ^ n := by
    exact_mod_cast Nat.sum_range_centralBinom_mul_centralBinom n
  calc
    ∑ i ∈ range (n + 1), b i * b (n - i) =
        (∑ i ∈ range (n + 1),
          (i.centralBinom : ℝ) * ((n - i).centralBinom : ℝ)) / 4 ^ n := by
      rw [sum_div]
      refine sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hp : (4 : ℝ) ^ n = 4 ^ i * 4 ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi']
      rw [hp]
      unfold b
      field_simp
    _ = 1 := by rw [h]; field_simp

private lemma harmonicFunction_eq_b (n : ℕ) : harmonicFunction (n + 1) =
    harmonicFunction n + b n := by
  rw [harmonicFunction_succ, b, Nat.centralBinom_eq_two_mul_choose]

/-! ### The downward steps as second differences -/

private noncomputable def z (p : ℕ) : ℝ :=
  if p = 0 then 0 else if p = 1 then (2 - √3) / 4 else
    6 ^ p * (2 * p - 5)‼ / (8 * √3 * p !)

private lemma sqrt_three_lt_two : √(3 : ℝ) < 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

private lemma z_nonneg (p : ℕ) : 0 ≤ z p := by
  unfold z
  split_ifs
  · rfl
  · exact div_nonneg (sub_nonneg.mpr sqrt_three_lt_two.le) (by norm_num)
  · positivity

private lemma critical_eq_z (p : ℕ) : criticalDiskPartition p = ENNReal.ofReal (z p) := by
  rcases p with _ | _ | p
  · simp [z]
  · simp [z]
  · rw [criticalDiskPartition_of_two_le (by omega)]
    simp [z]

private noncomputable def w (k : ℕ) : ℝ := 2 * (12 : ℝ)⁻¹ ^ k * z (k + 1)

private lemma w_nonneg (k : ℕ) : 0 ≤ w k := by
  unfold w
  exact mul_nonneg (by positivity) (z_nonneg _)

private lemma coeff_eq (k : ℕ) :
    2 * (12 : ℝ≥0∞)⁻¹ ^ k * criticalDiskPartition (k + 1) = ENNReal.ofReal (w k) := by
  rw [critical_eq_z, w, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

private lemma w_zero : w 0 = 1 - √3 / 2 := by
  simp [w, z]
  ring

private lemma z_add_two (k : ℕ) :
    z (k + 2) = ((k + 2).centralBinom : ℝ) * 3 ^ (k + 2) /
      (8 * √3 * ((2 * k + 3) * (2 * k + 1))) := by
  have hdf : ((2 * k + 3)‼ : ℝ) = (2 * k + 3) * ((2 * k + 1) * (2 * k - 1)‼) := by
    rw [Nat.doubleFactorial_two_mul_add_three]
    push_cast
    ring
  have hidx : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
  have hidx' : 2 * (k + 2) - 5 = 2 * k - 1 := by omega
  have hC : ((k + 2).centralBinom : ℝ) * (k + 2)! = 2 ^ (k + 2) * (2 * k + 3)‼ := by
    have h := Nat.centralBinom_mul_factorial (k + 2)
    rw [hidx] at h
    exact_mod_cast h
  have h6 : (6 : ℝ) ^ (k + 2) = 2 ^ (k + 2) * 3 ^ (k + 2) := by rw [← mul_pow]; norm_num
  simp only [z, show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, ↓reduceIte]
  rw [hidx', h6, div_eq_div_iff (by positivity) (by positivity)]
  -- The double factorial relation converts the closed form into central binomials.
  rw [hdf] at hC
  linear_combination (-(3 : ℝ) ^ (k + 2) * (8 * √3)) * hC

private lemma w_succ (k : ℕ) :
    w (k + 1) = √3 / 3 * (b k - 2 * b (k + 1) + b (k + 2)) := by
  have h0 := b_succ k
  have h1 := b_succ (k + 1)
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hw : w (k + 1) = √3 * b (k + 2) / ((2 * k + 3) * (2 * k + 1)) := by
    unfold w
    rw [show k + 1 + 1 = k + 2 by omega, z_add_two]
    unfold b
    have h12 : (12 : ℝ) ^ (k + 1) = 3 ^ (k + 1) * 4 ^ (k + 1) := by rw [← mul_pow]; norm_num
    rw [inv_pow, h12]
    simp only [show k + 2 = (k + 1) + 1 by omega, pow_succ]
    field_simp
    ring_nf
    -- Reduce powers of the square root.
    simp only [hs]
    ring
  rw [hw]
  -- Express the second difference through the recurrence of the central binomials.
  have e1 : b (k + 1) = (2 * k + 1) / (2 * (k + 1)) * b k := by
    field_simp
    linear_combination h0
  have e2 : b (k + 2) = (2 * k + 3) / (2 * (k + 2)) * b (k + 1) := by
    push_cast at h1
    rw [show k + 1 + 1 = k + 2 by omega] at h1
    field_simp
    linear_combination h1
  rw [e2, e1]
  field_simp
  ring

private lemma hasSum_of_tendsto_nonneg {f : ℕ → ℝ} {l : ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : Tendsto (fun N => ∑ k ∈ range N, f k) atTop (𝓝 l)) : HasSum f l :=
  (hasSum_iff_tendsto_nat_of_nonneg hf l).mpr h

private lemma hasSum_shift {f : ℕ → ℝ} {a c : ℝ} (h : HasSum (fun n => f (n + 1)) a)
    (hc : c = a + f 0) : HasSum f c := by
  apply (hasSum_nat_add_iff' 1).mp
  convert h using 1
  simp [hc]

/-! ### Total mass and mean -/

private lemma sum_w_succ (N : ℕ) :
    ∑ k ∈ range N, w (k + 1) = √3 / 3 * (1 / 2 - (b N - b (N + 1))) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ, ih, w_succ]
    ring

private lemma sum_w_moment (N : ℕ) :
    ∑ k ∈ range N, ((k : ℝ) + 1) * w (k + 1) =
      √3 / 3 * (1 - b N - N * (b N - b (N + 1))) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ, ih, w_succ]
    push_cast
    ring

private lemma tendsto_b_succ : Tendsto (fun N => b (N + 1)) atTop (𝓝 0) :=
  tendsto_b.comp (tendsto_add_atTop_nat 1)

private lemma hasSum_w : HasSum w (1 - 1 / √3) := by
  have ht : Tendsto (fun N => ∑ k ∈ range N, w (k + 1)) atTop (𝓝 (√3 / 3 * (1 / 2))) := by
    simp_rw [sum_w_succ]
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
      (tendsto_b.sub tendsto_b_succ) |>.const_mul (√3 / 3)
  refine hasSum_shift (hasSum_of_tendsto_nonneg (fun k => w_nonneg (k + 1)) ht) ?_
  rw [w_zero]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  field_simp
  nlinarith

private lemma hasSum_w_moment : HasSum (fun k : ℕ => (k : ℝ) * w k) (1 / √3) := by
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) * (b N - b (N + 1))) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => mul_nonneg (by positivity) (sub_nonneg.mpr (b_succ_le N)))
      (fun N => ?_) tendsto_b
    have h := b_succ N
    have h1 := b_nonneg (N + 1)
    have h2 := b_nonneg N
    have h3 : b N - b (N + 1) = b N / (2 * ((N : ℝ) + 1)) := by
      field_simp
      linear_combination -h
    rw [h3]
    rw [mul_div_assoc']
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [show (0 : ℝ) ≤ N by positivity]
  have ht : Tendsto (fun N => ∑ k ∈ range N, ((k : ℝ) + 1) * w (k + 1)) atTop
      (𝓝 (√3 / 3 * 1)) := by
    simp_rw [sum_w_moment]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_b).sub hlim |>.const_mul
      (√3 / 3)
  have hsum := hasSum_of_tendsto_nonneg (f := fun k : ℕ => ((k : ℝ) + 1) * w (k + 1))
    (fun k : ℕ => mul_nonneg (by positivity) (w_nonneg (k + 1))) ht
  refine hasSum_shift (f := fun k : ℕ => (k : ℝ) * w k) (by simpa using hsum) ?_
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  simp only [Nat.cast_zero, zero_mul, add_zero]
  field_simp
  nlinarith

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
  have h0 := conv_b m
  have h1 : ∑ j ∈ range (m + 1), b (j + 1) * b (m - j) = 1 - b (m + 1) := by
    have h := conv_b (m + 1)
    rw [sum_range_succ'] at h
    simp only [b_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub] at h
    linarith
  have h2 : ∑ j ∈ range (m + 1), b (j + 2) * b (m - j) =
      1 - b (m + 2) - 1 / 2 * b (m + 1) := by
    have h := conv_b (m + 2)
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
    rw [show m + 1 + 1 = m + 2 by omega] at *
    have hh := harmonicFunction_eq_b (m + 1)
    rw [show m + 1 + 1 = m + 2 by omega] at hh
    linarith

/-- The real-valued finite form of the harmonicity relation. -/
private lemma harmonic_finite (m : ℕ) :
    1 / √3 * harmonicFunction (m + 1 + 1) +
      ∑ k ∈ range (m + 1 + 1), w k * harmonicFunction (m + 1 - k) =
        harmonicFunction (m + 1) := by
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
  rw [hT, T_eq, harmonicFunction_eq_b (m + 1)]
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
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
    rw [e, perimeterStepLaw_neg_natCast, coeff_eq]
  have hup : perimeterStepLaw {((m + 1 + 1 : ℕ) : ℤ) - (m + 1 : ℕ)} =
      ENNReal.ofReal (1 / √3) := by
    have e : ((m + 1 + 1 : ℕ) : ℤ) - (m + 1 : ℕ) = 1 := by omega
    rw [e, perimeterStepLaw_one]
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
    rw [perimeterStepLaw_of_one_lt (by omega), zero_mul]

end Peeling

open Peeling

/-- **Budzinski's recurrence for the Markov constants** at the critical weight:
`C_p = (12√3)⁻¹ C_{p+1} + 2 ∑_{i < p} C_{p-i} Z(i + 1)` for `p ≥ 1`. -/
theorem markovConstant_eq_criticalDiskPartition {p : ℕ} (hp : 1 ≤ p) :
    markovConstant p =
      (12 * √3)⁻¹ * markovConstant (p + 1) +
        2 * ∑ i ∈ range p, markovConstant (p - i) * (criticalDiskPartition (i + 1)).toReal := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have h := harmonic_finite m
  rw [sum_range_succ] at h
  simp only [Nat.sub_self, harmonicFunction_zero, mul_zero, add_zero] at h
  have hterm : ∀ i ∈ range (m + 1),
      markovConstant (m + 1 - i) * (criticalDiskPartition (i + 1)).toReal * 2 =
        √3 * 12 ^ (m + 1) * (w i * harmonicFunction (m + 1 - i)) := by
    intro i hi
    have hi' : i ≤ m + 1 := (mem_range.mp hi).le
    rw [markovConstant_eq, critical_eq_z, ENNReal.toReal_ofReal (z_nonneg _)]
    unfold w
    have hp12 : (12 : ℝ) ^ (m + 1) = 12 ^ (m + 1 - i) * 12 ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi']
    rw [hp12, inv_pow]
    field_simp
  have hsum :
      2 * ∑ i ∈ range (m + 1), markovConstant (m + 1 - i) *
          (criticalDiskPartition (i + 1)).toReal =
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
