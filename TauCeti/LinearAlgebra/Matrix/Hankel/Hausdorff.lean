/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Polynomial.Bernstein
public import TauCeti.LinearAlgebra.Matrix.Hankel.RepresentingMeasure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Data.Nat.Choose.Ratio
import TauCeti.RingTheory.Polynomial.Bernstein

/-!
# Hausdorff's moment theorem

A real sequence `m` is *completely monotone* when `∑_{j ≤ n} (-1) ^ j C(n, j) m (k + j) ≥ 0` for
all `n` and `k`, that is `(-1) ^ n Δⁿ m ≥ 0` for the forward difference `Δ`. Hausdorff's theorem
says that `m` is completely monotone if and only if some measure carried by `[0, 1]` represents
`m`.

The sum is the Riesz functional `L_m` of `X ^ k (1 - X) ^ n`. If a measure `μ` carried by `[0, 1]`
represents `m`, this is `∫ x ^ k (1 - x) ^ n dμ ≥ 0`. Conversely, the weights
`w n j = L_m (bernsteinPolynomial ℝ n j)` are nonnegative, they sum to `m 0`, and
`∑_j C(j, k) w n j = C(n, k) m k`. Thus the atomic measure `∑_j w n j δ_{j / n}` has `k`-th
moment within `m 0 * C(k, 2) / n` of `m k`. For `m 0 > 0` the normalized measures lie in the
compact space of probability measures on `[0, 1]`, and a limit of a subsequence, scaled by
`m 0`, represents `m`. For `m 0 = 0` the sequence is `0`.

## Main definitions

* `TauCeti.IsCompletelyMonotoneSeq m`: `m` is completely monotone.

## Main statements

* `TauCeti.isCompletelyMonotoneSeq_iff_fwdDiff`: the definition with Mathlib's forward
  difference.
* `TauCeti.isCompletelyMonotoneSeq_iff_rieszFunctional_nonneg`: the definition with the Riesz
  functional.
* `TauCeti.isCompletelyMonotoneSeq_iff_exists_represents`: Hausdorff's theorem.

## References

* K. Schmüdgen, *Ten Lectures on the Moment Problem*, Theorem 1.18, p. 16.
-/

public section

open MeasureTheory Polynomial Filter Finset
open scoped Topology

namespace TauCeti

variable {m : ℕ → ℝ}

/-- A real sequence `m` is *completely monotone* when
`∑_{j ≤ n} (-1) ^ j C(n, j) m (k + j) ≥ 0` for all `n` and `k`. -/
def IsCompletelyMonotoneSeq (m : ℕ → ℝ) : Prop :=
  ∀ n k : ℕ, 0 ≤ ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * m (k + j)

/-- The defining property of `TauCeti.IsCompletelyMonotoneSeq`. -/
theorem isCompletelyMonotoneSeq_iff : IsCompletelyMonotoneSeq m ↔
    ∀ n k : ℕ, 0 ≤ ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * m (k + j) :=
  Iff.rfl

/-- The Riesz functional of `X ^ k (1 - X) ^ n` is `∑_{j ≤ n} (-1) ^ j C(n, j) m (k + j)`. -/
theorem rieszFunctional_X_pow_mul_one_sub_X_pow {R : Type*} [CommRing R] (m : ℕ → R)
    (k n : ℕ) : rieszFunctional m (X ^ k * (1 - X) ^ n) =
      ∑ j ∈ range (n + 1), (-1 : R) ^ j * (n.choose j : R) * m (k + j) := by
  rw [sub_eq_neg_add, add_pow, mul_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show (X : R[X]) ^ k * ((-X) ^ j * 1 ^ (n - j) * (n.choose j : R[X])) =
      C ((-1 : R) ^ j * n.choose j) * X ^ (k + j) by
    simp only [neg_pow (X : R[X]), one_pow, mul_one, pow_add, map_mul, map_pow, map_neg,
      map_one, map_natCast]
    ring, C_mul_X_pow_eq_monomial, rieszFunctional_monomial]

/-- A sequence is completely monotone iff its Riesz functional is nonnegative on every
`X ^ k (1 - X) ^ n`. -/
theorem isCompletelyMonotoneSeq_iff_rieszFunctional_nonneg :
    IsCompletelyMonotoneSeq m ↔ ∀ n k : ℕ, 0 ≤ rieszFunctional m (X ^ k * (1 - X) ^ n) := by
  simp only [rieszFunctional_X_pow_mul_one_sub_X_pow, isCompletelyMonotoneSeq_iff]

/-- A sequence is completely monotone iff `(-1) ^ n Δⁿ m ≥ 0` for Mathlib's forward difference
`Δ = fwdDiff 1`. -/
theorem isCompletelyMonotoneSeq_iff_fwdDiff :
    IsCompletelyMonotoneSeq m ↔ ∀ n k : ℕ, 0 ≤ (-1 : ℝ) ^ n * (fwdDiff 1)^[n] m k := by
  have h (n k : ℕ) : (-1 : ℝ) ^ n * (fwdDiff 1)^[n] m k =
      ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * m (k + j) := by
    rw [fwdDiff_iter_eq_sum_shift, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (mem_range.mp hj))
    have h1 : (-1 : ℝ) ^ i * (-1) ^ i = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [Nat.add_sub_cancel_left, smul_eq_mul, mul_one, zsmul_eq_mul, pow_add]
    push_cast
    linear_combination ((-1 : ℝ) ^ j * ((j + i).choose j : ℝ) * m (k + j)) * h1
  simp only [h, isCompletelyMonotoneSeq_iff]

/-- The terms of a completely monotone sequence are nonnegative. -/
theorem IsCompletelyMonotoneSeq.nonneg (h : IsCompletelyMonotoneSeq m) (k : ℕ) : 0 ≤ m k := by
  simpa using h 0 k

/-- A completely monotone sequence is antitone. -/
theorem IsCompletelyMonotoneSeq.antitone (h : IsCompletelyMonotoneSeq m) : Antitone m :=
  antitone_nat_of_succ_le fun k => by
    simpa [sum_range_succ, ← sub_eq_add_neg] using h 1 k

/-- The Riesz functional of a completely monotone sequence is nonnegative on the Bernstein
polynomials. -/
theorem IsCompletelyMonotoneSeq.rieszFunctional_bernsteinPolynomial_nonneg
    (h : IsCompletelyMonotoneSeq m) (n j : ℕ) :
    0 ≤ rieszFunctional m (bernsteinPolynomial ℝ n j) := by
  rw [bernsteinPolynomial, ← map_natCast C, mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (isCompletelyMonotoneSeq_iff_rieszFunctional_nonneg.mp h _ _)

/-- The Riesz functional values of the Bernstein polynomials of degree `n` sum to `m 0`. -/
theorem sum_rieszFunctional_bernsteinPolynomial {R : Type*} [CommRing R] (m : ℕ → R) (n : ℕ) :
    ∑ j ∈ range (n + 1), rieszFunctional m (bernsteinPolynomial R n j) = m 0 := by
  rw [← map_sum, bernsteinPolynomial.sum, rieszFunctional_one]

/-- The binomial moments of the Riesz functional values of the Bernstein polynomials:
`∑_{j ≤ n} C(j, k) L_m (bernsteinPolynomial R n j) = C(n, k) m k`. -/
theorem sum_choose_mul_rieszFunctional_bernsteinPolynomial {R : Type*} [CommRing R]
    (m : ℕ → R) (n k : ℕ) :
    ∑ j ∈ range (n + 1), (j.choose k : R) * rieszFunctional m (bernsteinPolynomial R n j) =
      n.choose k * m k := by
  have h := congrArg (rieszFunctional m) (bernsteinPolynomial.sum_choose_smul R n k)
  simp only [map_sum, map_nsmul, rieszFunctional_X_pow] at h
  simpa only [nsmul_eq_mul] using h

/-- For a completely monotone `m` and `k ≤ n`, the `k`-th moment
`∑_{j ≤ n} L_m (bernsteinPolynomial ℝ n j) (j / n) ^ k` of the Bernstein atoms exceeds `m k` by
at most `m 0 * C(k, 2) / n`. -/
theorem IsCompletelyMonotoneSeq.sum_rieszFunctional_bernsteinPolynomial_mul_div_pow_sub_mem
    (h : IsCompletelyMonotoneSeq m) {n k : ℕ} (hkn : k ≤ n) :
    ∑ j ∈ range (n + 1), rieszFunctional m (bernsteinPolynomial ℝ n j) * ((j : ℝ) / n) ^ k -
      m k ∈ Set.Icc 0 (m 0 * ((k.choose 2 : ℝ) / n)) := by
  have hC : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
  have hmk : ∑ j ∈ range (n + 1), rieszFunctional m (bernsteinPolynomial ℝ n j) *
      ((j.choose k : ℝ) / n.choose k) = m k := by
    simp_rw [mul_div_assoc', ← sum_div, mul_comm (rieszFunctional m _)]
    rw [sum_choose_mul_rieszFunctional_bernsteinPolynomial, mul_div_cancel_left₀ _ hC]
  have hjn {j : ℕ} (hj : j ∈ range (n + 1)) : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [← hmk, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine ⟨sum_nonneg fun j hj => mul_nonneg (h.rieszFunctional_bernsteinPolynomial_nonneg n j)
    (sub_nonneg.mpr (Nat.choose_div_choose_le_div_pow (hjn hj) k)), ?_⟩
  rw [← sum_rieszFunctional_bernsteinPolynomial m n, sum_mul]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (Nat.div_pow_sub_choose_div_choose_le (hjn hj) k)
    (h.rieszFunctional_bernsteinPolynomial_nonneg n j)

/-- The easy half of Hausdorff's theorem: a sequence represented by a measure carried by
`[0, 1]` is completely monotone. -/
theorem Represents.isCompletelyMonotoneSeq {μ : Measure ℝ} (h : Represents μ m)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 1) : IsCompletelyMonotoneSeq m := by
  refine isCompletelyMonotoneSeq_iff_rieszFunctional_nonneg.mpr fun n k => ?_
  rw [← (h.representsUpTo (k + n)).integral_eval (by compute_degree!)]
  refine integral_nonneg_of_ae (hμ.mono fun x hx => ?_)
  simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one, Pi.zero_apply]
  exact mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)

/-- The image in `ℝ` of a finite measure on a compact set `s` represents its moment
sequence `k ↦ ∫ y ^ k dν`. -/
theorem represents_map_subtypeVal {s : Set ℝ} [CompactSpace s] (ν : Measure s)
    [IsFiniteMeasure ν] : Represents (ν.map Subtype.val) fun k => ∫ y, (y : ℝ) ^ k ∂ν :=
  represents_iff.mpr fun k => by
    have hf : Continuous fun x : ℝ => x ^ k := continuous_pow k
    refine ⟨(integrable_map_measure hf.aestronglyMeasurable
      measurable_subtypeVal.aemeasurable).mpr ?_,
      integral_map measurable_subtypeVal.aemeasurable hf.aestronglyMeasurable⟩
    exact ((BoundedContinuousFunction.mkOfCompact
      ⟨fun y : s => (y : ℝ) ^ k, by fun_prop⟩).integrable ν).congr
        (ae_of_all _ fun y => BoundedContinuousFunction.mkOfCompact_apply _ y)

/-- The atomic measure `∑_{j ≤ n} (L_m (bernsteinPolynomial ℝ n j) / m 0) δ_{j / n}` on
`[0, 1]`. -/
private noncomputable def bernsteinAtoms (m : ℕ → ℝ) (n : ℕ) : Measure (Set.Icc (0 : ℝ) 1) :=
  ∑ j ∈ range (n + 1), ENNReal.ofReal (rieszFunctional m (bernsteinPolynomial ℝ n j) / m 0) •
    Measure.dirac (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n))

/-- For a completely monotone `m`, integration against `bernsteinAtoms m n` is the weighted sum
over the atoms `j / n`. -/
private theorem integral_bernsteinAtoms (h : IsCompletelyMonotoneSeq m) (n : ℕ)
    (f : Set.Icc (0 : ℝ) 1 → ℝ) :
    ∫ y, f y ∂bernsteinAtoms m n = ∑ j ∈ range (n + 1),
      rieszFunctional m (bernsteinPolynomial ℝ n j) / m 0 *
        f (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n)) := by
  rw [bernsteinAtoms, integral_finsetSum_measure fun j _ =>
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal
    (div_nonneg (h.rieszFunctional_bernsteinPolynomial_nonneg n j) (h.nonneg 0))]

/-- For a completely monotone `m` with `m 0 > 0`, `bernsteinAtoms m n` is a probability
measure. -/
private theorem isProbabilityMeasure_bernsteinAtoms (h : IsCompletelyMonotoneSeq m)
    (h0 : 0 < m 0) (n : ℕ) : IsProbabilityMeasure (bernsteinAtoms m n) := by
  constructor
  simp only [bernsteinAtoms, FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ =>
      div_nonneg (h.rieszFunctional_bernsteinPolynomial_nonneg n j) h0.le,
    ← sum_div, sum_rieszFunctional_bernsteinPolynomial, div_self h0.ne', ENNReal.ofReal_one]

/-- For a completely monotone `m`, the `k`-th moments of `bernsteinAtoms m n` tend to
`m k / m 0`. -/
private theorem tendsto_integral_pow_bernsteinAtoms (h : IsCompletelyMonotoneSeq m)
    (k : ℕ) : Tendsto (fun n => ∫ y, (y : ℝ) ^ k ∂bernsteinAtoms m n) atTop
      (𝓝 (m k / m 0)) := by
  have hint (n : ℕ) : ∫ y, (y : ℝ) ^ k ∂bernsteinAtoms m n = (∑ j ∈ range (n + 1),
      rieszFunctional m (bernsteinPolynomial ℝ n j) * ((j : ℝ) / n) ^ k) / m 0 := by
    rw [integral_bernsteinAtoms h n, sum_div]
    refine sum_congr rfl fun j hj => ?_
    rw [Set.projIcc_of_mem _ ⟨div_nonneg j.cast_nonneg n.cast_nonneg, div_le_one_of_le₀
      (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)) n.cast_nonneg⟩, div_mul_eq_mul_div]
  simp_rw [hint]
  refine Tendsto.div_const ?_ _
  have hup : Tendsto (fun n : ℕ => m k + m 0 * ((k.choose 2 : ℝ) / n)) atTop (𝓝 (m k)) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add ((tendsto_const_div_atTop_nhds_zero_nat _).const_mul (m 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    ((eventually_ge_atTop k).mono fun n hn => ?_) ((eventually_ge_atTop k).mono fun n hn => ?_)
  · exact sub_nonneg.mp (h.sum_rieszFunctional_bernsteinPolynomial_mul_div_pow_sub_mem hn).1
  · exact sub_le_iff_le_add'.mp (h.sum_rieszFunctional_bernsteinPolynomial_mul_div_pow_sub_mem hn).2

/-- A completely monotone sequence with `m 0 > 0` is `m 0` times the moment sequence of a
probability measure on `[0, 1]`. -/
private theorem IsCompletelyMonotoneSeq.exists_probabilityMeasure (h : IsCompletelyMonotoneSeq m)
    (h0 : 0 < m 0) : ∃ ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1),
      ∀ k, ∫ y, (y : ℝ) ^ k ∂(ν : Measure (Set.Icc (0 : ℝ) 1)) = m k / m 0 := by
  let ρ : ℕ → ProbabilityMeasure (Set.Icc (0 : ℝ) 1) := fun n =>
    ⟨bernsteinAtoms m n, isProbabilityMeasure_bernsteinAtoms h h0 n⟩
  obtain ⟨ν, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq ρ
  refine ⟨ν, fun k => ?_⟩
  have h₁ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
    (BoundedContinuousFunction.mkOfCompact ⟨fun y => (y : ℝ) ^ k, by fun_prop⟩)
  simp only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, ρ] at h₁
  exact tendsto_nhds_unique h₁ ((tendsto_integral_pow_bernsteinAtoms h k).comp hφ.tendsto_atTop)

/-- The hard half of Hausdorff's theorem: a completely monotone sequence is represented by a
measure carried by `[0, 1]`. -/
theorem IsCompletelyMonotoneSeq.exists_represents (h : IsCompletelyMonotoneSeq m) :
    ∃ μ : Measure ℝ, Represents μ m ∧ ∀ᵐ x ∂μ, x ∈ Set.Icc 0 1 := by
  rcases (h.nonneg 0).eq_or_lt with h0 | h0
  · have hm : m = 0 := funext fun k => le_antisymm ((h.antitone k.zero_le).trans h0.ge)
      (h.nonneg k)
    subst hm
    exact ⟨0, represents_zero, by simp⟩
  obtain ⟨ν, hν⟩ := h.exists_probabilityMeasure h0
  refine ⟨ENNReal.ofReal (m 0) • (ν : Measure (Set.Icc (0 : ℝ) 1)).map Subtype.val, ?_,
    Measure.ae_smul_measure ?_ _⟩
  · convert (represents_map_subtypeVal (ν : Measure (Set.Icc (0 : ℝ) 1))).smul
      (ENNReal.ofReal_ne_top (r := m 0)) using 1
    ext k
    rw [Pi.smul_apply, hν k, ENNReal.toReal_ofReal h0.le, smul_eq_mul, mul_div_cancel₀ _ h0.ne']
  · simpa only [Subtype.range_coe] using
      ae_map_mem_range (f := ((↑) : Set.Icc (0 : ℝ) 1 → ℝ))
        (by simpa only [Subtype.range_coe] using measurableSet_Icc)
        measurable_subtypeVal.aemeasurable

/-- **Hausdorff's moment theorem.** A real sequence is completely monotone if and only if some
measure carried by `[0, 1]` represents it. -/
theorem isCompletelyMonotoneSeq_iff_exists_represents (m : ℕ → ℝ) :
    IsCompletelyMonotoneSeq m ↔ ∃ μ : Measure ℝ, Represents μ m ∧ ∀ᵐ x ∂μ, x ∈ Set.Icc 0 1 :=
  ⟨IsCompletelyMonotoneSeq.exists_represents, fun ⟨_, h, hμ⟩ => h.isCompletelyMonotoneSeq hμ⟩

/-! ### Checks -/

/-- `(1, 1/2, 0, 0, …)` is not completely monotone: `n = 3`, `k = 0` gives `-1/2`. -/
example : ¬ IsCompletelyMonotoneSeq fun k => if k = 0 then 1 else if k = 1 then 1 / 2 else 0 :=
  fun h => by
    have := h 3 0
    norm_num [sum_range_succ, Nat.choose] at this

/-- The moments `2 ^ k` of `δ₂` fail at `n = 1`, `k = 0`. -/
example : ¬ IsCompletelyMonotoneSeq fun k => (2 : ℝ) ^ k := fun h => by
  have := h 1 0
  norm_num [sum_range_succ] at this

/-- The moments `(-1) ^ k` of `δ₋₁` fail at `n = 0`, `k = 1`. -/
example : ¬ IsCompletelyMonotoneSeq fun k => (-1 : ℝ) ^ k := fun h => by
  have := h 0 1
  norm_num at this

end TauCeti
