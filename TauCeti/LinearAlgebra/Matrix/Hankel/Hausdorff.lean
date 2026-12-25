/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hankel.CompletelyMonotone
public import TauCeti.LinearAlgebra.Matrix.Hankel.RepresentingMeasure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.LinearAlgebra.Matrix.Hankel.Bernstein

/-!
# Hausdorff's moment theorem

A real sequence `m` is completely monotone (`TauCeti.IsCompletelyMonotoneSeq`) if and only if
some measure carried by `[0, 1]` represents `m`.

## Main statements

* `TauCeti.Represents.isCompletelyMonotoneSeq`: a sequence represented by a measure carried by
  `[0, 1]` is completely monotone.
* `TauCeti.IsCompletelyMonotoneSeq.exists_represents`: a completely monotone sequence is
  represented by a measure carried by `[0, 1]`.
* `TauCeti.isCompletelyMonotoneSeq_iff_exists_represents`: Hausdorff's theorem.
* `TauCeti.IsCompletelyMonotoneSeq.existsUnique_represents`: the representing measure is unique
  among all measures on `ℝ`.

## Implementation notes

For `m 0 > 0` the existence uses the probability measures `∑_{j ≤ n} (w n j / m 0) δ_{j / n}`
on `[0, 1]`, with the weights `w n j = L_m (bernsteinPolynomial ℝ n j)`. The space of
probability measures on `[0, 1]` is compact, and `m 0` times the limit of a convergent
subsequence represents `m`.

## References

* K. Schmüdgen, *Ten Lectures on the Moment Problem*, arXiv:2008.12698, Theorem 1.18, p. 16.
-/

public section

open MeasureTheory Polynomial Filter Finset
open scoped Topology

namespace TauCeti

variable {m : ℕ → ℝ}

/-- The easy half of Hausdorff's theorem: a sequence represented by a measure carried by
`[0, 1]` is completely monotone. -/
theorem Represents.isCompletelyMonotoneSeq {μ : Measure ℝ} (h : Represents μ m)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 1) : IsCompletelyMonotoneSeq m := by
  refine isCompletelyMonotoneSeq_iff_rieszFunctional_nonneg.mpr fun n k => ?_
  rw [← (h.representsUpTo (k + n)).integral_eval (by compute_degree!)]
  refine integral_nonneg_of_ae (hμ.mono fun x hx => ?_)
  simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one, Pi.zero_apply]
  exact mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)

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
  have h₂ := (tendsto_integral_pow_bernsteinAtoms h k).comp hφ.tendsto_atTop
  simp only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, ρ] at h₁
  rw [Function.comp_def] at h₂
  exact tendsto_nhds_unique h₁ h₂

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
  · convert (represents_map_subtypeVal (Metric.isBounded_Icc 0 1)
      (ν : Measure (Set.Icc (0 : ℝ) 1))).smul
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

/-- **Uniqueness in Hausdorff's theorem.** A completely monotone sequence is represented by exactly
one measure on `ℝ`, namely the one carried by `[0, 1]` that
`TauCeti.IsCompletelyMonotoneSeq.exists_represents` provides. -/
theorem IsCompletelyMonotoneSeq.existsUnique_represents (h : IsCompletelyMonotoneSeq m) :
    ∃! μ : Measure ℝ, Represents μ m := by
  obtain ⟨μ, hμ, hμI⟩ := h.exists_represents
  exact ⟨μ, hμ, fun _ hν => hμ.eq_of_isCompact hν isCompact_Icc hμI⟩

/-! ### Checks -/

/-- The moments `1, 1/2, 1/2, ...` of `(δ₀ + δ₁) / 2` form a completely monotone sequence. -/
example : IsCompletelyMonotoneSeq
    ((ENNReal.ofReal (1 / 2)).toReal • ((fun k : ℕ => (0 : ℝ) ^ k) + fun k => (1 : ℝ) ^ k)) := by
  refine (((represents_dirac 0).add (represents_dirac 1)).smul
    ENNReal.ofReal_ne_top).isCompletelyMonotoneSeq ?_
  exact Measure.ae_smul_measure (ae_add_measure_iff.mpr
    ⟨(ae_dirac_iff measurableSet_Icc).mpr (by norm_num),
      (ae_dirac_iff measurableSet_Icc).mpr (by norm_num)⟩) _

end TauCeti
