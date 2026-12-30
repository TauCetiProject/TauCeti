/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Binomial
public import TauCeti.Probability.GeneratingFunction
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Multichoose
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.RingTheory.Binomial

/-!
# The Sibuya distribution

For `0 < α ≤ 1` the Sibuya law is the probability measure on the positive integers with generating
function `1 - (1 - z) ^ α`. Its mass at `k ≥ 1` is the negative of the coefficient of `z ^ k` in
`(1 - z) ^ α`, which in terms of multiset coefficients is `-Ring.multichoose (-α) k`; equivalently
it is `α (1 - α) (2 - α) ⋯ (k - 1 - α) / k!`. It is the law of the first success in independent
trials whose `k`-th trial succeeds with probability `α / k`.

The partial sums of the coefficients of `(1 - z) ^ α` are those of `(1 - z) ^ (α - 1)`, so the upper
tail is `P(X > n) = Ring.multichoose (1 - α) n`. For `0 < α < 1` it is of order `n ^ (-α)`, so the
mean is infinite, and these laws are the model example of a heavy-tailed law on the integers:
masses, tail and renewal measure all have closed forms. For `α = 1` the law is the point mass at
`1`.

## Main definitions

* `TauCeti.Probability.sibuyaWeightReal`: the masses.
* `TauCeti.Probability.sibuyaMeasure`: the Sibuya law, as a measure on `ℕ`.

## Main results

* `TauCeti.Probability.sibuyaWeightReal_add_one`: the mass at `k + 1` is
  `α / (k + 1) * Ring.multichoose (1 - α) k`.
* `TauCeti.Probability.isProbabilityMeasure_sibuyaMeasure`: normalization, for `0 < α ≤ 1`.
* `TauCeti.Probability.sibuyaMeasure_real_Ioi`: the upper tail.
* `TauCeti.Probability.pgf_sibuyaMeasure`: the generating function, on `[-1, 1]`.

## References

* M. Sibuya, *Generalized hypergeometric, digamma and trigamma distributions*, Annals of the
  Institute of Statistical Mathematics 31 (1979), 373–390.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

namespace Probability

variable {α : ℝ}

/-- The mass of the Sibuya law of parameter `α` at `k`: zero at `k = 0`, and minus the coefficient
of `z ^ k` in `(1 - z) ^ α` at `k ≥ 1`. -/
def sibuyaWeightReal (α : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else -Ring.multichoose (-α) k

/-- The Sibuya masses, at every index. -/
theorem sibuyaWeightReal_def (α : ℝ) (k : ℕ) :
    sibuyaWeightReal α k = if k = 0 then 0 else -Ring.multichoose (-α) k :=
  (rfl)

/-- The Sibuya law of parameter `α`, as a measure on `ℕ`. It is a probability measure for
`0 < α ≤ 1`. For `α` outside `[0, 1]` some of the weights are negative, and these are replaced
by `0`. -/
def sibuyaMeasure (α : ℝ) : Measure ℕ :=
  Measure.sum fun k ↦ ENNReal.ofReal (sibuyaWeightReal α k) • Measure.dirac k

/-- The Sibuya law as a weighted sum of Dirac masses. -/
theorem sibuyaMeasure_def (α : ℝ) :
    sibuyaMeasure α = Measure.sum fun k ↦ ENNReal.ofReal (sibuyaWeightReal α k) • Measure.dirac k :=
  (rfl)

/-! ### Masses -/

/-- The Sibuya law puts no mass at zero. -/
@[simp]
theorem sibuyaWeightReal_zero (α : ℝ) : sibuyaWeightReal α 0 = 0 := by
  simp [sibuyaWeightReal]

/-- At a positive integer the Sibuya mass is minus a coefficient of `(1 - z) ^ α`. -/
theorem sibuyaWeightReal_of_ne_zero (α : ℝ) {k : ℕ} (hk : k ≠ 0) :
    sibuyaWeightReal α k = -Ring.multichoose (-α) k := by
  simp [sibuyaWeightReal, hk]

/-- The Sibuya mass at `k + 1` is `α / (k + 1)` times the mass `Ring.multichoose (1 - α) k` of the
integers greater than `k`. -/
theorem sibuyaWeightReal_add_one (α : ℝ) (k : ℕ) :
    sibuyaWeightReal α (k + 1) = α / (k + 1) * Ring.multichoose (1 - α) k := by
  have h₁ := Ring.add_one_nsmul_multichoose_add_one (1 - α) k
  have h₂ := _root_.Ring.multichoose_succ_succ (-α) k
  rw [neg_add_eq_sub] at h₂
  rw [nsmul_eq_mul] at h₁
  push_cast at h₁
  rw [sibuyaWeightReal_of_ne_zero α k.succ_ne_zero]
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination (k + 1 : ℝ) * h₂ - h₁

/-- The Sibuya mass at one is `α`. -/
@[simp]
theorem sibuyaWeightReal_one (α : ℝ) : sibuyaWeightReal α 1 = α := by
  simpa using sibuyaWeightReal_add_one α 0

/-- For `0 ≤ α ≤ 1` the Sibuya masses are nonnegative. -/
theorem sibuyaWeightReal_nonneg (hα : α ∈ Icc 0 1) (k : ℕ) : 0 ≤ sibuyaWeightReal α k := by
  rcases k with _ | k
  · simp
  rw [sibuyaWeightReal_add_one]
  exact mul_nonneg (div_nonneg hα.1 (by positivity))
    (Ring.multichoose_nonneg (sub_nonneg.2 hα.2) k)

/-- The partial sums of the Sibuya masses. -/
theorem sum_range_sibuyaWeightReal (α : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), sibuyaWeightReal α k = 1 - Ring.multichoose (1 - α) n := by
  rw [← neg_add_eq_sub α 1, ← Ring.sum_range_multichoose, Finset.sum_range_succ',
    Finset.sum_range_succ']
  simp [sibuyaWeightReal_of_ne_zero]

/-- For `0 < α` the Sibuya masses sum to one. For `α > 1` some of them may be negative. -/
theorem hasSum_sibuyaWeightReal (hα : 0 < α) : HasSum (sibuyaWeightReal α) 1 := by
  -- The masses are of order `k ^ (-α - 1)`, so they are absolutely summable.
  have hO : sibuyaWeightReal α =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-α - 1) := by
    refine (Asymptotics.isBigO_of_div_tendsto_nhds ?_ _
      (Real.tendsto_multichoose_div_natCast_rpow (-α))).neg_left.congr' ?_ .rfl
    · filter_upwards [eventually_gt_atTop 0] with k hk h
      exact absurd h (Real.rpow_pos_of_pos (Nat.cast_pos.2 hk) _).ne'
    · filter_upwards [eventually_ne_atTop 0] with k hk
      exact (sibuyaWeightReal_of_ne_zero α hk).symm
  have hs : Summable (sibuyaWeightReal α) :=
    summable_of_isBigO_nat (Real.summable_nat_rpow.2 (by linarith)) hO
  rw [hs.hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 1]
  simpa only [sum_range_sibuyaWeightReal, sub_zero] using
    (Real.tendsto_multichoose_atTop_nhds_zero (sub_lt_self 1 hα)).const_sub 1

/-- The Sibuya measure is a probability measure for `0 < α ≤ 1`. -/
theorem isProbabilityMeasure_sibuyaMeasure (hα : α ∈ Ioc 0 1) :
    IsProbabilityMeasure (sibuyaMeasure α) :=
  (hasSum_sibuyaWeightReal hα.1).isProbabilityMeasure_sum_dirac
    (sibuyaWeightReal_nonneg ⟨hα.1.le, hα.2⟩)

/-- The singleton masses of the Sibuya measure. -/
@[simp]
theorem sibuyaMeasure_singleton (α : ℝ) (k : ℕ) :
    sibuyaMeasure α {k} = ENNReal.ofReal (sibuyaWeightReal α k) :=
  Measure.sum_smul_dirac_singleton

/-- The real singleton masses of the Sibuya measure, for `0 ≤ α ≤ 1`. -/
theorem sibuyaMeasure_real_singleton (hα : α ∈ Icc 0 1) (k : ℕ) :
    (sibuyaMeasure α).real {k} = sibuyaWeightReal α k := by
  rw [measureReal_def, sibuyaMeasure_singleton,
    ENNReal.toReal_ofReal (sibuyaWeightReal_nonneg hα k)]

/-- For `α = 0` all the masses vanish, so the Sibuya measure is zero. -/
@[simp]
theorem sibuyaMeasure_zero : sibuyaMeasure 0 = 0 := by
  have h (k : ℕ) : sibuyaWeightReal 0 k = 0 := by
    cases k <;> simp [sibuyaWeightReal_add_one]
  simp [sibuyaMeasure_def, h]

/-- The Sibuya law of parameter `1` is the point mass at `1`. -/
@[simp]
theorem sibuyaMeasure_one : sibuyaMeasure 1 = Measure.dirac 1 := by
  have := isProbabilityMeasure_sibuyaMeasure (α := 1) (by simp)
  exact Measure.eq_dirac_of_measure_singleton_eq_one (by simp)

/-! ### Cumulative masses and tails -/

/-- The cumulative mass of the Sibuya law through `n`. -/
theorem sibuyaMeasure_real_Iic (hα : α ∈ Icc 0 1) (n : ℕ) :
    (sibuyaMeasure α).real (Iic n) = 1 - Ring.multichoose (1 - α) n := by
  have hnonneg : ∀ k ∈ Finset.range (n + 1), 0 ≤ sibuyaWeightReal α k :=
    fun k _ ↦ sibuyaWeightReal_nonneg hα k
  rw [← sum_range_sibuyaWeightReal, ← Finset.coe_Iic, ← Nat.range_succ_eq_Iic, measureReal_def,
    ← sum_measure_singleton]
  simp only [sibuyaMeasure_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, ENNReal.toReal_ofReal (Finset.sum_nonneg hnonneg)]

/-- The upper tail of the Sibuya law: `P(X > n)` is the coefficient of `z ^ n` in
`(1 - z) ^ (α - 1)`. -/
theorem sibuyaMeasure_real_Ioi (hα : α ∈ Ioc 0 1) (n : ℕ) :
    (sibuyaMeasure α).real (Ioi n) = Ring.multichoose (1 - α) n := by
  have := isProbabilityMeasure_sibuyaMeasure hα
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    sibuyaMeasure_real_Iic ⟨hα.1.le, hα.2⟩, sub_sub_cancel]

/-- For `0 < α < 1`, the upper tail of the Sibuya law is
`P(X > n) = Γ(n + 1 - α) / (Γ(1 - α) n!)`. -/
theorem sibuyaMeasure_real_Ioi_eq_Gamma_div (hα : α ∈ Ioo 0 1) (n : ℕ) :
    (sibuyaMeasure α).real (Ioi n) =
      Real.Gamma (n + 1 - α) / (Real.Gamma (1 - α) * n.factorial) := by
  rw [sibuyaMeasure_real_Ioi ⟨hα.1, hα.2.le⟩,
    Real.multichoose_eq_Gamma_div (Real.ne_neg_natCast_of_pos (sub_pos.2 hα.2))]
  ring_nf

/-! ### The generating function -/

/-- The generating function of the Sibuya law is `1 - (1 - z) ^ α` on `[-1, 1]`. -/
theorem pgf_sibuyaMeasure (hα : α ∈ Icc 0 1) {z : ℝ} (hz : |z| ≤ 1) :
    pgf id (sibuyaMeasure α) z = 1 - (1 - z) ^ α := by
  rcases hα.1.eq_or_lt with rfl | hα₀
  · simp
  have := isProbabilityMeasure_sibuyaMeasure ⟨hα₀, hα.2⟩
  -- On the open interval this is the binomial series; both sides are continuous up to `±1`.
  have hopen : EqOn (pgf id (sibuyaMeasure α)) (fun x ↦ 1 - (1 - x) ^ α) (Ioo (-1) 1) := by
    intro x hx
    have h₁ := hasSum_multichoose_mul_geometric_of_abs_lt_one (r := -α) (abs_lt.2 hx)
    rw [Real.rpow_neg (sub_pos.2 hx.2).le, one_div, inv_inv] at h₁
    refine (hasSum_pgf (sibuyaMeasure α) (abs_lt.2 hx).le).unique
      (((hasSum_ite_eq 0 (1 : ℝ)).sub h₁).congr_fun fun k ↦ ?_)
    rw [sibuyaMeasure_real_singleton hα, sibuyaWeightReal_def]
    split_ifs with hk <;> simp [hk]
  have hcont : ContinuousOn (fun x : ℝ ↦ 1 - (1 - x) ^ α) (Icc (-1) 1) :=
    (continuous_const.sub
      ((continuous_const.sub continuous_id).rpow_const fun _ ↦ .inr hα₀.le)).continuousOn
  exact hopen.of_subset_closure (continuousOn_pgf _) hcont Ioo_subset_Icc_self
    (closure_Ioo (by norm_num)).ge (abs_le.1 hz)

end Probability

end TauCeti
