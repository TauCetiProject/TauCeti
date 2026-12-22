/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Moment
import TauCeti.Analysis.Normed.Module.RademacherSum.Levy
import TauCeti.MeasureTheory.Function.LpSeminorm.TailComparison

/-!
# Moments of maximal partial Rademacher sums

Lévy's reflection inequality bounds the Lᵖ seminorm of the largest partial signed sum by
`2^(1/p)` times the seminorm of the full signed sum. The partial sums are represented as a
vector with its supremum norm, including the empty index case.

## References

* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, §4.1.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal

namespace TauCeti

/-- Lévy's maximal inequality in moment form, for every real exponent (for `p ≤ 0` the
exponent `ENNReal.ofReal p` is `0` and the left side vanishes).
The output vector lists the nonempty initial partial sums. -/
theorem eLpNorm_partial_sum_units_smul_le {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ) (x : Fin n → E) :
    eLpNorm (fun ε : Fin n → ℤˣ ↦ fun k : Fin n ↦ ∑ j ∈ Iic k, ε j • x j)
        (.ofReal p) (uniformOn univ) ≤
      (2 : ℝ≥0∞) ^ (1 / p) * ENNReal.ofReal (rademacherMoment p x) := by
  rcases le_or_gt p 0 with hp | hp
  · simp [ENNReal.ofReal_of_nonpos hp, eLpNorm_exponent_zero .of_discrete]
  let μ : Measure (Fin n → ℤˣ) := uniformOn univ
  let M (ε : Fin n → ℤˣ) : Fin n → E := fun k ↦ ∑ j ∈ Iic k, ε j • x j
  let S (ε : Fin n → ℤˣ) : E := ∑ j, ε j • x j
  -- Lévy's reflection inequality compares the tails; for negative `t` both sets are `univ`.
  have htail (t : ℝ) : μ {ε | t < ‖M ε‖} ≤ 2 * μ {ε | t < ‖S ε‖} := by
    rcases lt_or_ge t 0 with ht | ht
    · simp only [ht.trans_le (norm_nonneg _), ofPred_true]
      exact le_mul_of_one_le_left' one_le_two
    have heq : {ε | t < ‖M ε‖} = {ε | ∃ k : Fin n, t < ‖∑ j ∈ Iic k, ε j • x j‖} := by
      ext ε
      simp only [mem_ofPred_eq, ← not_le, pi_norm_le_iff_of_nonneg ht, not_forall, M]
    rw [heq]
    simp only [μ, uniformOn_univ, Measure.count_apply_finite _ (Set.toFinite _),
      Set.Finite.toFinset_eq_toFinset, ← mul_div_assoc]
    gcongr
    have hN := ncard_exists_lt_norm_sum_Iic_le x t
    simp only [Set.ncard_eq_toFinset_card'] at hN
    dsimp only [S]
    exact_mod_cast hN
  refine (eLpNorm_le_rpow_inv_mul_of_measure_lt_le .of_discrete .of_discrete htail
    (.ofReal p)).trans_eq ?_
  rw [ENNReal.toReal_ofReal hp.le, ← one_div,
    eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment hp x]

end TauCeti
