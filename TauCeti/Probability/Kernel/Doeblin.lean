/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.Kernel.Composition.Power
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import TauCeti.Probability.Kernel.Harris
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.Composition.TotalVariation

/-!
# Doeblin's theorem

Let `P` be a Markov kernel with `ENNReal.ofReal α • ν ≤ P x` for every `x`, where `ν` is a
probability measure. If `0 < α`, there is exactly one invariant probability `π`. For any
invariant probability `π`, initial probability `μ`, step `n` and set `A`, the
setwise bound is `|(μ Pⁿ) A - π A| ≤ (1 - α)ⁿ` and the total variation bound is
`tvDist (μ Pⁿ) π ≤ (1 - α)ⁿ * tvDist μ π`.

Existence and uniqueness follow from Harris's theorem with zero drift function. The explicit
rate follows from `Kernel.tvDist_pow_comp_pow_comp_le_of_forall_smul_le`: the total variation
distance between the `n`-step laws is bounded by the initial distance times `(1 - α)ⁿ`.

## References

* M. Hairer, J. C. Mattingly, *Yet another look at Harris' ergodic theorem for Markov chains*,
  Seminar on Stochastic Analysis, Random Fields and Applications VI, Progr. Probab. 63 (2011),
  109–117, Theorem 1.2 (Harris’s theorem). Uniform minorization is its special case
  `V = 0`. The explicit rate `(1 - α)ⁿ` is proved directly here.
-/

public section

open MeasureTheory Set
open ProbabilityTheory.Kernel
open scoped ENNReal

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- If each row of a Markov kernel dominates `ENNReal.ofReal α • ν` for a probability
measure `ν`, then two rows are at total variation distance at most twice `1 - α`. -/
theorem Kernel.tvDist_div_two_le_of_forall_smul_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Kernel X Y) [IsMarkovKernel P]
    {ν : Measure Y} [IsProbabilityMeasure ν] {α : ℝ}
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) (x x' : X) :
    tvDist (P x) (P x') / 2 ≤ 1 - α := by
  have h := tvDist_le_of_le_of_le (hmin x) (hmin x')
  simp only [measureReal_ennreal_smul_apply, probReal_univ, mul_one] at h
  have hα : α ≤ (ENNReal.ofReal α).toReal := by
    rw [ENNReal.toReal_ofReal']
    exact le_max_left _ _
  linarith

/-- If every row of a Markov kernel dominates `ENNReal.ofReal α • ν` for a probability
measure `ν`, the total variation distance of the `n`-step laws of two initial measures of equal
mass is at most their initial distance times `(1 - α)ⁿ`. The real-valued distance is zero
for infinite-mass inputs. -/
theorem Kernel.tvDist_pow_comp_pow_comp_le_of_forall_smul_le
    (P : Kernel E E) [IsMarkovKernel P] {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ}
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) (μ μ' : Measure E)
    (hmass : μ univ = μ' univ) (n : ℕ) :
    tvDist ((P ^ n : Kernel E E) ∘ₘ μ) ((P ^ n : Kernel E E) ∘ₘ μ') ≤
      (1 - α) ^ n * tvDist μ μ' := by
  by_cases hμ : IsFiniteMeasure μ
  swap
  · have hpow : ¬ IsFiniteMeasure ((P ^ n : Kernel E E) ∘ₘ μ) := by
      intro hfin
      exact hμ ⟨by simpa only [Measure.comp_apply_univ] using hfin.measure_univ_lt_top⟩
    rw [tvDist_of_not_isFiniteMeasure (fun h ↦ hpow h.1),
      tvDist_of_not_isFiniteMeasure (fun h ↦ hμ h.1), mul_zero]
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure ν
  have hα : 0 ≤ 1 - α := by
    simpa only [tvDist_self, zero_div] using P.tvDist_div_two_le_of_forall_smul_le hmin x x
  induction n with
  | zero => simp [Kernel.one_def]
  | succ n ih =>
    rw [pow_succ', Kernel.mul_def, ← Measure.comp_assoc, ← Measure.comp_assoc]
    rw [pow_succ' (1 - α) n]
    calc
      _ ≤ (1 - α) * tvDist ((P ^ n : Kernel E E) ∘ₘ μ) ((P ^ n : Kernel E E) ∘ₘ μ') :=
        Measure.tvDist_comp_le_mul _ P (by simp [Measure.comp_apply_univ, hmass])
          (fun x y ↦ by linarith [P.tvDist_div_two_le_of_forall_smul_le hmin x y])
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ih hα

/-- If each row of a Markov kernel dominates `ENNReal.ofReal α • ν` for a probability
measure `ν`, then the `n`-step laws of any two initial probabilities differ on every
set by at most `(1 - α)ⁿ`. -/
theorem Kernel.abs_pow_comp_measureReal_sub_pow_comp_measureReal_le_of_forall_smul_le
    (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ}
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) (μ μ' : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (n : ℕ) (A : Set E) :
    |((P ^ n) ∘ₘ μ).real A - ((P ^ n : Kernel E E) ∘ₘ μ').real A| ≤ (1 - α) ^ n := by
  have hmass : ((P ^ n) ∘ₘ μ) univ = ((P ^ n : Kernel E E) ∘ₘ μ') univ := by simp
  have hbound := abs_measureReal_sub_le_tvDist_div_two hmass A
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure ν
  have hα : 0 ≤ 1 - α := by
    simpa only [tvDist_self, zero_div] using P.tvDist_div_two_le_of_forall_smul_le hmin x x
  have h := mul_le_mul_of_nonneg_left (tvDist_div_two_le_one (μ := μ) (ν := μ')) (pow_nonneg hα n)
  linarith [P.tvDist_pow_comp_pow_comp_le_of_forall_smul_le hmin μ μ' (by simp) n]

/-- If each row of a Markov kernel `P` dominates `ENNReal.ofReal α • ν` for a probability
measure `ν`, then `|Pⁿ(x, A) - Pⁿ(x', A)| ≤ (1 - α)ⁿ` for every set `A`. -/
theorem Kernel.abs_pow_apply_measureReal_sub_pow_apply_measureReal_le_of_forall_smul_le
    (P : Kernel E E) [IsMarkovKernel P] {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ}
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) (n : ℕ) (x x' : E) (A : Set E) :
    |((P ^ n) x).real A - ((P ^ n) x').real A| ≤ (1 - α) ^ n := by
  simpa only [Measure.dirac_bind (P ^ n).measurable] using
    P.abs_pow_comp_measureReal_sub_pow_comp_measureReal_le_of_forall_smul_le
      hmin (Measure.dirac x) (Measure.dirac x') n A

/-- **Doeblin's theorem**, existence and uniqueness: a Markov kernel minorized everywhere by
`ENNReal.ofReal α • ν`, with `0 < α` and `ν` a probability measure, has exactly one invariant
  probability. -/
theorem Kernel.existsUnique_invariant_probability_of_forall_smul_le
    (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 < α)
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) :
    ∃! π : Measure E, IsProbabilityMeasure π ∧ P.Invariant π := by
  exact P.existsUnique_invariant_probability_of_drift (ν := ν) (V := fun _ ↦ 0)
    (ρ := 0) (C := 0) (R := 1)
    measurable_const le_rfl zero_lt_one le_rfl hα (by norm_num)
    (fun _ ↦ by simp) (fun x _ ↦ hmin x)

/-- **Doeblin's theorem**, setwise rate. Suppose every row of a Markov kernel dominates
`ENNReal.ofReal α • ν` for a probability measure `ν`. For every invariant probability `π`,
initial probability `μ`, step `n` and set `A`, `|(μ Pⁿ) A - π A| ≤ (1 - α)ⁿ`. -/
theorem Kernel.abs_pow_comp_measureReal_sub_measureReal_le_of_forall_smul_le
    (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ}
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) {π : Measure E} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) (A : Set E) :
    |((P ^ n) ∘ₘ μ).real A - π.real A| ≤ (1 - α) ^ n := by
  simpa only [hπ.pow_comp n] using
    P.abs_pow_comp_measureReal_sub_pow_comp_measureReal_le_of_forall_smul_le hmin μ π n A

/-- **Doeblin's theorem**, total variation rate. If every row of a Markov kernel dominates
`ENNReal.ofReal α • ν` for a probability measure `ν`, the `n`-step distance to an invariant
measure `π` from an initial measure `μ` of the same mass is at most `(1 - α)ⁿ * tvDist μ π`. -/
theorem Kernel.tvDist_pow_comp_le_of_forall_smul_le (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ}
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) {π : Measure E}
    (hπ : P.Invariant π) (μ : Measure E) (hmass : μ univ = π univ) (n : ℕ) :
    tvDist ((P ^ n) ∘ₘ μ) π ≤ (1 - α) ^ n * tvDist μ π := by
  simpa only [hπ.pow_comp n] using
    P.tvDist_pow_comp_pow_comp_le_of_forall_smul_le hmin μ π hmass n

end ProbabilityTheory
