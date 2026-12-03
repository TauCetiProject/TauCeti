/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Mixing
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# The Dobrushin coefficient of a Markov kernel

`Kernel.dobrushinCoeff` is the one-step instance of `Kernel.tvBetweenStarts`, a conditional
supremum that is zero for unbounded row distances.
`Kernel.dobrushinCoeff_eq_zero_iff` characterizes finite kernels with identical rows, and
`Kernel.dobrushinCoeff_le_one_sub_sum_columnMinima` bounds the coefficient by
one minus the sum of the common singleton masses on a finite state space.
-/

public section

open MeasureTheory

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α]

/-- The real conditional supremum of half the pairwise `tvDist` distances between
one-step row laws. See Mitra, Romeo, and Sangiovanni-Vincentelli,
*Convergence and finite-time behavior of simulated annealing*, Definition 4.2. -/
noncomputable def dobrushinCoeff (κ : Kernel α α) : ℝ := κ.tvBetweenStarts 1

/-- The Dobrushin coefficient is `Kernel.tvBetweenStarts` at time one. -/
theorem dobrushinCoeff_eq_tvBetweenStarts (κ : Kernel α α) :
    κ.dobrushinCoeff = κ.tvBetweenStarts 1 := by rw [dobrushinCoeff]

/-- The Dobrushin coefficient of a finite kernel vanishes exactly when all its rows agree. -/
@[simp] theorem dobrushinCoeff_eq_zero_iff (κ : Kernel α α) [IsFiniteKernel κ] :
    κ.dobrushinCoeff = 0 ↔ ∀ x y, κ x = κ y := by
  rw [dobrushinCoeff_eq_tvBetweenStarts, tvBetweenStarts_one_eq_zero_iff]

/-- On a finite space with measurable singletons, if each row has mass at most one, the
Dobrushin coefficient is at most one minus the sum of the least singleton mass in each column. -/
theorem dobrushinCoeff_le_one_sub_sum_columnMinima [Fintype α] [MeasurableSingletonClass α]
    (κ : Kernel α α) (hκ : ∀ x, κ x Set.univ ≤ 1) :
    κ.dobrushinCoeff ≤ 1 - ∑ z : α, ⨅ x : α, (κ x).real {z} := by
  have (x : α) : IsFiniteMeasure (κ x) := ⟨(hκ x).trans_lt ENNReal.one_lt_top⟩
  have hmin (z x : α) : (⨅ a : α, (κ a).real {z}) ≤ (κ x).real {z} :=
    ciInf_le (Set.finite_range _).bddBelow x
  have hsum (x : α) : ∑ z : α, (κ x).real {z} ≤ 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ]
    exact (ENNReal.toReal_le_toReal (measure_ne_top (κ x) _) ENNReal.one_ne_top).2 (hκ x)
  rw [dobrushinCoeff_eq_tvBetweenStarts, tvBetweenStarts_def, pow_one]
  refine Real.iSup_le (fun ⟨x, y⟩ ↦ ?_) ?_
  · have hrow :
        (∑ z : α, |(κ x).real {z} - (κ y).real {z}|) ≤
          ∑ z : α, ((κ x).real {z} + (κ y).real {z} - 2 * ⨅ a : α, (κ a).real {z}) := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      exact abs_le.mpr ⟨by linarith [hmin z x], by linarith [hmin z y]⟩
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hrow
    rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]
    linarith [hsum x, hsum y]
  · rcases isEmpty_or_nonempty α with h | ⟨⟨x⟩⟩
    · simp
    · exact sub_nonneg.mpr ((Finset.sum_le_sum fun z _ ↦ hmin z x).trans (hsum x))

end ProbabilityTheory.Kernel
