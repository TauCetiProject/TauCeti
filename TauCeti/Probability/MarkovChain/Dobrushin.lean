/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Mixing
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Kernel.Composition.Power

/-!
# The Dobrushin coefficient of a Markov kernel

`Kernel.dobrushinCoeff` is the one-step instance of `Kernel.tvBetweenStarts`, a conditional
supremum that is zero for unbounded row distances.
`Kernel.tvBetweenStarts_one_eq_zero_iff` characterizes finite kernels with identical rows.
`Kernel.dobrushinCoeff_le_one_sub_sum_iInf` bounds the coefficient by
one minus the sum of the common singleton masses on a finite state space.
`Kernel.dobrushinCoeff_eq_iSup` gives the supremum directly in terms of the one-step rows.
`Kernel.dobrushinCoeff_comp_le` bounds the coefficient of `η ∘ₖ κ` by the product of their
coefficients when `κ` is Markov and `η` is finite, on a finite state space with measurable
singletons. `Kernel.dobrushinCoeff_list_prod_le` extends the bound to lists of Markov kernels.
-/

public section

open MeasureTheory

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α]

/-- The Dobrushin coefficient is the supremum of half the distances between pairs of rows. -/
theorem dobrushinCoeff_eq_iSup (κ : Kernel α α) :
    κ.dobrushinCoeff = ⨆ z : α × α, tvDist (κ z.1) (κ z.2) / 2 := by
  simpa only [pow_one] using κ.tvBetweenStarts_def 1

/-- On a finite space with measurable singletons, if each row has mass at most one, the
Dobrushin coefficient is at most one minus the sum of the least singleton mass in each column. -/
theorem dobrushinCoeff_le_one_sub_sum_iInf [Fintype α] [MeasurableSingletonClass α]
    (κ : Kernel α α) (hκ : ∀ x, κ x Set.univ ≤ 1) :
    κ.dobrushinCoeff ≤ 1 - ∑ z : α, ⨅ x : α, (κ x).real {z} := by
  have (x : α) : IsFiniteMeasure (κ x) := ⟨(hκ x).trans_lt ENNReal.one_lt_top⟩
  have hmin (z x : α) : (⨅ a : α, (κ a).real {z}) ≤ (κ x).real {z} :=
    ciInf_le (Set.finite_range _).bddBelow x
  have hsum (x : α) : ∑ z : α, (κ x).real {z} ≤ 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ]
    exact (ENNReal.toReal_le_toReal (measure_ne_top (κ x) _) ENNReal.one_ne_top).2 (hκ x)
  rw [dobrushinCoeff_eq_iSup]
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

/-- On a finite state space with measurable singletons, the Dobrushin coefficient of the
product of a list of Markov kernels is at most the product of their coefficients.
In the kernel product, the last entry acts first. -/
theorem dobrushinCoeff_list_prod_le [Finite α] [MeasurableSingletonClass α]
    {ks : List (Kernel α α)} (hks : ∀ κ ∈ ks, IsMarkovKernel κ) :
    ks.prod.dobrushinCoeff ≤ (ks.map dobrushinCoeff).prod := by
  induction ks with
  | nil =>
    simp only [List.prod_nil, List.map_nil]
    have : IsMarkovKernel (1 : Kernel α α) :=
      mem_markovSubmonoid.mp (markovSubmonoid α).one_mem
    exact tvBetweenStarts_le_one
  | cons η ks ih =>
    have : IsMarkovKernel η := hks η List.mem_cons_self
    have htail : ∀ κ ∈ ks, IsMarkovKernel κ := fun κ hκ ↦ hks κ (List.mem_cons_of_mem _ hκ)
    have : IsMarkovKernel ks.prod := mem_markovSubmonoid.mp
      (Submonoid.list_prod_mem (s := markovSubmonoid α) fun κ hκ ↦
        mem_markovSubmonoid.mpr (htail κ hκ))
    simp only [List.prod_cons, List.map_cons]
    rw [mul_def, mul_comm η.dobrushinCoeff]
    exact (ks.prod.dobrushinCoeff_comp_le η).trans
      (mul_le_mul_of_nonneg_right (ih htail) tvBetweenStarts_nonneg)

end ProbabilityTheory.Kernel
