/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.NewtonMaclaurin
public import TauCeti.Probability.PopulationSampling.Finite
import TauCeti.Probability.PopulationSampling.Reindex
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonMaclaurin

/-!
# Product moments of sampling without replacement

Draw a sample without replacement from a finite real population. The expected product over
any set of `r` positions is the elementary symmetric mean `TauCeti.normalizedEsymm r x`.
Positions in the population are distinguished even when their values coincide.

* `TauCeti.Probability.integral_prod_sampleWithoutReplacement` gives the exact formula.
  In particular each draw has the population mean, and the expected sample sum is the
  parameter used in the Poisson moment bounds for bounded populations.
* `TauCeti.Probability.integral_prod_sampleWithoutReplacement_le` gives the Panconesi–Srinivasan
  cylinder condition for a nonnegative population. The expected product is at most the
  population mean to the power `r`. For values in `[0, 1]` this allows the use of the Chernoff
  bounds for negatively dependent variables.

Realize the sample with a uniform permutation
(`TauCeti.Probability.map_readPopulation_comp_uniformOn_perm`). The image of the selected
positions is a uniform subset (`Finset.map_uniformOn_perm`). Its average product is bounded
by Maclaurin's inequality
(`Multiset.esymm_div_choose_le_sum_div_card_pow_of_nonneg`).

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., §2.22.
* R. Impagliazzo and V. Kabanets, *Constructive proofs of concentration bounds*, APPROX-RANDOM
  2010, Theorem 1.1, for the cylinder condition on zero-one variables.
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {ι κ : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- The expected product over a set of positions in a sample without replacement is the
corresponding elementary symmetric mean of the population, including the empty product. -/
theorem integral_prod_sampleWithoutReplacement (x : κ → ℝ) (e : ι ↪ κ) (s : Finset ι) :
    (∫ y, ∏ i ∈ s, y i ∂sampleWithoutReplacement (ι := ι) (Measure.dirac x)) =
      normalizedEsymm #s x := by
  classical
  have : Finite ι := Finite.of_injective e e.injective
  let _ : MeasurableSpace (Equiv.Perm κ) := ⊤
  have : MeasurableSingletonClass (Equiv.Perm κ) := ⟨fun _ ↦ trivial⟩
  have hmap := (s.map e).map_uniformOn_perm
  rw [card_map] at hmap
  calc
    _ = ∫ t, ∏ k ∈ t, x k ∂uniformOn (Set.powersetCard κ #s) := by
      rw [← map_readPopulation_comp_uniformOn_perm x e, ← hmap, ← coe_univ,
        integral_map_uniformOn_finset, integral_map_uniformOn_finset]
      simp only [prod_map, Equiv.coe_toEmbedding]
    _ = _ := by
      rw [Set.powersetCard.coe_finset, integral_uniformOn_finset, card_powersetCard, card_univ]
      simp [normalizedEsymm_def, MvPolynomial.esymm, div_eq_inv_mul]

/-- Each draw without replacement has the population mean. -/
theorem integral_eval_sampleWithoutReplacement (x : κ → ℝ) (e : ι ↪ κ) (i : ι) :
    (∫ y, y i ∂sampleWithoutReplacement (ι := ι) (Measure.dirac x)) =
      (∑ k, x k) / Fintype.card κ := by
  simpa only [prod_singleton, card_singleton, normalizedEsymm_def, MvPolynomial.esymm_one,
    map_sum, MvPolynomial.eval_X, Nat.choose_one_right] using
    integral_prod_sampleWithoutReplacement x e {i}

/-- The mean of a sample sum without replacement is the sample size times the population
mean. This includes the empty sample and the empty population. -/
theorem integral_sum_sampleWithoutReplacement [Fintype ι] (x : κ → ℝ) (e : ι ↪ κ) :
    (∫ y, ∑ i, y i ∂sampleWithoutReplacement (ι := ι) (Measure.dirac x)) =
      Fintype.card ι * (∑ k, x k) / Fintype.card κ := by
  rw [integral_finsetSum _ fun i _ ↦ by simp]
  simp only [integral_eval_sampleWithoutReplacement x e, sum_const, card_univ, nsmul_eq_mul,
    mul_div_assoc]

/-- **Panconesi–Srinivasan condition for sampling without replacement.** From a nonnegative
population, the expected product over any set of draws is at most the corresponding power
of the population mean. For an infeasible sample the law is zero. -/
theorem integral_prod_sampleWithoutReplacement_le {x : κ → ℝ} (hx : ∀ k, 0 ≤ x k)
    (s : Finset ι) :
    (∫ y, ∏ i ∈ s, y i ∂sampleWithoutReplacement (ι := ι) (Measure.dirac x)) ≤
      ((∑ k, x k) / Fintype.card κ) ^ #s := by
  rcases isEmpty_or_nonempty (ι ↪ κ) with h | ⟨⟨e⟩⟩
  · rw [sampleWithoutReplacement_eq_zero_of_isEmpty, integral_zero_measure]
    exact pow_nonneg (div_nonneg (sum_nonneg fun k _ ↦ hx k) (Nat.cast_nonneg _)) _
  rw [integral_prod_sampleWithoutReplacement x e, normalizedEsymm_def,
    ← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  simpa only [Multiset.card_map, card_val, card_univ, sum_map_val] using
    (univ.val.map x).esymm_div_choose_le_sum_div_card_pow_of_nonneg
      (Multiset.forall_mem_map_iff.2 fun k _ ↦ hx k) #s

end TauCeti.Probability
