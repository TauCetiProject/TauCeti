/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.ChildCount
public import TauCeti.Probability.GaltonWatson.BranchingProperty
public import TauCeti.Probability.GaltonWatson.Thinning
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Probability.Distributions.PoissonBinomial.Count

/-!
# The number of children of the root whose subtree has a given property

Let `T` be the Bienaymé–Galton–Watson (BGW) tree with offspring law `ν`, and let `A` be a measurable
set of trees, of probability `p`. Given that the root has `k` children, their subtrees are
independent BGW trees, so each of them lies in `A` independently with probability `p`. Hence the
number `T.childCount A` of children of the root whose subtree lies in `A` is a binomial thinning of
the number of children: its law is `TauCeti.Probability.thinLaw p ν`.

With `A` the set of infinite trees this is the law of the number of children of the root with an
infinite line of descent; for properties that are recursive in the number of children having them,
it turns the recursion into a fixed-point equation for the probability.

## Main statements

* `MeasureTheory.Measure.IsBGW.map_childCount`: under the branching property with offspring law
  `ν`, the number of children of the root whose subtree lies in `A` has law `thinLaw p ν`, where `p`
  is the probability of `A`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  proofs of Proposition 5.28 (iii), p. 156, and Theorem 5.29, pp. 158–159.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability TauCeti.LocallyFiniteTree
open scoped Finset

namespace MeasureTheory.Measure

variable {μ : Measure LocallyFiniteTree} {ν : Measure ℕ}

/-- **The number of children of the root whose subtree lies in `A`.** Under the branching property
with offspring law `ν`, the number of children of the root whose subtree lies in the measurable
set `A` has the law of `Bin(L, p)`, where `L` has law `ν` and `p` is the probability of `A`. -/
theorem IsBGW.map_childCount [IsProbabilityMeasure μ] (hμ : μ.IsBGW ν)
    {A : Set LocallyFiniteTree} (hA : MeasurableSet A) :
    μ.map (fun T ↦ T.childCount A) =
      thinLaw ⟨μ.real A, measureReal_nonneg, measureReal_le_one⟩ ν := by
  classical
  ext s -
  set p : unitInterval := ⟨μ.real A, measureReal_nonneg, measureReal_le_one⟩
  have hlaw (k : ℕ) : HasLaw (fun x : Fin k → LocallyFiniteTree ↦ #{i | x i ∈ A})
      (poissonBinomialMeasure fun _ : Fin k ↦ p) (Measure.pi fun _ ↦ μ) :=
    hasLaw_card_filter_mem_pi (fun _ : Fin k ↦ μ) (s := fun _ ↦ A) fun _ ↦ hA.nullMeasurableSet
  simp only [poissonBinomialMeasure_const, Fintype.card_fin] at hlaw
  rw [map_apply (measurable_childCount hA) .of_discrete, thinLaw_apply,
    ← tsum_measure_inter_preimage_singleton measurable_rootDegree]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : ν {k} = 0
  · rw [hk, zero_mul]
    exact measure_mono_null Set.inter_subset_right
      ((hμ.measure_preimage_rootDegree_singleton k).trans hk)
  -- given that the root has `k` children, count the independent subtrees that lie in `A`
  have hset : (fun T : LocallyFiniteTree ↦ T.childCount A) ⁻¹' s ∩ rootDegree ⁻¹' {k} =
      rootDegree ⁻¹' {k} ∩ (fun (T : LocallyFiniteTree) (i : Fin k) ↦ T.child ((i : ℕ) + 1)) ⁻¹'
        ((fun x : Fin k → LocallyFiniteTree ↦ #{i | x i ∈ A}) ⁻¹' s) := by
    ext T
    rw [Set.inter_comm]
    exact and_congr_right fun hT ↦ by
      simp only [Set.mem_preimage, T.childCount_eq_card_filter_fin hT A]
  have hcount : Measurable fun x : Fin k → LocallyFiniteTree ↦ #{i | x i ∈ A} := by
    simp only [Finset.card_filter]
    exact Finset.measurable_fun_sum _ fun i _ ↦
      measurable_const.ite (measurable_pi_apply i hA) measurable_const
  rw [hset, ← cond_mul_eq_inter (measurable_rootDegree (measurableSet_singleton k)),
    ← map_apply (by fun_prop) (hcount .of_discrete), hμ.map_cond_rootDegree hk,
    ← map_apply hcount .of_discrete, (hlaw k).map_eq, hμ.measure_preimage_rootDegree_singleton,
    mul_comm]

end MeasureTheory.Measure
