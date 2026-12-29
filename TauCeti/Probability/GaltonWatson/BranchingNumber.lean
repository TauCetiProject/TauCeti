/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.BranchingNumber
public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.Probability.GaltonWatson.Tree
public import TauCeti.Probability.Percolation.Tree.Basic
import TauCeti.Probability.GaltonWatson.ClusterTree
import TauCeti.Probability.GaltonWatson.GenerationSize
import TauCeti.Probability.GaltonWatson.Growth
import TauCeti.Probability.GaltonWatson.Inherited
import TauCeti.Probability.GaltonWatson.Thinning
import TauCeti.Probability.Percolation.Tree.Lyons

/-!
# The branching number and the critical probability of Bienaymé–Galton–Watson trees

Let `T` be the Bienaymé–Galton–Watson (BGW) tree of an offspring law `ν` on `ℕ`, of mean
`m ∈ [0, ∞]`. This file proves that, almost surely if `T` is infinite,

* the branching number of `T` is `br T = m`;
* the critical probability of Bernoulli bond percolation on `T` is `p_c(T) = 1 / m`, and
  `θ_T(p) > 0` for all `p` with `p m > 1` at once (Lyons).

Nothing is assumed beyond the mean, and `m = ∞` is allowed: then `p_c(T) = 0` and `br T = ∞`. For
`m ≤ 1` the tree is almost surely finite, unless every individual has exactly one child; in that
case it is a ray, with `p_c = 1` and `br = 1`.

## The proof

The bound `br T ≤ m` holds for almost every tree, by the growth of the generations
(`MeasureTheory.Measure.ae_branchingNumber_le_offspringMean`).

For `br T ≥ m`, let `p m > 1`. The trees with `br T < 1 / p` form an inherited set, so by the
zero–one law for inherited sets this set is almost surely the set of finite trees, or it has
probability `1`. In the second case Lyons's theorem for a fixed tree shows that almost no BGW tree
percolates at `p`. But the open cluster of the root of a BGW tree is a BGW tree for the `p`-thinned
offspring law, whose mean is `p m > 1`, so it is infinite with positive probability.

The statement on `p_c(T)` follows from the one on `br T`, by Lyons's theorem `p_c(T) = 1 / br T` for
a fixed infinite tree. Lyons and Peres prove the two statements in the opposite order.

## Main statements

* `MeasureTheory.Measure.ae_branchingNumber_eq_offspringMean`: almost surely on survival,
  `br T = m`.
* `MeasureTheory.Measure.ae_criticalProb_eq_inv_offspringMean`: almost surely on survival,
  `p_c(T) = 1 / m` and `θ_T(p) > 0` whenever `p m > 1`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §5.2, Proposition 5.9 and Corollary 5.10 (p. 141).
* R. Lyons, *Random walks and percolation on trees*, Ann. Probab. 18 (1990), 931–958.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability unitInterval
open scoped ENNReal

namespace MeasureTheory.Measure

open LocallyFiniteTree

variable (ν : Measure ℕ)

/-! ### The lower bound for the branching number -/

/-- If `br T < 1 / p`, then the tree of open edges at the root of `T` is almost surely finite, for a
Bernoulli random set of all words. -/
private theorem setBernoulli_compl_setOf_isFinite_keptTree_eq_zero {p : I} {T : LocallyFiniteTree}
    (hT : T.branchingNumber < (ENNReal.ofReal p)⁻¹) :
    setBer((Set.univ : Set (List ℕ)), p) {ω | (T.keptTree ω).IsFinite}ᶜ = 0 := by
  have hp : ENNReal.ofReal p * T.branchingNumber < 1 := by
    rw [mul_comm]
    exact ENNReal.mul_lt_of_lt_div (by rwa [one_div])
  have hθ := percolationProb_eq_zero_of_mul_branchingNumber_lt_one hp
  have hinter : Measurable fun ω : Set (List ℕ) ↦ ω ∩ {x | T.IsVertex x ∧ x ≠ []} :=
    measurable_id'.inter measurable_const
  rw [percolationProb_def, percolationLaw_def, ← Set.univ_inter {x | T.IsVertex x ∧ x ≠ []},
    ← map_inter_setBernoulli, measureReal_eq_zero_iff,
    map_apply hinter T.measurableSet_setOf_infinite_rootCluster] at hθ
  simpa [Set.compl_ofPred, isFinite_keptTree_iff_finite_rootCluster] using hθ

/-- If `p m > 1`, then almost surely on survival `br T ≥ 1 / p`. -/
private theorem ae_inv_le_branchingNumber [IsProbabilityMeasure ν] {p : I}
    (hp : 1 < ENNReal.ofReal p * ν.offspringMean) :
    ∀ᵐ T ∂bgwLaw ν, ¬T.IsFinite → (ENNReal.ofReal p)⁻¹ ≤ T.branchingNumber := by
  set A : Set LocallyFiniteTree := {T | T.branchingNumber < (ENNReal.ofReal p)⁻¹}
  have hA : A.IsInherited := Set.isInherited_iff.2
    ⟨fun T hT ↦ by simp [A, branchingNumber_eq_zero_iff.2 hT],
      fun T hT j _ ↦ (T.branchingNumber_child_le j).trans_lt hT⟩
  rcases bgwLaw_eq_extinctionProb_or_eq_one ν hA with h | h
  · -- `A` is almost surely the set of finite trees
    have hae := ae_eq_of_subset_of_measure_ge (μ := bgwLaw ν) hA.setOf_isFinite_subset
      (by rw [h, ← bgwLaw_isFinite, ofReal_measureReal])
      measurableSet_setOf_isFinite.nullMeasurableSet (measure_ne_top _ _)
    filter_upwards [hae.mem_iff] with T hT hinf
    exact not_lt.1 fun hlt ↦ hinf (hT.2 hlt)
  · -- otherwise almost no tree percolates at `p`, but the thinned process survives
    exfalso
    have hq : (thinLaw p ν).extinctionProb < 1 :=
      extinctionProb_lt_one_iff.2 (.inl (by rwa [offspringMean_thinLaw]))
    have hinf : MeasurableSet {T : LocallyFiniteTree | T.IsFinite}ᶜ :=
      measurableSet_setOf_isFinite.compl
    have hpre := measurable_keptTree hinf
    have hae : ∀ᵐ T ∂bgwLaw ν, setBer((Set.univ : Set (List ℕ)), p)
        {ω | (T.keptTree ω).IsFinite}ᶜ = 0 := by
      refine (prob_compl_eq_zero_iff (measurable_measure_prodMk_left hpre
        (measurableSet_singleton 0))).2 (le_antisymm prob_le_one (h.symm.trans_le ?_))
      exact measure_mono fun T hT ↦ setBernoulli_compl_setOf_isFinite_keptTree_eq_zero hT
    have hzero : bgwLaw (thinLaw p ν) {T : LocallyFiniteTree | T.IsFinite}ᶜ = 0 := by
      rw [← map_keptTree_prod_setBernoulli ν p (Set.subset_univ _),
        map_apply measurable_keptTree hinf]
      exact (measure_prod_null hpre).2 hae
    rw [← bgwLaw_isFinite, measureReal_def,
      (prob_compl_eq_zero_iff measurableSet_setOf_isFinite).1 hzero] at hq
    simp at hq

/-- Almost surely on survival, `br T ≥ m`. -/
private theorem ae_offspringMean_le_branchingNumber [IsProbabilityMeasure ν] :
    ∀ᵐ T ∂bgwLaw ν, ¬T.IsFinite → ν.offspringMean ≤ T.branchingNumber := by
  rcases le_or_gt ν.offspringMean 1 with hm | hm
  · exact ae_of_all _ fun T hT ↦ hm.trans (one_le_branchingNumber hT)
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto' hm
  have hn (n : ℕ) : ∀ᵐ T ∂bgwLaw ν, ¬T.IsFinite → u n ≤ T.branchingNumber := by
    have hu1 : (u n)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (hu n).1.le
    let p : I := ⟨(u n)⁻¹.toReal, ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top hu1⟩
    have hp : ENNReal.ofReal p = (u n)⁻¹ :=
      ENNReal.ofReal_toReal (hu1.trans_lt ENNReal.one_lt_top).ne
    have h := ae_inv_le_branchingNumber ν (p := p) (by
      rw [hp, mul_comm, ← div_eq_mul_inv, ENNReal.lt_div_iff_mul_lt
        (.inl (zero_lt_one.trans (hu n).1).ne') (.inl (hu n).2.ne_top), one_mul]
      exact (hu n).2)
    rwa [hp, inv_inv] at h
  filter_upwards [ae_all_iff.2 hn] with T hT hinf
  exact le_of_tendsto' hlim fun n ↦ hT n hinf

/-! ### The branching number and the critical probability -/

/-- **The branching number of a BGW tree** (Lyons–Peres, Corollary 5.10): almost surely, if the BGW
tree is infinite, its branching number is the mean of the offspring law, in `[0, ∞]`. -/
theorem ae_branchingNumber_eq_offspringMean :
    ∀ᵐ T ∂bgwLaw ν, ¬T.IsFinite → T.branchingNumber = ν.offspringMean := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [bgwLaw_of_not_isProbabilityMeasure hν]
  filter_upwards [ae_branchingNumber_le_offspringMean ν, ae_offspringMean_le_branchingNumber ν]
    with T hle hge hinf
  exact hle.antisymm (hge hinf)

/-- **Lyons's theorem for BGW trees** (Lyons–Peres, Proposition 5.9). Let `m ∈ [0, ∞]` be the mean
of the offspring law `ν`. Almost surely, if the BGW tree `T` is infinite, then the open cluster of
its root is infinite with positive probability for every `p` with `p m > 1`, and the critical
probability of `T` is `1 / m`. -/
theorem ae_criticalProb_eq_inv_offspringMean :
    ∀ᵐ T ∂bgwLaw ν, ¬T.IsFinite →
      (∀ p : I, 1 < ENNReal.ofReal p * ν.offspringMean → 0 < T.percolationProb p) ∧
        ENNReal.ofReal T.criticalProb = ν.offspringMean⁻¹ := by
  filter_upwards [ae_branchingNumber_eq_offspringMean ν] with T hT hinf
  rw [← hT hinf]
  exact ⟨fun p ↦ percolationProb_pos_of_one_lt_mul_branchingNumber,
    ofReal_criticalProb_eq_inv_branchingNumber hinf⟩

end MeasureTheory.Measure
