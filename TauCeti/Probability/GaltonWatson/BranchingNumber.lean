/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Growth
public import TauCeti.Probability.GaltonWatson.Process
public import TauCeti.Probability.GaltonWatson.Tree
public import TauCeti.Probability.Percolation.Tree.Basic
import TauCeti.Probability.GaltonWatson.ClusterTree
import TauCeti.Probability.GaltonWatson.GenerationSize
import TauCeti.Probability.GaltonWatson.Growth
import TauCeti.Probability.GaltonWatson.Inherited
import TauCeti.Probability.GaltonWatson.Percolation
import TauCeti.Probability.GaltonWatson.Thinning
import TauCeti.Probability.Percolation.Tree.Lyons

/-!
# The branching number, critical probability and growth rate of Bienaymé–Galton–Watson trees

Let `T` be the Bienaymé–Galton–Watson (BGW) tree of an offspring law `ν` on `ℕ`, of mean
`m ∈ [0, ∞]`. This file proves that, almost surely if `T` is infinite,

* the branching number of `T` is `br T = m`;
* the critical probability of Bernoulli bond percolation on `T` is `p_c(T) = 1 / m`, and
  `θ_T(p) > 0` for all `p` with `p m > 1` at once (Lyons);
* the generation sizes grow at the exponential rate `m`: `|T_n| ^ (1 / n) → m`, so the lower growth
  rate `gr T = liminf |T_n| ^ (1 / n)` is `m`.

Nothing is assumed beyond the mean, and `m = ∞` is allowed: then `p_c(T) = 0` and `br T = ∞`. For
`m ≤ 1` the tree is almost surely finite, unless every individual has exactly one child; in that
case it is a ray, with `p_c = 1` and `br = 1`. The ray percolates at its critical probability `1`;
it is the only exception, and every other BGW tree almost surely has `θ_T(p_c(T)) = 0`.

## The proof

The bound `br T ≤ m` holds for almost every tree, by the growth of the generations
(`MeasureTheory.Measure.ae_branchingNumber_le_offspringMean`).

For `br T ≥ m`, let `p m > 1`. The trees with `br T < 1 / p` form an inherited set, so by the
zero–one law for inherited sets this set is almost surely the set of finite trees, or it has
probability `1`. In the second case Lyons's theorem for a fixed tree shows that almost no BGW tree
percolates at `p`. But the open cluster of the root of a BGW tree is a BGW tree for the `p`-thinned
offspring law, whose mean is `p m > 1`, so it is infinite with positive probability.

The statement on `p_c(T)` follows from the one on `br T`, by Lyons's theorem `p_c(T) = 1 / br T` for
a fixed infinite tree. Lyons and Peres prove the two statements in the opposite order. There is no
percolation at `p_c(T) = 1 / m` because the cluster is then a critical or subcritical BGW tree.

For the growth rate, `m = br T ≤ gr T = liminf |T_n| ^ (1 / n)` on survival, while
`limsup |T_n| ^ (1 / n) ≤ m` almost surely by the first moment bound, so the liminf and the limsup
both equal `m`. No `L log L` condition and no Kesten–Stigum theorem is needed.

## Main statements

* `MeasureTheory.Measure.ae_branchingNumber_eq_offspringMean`: almost surely on survival,
  `br T = m`.
* `MeasureTheory.Measure.ae_criticalProb_eq_inv_offspringMean`: almost surely on survival,
  `p_c(T) = 1 / m` and `θ_T(p) > 0` whenever `p m > 1`.
* `MeasureTheory.Measure.ae_forall_percolationProb_eq_zero_iff_le_criticalProb`: if `ν ≠ δ₁`, then
  almost surely `θ_T(p) = 0` exactly when `p ≤ p_c(T)`. In particular `θ_T(p_c(T)) = 0`.
* `MeasureTheory.Measure.ae_lowerGrowth_eq_offspringMean`: almost surely on survival, `gr T = m`.
* `MeasureTheory.Measure.ae_tendsto_generationSize`: almost surely on survival,
  `|T_n| ^ (1 / n) → m`.
* `MeasureTheory.Measure.IsGaltonWatson.ae_tendsto_rpow_inv`: the same for every BGW process `Z`,
  almost surely on survival `(Z n) ^ (1 / n) → m`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §5.1, Exercise 5.4 (p. 139), and §5.2, Proposition 5.9 and Corollary 5.10 (p. 141).
* R. Lyons, *Random walks and percolation on trees*, Ann. Probab. 18 (1990), 931–958.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability unitInterval
open scoped ENNReal Topology

namespace MeasureTheory.Measure

open LocallyFiniteTree

variable (ν : Measure ℕ)

/-! ### The lower bound for the branching number -/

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
    filter_upwards [(ae_eq_setOf_isFinite_of_isInherited ν hA h).mem_iff] with T hT hinf
    exact not_lt.1 fun hlt ↦ hinf (hT.1 hlt)
  · -- otherwise almost no tree percolates at `p`, but the thinned process survives
    exfalso
    have hinf : MeasurableSet {T : LocallyFiniteTree | T.IsFinite}ᶜ :=
      measurableSet_setOf_isFinite.compl
    have hpre := measurable_keptTree hinf
    have hae : ∀ᵐ T ∂bgwLaw ν, setBer((Set.univ : Set (List ℕ)), p)
        {ω | (T.keptTree ω).IsFinite}ᶜ = 0 := by
      refine (prob_compl_eq_zero_iff (measurable_measure_prodMk_left hpre
        (measurableSet_singleton 0))).2 (le_antisymm prob_le_one (h.symm.trans_le ?_))
      refine measure_mono fun T hT ↦ ae_iff.1 <|
        ae_isFinite_keptTree_of_mul_branchingNumber_lt_one (Set.subset_univ _) ?_
      rw [mul_comm]
      exact ENNReal.mul_lt_of_lt_div (by rwa [one_div])
    have hzero : bgwLaw (thinLaw p ν) {T : LocallyFiniteTree | T.IsFinite}ᶜ = 0 := by
      rw [← map_keptTree_prod_setBernoulli ν p (Set.subset_univ _),
        map_apply measurable_keptTree hinf]
      exact (measure_prod_null hpre).2 hae
    exact absurd ((ae_isFinite_bgwLaw_iff (thinLaw p ν)).1 (ae_iff.2 hzero)).1
      (by rwa [offspringMean_thinLaw, not_le])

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

/-- **No percolation at the critical probability** (Lyons–Peres, proof of Proposition 5.9). Unless
every individual has exactly one child, almost surely the BGW tree `T` satisfies, for all `p` at
once, `θ_T(p) = 0` if and only if `p ≤ p_c(T)`. In particular `θ_T(p_c(T)) = 0`. The exception is
the ray, which has `p_c = 1` and `θ(1) = 1`. -/
theorem ae_forall_percolationProb_eq_zero_iff_le_criticalProb (h1 : ν {1} ≠ 1) :
    ∀ᵐ T ∂bgwLaw ν, ∀ p : I, T.percolationProb p = 0 ↔ (p : ℝ) ≤ T.criticalProb := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [bgwLaw_of_not_isProbabilityMeasure hν]
  filter_upwards [ae_criticalProb_eq_inv_offspringMean ν, ae_forall_percolationProb_eq_zero ν h1]
    with T hpc hzero p
  refine ⟨T.le_criticalProb, fun hp ↦ ?_⟩
  by_cases hT : T.IsFinite
  · exact percolationProb_eq_zero_of_isFinite hT p
  · exact hzero p <| ENNReal.le_inv_iff_mul_le.1 <|
      (ENNReal.ofReal_le_ofReal hp).trans_eq (hpc hT).2

/-! ### The growth rate -/

/-- **The lower growth rate of a BGW tree.** Almost surely, if the BGW tree `T` is infinite, its
lower growth rate `liminf |T_n| ^ (1 / n)` is the mean of the offspring law, in `[0, ∞]`. -/
theorem ae_lowerGrowth_eq_offspringMean :
    ∀ᵐ T ∂bgwLaw ν, ¬T.IsFinite → T.lowerGrowth = ν.offspringMean := by
  filter_upwards [ae_lowerGrowth_le_offspringMean ν, ae_branchingNumber_eq_offspringMean ν]
    with T hle hbr hinf
  exact hle.antisymm ((hbr hinf).symm.trans_le T.branchingNumber_le_lowerGrowth)

/-- **The growth rate of a BGW tree** (Lyons–Peres, Exercise 5.4). Almost surely, if the BGW tree
`T` is infinite, then `|T_n| ^ (1 / n) → m`, where `|T_n|` is the size of generation `n` and
`m ∈ [0, ∞]` is the offspring mean. No moment condition is assumed; for `m = ∞` the generation
sizes grow faster than every exponential. -/
theorem ae_tendsto_generationSize :
    ∀ᵐ T ∂bgwLaw ν, ¬T.IsFinite →
      Tendsto (fun n : ℕ ↦ (T.generationSize n : ℝ≥0∞) ^ (n : ℝ)⁻¹) atTop
        (𝓝 ν.offspringMean) := by
  filter_upwards [ae_lowerGrowth_eq_offspringMean ν, ae_limsup_generationSize_le ν]
    with T hgr hlim hinf
  exact tendsto_of_le_liminf_of_limsup_le ((hgr hinf).symm.trans lowerGrowth_def).le hlim

/-- **The growth rate of a BGW process.** Almost surely, if the process never dies out, then
`(Z n) ^ (1 / n) → m`, where `Z n` is the size of generation `n` and `m ∈ [0, ∞]` is the offspring
mean. -/
theorem IsGaltonWatson.ae_tendsto_rpow_inv {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω} (h : IsGaltonWatson ν Z μ) :
    ∀ᵐ ω ∂μ, (∀ n, Z n ω ≠ 0) →
      Tendsto (fun n : ℕ ↦ (Z n ω : ℝ≥0∞) ^ (n : ℝ)⁻¹) atTop (𝓝 ν.offspringMean) := by
  -- The event depends only on the path, whose law is that of the generation sizes of the BGW tree.
  have hmeas : Measurable fun x : ℕ → ℕ ↦ (∀ n, x n ≠ 0) →
      Tendsto (fun n : ℕ ↦ (x n : ℝ≥0∞) ^ (n : ℝ)⁻¹) atTop (𝓝 ν.offspringMean) :=
    (Measurable.forall fun n ↦ measurableSet_setOfPred.1 (by measurability)).imp <|
      measurableSet_setOfPred.1 <| measurableSet_tendsto _ fun n ↦ by fun_prop
  refine ((isGaltonWatson_iff.1 h).ae_iff hmeas).2 <|
    ((isGaltonWatson_iff.1 (isGaltonWatson_generationSize ν)).ae_iff hmeas).1 ?_
  filter_upwards [ae_tendsto_generationSize ν] with T hT hne
  exact hT fun hfin ↦ (isFinite_iff_exists_generationSize_eq_zero.1 hfin).elim hne

end MeasureTheory.Measure
