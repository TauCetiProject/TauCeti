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
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.MeasureTheory.MeasurableSpace.Eval
import TauCeti.Probability.GaltonWatson.BranchingProperty
import TauCeti.Probability.GaltonWatson.GenerationSize
import TauCeti.Probability.GaltonWatson.Inherited
import TauCeti.Probability.GaltonWatson.Thinning
import TauCeti.Probability.Percolation.Tree.Lyons
import TauCeti.Topology.Algebra.InfiniteSum.List

/-!
# The branching number and the critical probability of Bienaymé–Galton–Watson trees

Let `T` be the Bienaymé–Galton–Watson (BGW) tree of an offspring law `ν` on `ℕ`, of mean
`m ∈ [0, ∞]`. This file proves that, almost surely if `T` is infinite,

* the critical probability of Bernoulli bond percolation on `T` is `p_c(T) = 1 / m`, and
  `θ_T(p) > 0` for all `p` with `p m > 1` at once (Lyons);
* the branching number of `T` is `br T = m`.

Nothing is assumed beyond the mean, and `m = ∞` is allowed: then `p_c(T) = 0` and `br T = ∞`. For
`m ≤ 1` the tree is almost surely finite, unless every individual has exactly one child; in that
case it is a ray, with `p_c = 1` and `br = 1`.

## The proof

The bound `p_c(T) ≥ 1 / m` is the first-moment method: if `p m < 1`, the expected number `(p m) ^ n`
of open paths from the root to generation `n` tends to `0`.

For `br T ≥ m`, let `p m > 1`. The trees with `br T < 1 / p` form an inherited set, so by the
zero–one law for inherited sets it is enough that `br T ≥ 1 / p` with positive probability. For this
we use the functions `s n` of trees given by `s 0 = 0` and
`s (n + 1) T = ∏ (1 - p + p s n T_j)`, the product being over the subtrees `T_j` at the children of
the root. The value `s n T` is the probability that the open cluster of the root does not reach
depth `n`; only the recursion is used below, and the identification is not proved. The recursion has
two consequences.

* If the cutset `C` of `T` cuts off generation `n`, then `1 ≤ s n T + ∑_{x ∈ C} p ^ |x|`. So
  `1 ≤ sup s n T` when these sums have infimum `0`, in particular when `br T < 1 / p`.
* By the branching property, the expectation of `s n T` is the `n`-th iterate at `0` of the
  generating function of the `p`-thinned offspring law. It is at most the extinction probability of
  that law, which is less than `1` because its mean is `p m > 1`.

Lyons's theorem `p_c(T) = 1 / br T` for a fixed infinite tree `T` then relates the two bounds. Lyons
and Peres prove the statement on `p_c(T)` first, from the law of the open cluster of the root, and
deduce the one on `br T`.

## Main statements

* `MeasureTheory.Measure.ae_criticalProb_eq_inv_offspringMean`: almost surely on survival,
  `p_c(T) = 1 / m` and `θ_T(p) > 0` whenever `p m > 1`.
* `MeasureTheory.Measure.ae_branchingNumber_eq_offspringMean`: almost surely on survival,
  `br T = m`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §5.2, Proposition 5.9 and Corollary 5.10 (p. 141).
* R. Lyons, *Random walks and percolation on trees*, Ann. Probab. 18 (1990), 931–958.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability unitInterval
open scoped ENNReal Topology

namespace TauCeti.LocallyFiniteTree

/-! ### The recursion over the children of the root -/

/-- The function `s n` of the module docstring: `s 0 = 0`, and `s (n + 1) T` is the product of
`1 - p + p s n T_j` over the subtrees `T_j` at the children of the root. This is the recursion for
the probability that the open cluster of the root does not reach depth `n`. The identification with
that probability is not used, and not proved here. -/
private noncomputable def avoidLevel (p : I) : ℕ → LocallyFiniteTree → ℝ≥0∞
  | 0, _ => 0
  | n + 1, T => ∏ j ∈ Finset.Icc 1 T.rootDegree,
      (ENNReal.ofReal (1 - p) + ENNReal.ofReal p * avoidLevel p n (T.child j))

private theorem measurable_avoidLevel (p : I) (n : ℕ) : Measurable (avoidLevel p n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact Measurable.eval_index (g := fun (T : LocallyFiniteTree) k ↦ ∏ j ∈ Finset.Icc 1 k,
      (ENNReal.ofReal (1 - p) + ENNReal.ofReal p * avoidLevel p n (T.child j)))
      (by fun_prop) measurable_rootDegree

private theorem monotone_avoidLevel (p : I) : Monotone (avoidLevel p) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero => exact fun _ ↦ zero_le
  | succ n ih =>
    intro T
    simp only [avoidLevel]
    gcongr with j
    exact ih (T.child j)

/-- If every vertex of depth `n` has a prefix in `C`, then `1 ≤ s n T + ∑_{x ∈ C} p ^ |x|`. -/
private theorem one_le_avoidLevel_add_tsum (p : I) (n : ℕ) (T : LocallyFiniteTree)
    (C : Set (List ℕ)) (hC : ∀ y, T.IsVertex y → y.length = n → ∃ k, y.take k ∈ C) :
    1 ≤ avoidLevel p n T + ∑' x : C, ENNReal.ofReal p ^ (x : List ℕ).length := by
  induction n generalizing T C with
  | zero =>
    obtain ⟨k, hk⟩ := hC [] T.isVertex_nil rfl
    rw [List.take_nil] at hk
    refine le_add_of_nonneg_of_le zero_le ?_
    simpa using le_tsum (fun x : C ↦ ENNReal.ofReal p ^ (x : List ℕ).length) ⟨[], hk⟩
  | succ n ih =>
    by_cases hnil : [] ∈ C
    · refine le_add_of_nonneg_of_le zero_le ?_
      simpa using le_tsum (fun x : C ↦ ENNReal.ofReal p ^ (x : List ℕ).length) ⟨[], hnil⟩
    -- the part of `C` below the child `[j]` does the same for the subtree at `[j]`
    have hchild : ∀ j ∈ Finset.Icc 1 T.rootDegree,
        1 ≤ ENNReal.ofReal (1 - p) + ENNReal.ofReal p * avoidLevel p n (T.child j) +
          ∑' u : {u | j :: u ∈ C}, ENNReal.ofReal p ^ (j :: (u : List ℕ)).length := by
      intro j hj
      have h := ih (T.child j) {u | j :: u ∈ C} fun y hy hyn ↦ by
        obtain ⟨k, hk⟩ := hC (j :: y)
          (isVertex_cons.2 ⟨(Finset.mem_Icc.1 hj).1, (Finset.mem_Icc.1 hj).2, hy⟩) (by simp [hyn])
        cases k with
        | zero => exact absurd hk hnil
        | succ k => exact ⟨k, by simpa using hk⟩
      calc
        1 = ENNReal.ofReal (1 - p) + ENNReal.ofReal p * 1 := by
          rw [mul_one, ← ENNReal.ofReal_add (sub_nonneg.2 p.property.2) p.property.1,
            sub_add_cancel, ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal (1 - p) + ENNReal.ofReal p * (avoidLevel p n (T.child j) +
            ∑' u : {u | j :: u ∈ C}, ENNReal.ofReal p ^ (u : List ℕ).length) := by gcongr
        _ = _ := by
          simp only [List.length_cons, pow_succ', ENNReal.tsum_mul_left, mul_add, add_assoc]
    refine (Finset.one_le_prod_add_sum (fun _ _ ↦ zero_le) (fun _ _ ↦ zero_le) hchild).trans ?_
    rw [avoidLevel, ← tsum_biUnion_image_cons fun x ↦ ENNReal.ofReal p ^ x.length]
    gcongr
    exact tsum_mono_subtype (fun x ↦ ENNReal.ofReal p ^ x.length)
      (Set.iUnion₂_subset fun j _ ↦ Set.image_preimage_subset _ C)

/-- If `br T < 1 / p`, then `1 ≤ sup s n T`. -/
private theorem one_le_iSup_avoidLevel {p : I} {T : LocallyFiniteTree}
    (hT : T.branchingNumber < (ENNReal.ofReal p)⁻¹) : 1 ≤ ⨆ n, avoidLevel p n T := by
  by_contra! hlt
  have hinf := iInf_isCutset_tsum_eq_zero_of_branchingNumber_lt hT
  rw [inv_inv] at hinf
  -- some cutset sum is less than what is missing from `1`
  obtain ⟨C, hC, hsum⟩ := by
    simpa only [iInf_lt_iff, exists_prop] using hinf.trans_lt (tsub_pos_of_lt hlt)
  obtain ⟨N, hN⟩ := hC.exists_level
  have h := one_le_avoidLevel_add_tsum p N T C fun y hy hyN ↦
    (hN y hy hyN).imp fun _ hk ↦ hk.2.2
  refine (h.trans_lt ?_).false
  calc
    _ ≤ (⨆ n, avoidLevel p n T) + ∑' x : C, ENNReal.ofReal p ^ (x : List ℕ).length := by
      gcongr
      exact le_iSup (avoidLevel p · T) N
    _ < 1 := by
      rw [add_comm]
      exact lt_tsub_iff_right.1 hsum

end TauCeti.LocallyFiniteTree

namespace MeasureTheory.Measure

open LocallyFiniteTree

variable (ν : Measure ℕ)

/-! ### The lower bound for the branching number -/

/-- The expectation of `avoidLevel p n` for the BGW tree is the `n`-th iterate at `0` of the
generating function of the thinned offspring law. -/
private theorem lintegral_avoidLevel_bgwLaw [IsProbabilityMeasure ν] (p : I) (n : ℕ) :
    ∫⁻ T, avoidLevel p n T ∂bgwLaw ν = ENNReal.ofReal ((pgf id (thinLaw p ν))^[n] 0) := by
  induction n with
  | zero => simp [avoidLevel]
  | succ n ih =>
    have hmeas := measurable_avoidLevel p n
    obtain ⟨hs0, hs1⟩ := iterate_pgf_zero_mem_Icc (thinLaw p ν) n
    rw [Function.iterate_succ_apply']
    set s := (pgf id (thinLaw p ν))^[n] 0
    have ht0 : 0 ≤ 1 - (p : ℝ) + p * s :=
      add_nonneg (sub_nonneg.2 p.property.2) (mul_nonneg p.property.1 hs0)
    have ht1 : 1 - (p : ℝ) + p * s ≤ 1 := by nlinarith [p.property.1]
    have hint : ∫⁻ T, (ENNReal.ofReal (1 - p) + ENNReal.ofReal p * avoidLevel p n T) ∂bgwLaw ν =
        ENNReal.ofReal (1 - p + p * s) := by
      rw [lintegral_add_left measurable_const, lintegral_const_mul _ hmeas, ih,
        lintegral_const, measure_univ, mul_one, ENNReal.ofReal_add (sub_nonneg.2 p.property.2)
        (mul_nonneg p.property.1 hs0), ENNReal.ofReal_mul p.property.1]
    simp only [avoidLevel]
    rw [(isBGW_bgwLaw ν).lintegral_prod_child (g := fun T ↦ ENNReal.ofReal (1 - p) +
        ENNReal.ofReal p * avoidLevel p n T) (by fun_prop), hint,
      pgf_thinLaw p ν (abs_le.2 ⟨by linarith, hs1⟩), pgf_def,
      ofReal_integral_eq_lintegral_ofReal
        (integrable_pow_of_abs_le_one aemeasurable_id (abs_le.2 ⟨by linarith, ht1⟩))
        (ae_of_all _ fun k ↦ pow_nonneg ht0 _), lintegral_countable']
    exact tsum_congr fun k ↦ by rw [id_eq, ENNReal.ofReal_pow ht0, mul_comm]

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
  · -- otherwise `sup s n T` would almost surely be at least `1`, but its mean is less than `1`
    exfalso
    have hq : (thinLaw p ν).extinctionProb < 1 :=
      extinctionProb_lt_one_iff.2 (.inl (by rwa [offspringMean_thinLaw]))
    refine (ENNReal.ofReal_lt_one.2 hq).not_ge ?_
    calc
      1 = 1 * bgwLaw ν A := by rw [h, one_mul]
      _ ≤ 1 * bgwLaw ν {T | 1 ≤ ⨆ n, avoidLevel p n T} := by
        gcongr
        exact fun T hT ↦ one_le_iSup_avoidLevel hT
      _ ≤ ∫⁻ T, ⨆ n, avoidLevel p n T ∂bgwLaw ν :=
        mul_meas_ge_le_lintegral (.iSup (measurable_avoidLevel p)) 1
      _ = ⨆ n, ENNReal.ofReal ((pgf id (thinLaw p ν))^[n] 0) := by
        simp only [lintegral_iSup (measurable_avoidLevel p) (monotone_avoidLevel p),
          lintegral_avoidLevel_bgwLaw]
      _ ≤ ENNReal.ofReal (thinLaw p ν).extinctionProb :=
        iSup_le fun n ↦ ENNReal.ofReal_le_ofReal <|
          iterate_pgf_zero_le _ extinctionProb_nonneg pgf_extinctionProb.le n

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

/-! ### The lower bound for the critical probability -/

/-- **First-moment bound.** If `p m < 1`, there is almost surely no percolation: the expected number
of open paths from the root to generation `n` is `(p m) ^ n`. -/
private theorem ae_percolationProb_eq_zero_of_mul_offspringMean_lt_one [IsProbabilityMeasure ν]
    {p : I} (hp : ENNReal.ofReal p * ν.offspringMean < 1) :
    ∀ᵐ T ∂bgwLaw ν, T.percolationProb p = 0 := by
  set g : LocallyFiniteTree → ℝ≥0∞ :=
    fun T ↦ ⨅ n : ℕ, ENNReal.ofReal p ^ (n + 1) * T.generationSize (n + 1)
  have hmeas (n : ℕ) : Measurable fun T : LocallyFiniteTree ↦ (T.generationSize n : ℝ≥0∞) :=
    (measurable_of_countable _).comp (measurable_generationSize n)
  have hg : ∫⁻ T, g T ∂bgwLaw ν = 0 := by
    refine nonpos_iff_eq_zero.1 <| ge_of_tendsto' ((tendsto_add_atTop_iff_nat 1).2
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp)) fun n ↦ ?_
    calc
      _ ≤ ∫⁻ T, ENNReal.ofReal p ^ (n + 1) * T.generationSize (n + 1) ∂bgwLaw ν :=
        lintegral_mono fun T ↦ iInf_le _ n
      _ = _ := by
        rw [lintegral_const_mul _ (hmeas _), (isGaltonWatson_generationSize ν).lintegral_eq_pow,
          mul_pow]
  filter_upwards [(lintegral_eq_zero_iff (.iInf fun n ↦ (hmeas _).const_mul _)).1 hg] with T hT
  refine (ENNReal.ofReal_eq_zero.1 (nonpos_iff_eq_zero.1 ?_)).antisymm (T.percolationProb_nonneg p)
  refine (le_iInf fun n ↦ ?_).trans hT.le
  refine (ofReal_percolationProb_le_tsum p
    (T.isCutset_setOf_isVertex_length n.succ_ne_zero)).trans_eq ?_
  rw [tsum_congr fun x ↦ by rw [x.property.2], ENNReal.tsum_set_const, ← natCast_generationSize,
    ENat.toENNReal_coe, mul_comm, ← ENNReal.ofReal_coe_nnreal, coe_toNNReal]

/-- Almost surely on survival, `p_c(T) ≥ 1 / m`. -/
private theorem ae_inv_offspringMean_le_criticalProb [IsProbabilityMeasure ν] :
    ∀ᵐ T ∂bgwLaw ν, ¬T.IsFinite → ν.offspringMean⁻¹ ≤ ENNReal.ofReal T.criticalProb := by
  rcases lt_or_ge ν.offspringMean 1 with hm | hm
  · -- the tree is almost surely finite, since it does not percolate even for `p = 1`
    filter_upwards [ae_percolationProb_eq_zero_of_mul_offspringMean_lt_one ν (p := 1)
      (by simpa using hm)] with T hT hinf
    exact absurd ((percolationProb_one_of_not_isFinite hinf).symm.trans hT) one_ne_zero
  rcases eq_or_ne ν.offspringMean ∞ with htop | htop
  · simp [htop]
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto' (ENNReal.inv_pos.2 htop)
  have hn (n : ℕ) : ∀ᵐ T ∂bgwLaw ν, u n ≤ ENNReal.ofReal T.criticalProb := by
    have hu1 : u n ≤ 1 := (hu n).2.le.trans (ENNReal.inv_le_one.2 hm)
    let p : I := ⟨(u n).toReal, ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top hu1⟩
    have hp : ENNReal.ofReal p = u n := ENNReal.ofReal_toReal (hu1.trans_lt ENNReal.one_lt_top).ne
    filter_upwards [ae_percolationProb_eq_zero_of_mul_offspringMean_lt_one ν (p := p) (by
      rw [hp]
      exact ENNReal.mul_lt_of_lt_div (by rw [one_div]; exact (hu n).2))] with T hT
    rw [← hp]
    exact ENNReal.ofReal_le_ofReal (le_criticalProb hT)
  filter_upwards [ae_all_iff.2 hn] with T hT _
  exact le_of_tendsto' hlim hT

/-! ### The critical probability and the branching number -/

/-- **Lyons's theorem for BGW trees** (Lyons–Peres, Proposition 5.9). Let `m ∈ [0, ∞]` be the mean
of the offspring law `ν`. Almost surely, if the BGW tree `T` is infinite, then the open cluster of
its root is infinite with positive probability for every `p` with `p m > 1`, and the critical
probability of `T` is `1 / m`. -/
theorem ae_criticalProb_eq_inv_offspringMean :
    ∀ᵐ T ∂bgwLaw ν, ¬T.IsFinite →
      (∀ p : I, 1 < ENNReal.ofReal p * ν.offspringMean → 0 < T.percolationProb p) ∧
        ENNReal.ofReal T.criticalProb = ν.offspringMean⁻¹ := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [bgwLaw_of_not_isProbabilityMeasure hν]
  filter_upwards [ae_offspringMean_le_branchingNumber ν, ae_inv_offspringMean_le_criticalProb ν]
    with T hbr hpc hinf
  refine ⟨fun p hp ↦ percolationProb_pos_of_one_lt_mul_branchingNumber (hp.trans_le ?_),
    le_antisymm ?_ (hpc hinf)⟩
  · gcongr
    exact hbr hinf
  · rw [ofReal_criticalProb_eq_inv_branchingNumber hinf]
    exact ENNReal.inv_le_inv.2 (hbr hinf)

/-- **The branching number of a BGW tree** (Lyons–Peres, Corollary 5.10): almost surely, if the BGW
tree is infinite, its branching number is the mean of the offspring law, in `[0, ∞]`. -/
theorem ae_branchingNumber_eq_offspringMean :
    ∀ᵐ T ∂bgwLaw ν, ¬T.IsFinite → T.branchingNumber = ν.offspringMean := by
  filter_upwards [ae_criticalProb_eq_inv_offspringMean ν] with T hT hinf
  rw [← inv_inj, ← ofReal_criticalProb_eq_inv_branchingNumber hinf, (hT hinf).2]

end MeasureTheory.Measure
