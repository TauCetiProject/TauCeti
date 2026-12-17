/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Ergodic.SubadditiveProcess
public import TauCeti.Probability.Process.PathLaw.Shift
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Order
import TauCeti.Probability.Ergodic.Bernoulli.Shift
import TauCeti.Probability.Ergodic.InvariantSigma
import TauCeti.Probability.Ergodic.PointwiseErgodic

/-!
# The range of a random walk

Let `G` be a commutative additive monoid, `ω : ℕ → G` the increments of a walk started at `0` and
`S_k = ω 0 + ⋯ + ω (k - 1)` its position at time `k`. This file studies the number `R_n` of
distinct sites among `S_1, …, S_n`. The definitions, subadditivity and the upper bound need no
more; the lower bound and the limit theorems assume `G` cancellative (`AddCancelCommMonoid`, for
instance an abelian group). The measure-theoretic results assume measurable singletons and a
measurable addition (as for a countable `G`, or for `ℝ^d` with its Borel σ-algebra), and the
measurability of `R_n` uses either cancellation or countability of `G`.

## Main definitions

* `TauCeti.rangeCard ω n`: the number `R_n` of distinct sites among `S_1, …, S_n`, with
  `TauCeti.rangeCard_def`.
* `TauCeti.noReturn G`: the event that `S_k ≠ 0` for every `k ≥ 1`, with
  `TauCeti.mem_noReturn_iff`.
* `TauCeti.noReturnWithin G k`: the event that `S_j ≠ 0` for `1 ≤ j ≤ k`, with
  `TauCeti.mem_noReturnWithin_iff`; these events decrease to `noReturn G`
  (`TauCeti.iInter_noReturnWithin`).

## Main results

* `TauCeti.rangeCard_add_le`: `R_{m+n} ≤ R_m + R_n ∘ shift^m`; hence
  `MeasureTheory.Measure.isSubadditiveProcess_rangeCard`: for cancellative `G` with measurable
  addition and singletons, `n ↦ R_n` is a subadditive process over the shift for every law of the
  increments (Durrett, Example 6.4.3). The countable, possibly noncancellative case is covered by
  `MeasureTheory.Measure.isSubadditiveProcess_rangeCard_of_countable`.
* `TauCeti.tendsto_rangeCard_div_of_tendsto`: the deterministic core: if the Birkhoff averages
  of the indicators of `noReturn G` and of `noReturnWithin G k` along `ω` converge, to `a` and to
  values `b k` with `inf_k b k ≤ a`, then `R_n / n → a`.
* `MeasureTheory.Measure.tendsto_rangeCard_div`: **Kesten–Spitzer–Whitman, stationary form.** For
  cancellative `G` and a finite shift-invariant law of the increments, `R_n / n` converges almost
  surely to the conditional expectation of the indicator of `noReturn G` given the
  shift-invariant σ-algebra (Durrett, Theorem 6.3.1).
* `MeasureTheory.Measure.tendsto_rangeCard_div_of_ergodic`: for an ergodic shift on a probability
  space of increments, the limit is the probability of never returning.
* `MeasureTheory.Measure.tendsto_rangeCard_div_iid`: **Kesten–Spitzer–Whitman.** For i.i.d.
  increments, `R_n / n` converges almost surely to the probability of never returning.
* `MeasureTheory.Measure.ae_notMem_noReturn_iff_tendsto_rangeCard_div`: for a shift-ergodic
  probability law, the walk returns almost surely exactly when `R_n / n → 0` almost surely.

The proof is Durrett's: a site `S_j` with `1 ≤ j ≤ n` is counted once at its last visit at
or before time `n`, so
`∑_{1 ≤ j ≤ n} 1_{noReturn} ∘ shift^j ≤ R_n ≤ (k + 1) + ∑_{j < n} 1_{A_k} ∘ shift^j`
with `A_k = noReturnWithin G k`. Birkhoff's theorem applies to both sides, and the conditional
probabilities of `A_k` decrease to that of `noReturn G`.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019,
  Theorem 6.3.1, p. 294, and Example 6.4.3, p. 297.
-/

public section

open MeasureTheory Filter Finset Topology TauCeti.Probability

namespace TauCeti

section Walk

variable {G : Type*} [AddCommMonoid G]

open scoped Classical in
/-- The number of distinct sites `S_1, …, S_n` visited by the walk with increments `ω`, where
`S_k = ω 0 + ⋯ + ω (k - 1)`. -/
noncomputable def rangeCard (ω : ℕ → G) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).image fun k ↦ ∑ i ∈ Finset.range k, ω i).card

/-- Unfolding lemma for `rangeCard`. -/
theorem rangeCard_def [DecidableEq G] (ω : ℕ → G) (n : ℕ) :
    rangeCard ω n = ((Finset.Icc 1 n).image fun k ↦ ∑ i ∈ Finset.range k, ω i).card := by
  unfold rangeCard
  convert rfl

/-- The range at time zero is empty. -/
@[simp]
theorem rangeCard_zero (ω : ℕ → G) : rangeCard ω 0 = 0 := by
  classical
  simp [rangeCard_def]

/-- The range stays unchanged when the next position has already been visited, and otherwise
increases by one. -/
theorem rangeCard_succ [DecidableEq G] (ω : ℕ → G) (n : ℕ) :
    rangeCard ω (n + 1) =
      if (∑ i ∈ Finset.range (n + 1), ω i) ∈
          (Finset.Icc 1 n).image (fun j ↦ ∑ i ∈ Finset.range j, ω i)
      then rangeCard ω n else rangeCard ω n + 1 := by
  have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) :=
    (Finset.insert_Icc_right_eq_Icc_succ (a := 1) (b := n) (Nat.succ_pos n)).symm
  simp only [rangeCard_def, hI, Finset.image_insert, Finset.card_insert_eq_ite]

/-- At most `n` distinct sites are visited in the first `n` steps. -/
theorem rangeCard_le (ω : ℕ → G) (n : ℕ) : rangeCard ω n ≤ n := by
  classical
  rw [rangeCard_def]
  exact Finset.card_image_le.trans (by simp)

/-- The number of visited sites is nondecreasing in time. -/
theorem rangeCard_mono (ω : ℕ → G) : Monotone (rangeCard ω) := by
  classical
  intro m n hmn
  simp only [rangeCard_def]
  exact Finset.card_le_card (Finset.image_subset_image (Finset.Icc_subset_Icc_right hmn))

/-- The event that the walk never returns to its starting point. -/
def noReturn (G : Type*) [AddCommMonoid G] : Set (ℕ → G) :=
  {ω | ∀ k, 1 ≤ k → ∑ i ∈ Finset.range k, ω i ≠ 0}

/-- The event that the walk does not return to its starting point within `k` steps. -/
def noReturnWithin (G : Type*) [AddCommMonoid G] (k : ℕ) : Set (ℕ → G) :=
  {ω | ∀ j, 1 ≤ j → j ≤ k → ∑ i ∈ Finset.range j, ω i ≠ 0}

/-- Membership in `noReturn G`: `S_k ≠ 0` for every `k ≥ 1`. -/
@[simp]
theorem mem_noReturn_iff {ω : ℕ → G} :
    ω ∈ noReturn G ↔ ∀ k, 1 ≤ k → ∑ i ∈ Finset.range k, ω i ≠ 0 :=
  Iff.rfl

/-- Membership in `noReturnWithin G k`: `S_j ≠ 0` for `1 ≤ j ≤ k`. -/
@[simp]
theorem mem_noReturnWithin_iff {ω : ℕ → G} {k : ℕ} :
    ω ∈ noReturnWithin G k ↔ ∀ j, 1 ≤ j → j ≤ k → ∑ i ∈ Finset.range j, ω i ≠ 0 :=
  Iff.rfl

/-- Never returning implies not returning within `k` steps. -/
theorem noReturn_subset_noReturnWithin (k : ℕ) : noReturn G ⊆ noReturnWithin G k :=
  fun _ hω j hj _ ↦ hω j hj

/-- Not returning within `k` steps is a stronger condition as `k` grows: the events
`noReturnWithin G k` decrease. -/
theorem antitone_noReturnWithin : Antitone (noReturnWithin G) :=
  fun _ _ hkl _ hω j hj hjk ↦ hω j hj (hjk.trans hkl)

/-- The walk never returns exactly when it does not return within any number of steps. -/
theorem iInter_noReturnWithin : ⋂ k, noReturnWithin G k = noReturn G := by
  ext ω
  simp only [Set.mem_iInter]
  exact ⟨fun h j hj ↦ h j j hj le_rfl, fun h k ↦ noReturn_subset_noReturnWithin k h⟩

/-- The range only depends on the first `n` increments. -/
theorem rangeCard_congr {ω ω' : ℕ → G} {n : ℕ} (h : ∀ i < n, ω i = ω' i) :
    rangeCard ω n = rangeCard ω' n := by
  classical
  simp only [rangeCard_def]
  congr 1
  refine Finset.image_congr fun k hk ↦ Finset.sum_congr rfl fun i hi ↦ h i ?_
  exact (Finset.mem_range.1 hi).trans_le (Finset.mem_Icc.1 hk).2

/-- **Subadditivity of the range.** The sites visited at times `m + 1, …, m + n` are the sites
of the shifted walk, translated by `S_m`. -/
theorem rangeCard_add_le (ω : ℕ → G) (m n : ℕ) :
    rangeCard ω (m + n) ≤ rangeCard ω m + rangeCard ((shift G)^[m] ω) n := by
  classical
  simp only [rangeCard_def]
  set S : ℕ → G := fun k ↦ ∑ i ∈ Finset.range k, ω i
  set S' : ℕ → G := fun k ↦ ∑ i ∈ Finset.range k, (shift G)^[m] ω i
  have hsub : (Finset.Icc 1 (m + n)).image S ⊆
      (Finset.Icc 1 m).image S ∪ ((Finset.Icc 1 n).image S').image (S m + ·) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    rcases le_or_gt k m with hkm | hkm
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by grind))
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hkm.le
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨S' i,
        Finset.mem_image_of_mem _ (by grind),
        (sum_range_add_eq_add_sum_shift_iterate ω m i).symm⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _))

/-- **Upper bound for the range:** `R_n ≤ k + 1 + ∑_{j < n} 1_{noReturnWithin G k} ∘ shift^j`. -/
theorem rangeCard_le_add_birkhoffSum_noReturnWithin (k n : ℕ) (ω : ℕ → G) :
    (rangeCard ω n : ℝ) ≤
      k + 1 + birkhoffSum (shift G) ((noReturnWithin G k).indicator fun _ ↦ (1 : ℝ)) n ω := by
  classical
  simp only [birkhoffSum, Set.indicator_apply, Finset.sum_boole]
  set S : ℕ → G := fun k ↦ ∑ i ∈ Finset.range k, ω i
  -- Count each site at its last visit; an early last visit gives no return within `k` steps.
  set L := (Finset.Icc 1 n).filter fun j ↦ ∀ j' ∈ Finset.Ioc j n, S j' ≠ S j
  have himage : (Finset.Icc 1 n).image S ⊆ L.image S := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    have hne : ((Finset.Icc j n).filter fun j' ↦ S j' = S j).Nonempty :=
      ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, (Finset.mem_Icc.1 hj).2⟩, rfl⟩⟩
    set t := ((Finset.Icc j n).filter fun j' ↦ S j' = S j).max' hne
    have ht := Finset.mem_filter.1 (Finset.max'_mem _ hne)
    have htj := Finset.mem_Icc.1 ht.1
    refine Finset.mem_image.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_Icc.2
      ⟨(Finset.mem_Icc.1 hj).1.trans htj.1, htj.2⟩, fun j' hj' hj't ↦ ?_⟩, ht.2⟩
    obtain ⟨htj', hj'n⟩ := Finset.mem_Ioc.1 hj'
    exact (Finset.le_max' _ j' (Finset.mem_filter.2
      ⟨Finset.mem_Icc.2 ⟨htj.1.trans htj'.le, hj'n⟩, hj't.trans ht.2⟩)).not_gt htj'
  have hL : L ⊆ ((Finset.range n).filter fun j ↦ (shift G)^[j] ω ∈ noReturnWithin G k) ∪
      Finset.Ioc (n - (k + 1)) n := by
    intro j hj
    obtain ⟨hj, hlast⟩ := Finset.mem_filter.1 hj
    rcases le_or_gt j (n - (k + 1)) with hjk | hjk
    · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨by grind, fun i hi hik h0 ↦ ?_⟩)
      exact hlast (j + i) (by grind) (sum_range_add_eq_left_of_sum_shift_iterate_eq_zero h0)
    · exact Finset.mem_union_right _ (by grind)
  have hcard := ((Finset.card_le_card himage).trans Finset.card_image_le).trans
    ((Finset.card_le_card hL).trans (Finset.card_union_le _ _))
  rw [Nat.card_Ioc] at hcard
  have hR : rangeCard ω n = ((Finset.Icc 1 n).image S).card := rangeCard_def ω n
  have : rangeCard ω n ≤ k + 1 +
      ((Finset.range n).filter fun j ↦ (shift G)^[j] ω ∈ noReturnWithin G k).card := by
    omega
  exact_mod_cast this

end Walk

section Cancel

variable {G : Type*} [AddCancelCommMonoid G]

/-- **Lower bound for the range.** The number of times `j < n` after which the shifted walk
never returns is at most `R_n + 1`. -/
theorem birkhoffSum_noReturn_le (n : ℕ) (ω : ℕ → G) :
    birkhoffSum (shift G) ((noReturn G).indicator fun _ ↦ (1 : ℝ)) n ω ≤ rangeCard ω n + 1 := by
  classical
  simp only [birkhoffSum, Set.indicator_apply, Finset.sum_boole]
  set p : ℕ → Prop := fun j ↦ (shift G)^[j] ω ∈ noReturn G
  set S : ℕ → G := fun k ↦ ∑ i ∈ Finset.range k, ω i
  have hinj : Set.InjOn S ((Finset.Icc 1 n).filter p) := by
    -- Equal sites at two such times would be a return of the walk shifted by the earlier one.
    have key {j j' : ℕ} (hj : p j) (hjj' : j < j') : S j ≠ S j' := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjj'.le
      exact fun h ↦ hj k (by omega) (sum_range_add_eq_left_iff.1 h.symm)
    intro j hj j' hj' h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj hj'
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · exact absurd h (key hj.2 hlt)
    · exact heq
    · exact absurd h.symm (key hj'.2 hgt)
  have hcard : ((Finset.Icc 1 n).filter p).card ≤ rangeCard ω n := by
    rw [← Finset.card_image_of_injOn hinj, rangeCard_def]
    exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  have hrange : (Finset.range n).filter p ⊆ insert 0 ((Finset.Icc 1 n).filter p) := by
    intro j hj
    obtain ⟨hjn, hp⟩ := Finset.mem_filter.1 hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hj0, (Finset.mem_range.1 hjn).le⟩, hp⟩)
  have := (Finset.card_le_card hrange).trans (Finset.card_insert_le _ _)
  exact_mod_cast this.trans (Nat.add_le_add_right hcard 1)

/-- **Deterministic Kesten–Spitzer–Whitman.** If the frequencies of the times at which the
shifted walk never returns tend to `a`, those at which it does not return within `k` steps tend
to `b k`, and for every `ε > 0` some `b k` is below `a + ε`, then `R_n / n → a`. -/
theorem tendsto_rangeCard_div_of_tendsto {ω : ℕ → G} {a : ℝ} {b : ℕ → ℝ}
    (ha : Tendsto (fun n ↦ birkhoffAverage ℝ (shift G)
      ((noReturn G).indicator fun _ ↦ (1 : ℝ)) n ω) atTop (𝓝 a))
    (hb : ∀ k, Tendsto (fun n ↦ birkhoffAverage ℝ (shift G)
      ((noReturnWithin G k).indicator fun _ ↦ (1 : ℝ)) n ω) atTop (𝓝 (b k)))
    (hab : ∀ ε > 0, ∃ k, b k < a + ε) :
    Tendsto (fun n : ℕ ↦ (rangeCard ω n : ℝ) / n) atTop (𝓝 a) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · -- Lower bound: `R_n / n ≥ A_n - 1 / n`.
    have hlim := ha.sub hinv
    rw [sub_zero] at hlim
    filter_upwards [hlim.eventually (lt_mem_nhds hc)] with n hn
    refine hn.trans_le ?_
    rw [birkhoffAverage, smul_eq_mul, ← mul_sub_one, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [birkhoffSum_noReturn_le n ω])
      (inv_nonneg.2 n.cast_nonneg)
  · -- Upper bound: `R_n / n ≤ (k + 1) / n + B_{k,n}` with `b k < c`.
    obtain ⟨k, hk⟩ := hab (c - a) (by linarith)
    have hlim := (hinv.const_mul ((k : ℝ) + 1)).add (hb k)
    rw [mul_zero, zero_add] at hlim
    have hbc : b k < c := by linarith
    filter_upwards [hlim.eventually (gt_mem_nhds hbc)] with n hn
    refine lt_of_le_of_lt ?_ hn
    rw [birkhoffAverage, smul_eq_mul, div_eq_inv_mul, mul_comm _ (n : ℝ)⁻¹, ← mul_add]
    exact mul_le_mul_of_nonneg_left (rangeCard_le_add_birkhoffSum_noReturnWithin k n ω)
      (inv_nonneg.2 n.cast_nonneg)

end Cancel

section Measure

variable {G : Type*} [AddCommMonoid G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableSingletonClass G]

/-- Not returning within `k` steps is a measurable event. -/
theorem measurableSet_noReturnWithin (k : ℕ) : MeasurableSet (noReturnWithin G k) := by
  have hset : noReturnWithin G k = ⋂ j ∈ Finset.Icc 1 k,
      (fun ω : ℕ → G ↦ ∑ i ∈ Finset.range j, ω i) ⁻¹' {0}ᶜ := by
    ext ω
    simp [noReturnWithin, Finset.mem_Icc, and_imp]
  rw [hset]
  exact Finset.measurableSet_biInter _ fun j _ ↦ (Finset.measurable_sum _ fun i _ ↦
    measurable_pi_apply i) (measurableSet_singleton 0).compl

/-- Never returning is a measurable event. -/
theorem measurableSet_noReturn : MeasurableSet (noReturn G) :=
  iInter_noReturnWithin (G := G) ▸ MeasurableSet.iInter measurableSet_noReturnWithin

end Measure

section Countable

variable {G : Type*} [AddCommMonoid G] [MeasurableSpace G] [MeasurableSingletonClass G]
  [Countable G]

/-- For countable `G`, the range at a fixed time is a measurable function of the
increments. -/
theorem measurable_rangeCard_of_countable (n : ℕ) : Measurable fun ω : ℕ → G ↦ rangeCard ω n := by
  -- The range is a function of the first `n` increments, which range over a countable type.
  let r : (Fin n → G) → ℕ := fun x ↦ rangeCard (fun i ↦ if h : i < n then x ⟨i, h⟩ else 0) n
  have : (fun ω : ℕ → G ↦ rangeCard ω n) = r ∘ fun ω i ↦ ω i := by
    funext ω
    exact rangeCard_congr fun i hi ↦ by simp [hi]
  rw [this]
  exact (measurable_of_countable r).comp (Measurable.of_eval fun i ↦ measurable_pi_apply _)

end Countable

section MeasureCancel

variable {G : Type*} [AddCancelCommMonoid G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableSingletonClass G]

/-- For cancellative `G` with measurable addition and singletons, the range at a fixed time is
measurable, without a countability assumption. -/
theorem measurable_rangeCard (n : ℕ) : Measurable fun ω : ℕ → G ↦ rangeCard ω n := by
  classical
  induction n with
  | zero => simpa only [rangeCard_zero] using (measurable_const : Measurable fun _ : ℕ → G ↦ 0)
  | succ n ih =>
    -- A new site is added unless the final position equals an earlier position.
    let A : Set (ℕ → G) := ⋃ j ∈ Finset.Icc 1 n,
      {ω | ∑ i ∈ Finset.range (n + 1 - j), (shift G)^[j] ω i = 0}
    have hA : MeasurableSet A := Finset.measurableSet_biUnion _ fun j _ ↦
      (Finset.measurable_sum _ fun i _ ↦
        (measurable_pi_apply i).comp (measurable_shift_iterate j)) (measurableSet_singleton 0)
    have hrec (ω : ℕ → G) : rangeCard ω (n + 1) =
        if ω ∈ A then rangeCard ω n else rangeCard ω n + 1 := by
      have hmem : (∑ i ∈ Finset.range (n + 1), ω i) ∈
          (Finset.Icc 1 n).image (fun j ↦ ∑ i ∈ Finset.range j, ω i) ↔ ω ∈ A := by
        simp only [Finset.mem_image, A, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        refine exists_congr fun j ↦ and_congr_right fun hj ↦ ?_
        have hsum := sum_range_add_eq_left_iff (ω := ω) (j := j) (k := n + 1 - j)
        rw [Nat.add_sub_cancel' ((Finset.mem_Icc.1 hj).2.trans (Nat.le_succ n))] at hsum
        exact eq_comm.trans hsum
      simp only [rangeCard_succ, hmem]
    have hfun : (fun ω : ℕ → G ↦ rangeCard ω (n + 1)) =
        (fun ω ↦ if ω ∈ A then rangeCard ω n else rangeCard ω n + 1) := funext hrec
    rw [hfun]
    exact ih.ite hA (ih.add_const 1)

end MeasureCancel

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

section Add

variable {G : Type*} [AddCommMonoid G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- The measure of not returning within `k` steps decreases to that of never returning. -/
theorem tendsto_measureReal_noReturnWithin [MeasurableAdd₂ G] (m : Measure (ℕ → G))
    [IsFiniteMeasure m] :
    Tendsto (fun k ↦ m.real (noReturnWithin G k)) atTop (𝓝 (m.real (noReturn G))) := by
  have h := tendsto_measure_iInter_atTop (μ := m)
    (fun k ↦ (measurableSet_noReturnWithin (G := G) k).nullMeasurableSet)
    antitone_noReturnWithin ⟨0, measure_ne_top _ _⟩
  rw [iInter_noReturnWithin] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

/-- **The range is a subadditive process** over the shift, for every law of the increments
(Durrett, Example 6.4.3). -/
theorem isSubadditiveProcess_rangeCard_of_countable [Countable G] (m : Measure (ℕ → G)) :
    IsSubadditiveProcess m (shift G) (fun n ω ↦ (rangeCard ω n : ℝ)) where
  aestronglyMeasurable n _ :=
    (measurable_from_nat.comp (measurable_rangeCard_of_countable n)).aestronglyMeasurable
  ae_le a b _ _ := ae_of_all _ fun ω ↦ by exact_mod_cast rangeCard_add_le ω a b

end Add

section Cancel

variable {G : Type*} [AddCancelCommMonoid G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableSingletonClass G]

/-- **The range is a subadditive process** over the shift for every law of cancellative increments
with measurable addition and singletons (Durrett, Example 6.4.3). -/
theorem isSubadditiveProcess_rangeCard (m : Measure (ℕ → G)) :
    IsSubadditiveProcess m (shift G) (fun n ω ↦ (rangeCard ω n : ℝ)) where
  aestronglyMeasurable n _ :=
    (measurable_from_nat.comp (measurable_rangeCard n)).aestronglyMeasurable
  ae_le a b _ _ := ae_of_all _ fun ω ↦ by exact_mod_cast rangeCard_add_le ω a b

/-- **Kesten–Spitzer–Whitman, stationary form.** For stationary increments, that is, a finite
shift-invariant law `m` of the increments, `R_n / n` converges `m`-almost surely to the
conditional expectation of the indicator of never returning given the shift-invariant σ-algebra
(for a probability measure: the invariant conditional probability of never returning). -/
theorem tendsto_rangeCard_div (m : Measure (ℕ → G)) [IsFiniteMeasure m]
    (hm : MeasurePreserving (shift G) m m) :
    ∀ᵐ ω ∂m, Tendsto (fun n : ℕ ↦ (rangeCard ω n : ℝ) / n) atTop
      (𝓝 ((m[(noReturn G).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.invariants (shift G)]) ω)) := by
  set f := (noReturn G).indicator fun _ ↦ (1 : ℝ)
  set F : ℕ → (ℕ → G) → ℝ := fun k ↦ (noReturnWithin G k).indicator fun _ ↦ (1 : ℝ)
  have hf : Integrable f m := (integrable_const 1).indicator measurableSet_noReturn
  have hF (k : ℕ) : Integrable (F k) m :=
    (integrable_const 1).indicator (measurableSet_noReturnWithin k)
  -- The integrals of `F k - f` tend to `0`.
  have hint : Tendsto (fun k ↦ ∫ ω, F k ω - f ω ∂m) atTop (𝓝 0) := by
    have := (tendsto_measureReal_noReturnWithin m).sub_const (m.real (noReturn G))
    rw [sub_self] at this
    refine this.congr fun k ↦ ?_
    rw [integral_sub (hF k) hf]
    simp only [F, f, ← Pi.one_def, integral_indicator_one (measurableSet_noReturnWithin k),
      integral_indicator_one measurableSet_noReturn]
  have hD (k : ℕ) : 0 ≤ᵐ[m] fun ω ↦ F k ω - f ω := ae_of_all _ fun ω ↦ by
    simp only [Pi.zero_apply, sub_nonneg, f, F]
    exact Set.indicator_le_indicator_of_subset (noReturn_subset_noReturnWithin k)
      (fun _ ↦ zero_le_one) ω
  have hclose (j : ℕ) := ae_exists_condExp_lt_of_tendsto_integral
    (MeasurableSpace.invariants_le (shift G)) hD hint (Nat.one_div_pos_of_nat (n := j))
  filter_upwards [hm.ae_tendsto_birkhoffAverage_condExp hf,
    ae_all_iff.2 fun k ↦ hm.ae_tendsto_birkhoffAverage_condExp (hF k), ae_all_iff.2 hclose,
    ae_all_iff.2 fun k ↦ condExp_sub (hF k) hf (MeasurableSpace.invariants (shift G))]
    with ω ha hb hc hsub
  refine tendsto_rangeCard_div_of_tendsto ha hb fun ε hε ↦ ?_
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨k, hk⟩ := hc j
  -- `hk` is stated for `fun ω ↦ F k ω - f ω`, which is `F k - f` by definition.
  have hk' : m[F k - f | MeasurableSpace.invariants (shift G)] ω < 1 / (j + 1) := hk
  rw [hsub k, Pi.sub_apply] at hk'
  exact ⟨k, by linarith⟩

/-- **Kesten–Spitzer–Whitman, ergodic form.** For a shift-ergodic probability law of the
increments, `R_n / n` converges almost surely to the probability of never returning. -/
theorem tendsto_rangeCard_div_of_ergodic (m : Measure (ℕ → G)) [IsProbabilityMeasure m]
    (hm : Ergodic (shift G) m) :
    ∀ᵐ ω ∂m, Tendsto (fun n : ℕ ↦ (rangeCard ω n : ℝ) / n) atTop (𝓝 (m.real (noReturn G))) := by
  filter_upwards [tendsto_rangeCard_div m hm.toMeasurePreserving,
    hm.toPreErgodic.condExp_invariants_ae_eq_integral
      ((noReturn G).indicator (1 : (ℕ → G) → ℝ))]
    with ω hlim heq
  simp only [← Pi.one_def] at hlim
  rw [← integral_indicator_one measurableSet_noReturn, ← heq]
  exact hlim

/-- **Kesten–Spitzer–Whitman.** For i.i.d. increments, `R_n / n` converges almost surely to the
probability of never returning. -/
theorem tendsto_rangeCard_div_iid (ν : Measure G) [IsProbabilityMeasure ν] :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν), Tendsto (fun n : ℕ ↦ (rangeCard ω n : ℝ) / n)
      atTop (𝓝 ((Measure.infinitePi fun _ : ℕ ↦ ν) (noReturn G)).toReal) := by
  simpa only [measureReal_def] using
    tendsto_rangeCard_div_of_ergodic _ (Measure.ergodic_shift_infinitePi_const ν)

/-- **Recurrence criterion.** For a shift-ergodic probability law of the increments, the walk
returns to its starting point almost surely exactly when `R_n / n → 0` almost surely. -/
theorem ae_notMem_noReturn_iff_tendsto_rangeCard_div (m : Measure (ℕ → G))
    [IsProbabilityMeasure m] (hm : Ergodic (shift G) m) :
    (∀ᵐ ω ∂m, ω ∉ noReturn G) ↔
      ∀ᵐ ω ∂m, Tendsto (fun n : ℕ ↦ (rangeCard ω n : ℝ) / n) atTop (𝓝 0) := by
  have hlim := tendsto_rangeCard_div_of_ergodic m hm
  rw [← measure_eq_zero_iff_ae_notMem, ← measureReal_eq_zero_iff (measure_ne_top m (noReturn G))]
  refine ⟨fun h ↦ h ▸ hlim, fun h ↦ ?_⟩
  obtain ⟨ω, h1, h0⟩ := (hlim.and h).exists
  exact tendsto_nhds_unique h1 h0

end Cancel

end MeasureTheory.Measure
