/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Data.Fin.Tuple.Rank
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.Data.Fin.Tuple.RelativeRank
import TauCeti.Data.Fin.Tuple.Sort
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.MeasurableSpace.Sort
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi.Cond
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Ranks of an i.i.d. sample with null singletons

The sorting permutation and the sorted tuple have a product joint law. Each permutation
labels a chamber that contributes the same measure to the sorted tuple. The resulting uniform
permutation lists the original indices in increasing order of their observations. For a sample
with distinct entries its inverse gives the zero-based position of each original index in the
sorted sample, and the rank is that position plus one.

For the rank vector `TauCeti.rank` this gives the law of the ranks. For a σ-finite measure with
null singletons, the product measure of the event that the ranks are a given permutation shifted
by one and the sorted sample lies in a set `A` is `(n!)⁻¹` times that of the event that the sorted
sample lies in `A`; for a probability measure this says that the ranks are uniform on the
permutations shifted by one and independent of the sorted sample. Since a permutation is
determined by its relative ranks, the relative ranks of such a sample are then uniform on the `n!`
vectors `r` with `r i ≤ i`. For a symmetric probability law
with null singletons on a linearly ordered additive group, the signs of the observations are
moreover independent fair coin flips, independent of the absolute ranks `TauCeti.absRank`, which are
also uniform on the permutations shifted by one, because flipping the signs of some coordinates
preserves the law of the sample and its absolute ranks.

## Main results

* `TauCeti.map_prod_sort_orderStatistics_pi` — the sorting permutation and the sorted sample are
  independent, with the uniform law on the permutations;
* `MeasureTheory.Measure.measure_rank_eq_perm` — the law of the ranks: for a σ-finite measure
  with null singletons, the event that the ranks are `σ + 1` and the sorted sample lies in a set
  `A` has `(n!)⁻¹` times the mass of the event that the sorted sample lies in `A`;
* `MeasureTheory.Measure.measure_card_filter_Iio_lt_eq` — the law of the relative ranks: for a
  probability law with null singletons, the relative ranks `#{j < i | x i < x j}` of the sample
  take each vector `r` with `r i ≤ i` with probability `(n!)⁻¹`;
* `MeasureTheory.Measure.ae_exists_perm_rank_eq`, `MeasureTheory.Measure.ae_exists_perm_absRank_eq`
  — almost surely the ranks, and the absolute ranks, are a permutation shifted by one;
* `MeasureTheory.Measure.integrable_comp_ranks` — every real function of the rank vector is
  integrable against a finite measure;
* `MeasureTheory.Measure.integral_comp_rank_comp_perm` — relabelling the coordinates does not
  change the law of the rank vector;
* `MeasureTheory.Measure.ae_sum_rank_eq` — almost surely `∑ᵢ g (rank x i) = ∑_{k < n} g (k + 1)`;
* `MeasureTheory.Measure.integral_rank_apply`,
  `MeasureTheory.Measure.sub_one_mul_integral_rank_mul_rank_of_ne`
  — the rank of one observation is uniform on `{1, …, n}`, and the ranks of two distinct
  observations are uniform on the ordered pairs of distinct values;
* `MeasureTheory.Measure.measureReal_pi_forall_ne_lt` — each observation of an i.i.d. sample
  indexed by a finite type is the strict maximum with probability `1 / card ι`;
* `MeasureTheory.Measure.measureReal_pi_forall_ne_gt`,
  `MeasureTheory.Measure.measureReal_pi_forall_mem_and_forall_ne_gt` — the same for the strict
  minimum, and its version for observations restricted to a set `S`, with value
  `μ S ^ card ι / card ι`;
* `MeasureTheory.Measure.measure_absRank_eq_perm` — the absolute ranks of a sample from a
  probability law with null singletons are uniform on the permutations shifted by one;
* `TauCeti.measurableSet_signs_absRank` — the set of vectors with given signs and given absolute
  ranks is measurable;
* `MeasureTheory.Measure.measure_signs_absRank_eq` — for a symmetric probability law with null
  singletons, every sign
  vector and every absolute-rank permutation, shifted by one, together have probability
  `(2ⁿ n!)⁻¹`.

## References

* D. R. Cox and D. V. Hinkley, *Theoretical Statistics*, Chapman and Hall, 1974, Example 2.11.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Lemmas 13.1
  and 13.17.
-/

public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace TauCeti

section SortingPermutation

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
  [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
  {n : ℕ} {P : Measure α} [IsProbabilityMeasure P] [NullSingletonClass P]

/-- Restricting the sample to one sorting permutation gives exactly `1 / n!` of the
sorted law. The scaling applies on every measurable set of sorted tuples. -/
theorem map_orderStatistics_pi_restrict_sort_eq (σ : Equiv.Perm (Fin n)) :
    ((Measure.pi fun _ : Fin n ↦ P).restrict {x | Tuple.sort x = σ}).map
        (fun x i ↦ orderStatistic i x) =
      (n.factorial : ℝ≥0∞)⁻¹ •
        (Measure.pi fun _ : Fin n ↦ P).map (fun x i ↦ orderStatistic i x) := by
  have hinj : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P), Injective x :=
    Probability.ae_injective_pi fun _ ↦ P
  have hsets : {x : Fin n → α | Tuple.sort x = σ} =ᵐ[Measure.pi fun _ : Fin n ↦ P]
      {x | StrictMono (x ∘ σ)} := by
    filter_upwards [hinj] with x hx
    exact (Tuple.strictMono_comp_perm_iff_sort_eq hx σ).symm
  rw [Measure.restrict_congr_set hsets, Probability.map_orderStatistics_pi_restrict_strictMono_comp,
    Probability.map_orderStatistics_pi, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
    ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _), one_smul]

/-- The probability of a specified sorting permutation and a measurable constraint on
the sorted sample is `1 / n!` times the probability of the constraint alone. -/
theorem measureReal_sort_eq_inter_preimage_orderStatistics (σ : Equiv.Perm (Fin n))
    {B : Set (Fin n → α)} (hB : MeasurableSet B) :
    (Measure.pi fun _ : Fin n ↦ P).real
      ({x | Tuple.sort x = σ} ∩ (fun x i ↦ orderStatistic i x) ⁻¹' B) =
    ((n.factorial : ℝ)⁻¹) *
      (Measure.pi fun _ : Fin n ↦ P).real ((fun x i ↦ orderStatistic i x) ⁻¹' B) := by
  have hS := measurable_orderStatistics (α := α) (n := n)
  have h := congrArg (fun μ : Measure (Fin n → α) ↦ μ.real B)
    (map_orderStatistics_pi_restrict_sort_eq (P := P) σ)
  simpa [map_measureReal_apply hS hB, measureReal_restrict_apply (hS hB), inter_comm] using h

variable [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]

/-- The joint law of the sorting permutation and the vector of ordered observations is
the product of the uniform permutation law and the law of the ordered observations. -/
theorem map_prod_sort_orderStatistics_pi :
    (Measure.pi fun _ : Fin n ↦ P).map (fun x ↦ (Tuple.sort x, fun i ↦ orderStatistic i x)) =
      (uniformOn univ).prod
        ((Measure.pi fun _ : Fin n ↦ P).map (fun x i ↦ orderStatistic i x)) := by
  let ρ := Measure.pi fun _ : Fin n ↦ P
  let S : (Fin n → α) → Fin n → α := fun x i ↦ orderStatistic i x
  let J := ρ.map (fun x ↦ (Tuple.sort x, S x))
  let Q : Measure (Equiv.Perm (Fin n) × (Fin n → α)) := (uniformOn univ).prod (ρ.map S)
  have hS : Measurable S := measurable_orderStatistics
  have hJ : Measurable (fun x ↦ (Tuple.sort x, S x)) := Tuple.measurable_sort.prodMk hS
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  -- For a fixed B, the two measures on permutations agree at every singleton.
  have hsections : ((J.restrict (univ ×ˢ B)).map Prod.fst) =
      ((Q.restrict (univ ×ˢ B)).map Prod.fst) := by
    refine Measure.ext_of_singleton fun σ ↦ ?_
    simp only [Measure.map_fst_restrict_prod_apply _ _ _ (measurableSet_singleton σ), inter_univ]
    have hσ : (uniformOn univ : Measure (Equiv.Perm (Fin n))) {σ} =
        (n.factorial : ℝ≥0∞)⁻¹ := by
      simp [uniformOn_univ, Fintype.card_perm]
    have h : ((ρ.restrict {x | Tuple.sort x = σ}).map S) B =
        ((n.factorial : ℝ≥0∞)⁻¹ • ρ.map S) B :=
      congrArg (fun μ : Measure (Fin n → α) ↦ μ B)
        (map_orderStatistics_pi_restrict_sort_eq (P := P) σ)
    rw [Measure.map_apply hS hB, Measure.restrict_apply (hS hB), smul_apply, smul_eq_mul] at h
    simpa only [J, Q, Measure.map_apply hJ ((measurableSet_singleton σ).prod hB),
      mk_preimage_prod, preimage_singleton, Measure.prod_prod, hσ, inter_comm] using h
  simpa only [Measure.map_fst_restrict_prod_apply _ _ _ hA, inter_univ] using
    congrArg (fun μ : Measure (Equiv.Perm (Fin n)) ↦ μ A) hsections

/-- The sorting permutation of an i.i.d. sample from a law with null singletons is uniformly
distributed. -/
theorem map_sort_pi_eq_uniformOn :
    (Measure.pi fun _ : Fin n ↦ P).map Tuple.sort =
      (uniformOn univ : Measure (Equiv.Perm (Fin n))) := by
  have hS := measurable_orderStatistics (α := α) (n := n)
  have h := congrArg (Measure.map Prod.fst) (map_prod_sort_orderStatistics_pi (P := P) (n := n))
  have : IsProbabilityMeasure ((Measure.pi fun _ : Fin n ↦ P).map
      (fun x i ↦ orderStatistic i x)) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance
  simpa [Measure.map_map measurable_fst (Tuple.measurable_sort.prodMk hS), Function.comp_def]
    using h

/-- The sorting permutation is independent of the ordered observations in an i.i.d. sample from
a law with null singletons. -/
theorem indepFun_sort_orderStatistics_pi :
    IndepFun Tuple.sort (fun x i ↦ orderStatistic i x) (Measure.pi fun _ : Fin n ↦ P) := by
  have hS := measurable_orderStatistics (α := α) (n := n)
  rw [indepFun_iff_map_prod_eq_prod_map_map Tuple.measurable_sort.aemeasurable hS.aemeasurable,
    map_sort_pi_eq_uniformOn]
  exact map_prod_sort_orderStatistics_pi

end SortingPermutation

section Rank

section MeasurableEq

variable {α : Type*} [LinearOrder α] [MeasurableSpace α] [MeasurableEq α] {n : ℕ}

/-- Almost every i.i.d. sample from a σ-finite measure with null singletons has a rank vector
that is a permutation shifted by one. -/
theorem _root_.MeasureTheory.Measure.ae_exists_perm_rank_eq (P : Measure α) [SigmaFinite P]
    [NullSingletonClass P] :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P), ∃ σ : Equiv.Perm (Fin n),
      ∀ i, rank x i = (σ i : ℕ) + 1 := by
  filter_upwards [Probability.ae_injective_pi fun _ : Fin n ↦ P] with x hx
  exact ⟨(Tuple.sort x).symm, fun i ↦ rank_eq_sort_symm_add_one x i fun _ h ↦ hx h⟩

end MeasurableEq

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
  [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] {n : ℕ}

/-- **The law of the ranks.** For a σ-finite measure `P` with null singletons, every permutation
`σ` and every set `A` of sorted tuples, the product measure of the event that the ranks of the
sample are `σ + 1` and the sorted sample `x ∘ Tuple.sort x` lies in `A` is `(n!)⁻¹` times the
product measure of the event that the sorted sample lies in `A`. When `P` is a probability
measure, this says that the rank vector of an i.i.d. sample is uniform on the permutations,
shifted by one, and independent of the sorted sample; with `A = univ`, the rank vector takes each
permutation, shifted by one, with probability `(n!)⁻¹`. -/
theorem _root_.MeasureTheory.Measure.measure_rank_eq_perm (P : Measure α) [SigmaFinite P]
    [NullSingletonClass P] (σ : Equiv.Perm (Fin n)) (A : Set (Fin n → α)) :
    (Measure.pi fun _ : Fin n ↦ P)
        {x | (∀ i, rank x i = (σ i : ℕ) + 1) ∧ (fun i ↦ x (Tuple.sort x i)) ∈ A} =
      ((n.factorial : ℝ≥0∞))⁻¹ *
        (Measure.pi fun _ : Fin n ↦ P) {x | (fun i ↦ x (Tuple.sort x i)) ∈ A} := by
  set ρ := Measure.pi fun _ : Fin n ↦ P
  set X : Set (Fin n → α) := {x | (fun i ↦ x (Tuple.sort x i)) ∈ A}
  let C : Equiv.Perm (Fin n) → Set (Fin n → α) := fun τ ↦ {x | StrictMono (x ∘ τ)}
  have hinj : ∀ᵐ x ∂ρ, Injective x := Probability.ae_injective_pi fun _ ↦ P
  -- A coordinate permutation preserves `ρ` and the sorted sample, so `X` has `n!` times the mass
  -- of its intersection with any one chamber.
  have hρ (τ : Equiv.Perm (Fin n)) : MeasurePreserving (fun x : Fin n → α ↦ x ∘ τ) ρ ρ :=
    MeasurableEquiv.coe_arrowCongr'_symm_refl (β := α) τ ▸
      measurePreserving_arrowCongr' (fun _ ↦ P) (fun _ ↦ P) τ.symm (.refl α) fun _ ↦ .id P
  have hXτ (τ : Equiv.Perm (Fin n)) (x : Fin n → α) : x ∘ τ ∈ X ↔ x ∈ X := by
    refine iff_of_eq (congrArg (· ∈ A) (funext fun i ↦ ?_))
    simpa only [orderStatistic_def] using orderStatistic_comp_perm i x τ
  -- The rank event is the cell of the chamber `σ.symm`, up to ties.
  have hset : {x : Fin n → α | (∀ i, rank x i = (σ i : ℕ) + 1) ∧
      (fun i ↦ x (Tuple.sort x i)) ∈ A} =ᵐ[ρ] X ∩ C σ.symm := by
    filter_upwards [hinj] with x hx
    simp only [X, C, mem_ofPred_eq, mem_inter_iff, forall_rank_eq_iff_sort_eq_symm hx,
      Tuple.strictMono_comp_perm_iff_sort_eq hx, and_comm]
  rw [measure_congr hset, Probability.measure_eq_factorial_mul_measure_inter_setOf_strictMono_comp
    hρ hinj hXτ σ.symm, ← mul_assoc,
    ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul]

open scoped Finset in
/-- **The law of the relative ranks.** For an i.i.d. sample from a probability law `P` with null
singletons, the vector of relative ranks `i ↦ #{j < i | x i < x j}` of the sample takes each
vector `r` with `r i ≤ i` for every `i` with probability `(n!)⁻¹`, and other vectors with
probability `0`. -/
theorem _root_.MeasureTheory.Measure.measure_card_filter_Iio_lt_eq (P : Measure α)
    [IsProbabilityMeasure P] [NullSingletonClass P] (r : Fin n → ℕ) :
    (Measure.pi fun _ : Fin n ↦ P) {y | ∀ i, #{j ∈ Finset.Iio i | y i < y j} = r i} =
      if ∀ i, r i ≤ i then ((n.factorial : ℝ≥0∞))⁻¹ else 0 := by
  classical
  set ρ := Measure.pi fun _ : Fin n ↦ P
  -- The relative ranks of a sample whose ranks are `σ + 1` are those of `σ`.
  let C : Equiv.Perm (Fin n) → Set (Fin n → α) := fun σ ↦ {y | ∀ i, rank y i = (σ i : ℕ) + 1}
  have hC (σ : Equiv.Perm (Fin n)) {y : Fin n → α} (hy : y ∈ C σ) (i j : Fin n) :
      y i < y j ↔ σ i < σ j := by
    rw [← rank_lt_rank_iff, hy i, hy j, add_lt_add_iff_right, Fin.val_fin_lt]
  have hCdisj : Pairwise (Function.onFun Disjoint C) := fun σ τ hστ ↦
    Set.disjoint_left.2 fun y hσ hτ ↦ hστ (Equiv.ext fun i ↦ Fin.ext (by
      have := (hσ i).symm.trans (hτ i)
      omega))
  have hCmeas (σ : Equiv.Perm (Fin n)) : MeasurableSet (C σ) := by
    simp only [C, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurable_rank i (measurableSet_singleton _)
  have hCμ (σ : Equiv.Perm (Fin n)) : ρ (C σ) = ((n.factorial : ℝ≥0∞))⁻¹ := by
    simpa [C, ρ] using P.measure_rank_eq_perm σ Set.univ
  -- Almost every sample lies in exactly one `C σ`.
  have hset : {y : Fin n → α | ∀ i, #{j ∈ Finset.Iio i | y i < y j} = r i} =ᵐ[ρ]
      ⋃ σ ∈ ({σ | ∀ i, #{j ∈ Finset.Iio i | σ i < σ j} = r i} :
        Finset (Equiv.Perm (Fin n))), C σ := by
    refine Filter.Eventually.set_eq ?_
    filter_upwards [P.ae_exists_perm_rank_eq (n := n)] with y ⟨σ, hσ⟩
    have hyσ : y ∈ C σ := hσ
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    constructor
    · intro hy
      exact ⟨σ, fun i ↦ by simpa only [hC σ hyσ] using hy i, hyσ⟩
    · rintro ⟨τ, hτ, hyτ⟩ i
      simpa only [hC τ hyτ] using hτ i
  rw [measure_congr hset, measure_biUnion_finset (fun σ _ τ _ h ↦ hCdisj h)
    (fun σ _ ↦ hCmeas σ)]
  simp only [hCμ, Finset.sum_const, nsmul_eq_mul]
  split_ifs with hr
  · obtain ⟨σ, hσ, huniq⟩ := existsUnique_perm_card_filter_Iio_lt_eq hr
    rw [Finset.card_eq_one.2 ⟨σ, by ext τ; simpa using ⟨huniq τ, fun h ↦ h ▸ hσ⟩⟩, Nat.cast_one,
      one_mul]
  · push Not at hr
    obtain ⟨i, hi⟩ := hr
    have hempty : ({σ | ∀ i, #{j ∈ Finset.Iio i | σ i < σ j} = r i} :
        Finset (Equiv.Perm (Fin n))) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun σ _ hσ ↦ hi.not_ge ?_
      rw [← hσ i]
      exact card_filter_Iio_lt_le σ i
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]

/-- A real function of the rank vector of a tuple is integrable against every finite measure,
since it takes finitely many values. -/
theorem _root_.MeasureTheory.Measure.integrable_comp_ranks {ι : Type*} [Fintype ι]
    (μ : Measure (ι → α)) [IsFiniteMeasure μ] (g : (ι → ℕ) → ℝ) :
    Integrable (fun x ↦ g (rank x)) μ := by
  classical
  refine Integrable.of_bound
    ((measurable_of_countable g).comp measurable_ranks).aestronglyMeasurable
    (∑ s ∈ Fintype.piFinset fun _ : ι ↦ Finset.range (Fintype.card ι + 1), ‖g s‖)
    (ae_of_all _ fun x ↦ ?_)
  exact Finset.single_le_sum (f := fun s ↦ ‖g s‖) (fun _ _ ↦ norm_nonneg _)
    (Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (rank_le_card x i)))

omit [TopologicalSpace α] [OrderClosedTopology α] [SecondCountableTopology α]
  [OpensMeasurableSpace α] in
/-- Relabelling the coordinates of an i.i.d. sample does not change the law of its rank vector:
for every permutation `τ` and every real function `g` of the rank vector,
`∫ g (rank x ∘ τ) = ∫ g (rank x)`. -/
theorem _root_.MeasureTheory.Measure.integral_comp_rank_comp_perm (P : Measure α) [SigmaFinite P]
    (τ : Equiv.Perm (Fin n)) (g : (Fin n → ℕ) → ℝ) :
    ∫ x, g (fun i ↦ rank x (τ i)) ∂(Measure.pi fun _ : Fin n ↦ P) =
      ∫ x, g (rank x) ∂(Measure.pi fun _ : Fin n ↦ P) := by
  rw [← (measurePreserving_arrowCongr' (fun _ : Fin n ↦ P) (fun _ ↦ P) τ.symm (.refl α)
    fun _ ↦ .id P).integral_comp' fun y ↦ g (rank y), MeasurableEquiv.coe_arrowCongr'_symm_refl]
  exact integral_congr_ae (ae_of_all _ fun x ↦
    congrArg g (funext fun i ↦ (rank_comp_equiv x τ i).symm))

/-- For an i.i.d. sample of size `n` from a σ-finite measure with null singletons, almost surely
the ranks run through `1, …, n`, so `∑ᵢ g (rank x i) = ∑_{k < n} g (k + 1)` for every `g`. -/
theorem _root_.MeasureTheory.Measure.ae_sum_rank_eq {M : Type*} [AddCommMonoid M] (P : Measure α)
    [SigmaFinite P] [NullSingletonClass P] (g : ℕ → M) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P), ∑ i, g (rank x i) = ∑ k ∈ Finset.range n, g (k + 1) := by
  filter_upwards [P.ae_exists_perm_rank_eq (n := n)] with x ⟨σ, hσ⟩
  simp only [hσ]
  rw [Equiv.sum_comp σ fun k : Fin n ↦ g ((k : ℕ) + 1)]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ g (k + 1)) n

/-- **The rank of one observation is uniform.** For an i.i.d. sample of size `n` from a
probability law with null singletons, the rank of each observation is uniform on `{1, …, n}`:
`∫ g (rank x i) = n⁻¹ ∑_{k < n} g (k + 1)` for every real function `g`. -/
theorem _root_.MeasureTheory.Measure.integral_rank_apply (P : Measure α) [IsProbabilityMeasure P]
    [NullSingletonClass P] (g : ℕ → ℝ) (i : Fin n) :
    ∫ x, g (rank x i) ∂(Measure.pi fun _ : Fin n ↦ P) =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (k + 1) := by
  set ρ := Measure.pi fun _ : Fin n ↦ P
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos i).ne'
  -- Each rank has the same law, by the coordinate swap of `i` and `j`.
  have hsym (j : Fin n) : ∫ x, g (rank x j) ∂ρ = ∫ x, g (rank x i) ∂ρ := by
    simpa [Equiv.swap_apply_left] using
      P.integral_comp_rank_comp_perm (Equiv.swap i j) fun s ↦ g (s i)
  -- The ranks are almost surely a permutation of `1, …, n`, so their sum is deterministic.
  have hsum : ∫ x, ∑ j, g (rank x j) ∂ρ = ∑ k ∈ Finset.range n, g (k + 1) := by
    rw [integral_congr_ae (P.ae_sum_rank_eq g), integral_const, probReal_univ, one_smul]
  rw [integral_finsetSum _ fun j _ ↦ ρ.integrable_comp_ranks fun s ↦ g (s j)] at hsum
  simp only [hsym, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [← hsum]
  field_simp

/-- **Each observation is the strict maximum with equal probability.** For an i.i.d. sample
indexed by a finite type `ι` from a probability law with null singletons, observation `k` exceeds
every other observation with probability `1 / card ι`. -/
theorem _root_.MeasureTheory.Measure.measureReal_pi_forall_ne_lt {ι : Type*} [Fintype ι]
    (P : Measure α) [IsProbabilityMeasure P] [NullSingletonClass P] (k : ι) :
    (Measure.pi fun _ : ι ↦ P).real {y | ∀ i ≠ k, y i < y k} = (Fintype.card ι : ℝ)⁻¹ := by
  classical
  set n := Fintype.card ι with hn
  set S := {y : ι → α | ∀ i ≠ k, y i < y k}
  have hS : MeasurableSet S := by
    simp only [S, ofPred_forall]
    exact .iInter fun i ↦ .iInter fun _ ↦ measurableSet_lt (by fun_prop) (by fun_prop)
  -- Almost surely the observations are distinct, so `k` is the strict maximum exactly when its
  -- rank is `n`.
  have hrank : ∀ᵐ y ∂Measure.pi fun _ : ι ↦ P,
      S.indicator 1 y = if rank y k = n then (1 : ℝ) else 0 := by
    filter_upwards [Probability.ae_injective_pi fun _ : ι ↦ P] with y hy
    have : rank y k = n ↔ y ∈ S := by
      rw [rank_def, hn, ← Finset.card_univ]
      simp only [Finset.card_filter_eq_iff, Finset.mem_univ, true_imp_iff, S, mem_ofPred_eq]
      refine ⟨fun h i hi ↦ (h i).lt_of_ne (hy.ne hi), fun h i ↦ ?_⟩
      rcases eq_or_ne i k with rfl | hi
      exacts [le_rfl, (h i hi).le]
    simp [this, indicator_apply]
  -- Relabelling the coordinates by `Fin n`, the rank of `k` is uniform on `{1, …, n}`.
  set σ := Fintype.equivFin ι
  rw [← integral_indicator_one hS, integral_congr_ae hrank,
    ← (measurePreserving_arrowCongr' (fun _ : Fin n ↦ P) (fun _ : ι ↦ P) σ.symm (.refl α)
      fun _ ↦ .id P).integral_comp' fun y ↦ if rank y k = n then (1 : ℝ) else 0,
    MeasurableEquiv.coe_arrowCongr'_symm_refl]
  simp only [rank_comp_equiv]
  rw [P.integral_rank_apply (fun r ↦ if r = n then 1 else 0) (σ k)]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (Fin.pos (σ k)).ne'
  simp [hn, hm]

/-- **Each observation is the strict minimum with equal probability.** For an i.i.d. sample
indexed by a finite type `ι` from a probability law with null singletons, observation `k` is
smaller than every other observation with probability `1 / card ι`. -/
theorem _root_.MeasureTheory.Measure.measureReal_pi_forall_ne_gt {ι : Type*} [Fintype ι]
    (P : Measure α) [IsProbabilityMeasure P] [NullSingletonClass P] (k : ι) :
    (Measure.pi fun _ : ι ↦ P).real {y | ∀ i ≠ k, y k < y i} = (Fintype.card ι : ℝ)⁻¹ := by
  -- Transport the sample along `OrderDual.toDual`, which turns the minimum into a maximum. This
  -- map is measurable because `αᵒᵈ` carries the σ-algebra of `α`.
  have hd : Measurable (OrderDual.toDual : α → αᵒᵈ) := measurable_id
  have : NullSingletonClass (P.map OrderDual.toDual) :=
    Measure.nullSingletonClass_map_of_injective hd.aemeasurable OrderDual.toDual.injective
  have hS : MeasurableSet {y : ι → αᵒᵈ | ∀ i ≠ k, y i < y k} := by
    simp only [ofPred_forall]
    exact .iInter fun i ↦ .iInter fun _ ↦ measurableSet_lt (by fun_prop) (by fun_prop)
  rw [← (P.map OrderDual.toDual).measureReal_pi_forall_ne_lt k,
    ← (measurePreserving_pi _ _ fun _ : ι ↦ hd.measurePreserving P).measureReal_preimage
      hS.nullMeasurableSet]
  simp only [preimage_ofPred_eq, OrderDual.toDual_lt_toDual]

/-- **The strict minimum of observations restricted to a set.** Let `S` be a measurable set of
finite measure on which `μ` has null singletons. Under the product of copies of `μ` indexed by a
finite type `ι`, the event that all observations lie in `S` and observation `k` is
smaller than every other one has measure `μ S ^ card ι / card ι`. -/
theorem _root_.MeasureTheory.Measure.measureReal_pi_forall_mem_and_forall_ne_gt {ι : Type*}
    [Fintype ι] (μ : Measure α) {S : Set α} [NullSingletonClass (μ.restrict S)]
    (hSm : MeasurableSet S) (hS : μ S ≠ ∞) (k : ι) :
    (Measure.pi fun _ : ι ↦ μ).real {y | (∀ i, y i ∈ S) ∧ ∀ i ≠ k, y k < y i} =
      μ.real S ^ Fintype.card ι / Fintype.card ι := by
  have hsub : {y : ι → α | (∀ i, y i ∈ S) ∧ ∀ i ≠ k, y k < y i} ⊆ univ.pi fun _ ↦ S :=
    fun y hy i _ ↦ hy.1 i
  have hcard : Fintype.card ι ≠ 0 := (Fintype.card_pos_iff.2 ⟨k⟩).ne'
  rw [measureReal_def, ← Measure.restrict_eq_self _ hsub,
    Measure.restrict_pi_pi_of_measurableSet _ fun _ ↦ hSm,
    Measure.pi_restrict_eq_pow_smul_pi_cond μ S hS, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ← measureReal_def, ← measureReal_def]
  rcases eq_or_ne (μ S) 0 with h0 | h0
  · simp [measureReal_def, h0, hcard]
  have := cond_isProbabilityMeasure_of_finite h0 hS
  -- Under the conditional law every observation lies in `S`, so only the minimum matters.
  have hmem : ∀ᵐ y ∂Measure.pi fun _ : ι ↦ μ[|S], ∀ i, y i ∈ S :=
    Measure.ae_pi_of_ae fun _ ↦ ae_cond_mem hSm
  rw [div_eq_mul_inv, ← Measure.measureReal_pi_forall_ne_gt (μ[|S]) k]
  congr 1
  refine measureReal_congr ?_
  filter_upwards [hmem] with y hy
  exact and_iff_right hy

/-- **The ranks of two observations are uniform on the distinct pairs.** For an i.i.d. sample of
size `n` from a probability law with null singletons and two distinct indices `i ≠ j`,
`(n - 1) ∫ f (rank x i) g (rank x j)` is
`n⁻¹ ((∑ₖ f (k + 1)) (∑ₖ g (k + 1)) - ∑ₖ f (k + 1) g (k + 1))`, with the sums over `k < n`. -/
theorem _root_.MeasureTheory.Measure.sub_one_mul_integral_rank_mul_rank_of_ne (P : Measure α)
    [IsProbabilityMeasure P] [NullSingletonClass P] (f g : ℕ → ℝ) {i j : Fin n} (hij : i ≠ j) :
    ((n : ℝ) - 1) * ∫ x, f (rank x i) * g (rank x j) ∂(Measure.pi fun _ : Fin n ↦ P) =
      (n : ℝ)⁻¹ * ((∑ k ∈ Finset.range n, f (k + 1)) * (∑ k ∈ Finset.range n, g (k + 1)) -
        ∑ k ∈ Finset.range n, f (k + 1) * g (k + 1)) := by
  set ρ := Measure.pi fun _ : Fin n ↦ P
  set M := ∫ x, f (rank x i) * g (rank x j) ∂ρ
  have hint (l : Fin n) : Integrable (fun x ↦ f (rank x i) * g (rank x l)) ρ :=
    ρ.integrable_comp_ranks fun s ↦ f (s i) * g (s l)
  -- For `l ≠ i`, the swap of `j` and `l` fixes `i`, so every off-diagonal pair has the law of
  -- `(i, j)`.
  have hsym (l : Fin n) (hl : l ≠ i) : ∫ x, f (rank x i) * g (rank x l) ∂ρ = M := by
    simpa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hij hl.symm] using
      P.integral_comp_rank_comp_perm (Equiv.swap j l) fun s ↦ f (s i) * g (s j)
  -- Summing over `l`, the ranks `rank x l` run through `1, …, n` almost surely.
  have hsum : ∑ l, ∫ x, f (rank x i) * g (rank x l) ∂ρ =
      (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, f (k + 1)) * ∑ k ∈ Finset.range n, g (k + 1) := by
    rw [← integral_finsetSum _ fun l _ ↦ hint l]
    rw [integral_congr_ae (g := fun x ↦ f (rank x i) * ∑ k ∈ Finset.range n, g (k + 1)),
      integral_mul_const, P.integral_rank_apply f i]
    filter_upwards [P.ae_sum_rank_eq g] with x hx
    rw [← Finset.mul_sum, hx]
  have hdiag : ∫ x, f (rank x i) * g (rank x i) ∂ρ =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (k + 1) * g (k + 1) :=
    P.integral_rank_apply (fun k ↦ f k * g k) i
  have hcard : ((Finset.univ.erase i).card : ℝ) = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_pred (Fin.pos i)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag,
    Finset.sum_congr rfl fun l hl ↦ hsym l (Finset.ne_of_mem_erase hl), Finset.sum_const,
    nsmul_eq_mul, hcard] at hsum
  linear_combination hsum

end Rank

section AbsRank

variable {α : Type*} [AddGroup α] [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
  [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] [MeasurableNeg α]
  {n : ℕ}

/-- Almost every i.i.d. sample from a σ-finite measure with null singletons has a vector of
absolute ranks that is a permutation shifted by one. -/
theorem _root_.MeasureTheory.Measure.ae_exists_perm_absRank_eq (P : Measure α)
    [SigmaFinite P] [NullSingletonClass P] :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P), ∃ σ : Equiv.Perm (Fin n),
      ∀ i, absRank x i = (σ i : ℕ) + 1 := by
  have : NullSingletonClass P.toFinite :=
    .of_absolutelyContinuous (toFinite_absolutelyContinuous P)
  have := P.toFinite.nullSingletonClass_map_abs
  have h : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P.toFinite), ∃ σ : Equiv.Perm (Fin n),
      ∀ i, absRank x i = (σ i : ℕ) + 1 := by
    filter_upwards [P.toFinite.measurePreserving_pi_abs.quasiMeasurePreserving.ae
      (P.toFinite.map fun t ↦ |t|).ae_exists_perm_rank_eq] with x hx
    simpa only [absRank_eq_rank] using hx
  exact h.filter_mono
    (Measure.AbsolutelyContinuous.pi fun _ ↦ absolutelyContinuous_toFinite P).ae_le

/-- Under a probability measure with null singletons the vector of absolute ranks of an i.i.d.
sample takes each permutation, shifted by one, with probability `(n!)⁻¹`. -/
theorem _root_.MeasureTheory.Measure.measure_absRank_eq_perm (P : Measure α)
    [IsProbabilityMeasure P] [NullSingletonClass P] (σ : Equiv.Perm (Fin n)) :
    (Measure.pi fun _ : Fin n ↦ P) {x | ∀ i, absRank x i = (σ i : ℕ) + 1} =
      ((n.factorial : ℝ≥0∞))⁻¹ := by
  have := P.nullSingletonClass_map_abs
  have : IsProbabilityMeasure (P.map fun t ↦ |t|) :=
    (Measure.isProbabilityMeasure_map_iff measurable_abs_of_measurableNeg.aemeasurable).2
      inferInstance
  have h := (P.map fun t ↦ |t|).measure_rank_eq_perm σ univ
  simp only [mem_univ, and_true, ofPred_true, measure_univ, mul_one] at h
  have hmeas : MeasurableSet {y : Fin n → α | ∀ i, rank y i = (σ i : ℕ) + 1} :=
    measurableSet_setOfPred.2 (Measurable.forall fun i ↦ (measurable_rank i).eq measurable_const)
  rw [← h, ← P.measurePreserving_pi_abs.measure_preimage hmeas.nullMeasurableSet]
  simp only [preimage, absRank_eq_rank, mem_ofPred_eq]

end AbsRank

section SignedRank

variable {α : Type*} [AddGroup α] [LinearOrder α] [AddLeftStrictMono α] [TopologicalSpace α]
  [OrderClosedTopology α] [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [MeasurableNeg α] {n : ℕ}

omit [AddLeftStrictMono α] in
/-- The set of vectors `x` with signs `b` (`0 < x i` exactly when `b i`) and absolute ranks
`σ + 1` is measurable. -/
theorem measurableSet_signs_absRank (b : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    MeasurableSet
      {x : Fin n → α | (∀ i, decide (0 < x i) = b i) ∧ ∀ i, absRank x i = (σ i : ℕ) + 1} := by
  refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.forall fun i ↦ ?_))
  · simpa only [funext_iff] using
      (measurable_pi_decide_pos (α := α) (ι := Fin n)).eq measurable_const
  · exact (measurable_absRank i).eq measurable_const

/-- Under a negation-invariant product measure with null singletons, the event that an i.i.d.
sample has signs `b` and absolute ranks `σ + 1` has the same product-measure mass for every sign
vector `b`. -/
private theorem _root_.MeasureTheory.Measure.measure_signs_absRank_eq_measure_signs_absRank
    (P : Measure α) [SigmaFinite P] [NullSingletonClass P] (hsymm : P.map Neg.neg = P)
    (σ : Equiv.Perm (Fin n)) (b b' : Fin n → Bool) :
    (Measure.pi fun _ : Fin n ↦ P)
        {x | (∀ i, decide (0 < x i) = b' i) ∧ ∀ i, absRank x i = (σ i : ℕ) + 1} =
      (Measure.pi fun _ : Fin n ↦ P)
        {x | (∀ i, decide (0 < x i) = b i) ∧ ∀ i, absRank x i = (σ i : ℕ) + 1} := by
  -- Flipping the sign of the coordinates where `b` and `b'` differ preserves the law of the
  -- sample and the absolute ranks, and off the null set where a coordinate vanishes it turns
  -- the signs `b` into the signs `b'`.
  have : P.IsNegInvariant := ⟨hsymm⟩
  let g : Fin n → α → α := fun i ↦ if b i = b' i then id else Neg.neg
  have hf : MeasurePreserving (fun x i ↦ g i (x i)) (Measure.pi fun _ ↦ P)
      (Measure.pi fun _ ↦ P) :=
    measurePreserving_pi _ _ fun i ↦ by
      simp only [g]
      split_ifs
      exacts [MeasurePreserving.id P, Measure.measurePreserving_neg P]
  rw [← hf.measure_preimage (measurableSet_signs_absRank b σ).nullMeasurableSet]
  refine measure_congr ?_
  filter_upwards [ae_all_iff.2 fun i ↦ Measure.ae_eval_ne (fun _ ↦ P) i 0] with x hx
  have habs : absRank (fun i ↦ g i (x i)) = absRank x := absRank_congr fun j ↦ by
    simp only [g]
    split_ifs <;> simp
  simp only [mem_preimage, mem_ofPred_eq, habs]
  refine and_congr_left' (forall_congr' fun i ↦ ?_)
  simp only [g]
  rcases (hx i).lt_or_gt with h | h <;> by_cases hb : b i = b' i <;>
    simp [hb, h, h.not_gt, Bool.eq_not_iff, ne_comm]

/-- **Signed ranks.** Under a negation-invariant probability measure with null singletons the
signs `1_{0 < x i}` of an i.i.d. sample are independent fair Bernoulli variables, independent of
the vector of absolute ranks, which takes each permutation, shifted by one, with probability
`(n!)⁻¹`: every sign vector `b` and permutation `σ` together have probability `(2ⁿ n!)⁻¹`. -/
theorem _root_.MeasureTheory.Measure.measure_signs_absRank_eq (P : Measure α)
    [IsProbabilityMeasure P] [NullSingletonClass P] (hsymm : P.map Neg.neg = P) (b : Fin n → Bool)
    (σ : Equiv.Perm (Fin n)) :
    (Measure.pi fun _ : Fin n ↦ P)
        {x | (∀ i, decide (0 < x i) = b i) ∧ ∀ i, absRank x i = (σ i : ℕ) + 1} =
      ((2 ^ n * n.factorial : ℕ) : ℝ≥0∞)⁻¹ := by
  set μ := Measure.pi fun _ : Fin n ↦ P
  let E : (Fin n → Bool) → Set (Fin n → α) := fun b ↦
    {x | (∀ i, decide (0 < x i) = b i) ∧ ∀ i, absRank x i = (σ i : ℕ) + 1}
  -- The sign label cuts the absolute-rank event into the events `E b'`.
  have hcell (b' : Fin n → Bool) : {x : Fin n → α | ∀ i, absRank x i = (σ i : ℕ) + 1} ∩
      (fun x i ↦ decide (0 < x i)) ⁻¹' {b'} = E b' := by
    ext x
    simp only [E, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, funext_iff,
      and_comm]
  have hsum := tsum_measure_inter_preimage_singleton (μ := μ)
    (measurable_pi_decide_pos (α := α) (ι := Fin n))
    {x : Fin n → α | ∀ i, absRank x i = (σ i : ℕ) + 1}
  simp only [hcell] at hsum
  -- Each of the `2 ^ n` cells has the same mass, and they add up to `(n!)⁻¹`.
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have hmass : ((n.factorial : ℕ) : ℝ≥0∞)⁻¹ = 2 ^ n * μ (E b) := by
    rw [← P.measure_absRank_eq_perm σ, ← hsum, tsum_fintype,
      Finset.sum_congr rfl fun b' _ ↦ P.measure_signs_absRank_eq_measure_signs_absRank hsymm σ b b']
    simp [hcard, nsmul_eq_mul, μ, E]
  push_cast
  rw [ENNReal.mul_inv (by simp) (by simp), hmass]
  exact (ENNReal.inv_mul_cancel_left (by simp) (by simp)).symm

end SignedRank

end TauCeti
