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
import TauCeti.Data.Fin.Tuple.Sort
import TauCeti.MeasureTheory.MeasurableSpace.Sort
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.MeasureTheory.MeasurableSpace.StrictMono
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Ranks of an atomless i.i.d. sample

The sorting permutation and the sorted tuple have a product joint law. Each permutation
labels a chamber that contributes the same measure to the sorted tuple. The resulting uniform
permutation lists the original indices in increasing order of their observations. For a sample
with distinct entries its inverse gives the zero-based position of each original index in the
sorted sample, and the rank is that position plus one.

For the rank vector `TauCeti.rank` this is the law of the ranks: the ranks are uniform on the
permutations shifted by one, and independent of the sorted sample. For a symmetric atomless law
on a linearly ordered additive group, the signs of the observations are moreover independent fair
coin flips, independent of the absolute ranks `TauCeti.absRank`, which are also uniform on the
permutations shifted by one, because flipping the signs of some coordinates preserves the law of
the sample and its absolute ranks.

## Main results

* `TauCeti.map_prod_sort_orderStatistics_pi` — the sorting permutation and the sorted sample are
  independent, with the uniform law on the permutations;
* `MeasureTheory.Measure.measure_rank_eq_perm` — the law of the ranks: for a finite measure with
  null singletons, the event that the ranks are `σ + 1` and the sorted sample lies in a set `A`
  has `(n!)⁻¹` times the mass of the event that the sorted sample lies in `A`;
* `MeasureTheory.Measure.ae_exists_perm_rank_eq`, `MeasureTheory.Measure.ae_exists_perm_absRank_eq`
  — almost surely the ranks, and the absolute ranks, are a permutation shifted by one;
* `MeasureTheory.Measure.measure_absRank_eq_perm` — the absolute ranks of an atomless sample are
  uniform on the permutations shifted by one;
* `MeasureTheory.Measure.measure_signs_absRank_eq` — for a symmetric atomless law, every sign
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

/-- The sorting permutation of an atomless i.i.d. sample is uniformly distributed. -/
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

/-- The sorting permutation is independent of the ordered observations in an atomless
i.i.d. sample. -/
theorem indepFun_sort_orderStatistics_pi :
    IndepFun Tuple.sort (fun x i ↦ orderStatistic i x) (Measure.pi fun _ : Fin n ↦ P) := by
  have hS := measurable_orderStatistics (α := α) (n := n)
  rw [indepFun_iff_map_prod_eq_prod_map_map Tuple.measurable_sort.aemeasurable hS.aemeasurable,
    map_sort_pi_eq_uniformOn]
  exact map_prod_sort_orderStatistics_pi

end SortingPermutation

section Rank

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
  [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] {n : ℕ}

/-- An i.i.d. sample from a finite measure with null singletons has distinct entries almost
everywhere: the measure is a multiple of a probability measure with null singletons. -/
private theorem ae_injective_pi_of_isFiniteMeasure (P : Measure α) [IsFiniteMeasure P]
    [NullSingletonClass P] : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P), Injective x := by
  rcases eq_or_ne P 0 with rfl | hP
  · rcases n with _ | n
    · exact ae_of_all _ fun x ↦ injective_of_subsingleton x
    · have h0 : Measure.pi (fun _ : Fin (n + 1) ↦ (0 : Measure α)) = 0 := by
        rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
        simp
      simp [h0]
  have : NeZero P := ⟨hP⟩
  have hc : ((P univ).toNNReal : ℝ≥0∞) = P univ := ENNReal.coe_toNNReal (measure_ne_top _ _)
  have hPQ : P = (P univ).toNNReal • ((P univ)⁻¹ • P) := by
    ext s
    rw [Measure.coe_nnreal_smul_apply, hc, smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (NeZero.ne _) (measure_ne_top _ _), one_mul]
  rw [hPQ, Measure.pi_smul]
  exact Measure.ae_smul_measure (Probability.ae_injective_pi _) _

variable (P : Measure α) [IsFiniteMeasure P] [NullSingletonClass P]

/-- **The law of the ranks.** Under a finite measure with null singletons the rank vector of an
i.i.d. sample is uniform on the permutations, shifted by one, and independent of the sorted
sample `x ∘ Tuple.sort x`: for every permutation `σ` and every set `A` of sorted tuples, the
event that the ranks are `σ + 1` and the sorted sample lies in `A` has `(n!)⁻¹` times the mass
of the event that the sorted sample lies in `A`. With `A = univ` and a probability measure the
rank vector takes each permutation, shifted by one, with probability `(n!)⁻¹`. -/
theorem _root_.MeasureTheory.Measure.measure_rank_eq_perm (σ : Equiv.Perm (Fin n))
    (A : Set (Fin n → α)) :
    (Measure.pi fun _ : Fin n ↦ P)
        {x | (∀ i, rank x i = (σ i : ℕ) + 1) ∧ (fun i ↦ x (Tuple.sort x i)) ∈ A} =
      ((n.factorial : ℝ≥0∞))⁻¹ *
        (Measure.pi fun _ : Fin n ↦ P) {x | (fun i ↦ x (Tuple.sort x i)) ∈ A} := by
  set ρ := Measure.pi fun _ : Fin n ↦ P
  set X : Set (Fin n → α) := {x | (fun i ↦ x (Tuple.sort x i)) ∈ A}
  -- The strict chambers, labelled by permutations, are measurable and disjoint, and they cover
  -- almost every sample.
  let C : Equiv.Perm (Fin n) → Set (Fin n → α) := fun τ ↦ {x | StrictMono (x ∘ τ)}
  have hC (τ : Equiv.Perm (Fin n)) : MeasurableSet (C τ) :=
    measurableSet_setOf_strictMono.preimage (Measurable.of_eval fun i ↦ measurable_pi_apply (τ i))
  have hdis : Pairwise (Disjoint on C) := fun τ τ' hττ' ↦ disjoint_left.2 fun x hx hx' ↦ hττ' <|
    have hinj : Injective x := hx.injective.of_comp_right τ.surjective
    ((Tuple.strictMono_comp_perm_iff_sort_eq hinj τ).1 hx).symm.trans
      ((Tuple.strictMono_comp_perm_iff_sort_eq hinj τ').1 hx')
  have hinj := ae_injective_pi_of_isFiniteMeasure P (n := n)
  have hcover : ∀ᵐ x ∂ρ, x ∈ ⋃ τ, C τ := by
    filter_upwards [hinj] with x hx
    exact mem_iUnion.2 ⟨Tuple.sort x, Tuple.strictMono_comp_sort hx⟩
  -- A coordinate permutation preserves `ρ` and the sorted sample, and moves the chambers, so
  -- every chamber meets `X` in the same mass.
  have hcell (τ : Equiv.Perm (Fin n)) : ρ (X ∩ C τ) = ρ (X ∩ C 1) := by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ α) τ.symm
    have he (x : Fin n → α) : e x = x ∘ τ := by
      funext i
      simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    have hpre : e ⁻¹' (X ∩ C 1) = X ∩ C τ := by
      ext x
      simp only [mem_preimage, he, X, C, mem_inter_iff, mem_ofPred_eq, Equiv.Perm.coe_one,
        comp_id]
      refine and_congr_left' (iff_of_eq (congrArg (· ∈ A) (funext fun i ↦ ?_)))
      simpa only [orderStatistic_def] using orderStatistic_comp_perm i x τ
    rw [← hpre, (measurePreserving_piCongrLeft (fun _ : Fin n ↦ P) τ.symm).measure_preimage_equiv]
  -- Splitting `X` along the chambers gives `n!` copies of one chamber.
  have hsplit : ρ X = n.factorial * ρ (X ∩ C 1) := by
    calc ρ X = ρ (X ∩ ⋃ τ, C τ) := measure_congr <| by
            filter_upwards [hcover] with x hx
            simp [hx]
      _ = ∑ τ, ρ (X ∩ C τ) := by
          rw [← Measure.restrict_apply' (.iUnion hC), Measure.restrict_iUnion hdis hC,
            Measure.sum_apply_of_countable, tsum_fintype]
          exact Finset.sum_congr rfl fun τ _ ↦ Measure.restrict_apply' (hC τ)
      _ = n.factorial * ρ (X ∩ C 1) := by
          simp only [hcell, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
            Fintype.card_fin, nsmul_eq_mul]
  -- The rank event is the cell of the chamber `σ.symm`, up to ties.
  have hset : {x : Fin n → α | (∀ i, rank x i = (σ i : ℕ) + 1) ∧
      (fun i ↦ x (Tuple.sort x i)) ∈ A} =ᵐ[ρ] X ∩ C σ.symm := by
    filter_upwards [hinj] with x hx
    simp only [X, C, mem_ofPred_eq, mem_inter_iff, forall_rank_eq_iff_sort_eq_symm hx,
      Tuple.strictMono_comp_perm_iff_sort_eq hx, and_comm]
  rw [measure_congr hset, hsplit, hcell, ← mul_assoc,
    ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul]

/-- Almost every i.i.d. sample from a finite measure with null singletons has a rank vector that
is a permutation shifted by one. -/
theorem _root_.MeasureTheory.Measure.ae_exists_perm_rank_eq :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P), ∃ σ : Equiv.Perm (Fin n),
      ∀ i, rank x i = (σ i : ℕ) + 1 := by
  filter_upwards [ae_injective_pi_of_isFiniteMeasure P] with x hx
  exact ⟨(Tuple.sort x).symm, fun i ↦ rank_eq_sort_symm_add_one x i fun _ h ↦ hx h⟩

end Rank

section AbsRank

variable {α : Type*} [AddGroup α] [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
  [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] [MeasurableNeg α]
  {n : ℕ}

/-- The absolute value is measurable. -/
private theorem measurable_abs' : Measurable fun t : α ↦ |t| := by
  have h : Measurable fun t : α ↦ max t (-t) := measurable_id.max measurable_neg
  simpa only [abs_eq_max_neg] using h

/-- The law of `|X|` has null singletons when that of `X` has: the fibre of `t` under `|·|` is
contained in `{t, -t}`. -/
private theorem nullSingletonClass_map_abs (P : Measure α) [NullSingletonClass P] :
    NullSingletonClass (P.map fun t ↦ |t|) :=
  Measure.nullSingletonClass_map_of_countable_preimage measurable_abs'.aemeasurable fun t ↦
    ((toFinite {t, -t}).subset fun s hs ↦ by
      simp only [mem_preimage, mem_singleton_iff, abs_eq_max_neg] at hs
      simp only [mem_insert_iff, mem_singleton_iff]
      rcases max_choice s (-s) with h | h <;> rw [h] at hs
      exacts [.inl hs, .inr (neg_eq_iff_eq_neg.1 hs)]).countable

/-- Taking absolute values coordinatewise sends an i.i.d. sample to an i.i.d. sample from the law
of `|X|`. -/
private theorem measurePreserving_pi_abs (P : Measure α) [IsFiniteMeasure P] :
    MeasurePreserving (fun (x : Fin n → α) i ↦ |x i|) (Measure.pi fun _ : Fin n ↦ P)
      (Measure.pi fun _ : Fin n ↦ P.map fun t ↦ |t|) :=
  measurePreserving_pi (fun _ ↦ P) (fun _ ↦ P.map fun t ↦ |t|) fun _ ↦
    measurable_abs'.measurePreserving P

/-- Almost every i.i.d. sample from a finite measure with null singletons has a vector of
absolute ranks that is a permutation shifted by one. -/
theorem _root_.MeasureTheory.Measure.ae_exists_perm_absRank_eq (P : Measure α)
    [IsFiniteMeasure P] [NullSingletonClass P] :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P), ∃ σ : Equiv.Perm (Fin n),
      ∀ i, absRank x i = (σ i : ℕ) + 1 := by
  have := nullSingletonClass_map_abs P
  filter_upwards [(measurePreserving_pi_abs P (n := n)).quasiMeasurePreserving.ae
    ((P.map fun t ↦ |t|).ae_exists_perm_rank_eq)] with x hx
  simpa only [absRank_eq_rank] using hx

/-- Under a probability measure with null singletons the vector of absolute ranks of an i.i.d.
sample takes each permutation, shifted by one, with probability `(n!)⁻¹`. -/
theorem _root_.MeasureTheory.Measure.measure_absRank_eq_perm (P : Measure α)
    [IsProbabilityMeasure P] [NullSingletonClass P] (σ : Equiv.Perm (Fin n)) :
    (Measure.pi fun _ : Fin n ↦ P) {x | ∀ i, absRank x i = (σ i : ℕ) + 1} =
      ((n.factorial : ℝ≥0∞))⁻¹ := by
  have := nullSingletonClass_map_abs P
  have : IsProbabilityMeasure (P.map fun t ↦ |t|) :=
    (Measure.isProbabilityMeasure_map_iff measurable_abs'.aemeasurable).2 inferInstance
  have h := (P.map fun t ↦ |t|).measure_rank_eq_perm σ univ
  simp only [mem_univ, and_true, ofPred_true, measure_univ, mul_one] at h
  have hmeas : MeasurableSet {y : Fin n → α | ∀ i, rank y i = (σ i : ℕ) + 1} :=
    measurableSet_setOfPred.2 (Measurable.forall fun i ↦ (measurable_rank i).eq measurable_const)
  rw [← h, ← (measurePreserving_pi_abs P).measure_preimage hmeas.nullMeasurableSet]
  simp only [preimage, absRank_eq_rank, mem_ofPred_eq]

end AbsRank

section SignedRank

variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] [TopologicalSpace α]
  [OrderClosedTopology α] [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [MeasurableNeg α] {n : ℕ}

omit [IsOrderedAddMonoid α] [MeasurableNeg α] in
/-- The vector of signs `x ↦ (decide (0 < x i))ᵢ` of a sample is measurable. -/
private theorem measurable_signs : Measurable fun (x : Fin n → α) i ↦ decide (0 < x i) :=
  measurable_pi_iff.2 fun i ↦ measurable_to_bool <| by
    simpa only [preimage, mem_singleton_iff, decide_eq_true_eq] using
      measurableSet_lt measurable_const (measurable_pi_apply i)

omit [IsOrderedAddMonoid α] in
/-- The event that an i.i.d. sample has signs `b` and absolute ranks `σ + 1` is measurable. -/
private theorem measurableSet_signs_absRank (b : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    MeasurableSet
      {x : Fin n → α | (∀ i, decide (0 < x i) = b i) ∧ ∀ i, absRank x i = (σ i : ℕ) + 1} := by
  refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.forall fun i ↦ ?_))
  · simpa only [funext_iff] using measurable_signs.eq measurable_const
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
  have hsum := tsum_measure_inter_preimage_singleton (μ := μ) measurable_signs
    {x : Fin n → α | ∀ i, absRank x i = (σ i : ℕ) + 1}
  simp only [hcell] at hsum
  -- Each of the `2 ^ n` cells has the same mass, and they add up to `(n!)⁻¹`.
  have hmass : ((n.factorial : ℕ) : ℝ≥0∞)⁻¹ = 2 ^ n * μ (E b) := by
    rw [← P.measure_absRank_eq_perm σ, ← hsum,
      tsum_congr fun b' ↦ P.measure_signs_absRank_eq_measure_signs_absRank hsymm σ b b',
      ENNReal.tsum_const, ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    push_cast
    rfl
  rw [Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp), hmass, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.inv_mul_cancel_left (by simp) (by simp)]

end SignedRank

end TauCeti
