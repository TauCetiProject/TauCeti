/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Combinatorics.Enumerative.Bell.Setoid
public import TauCeti.MeasureTheory.Constructions.Setoid.Exchangeable
public import TauCeti.Order.Setoid.Partition.Snoc

/-!
# Exchangeable partition probability functions

An *exchangeable partition probability function* (EPPF) is a function `f` of finite multisets of
positive integers that records the probability `f b` of any *one* labelled partition with block
sizes `b`. Adding one label to a partition either creates a new singleton or enlarges one of its
blocks, so these probabilities satisfy the addition rule
`f b = f (1 ::ₘ b) + ∑ k ∈ b, f ((k + 1) ::ₘ b.erase k)`,
with one summand for each occurrence of `k` in `b`. The predicate `TauCeti.IsEPPF` asks for this
rule, for nonnegativity, and for the value `1` on the empty multiset. It also fixes the value `0` on
the multisets containing `0`, which are not block sizes of a partition, so that an EPPF is
determined by its probabilities.

`MeasureTheory.Measure.HasEPPF μ f` says that a measure `μ` on the partitions of `ℕ` gives the
cylinder of each partition `p` of an initial segment the mass `f p.sizes`.

## Main statements

* `TauCeti.IsEPPF.existsUnique_hasEPPF`: every EPPF belongs to exactly one measure on the partitions
  of `ℕ`, which is an exchangeable probability measure (`HasEPPF.isProbabilityMeasure`,
  `HasEPPF.isPartitionExchangeable`).
* `MeasureTheory.Measure.isPartitionExchangeable_iff_existsUnique_isEPPF_and_hasEPPF`: a probability
  measure on the partitions of `ℕ` is exchangeable exactly when it has an EPPF, and the EPPF is then
  unique.
* `MeasureTheory.Measure.HasEPPF.cond_preimage_singleton`: the predictive probabilities are ratios
  of values of the EPPF (`HasEPPF.cond_real_preimage_singleton` in real numbers).
* `MeasureTheory.Measure.HasEPPF.measure_setOf_sizes_eq`: the block sizes of the restriction to
  `n` labels are `s` with probability `Multiset.bell s * f s`
  (`HasEPPF.measureReal_setOf_sizes_eq` in real numbers).
* `MeasureTheory.Measure.HasEPPF.cond_preimage_singleton_setOf_sizes_eq`: given its block
  sizes, the restriction is uniformly distributed over the partitions with these block sizes.

## References

* J. Pitman, *Combinatorial Stochastic Processes*, Lecture Notes in Mathematics 1875, Springer,
  2006, Section 2.2, in particular the addition rule (2.9).
-/

public section

open MeasureTheory Setoid ProbabilityTheory

namespace TauCeti

/-- An *exchangeable partition probability function*: a nonnegative function of finite multisets of
positive integers with value `1` at the empty multiset that satisfies the addition rule for adding
one label to a partition. On multisets containing `0`, which are not block sizes of a partition, the
value is `0`. -/
@[mk_iff]
structure IsEPPF (f : Multiset ℕ → ℝ) : Prop where
  /-- The partition of no labels has probability one. -/
  apply_zero : f 0 = 1
  /-- The values are nonnegative. -/
  nonneg (s : Multiset ℕ) : 0 ≤ f s
  /-- The value is zero at multisets that are not block sizes. -/
  eq_zero_of_zero_mem {s : Multiset ℕ} : 0 ∈ s → f s = 0
  /-- The addition rule: a new label forms a singleton or joins one of the blocks. -/
  eq_add_sum {s : Multiset ℕ} : 0 ∉ s →
    f s = f (1 ::ₘ s) + (s.map fun k => f ((k + 1) ::ₘ s.erase k)).sum

/-- The value of an EPPF at the block sizes of a partition of `Fin n` is the sum of its values at
the block sizes of the extensions by one label. -/
theorem IsEPPF.eq_sum_snoc {f : Multiset ℕ → ℝ} (hf : IsEPPF f) {n : ℕ} (p : Setoid (Fin n))
    [Fintype (Quotient p)] : f p.sizes = ∑ c, f (p.snoc c).sizes := by
  rw [sum_apply_sizes_snoc, ← hf.eq_add_sum p.zero_notMem_sizes]

/-- The weights given by a nonnegative function `f` of the block sizes are consistent exactly when
`f` satisfies the addition rule at the block sizes of every partition of an initial segment. -/
private theorem isConsistent_ofReal_sizes_iff {f : Multiset ℕ → ℝ} (hf : ∀ s, 0 ≤ f s) :
    (IsConsistent fun _ p => ENNReal.ofReal (f p.sizes)) ↔
      ∀ (n : ℕ) (p : Setoid (Fin n)), f p.sizes =
        f (1 ::ₘ p.sizes) + (p.sizes.map fun k => f ((k + 1) ::ₘ p.sizes.erase k)).sum := by
  classical
  refine isConsistent_iff.trans (forall₂_congr fun n p => ?_)
  let _ := Fintype.ofFinite (Quotient p)
  have hsum : ∑' q : Setoid.comap Fin.castSucc ⁻¹' {p}, ENNReal.ofReal (f q.val.sizes) =
      ENNReal.ofReal (∑ c, f (p.snoc c).sizes) := by
    rw [← p.snocEquiv.tsum_eq, tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun _ _ => hf _]
    simp only [coe_snocEquiv_apply]
  rw [hsum, ENNReal.ofReal_eq_ofReal_iff (hf _) (Finset.sum_nonneg fun _ _ => hf _),
    sum_apply_sizes_snoc]

/-- The weights that an EPPF gives to the partitions of the initial segments are consistent. -/
theorem IsEPPF.isConsistent {f : Multiset ℕ → ℝ} (hf : IsEPPF f) :
    IsConsistent fun _ p => ENNReal.ofReal (f p.sizes) :=
  (isConsistent_ofReal_sizes_iff hf.nonneg).2 fun _ p => hf.eq_add_sum p.zero_notMem_sizes

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

variable {μ : Measure (Setoid ℕ)} {f g : Multiset ℕ → ℝ}

/-- The measure `μ` on the partitions of `ℕ` *has the EPPF* `f` when the event that the restriction
to the first `n` labels is a given partition `p` has mass `f p.sizes`, for all `n` and `p`. The real
values of `f` are read as masses by `ENNReal.ofReal`; for an EPPF they are nonnegative. -/
def HasEPPF (μ : Measure (Setoid ℕ)) (f : Multiset ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (p : Setoid (Fin n)), μ (Setoid.comap Fin.val ⁻¹' {p}) = ENNReal.ofReal (f p.sizes)

/-- Unfolding the property of having a given EPPF. -/
theorem hasEPPF_iff :
    μ.HasEPPF f ↔ ∀ (n : ℕ) (p : Setoid (Fin n)),
      μ (Setoid.comap Fin.val ⁻¹' {p}) = ENNReal.ofReal (f p.sizes) :=
  Iff.rfl

/-- The mass of the cylinder of `p` is the value of the EPPF at the block sizes of `p`. -/
theorem HasEPPF.measure_preimage_singleton (hμ : μ.HasEPPF f) {n : ℕ} (p : Setoid (Fin n)) :
    μ (Setoid.comap Fin.val ⁻¹' {p}) = ENNReal.ofReal (f p.sizes) :=
  hμ n p

/-- The value of `f` at the block sizes of `p`, if nonnegative, is the real mass of the cylinder of
`p`. -/
theorem HasEPPF.measureReal_preimage_singleton (hμ : μ.HasEPPF f) {n : ℕ} (p : Setoid (Fin n))
    (hp : 0 ≤ f p.sizes) : μ.real (Setoid.comap Fin.val ⁻¹' {p}) = f p.sizes := by
  rw [measureReal_def, hμ.measure_preimage_singleton, ENNReal.toReal_ofReal hp]

/-- The total mass of a measure with EPPF `f` is `f 0`. -/
theorem HasEPPF.measure_univ (hμ : μ.HasEPPF f) : μ Set.univ = ENNReal.ofReal (f 0) := by
  rw [← preimage_comap_val_zero ⊤, hμ.measure_preimage_singleton, sizes_of_isEmpty]

/-- A measure with an EPPF is a probability measure. -/
theorem HasEPPF.isProbabilityMeasure (hμ : μ.HasEPPF f) (hf : IsEPPF f) :
    IsProbabilityMeasure μ :=
  ⟨by rw [hμ.measure_univ, hf.apply_zero, ENNReal.ofReal_one]⟩

/-- A measure whose cylinder masses are a function of the block sizes is exchangeable. -/
theorem HasEPPF.isPartitionExchangeable (hμ : μ.HasEPPF f) : μ.IsPartitionExchangeable := by
  have : IsFiniteMeasure μ := ⟨by rw [hμ.measure_univ]; exact ENNReal.ofReal_lt_top⟩
  exact isPartitionExchangeable_iff_forall_measure_preimage_eq_of_sizes_eq.2
    fun n p q h => by rw [hμ.measure_preimage_singleton, hμ.measure_preimage_singleton, h]

/-- **An EPPF specifies one law.** For every EPPF `f` there is exactly one measure on the partitions
of `ℕ` giving each partition `p` of an initial segment the probability `f p.sizes`. It is a
probability measure by `HasEPPF.isProbabilityMeasure` and exchangeable by
`HasEPPF.isPartitionExchangeable`. -/
theorem _root_.TauCeti.IsEPPF.existsUnique_hasEPPF (hf : IsEPPF f) :
    ∃! μ : Measure (Setoid ℕ), μ.HasEPPF f := by
  simpa only [hasEPPF_iff] using existsUnique_extension hf.isConsistent ENNReal.ofReal_ne_top

/-- A measure on the partitions of `ℕ` has at most one EPPF. -/
theorem HasEPPF.eq_of_isEPPF (hμf : μ.HasEPPF f) (hμg : μ.HasEPPF g) (hf : IsEPPF f)
    (hg : IsEPPF g) : f = g := by
  funext s
  by_cases hs : 0 ∈ s
  · rw [hf.eq_zero_of_zero_mem hs, hg.eq_zero_of_zero_mem hs]
  · obtain ⟨n, p, rfl⟩ := exists_fin_sizes_eq_iff.2 hs
    rw [← ENNReal.ofReal_eq_ofReal_iff (hf.nonneg _) (hg.nonneg _),
      ← hμf.measure_preimage_singleton, ← hμg.measure_preimage_singleton]

/-- If the cylinder masses of `μ` are given by a nonnegative function `f` of the block sizes, then
`f` satisfies the addition rule at the block sizes of every partition. -/
private theorem HasEPPF.eq_add_sum (hμ : μ.HasEPPF f) (hf : ∀ s, 0 ≤ f s) {n : ℕ}
    (p : Setoid (Fin n)) :
    f p.sizes = f (1 ::ₘ p.sizes) + (p.sizes.map fun k => f ((k + 1) ::ₘ p.sizes.erase k)).sum := by
  have h := isConsistent_measure_preimage_comap_val_singleton μ
  simp only [hμ.measure_preimage_singleton] at h
  exact (isConsistent_ofReal_sizes_iff hf).1 h n p

/-- An exchangeable probability measure on the partitions of `ℕ` has an EPPF. -/
theorem IsPartitionExchangeable.exists_isEPPF_and_hasEPPF [IsProbabilityMeasure μ]
    (hμ : μ.IsPartitionExchangeable) : ∃ f, IsEPPF f ∧ μ.HasEPPF f := by
  classical
  -- At block sizes, take the probability of a chosen partition with these block sizes.
  let f : Multiset ℕ → ℝ := fun s =>
    if h : ∃ (n : ℕ) (p : Setoid (Fin n)), p.sizes = s then
      μ.real (Setoid.comap Fin.val ⁻¹' {h.choose_spec.choose}) else 0
  have hf (n : ℕ) (p : Setoid (Fin n)) : f p.sizes = μ.real (Setoid.comap Fin.val ⁻¹' {p}) := by
    have h : ∃ (m : ℕ) (q : Setoid (Fin m)), q.sizes = p.sizes := ⟨n, p, rfl⟩
    simp only [f, h, ↓reduceDIte]
    rw [measureReal_def, measureReal_def,
      hμ.measure_preimage_eq_of_sizes_eq h.choose_spec.choose_spec]
  have hnonneg (s : Multiset ℕ) : 0 ≤ f s := by
    simp only [f]
    split_ifs
    exacts [measureReal_nonneg, le_rfl]
  have hμf : μ.HasEPPF f := hasEPPF_iff.2 fun n p => by
    rw [hf, ofReal_measureReal]
  refine ⟨f, ⟨?_, hnonneg, fun {s} hs => ?_, fun {s} hs => ?_⟩, hμf⟩
  · rw [← sizes_of_isEmpty (⊤ : Setoid (Fin 0)), hf, preimage_comap_val_zero, probReal_univ]
  · have h : ¬∃ (n : ℕ) (p : Setoid (Fin n)), p.sizes = s :=
      fun h => exists_fin_sizes_eq_iff.1 h hs
    simp only [f, h, ↓reduceDIte]
  · obtain ⟨n, p, rfl⟩ := exists_fin_sizes_eq_iff.2 hs
    exact hμf.eq_add_sum hnonneg p

/-- **Exchangeable laws and EPPFs.** A probability measure on the partitions of `ℕ` is exchangeable
exactly when it has a unique EPPF. -/
theorem isPartitionExchangeable_iff_existsUnique_isEPPF_and_hasEPPF [IsProbabilityMeasure μ] :
    μ.IsPartitionExchangeable ↔ ∃! f, IsEPPF f ∧ μ.HasEPPF f := by
  refine ⟨fun hμ => ?_, fun h => h.exists.choose_spec.2.isPartitionExchangeable⟩
  obtain ⟨f, hf, hμf⟩ := hμ.exists_isEPPF_and_hasEPPF
  exact ⟨f, ⟨hf, hμf⟩, fun g hg => hg.2.eq_of_isEPPF hμf hg.1 hf⟩

/-- **Predictive probabilities.** Given that the restriction to the first `m` labels is `p`, a
partition `q` of the first `n ≥ m` labels extending `p` is observed with probability
`f q.sizes / f p.sizes`. Both sides are zero if `f p.sizes = 0`. -/
theorem HasEPPF.cond_preimage_singleton (hμ : μ.HasEPPF f) {m n : ℕ} (hmn : m ≤ n)
    {p : Setoid (Fin m)} {q : Setoid (Fin n)} (hq : Setoid.comap (Fin.castLE hmn) q = p)
    (hp : 0 ≤ f p.sizes) :
    μ[Setoid.comap Fin.val ⁻¹' {q} | Setoid.comap Fin.val ⁻¹' {p}] =
      ENNReal.ofReal (f q.sizes / f p.sizes) := by
  have hsub : Setoid.comap Fin.val ⁻¹' {q} ⊆ (Setoid.comap Fin.val ⁻¹' {p} : Set (Setoid ℕ)) := by
    rw [preimage_comap_val_eq_preimage_comap_castLE hmn {p}]
    exact Set.preimage_mono (Set.singleton_subset_iff.2
      (Set.mem_preimage.2 (Set.mem_singleton_iff.2 hq)))
  rw [cond_apply (Setoid.measurable_comap _ (measurableSet_singleton p)), Set.inter_eq_right.2 hsub]
  obtain hp | hp := hp.eq_or_lt
  · have h0 : μ (Setoid.comap Fin.val ⁻¹' {q}) = 0 :=
      measure_mono_null hsub (by rw [hμ.measure_preimage_singleton, ← hp, ENNReal.ofReal_zero])
    rw [h0, mul_zero, ← hp, div_zero, ENNReal.ofReal_zero]
  · rw [hμ.measure_preimage_singleton, hμ.measure_preimage_singleton,
      ENNReal.ofReal_div_of_pos hp, ENNReal.div_eq_inv_mul]

/-- The predictive probability of a partition `q` of the first `n ≥ m` labels, given its restriction
`p` to the first `m` labels, is the real number `f q.sizes / f p.sizes`. -/
theorem HasEPPF.cond_real_preimage_singleton (hμ : μ.HasEPPF f) {m n : ℕ} (hmn : m ≤ n)
    {p : Setoid (Fin m)} {q : Setoid (Fin n)} (hq : Setoid.comap (Fin.castLE hmn) q = p)
    (hp : 0 ≤ f p.sizes) (hq0 : 0 ≤ f q.sizes) :
    μ[|Setoid.comap Fin.val ⁻¹' {p}].real (Setoid.comap Fin.val ⁻¹' {q}) =
      f q.sizes / f p.sizes := by
  rw [measureReal_def, hμ.cond_preimage_singleton hmn hq hp,
    ENNReal.toReal_ofReal (div_nonneg hq0 hp)]

/-! ### The law of the block sizes -/

/-- **The law of the block sizes.** Under a law with EPPF `f`, the restriction to the first `n`
labels has block sizes `s` with probability `Multiset.bell s * f s`, for every multiset `s` of
positive integers with sum `n`. -/
theorem HasEPPF.measure_setOf_sizes_eq (hμ : μ.HasEPPF f) {n : ℕ} {s : Multiset ℕ} (hs : 0 ∉ s)
    (hn : s.sum = n) :
    μ {r | (Setoid.comap (Fin.val : Fin n → ℕ) r).sizes = s} = s.bell * ENNReal.ofReal (f s) := by
  have h := tsum_measure_preimage_singleton (μ := μ) (f := Setoid.comap (Fin.val : Fin n → ℕ))
    (Set.toFinite {p : Setoid (Fin n) | p.sizes = s}).countable
    fun p _ => Setoid.measurable_comap _ (measurableSet_singleton p)
  rw [Set.preimage_ofPred_eq] at h
  let _ := Fintype.ofFinite {p : Setoid (Fin n) | p.sizes = s}
  have hterm (p : {p : Setoid (Fin n) | p.sizes = s}) :
      μ (Setoid.comap Fin.val ⁻¹' {p.val}) = ENNReal.ofReal (f s) := by
    rw [hμ.measure_preimage_singleton, Set.mem_ofPred.1 p.property]
  have hcard : Fintype.card {p : Setoid (Fin n) | p.sizes = s} = s.bell := by
    rw [← Nat.card_eq_fintype_card, Set.coe_ofPred, card_sizes hs (by rw [hn, Nat.card_fin])]
  rw [← h, tsum_congr hterm, tsum_fintype, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]

/-- The law of the block sizes in real numbers: `s` has probability `Multiset.bell s * f s`. -/
theorem HasEPPF.measureReal_setOf_sizes_eq (hμ : μ.HasEPPF f) {n : ℕ} {s : Multiset ℕ}
    (hs : 0 ∉ s) (hn : s.sum = n) (hf : 0 ≤ f s) :
    μ.real {r | (Setoid.comap (Fin.val : Fin n → ℕ) r).sizes = s} = s.bell * f s := by
  rw [measureReal_def, hμ.measure_setOf_sizes_eq hs hn, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hf]

/-- **The partition is uniform given its block sizes.** Conditionally on the block sizes of the
restriction to the first `n` labels, if they have positive probability, each partition with these
block sizes has the same probability `(Multiset.bell p.sizes)⁻¹`. -/
theorem HasEPPF.cond_preimage_singleton_setOf_sizes_eq (hμ : μ.HasEPPF f) {n : ℕ}
    (p : Setoid (Fin n)) (hp : 0 < f p.sizes) :
    μ[Setoid.comap Fin.val ⁻¹' {p} | {r | (Setoid.comap (Fin.val : Fin n → ℕ) r).sizes = p.sizes}] =
      (p.sizes.bell : ENNReal)⁻¹ := by
  have hmeas : MeasurableSet {r | (Setoid.comap (Fin.val : Fin n → ℕ) r).sizes = p.sizes} := by
    rw [← Set.preimage_ofPred_eq (p := fun q : Setoid (Fin n) => q.sizes = p.sizes)]
    exact Setoid.measurable_comap _ (Set.toFinite _).measurableSet
  have hsub : Setoid.comap Fin.val ⁻¹' {p} ⊆
      {r | (Setoid.comap (Fin.val : Fin n → ℕ) r).sizes = p.sizes} := fun r hr => by
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff.1 (Set.mem_preimage.1 hr)]
  rw [cond_apply hmeas, Set.inter_eq_right.2 hsub, hμ.measure_preimage_singleton,
    hμ.measure_setOf_sizes_eq p.zero_notMem_sizes (by rw [sum_sizes, Nat.card_fin]),
    ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inl (ENNReal.natCast_ne_top _)), mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top, mul_one]

end MeasureTheory.Measure
