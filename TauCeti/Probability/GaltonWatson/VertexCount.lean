/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Weight
public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.Probability.GaltonWatson.Tree
public import TauCeti.Topology.Instances.CantorSpace
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.GaltonWatson.Forest
import TauCeti.Probability.GaltonWatson.GenerationSize
import TauCeti.Probability.GaltonWatson.TotalProgeny
import TauCeti.Probability.ProductMeasure

/-!
# The number of vertices of a Bienaymé–Galton–Watson tree

Let `T` be the Bienaymé–Galton–Watson (BGW) tree with offspring law `ν`, of law
`MeasureTheory.Measure.bgwLaw ν`, and let `|T|` be its number of vertices. The probability that
`|T| = n` is the partition function of the weights `k ↦ ν {k}` on the plane trees with `n`
vertices. By the discrete Vervaat transform it is also, for `n ≥ 1`, `1 / n` times the probability
that `n` independent offspring numbers add up to `n - 1` (Kemperman's formula). So the sizes of
positive probability are read off the support of `ν`: they are all `1` modulo the span `d` of `ν`,
and when `ν {0} ≠ 0` all large `n ≡ 1 (mod d)` occur.

## Main results

* `MeasureTheory.Measure.bgwLaw_vertexCount`: `P(|T| = n)` is a partition function.
* `MeasureTheory.Measure.natCast_mul_bgwLaw_vertexCount`: **Kemperman's formula**
  `n P(|T| = n) = P(ξ₁ + ⋯ + ξₙ = n - 1)` for `n ≥ 1` and independent `ξᵢ` of law `ν`;
  `MeasureTheory.Measure.natCast_mul_bgwLaw_vertexCount_eq_sum` writes the right side as a finite
  sum, and `MeasureTheory.Measure.natCast_mul_measureReal_bgwLaw_vertexCount` is the formula for
  real-valued probabilities.
* `MeasureTheory.Measure.natCast_mul_cond_wordCylinder`: the probability that `n` independent
  offspring numbers conditioned on adding up to `n - 1` start with a given word, in terms of the
  partition function.
* `MeasureTheory.Measure.bgwLaw_vertexCount_of_forall_two_le`: `P(|T| = n) = ν {0} ν {1}ⁿ⁻¹` for
  `n ≥ 1` when `ν` charges no `k ≥ 2`.
* `MeasureTheory.Measure.bgwLaw_geometricMeasure_vertexCount`: with geometric offspring of
  parameter `p ≠ 0`, `P(|T| = n) = catalan (n - 1) (1 - p)^(n - 1) p^n` for `n ≥ 1`.
* `MeasureTheory.Measure.bgwLaw_poissonMeasure_vertexCount`: **Borel's law**: with Poisson offspring
  of mean `c`, `P(|T| = n) = e^{-cn} (cn)^(n - 1) / n!` for `n ≥ 1`.
* `MeasureTheory.Measure.bgwLaw_vertexCount_ne_zero_iff`: `P(|T| = n) ≠ 0` exactly when there
  are `n` values charged by `ν` whose sum plus one is `n`. In particular
  `MeasureTheory.Measure.bgwLaw_vertexCount_eq_zero_of_apply_zero`: `P(|T| = n) = 0` for every `n`
  if `ν {0} = 0`.
* `MeasureTheory.Measure.modEq_offspringSpan_of_bgwLaw_vertexCount_ne_zero` and
  `MeasureTheory.Measure.eventually_bgwLaw_vertexCount_ne_zero`: the span condition.
* `MeasureTheory.Measure.nhds_top_inf_principal_bgwLaw_vertexCount_ne_zero_le_map`: a property of
  the sizes `d j + 1` with `j` large holds for all large sizes of positive probability, if the tree
  is almost surely finite.
* `MeasureTheory.Measure.bgwLaw_setOf_le_vertexCount_ne_zero`: `P(|T| ≥ n) ≠ 0` for every `n` if the
  offspring mean is not zero.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), (2.6), p. 6, Theorem 14.5, p. 63, and Corollary 14.6,
  p. 64.
* J. Pitman, *Combinatorial stochastic processes*, Lecture Notes in Math. 1875, Springer (2006),
  (6.14), p. 128.
* R. Abraham, J.-F. Delmas, *An introduction to Galton–Watson trees and their local limits*,
  arXiv:1506.05571, Lemma 3.22, p. 24, and (35), p. 23.
* R. van der Hofstad, *Random Graphs and Complex Networks, Volume 1*, Cambridge University Press
  (2017), Theorem 3.13, the law of the total progeny, of which Borel's law is the Poisson case.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean: an
  earlier Lean formalization, in the modules `BGW.LocallyFinite.SizeConditioning` (theorems
  `bienaymeLaw_sizeEvent`, the counterpart of `bgwLaw_vertexCount`, and
  `bienaymeLaw_sizeEvent_ne_zero_iff`, where the sizes of positive probability are those of the
  trees of nonzero weight) and `BGW.LocallyFinite.WalkLaw` (theorem
  `natCast_mul_bienaymeLaw_sizeEvent_eq_pi`, Kemperman's formula with the product measure, as in
  `natCast_mul_partitionFunction_eq_pi`). In v1.1.3, the module `BGW.Spine.SizeLocalLimit` (theorem
  `bienaymeLaw_poisson_one_sizeEvent_toReal`) proves Borel's law for Poisson offspring of mean `1`,
  and the module `BGW.LocallyFinite.SizeTailConditioning` (theorem
  `bienaymeLaw_sizeGeEvent_ne_zero_of_exists_pos_degree`) proves `P(|T| ≥ n) ≠ 0` when `ν {0} ≠ 0`
  and `ν` charges some `k ≥ 1`, through complete trees. The proof here uses generation sizes.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Measure

/-- On the event that the BGW tree has `n` vertices, its law is the sum over the plane trees `t`
with `n` vertices of the point masses at `t`, weighted by `∏ ν {k_v(t)}`. -/
theorem restrict_vertexCount_bgwLaw (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ) :
    (bgwLaw ν).restrict {T : LocallyFiniteTree | T.vertexCount = n} =
      Measure.sum fun t : {t : PlaneTree Unit // t.size = n} ↦
        t.val.weight (fun k ↦ ν {k}) • dirac t.val.toLocallyFinite := by
  have hset : {T : LocallyFiniteTree | T.vertexCount = n} =
      ⋃ t : {t : PlaneTree Unit // t.size = n}, {t.val.toLocallyFinite} := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · intro hT
      have hfin : T.IsFinite := by
        rw [← LocallyFiniteTree.vertexCount_ne_top_iff, hT]
        exact ENat.natCast_ne_top n
      obtain ⟨t, rfl⟩ : T ∈ Set.range (PlaneTree.toLocallyFinite : PlaneTree Unit → _) := by
        rwa [PlaneTree.range_toLocallyFinite]
      rw [PlaneTree.vertexCount_toLocallyFinite] at hT
      exact ⟨⟨t, Nat.cast_injective hT⟩, rfl⟩
    · rintro ⟨⟨t, rfl⟩, rfl⟩
      exact PlaneTree.vertexCount_toLocallyFinite t
  rw [hset, restrict_iUnion _ fun _ ↦ measurableSet_singleton _]
  · simp only [restrict_singleton, bgwLaw_singleton, PlaneTree.weight_def]
  · intro s t hst
    simpa [Function.onFun, Subtype.val_inj] using hst

/-- The BGW tree has `n` vertices with probability `∑_{|t| = n} ∏_v ν {k_v(t)}`, the partition
function of the weights `k ↦ ν {k}` (Janson, (2.6)). -/
theorem bgwLaw_vertexCount (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ) :
    bgwLaw ν {T : LocallyFiniteTree | T.vertexCount = n} =
      PlaneTree.partitionFunction (fun k ↦ ν {k}) n := by
  rw [← restrict_apply_self, restrict_vertexCount_bgwLaw, sum_apply_of_countable,
    PlaneTree.partitionFunction_def]
  refine tsum_congr fun t ↦ ?_
  simp [t.property]

/-- The number `n` times the partition function of the weights `k ↦ ν {k}` is the probability that
`n` independent numbers of law `ν` add up to `n - 1`. The condition is written `∑ i, x i + 1 = n`,
which fails for the empty word. -/
theorem natCast_mul_partitionFunction_eq_pi (ν : Measure ℕ) [SigmaFinite ν] (n : ℕ) :
    (n : ℝ≥0∞) * PlaneTree.partitionFunction (fun k ↦ ν {k}) n =
      Measure.pi (fun _ : Fin n ↦ ν) {x : Fin n → ℕ | ∑ i, x i + 1 = n} := by
  rw [PlaneTree.mul_partitionFunction_eq_tsum_prod, ← setLIntegral_one,
    lintegral_countable _ (Set.to_countable _)]
  simp only [pi_singleton, one_mul]
  -- The two sums range over the subtype and over the corresponding set of words.
  rfl

/-- The form of `MeasureTheory.Measure.natCast_mul_partitionFunction_eq_pi` for an infinite sequence
of independent numbers of law `ν`. -/
theorem natCast_mul_partitionFunction_eq_infinitePi (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (n : ℕ) :
    (n : ℝ≥0∞) * PlaneTree.partitionFunction (fun k ↦ ν {k}) n =
      infinitePi (fun _ : ℕ ↦ ν) {x : ℕ → ℕ | ∑ i ∈ Finset.range n, x i + 1 = n} := by
  rw [PlaneTree.mul_partitionFunction_eq_tsum_prod, infinitePi_setOf_sum_range_add_eq]

/-- Let `x 0, x 1, …` be independent numbers of law `ν`, let `d` be a word and `n = d.length + m`.
The probability that the sequence starts with `d`, given that the first `n` numbers add up to
`n - 1`, multiplied by `n`, is the product of the masses of the letters of `d`, times the
probability that the next `m` numbers complete the sum, divided by the partition function at size
`n`. When the conditioning event has probability zero, both sides are zero, and so they are when `ν`
is not a probability measure, by the convention for infinite products. -/
theorem natCast_mul_cond_wordCylinder (ν : Measure ℕ) (d : List ℕ) (m : ℕ) :
    ((d.length + m : ℕ) : ℝ≥0∞) * (infinitePi fun _ : ℕ ↦ ν)[|{x : ℕ → ℕ |
        ∑ i ∈ Finset.range (d.length + m), x i + 1 = d.length + m}] (PiNat.wordCylinder d) =
      (d.map fun k ↦ ν {k}).prod *
          infinitePi (fun _ : ℕ ↦ ν)
            {x : ℕ → ℕ | ∑ i ∈ Finset.range m, x i + (d.sum + 1) = d.length + m} /
        PlaneTree.partitionFunction (fun k ↦ ν {k}) (d.length + m) := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · -- the infinite product of measures that are not probability measures is zero by convention
    simp [ProbabilityTheory.cond,
      TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
        (μ := fun _ : ℕ ↦ ν) fun h ↦ hν (h 0)]
  have hmeas : MeasurableSet {x : ℕ → ℕ |
      ∑ i ∈ Finset.range (d.length + m), x i + 1 = d.length + m} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  rw [cond_apply hmeas, Set.inter_comm, infinitePi_wordCylinder_inter_setOf_sum_range_add_eq,
    ← natCast_mul_partitionFunction_eq_infinitePi]
  obtain hn | hn := eq_or_ne (d.length + m) 0
  · obtain rfl : m = 0 := by omega
    simp [hn]
  · have hn' : ((d.length + m : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [ENNReal.mul_inv (.inl hn') (.inl (ENNReal.natCast_ne_top _)), mul_assoc,
      ENNReal.mul_inv_cancel_left hn' (ENNReal.natCast_ne_top _), ENNReal.div_eq_inv_mul]

/-- **Kemperman's formula.** For `n ≥ 1`, `n` times the probability that the BGW tree has `n`
vertices is the probability that `n` independent offspring numbers add up to `n - 1`. The
hypothesis excludes `n = 0`, where the left side is `0` and the right side is `1`. -/
theorem natCast_mul_bgwLaw_vertexCount (ν : Measure ℕ) [IsProbabilityMeasure ν] {n : ℕ}
    (hn : 1 ≤ n) :
    (n : ℝ≥0∞) * bgwLaw ν {T : LocallyFiniteTree | T.vertexCount = n} =
      ν.convolutionPower n {n - 1} := by
  rw [← bgwForestLaw_one_preimage]
  simpa using natCast_mul_bgwForestLaw_sum_vertexCount ν hn

/-- **Kemperman's formula**, for real-valued probabilities: for `n ≥ 1`, `n P(|T| = n)` is the
probability that `n` independent offspring numbers add up to `n - 1`. -/
theorem natCast_mul_measureReal_bgwLaw_vertexCount (ν : Measure ℕ) [IsProbabilityMeasure ν] {n : ℕ}
    (hn : 1 ≤ n) :
    n * (bgwLaw ν).real {T : LocallyFiniteTree | T.vertexCount = n} =
      (ν.convolutionPower n).real {n - 1} := by
  rw [measureReal_def, measureReal_def, ← natCast_mul_bgwLaw_vertexCount ν hn, ENNReal.toReal_mul,
    ENNReal.toReal_natCast]

/-- **Kemperman's formula**, as a finite sum: for `n ≥ 1`, `n` times the probability that the BGW
tree has `n` vertices is the sum of `∏ i, ν {x i}` over the words `x` of `n` numbers adding up to
`n - 1`. -/
theorem natCast_mul_bgwLaw_vertexCount_eq_sum (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ≥0∞) * bgwLaw ν {T : LocallyFiniteTree | T.vertexCount = n} =
      ∑ x ∈ Finset.finAntidiagonal n (n - 1), ∏ i, ν {x i} := by
  have hset : {x : Fin n → ℕ | ∑ i, x i + 1 = n} = Finset.finAntidiagonal n (n - 1) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_finAntidiagonal]
    omega
  rw [bgwLaw_vertexCount, natCast_mul_partitionFunction_eq_pi, hset, ← sum_measure_singleton]
  simp only [pi_singleton]

/-- When `ν` charges no `k ≥ 2`, the only tree with `n ≥ 1` vertices that can have positive
probability is the path, and `P(|T| = n) = ν {0} * ν {1} ^ (n - 1)`. -/
theorem bgwLaw_vertexCount_of_forall_two_le (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν : ∀ k, 2 ≤ k → ν {k} = 0) {n : ℕ} (hn : 1 ≤ n) :
    bgwLaw ν {T : LocallyFiniteTree | T.vertexCount = n} = ν {0} * ν {1} ^ (n - 1) := by
  refine (ENNReal.mul_right_inj (a := (n : ℝ≥0∞)) (by simp; omega) (by simp)).1 ?_
  -- The words of numbers `0` and `1` adding up to `n - 1` have exactly one zero, at `i`.
  let word (i : Fin n) : Fin n → ℕ := Function.update 1 i 0
  have hword : Function.Injective word := fun i j hij ↦ by
    by_contra h
    simpa [word, h] using congrFun hij i
  have hprod (i : Fin n) : ∏ j, ν {word i j} = ν {0} * ν {1} ^ (n - 1) := by
    rw [Fintype.prod_eq_mul_prod_compl i, Finset.prod_congr rfl (g := fun _ ↦ ν {1})]
    · simp [word, Finset.card_compl]
    · intro j hj
      simp [word, Function.update_of_ne (by simpa using hj : j ≠ i)]
  have hsum (i : Fin n) : ∑ j, word i j = n - 1 := by
    simp [word, Finset.sum_update_of_mem, Finset.card_sdiff]
  rw [natCast_mul_bgwLaw_vertexCount_eq_sum ν hn,
    ← Finset.sum_subset (s₁ := Finset.univ.image word), Finset.sum_image hword.injOn]
  · simp [hprod]
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    simp [hsum]
  · intro x hx hx'
    rw [Finset.mem_finAntidiagonal] at hx
    by_contra hne
    have hle (i : Fin n) : x i ≤ 1 := by
      by_contra hi
      exact hne (Finset.prod_eq_zero (Finset.mem_univ i) (hν _ (by omega)))
    obtain ⟨i, hi⟩ : ∃ i, x i = 0 := by
      by_contra! h
      have hx1 (i : Fin n) : x i = 1 := le_antisymm (hle i) (Nat.one_le_iff_ne_zero.2 (h i))
      simp [hx1] at hx
      omega
    have hrest : ∑ j ∈ Finset.univ.erase i, x j = ∑ j ∈ Finset.univ.erase i, 1 := by
      rw [Finset.sum_erase _ hi, hx]
      simp
    have hone := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle j).1 hrest
    refine hx' (Finset.mem_image.2 ⟨i, Finset.mem_univ i, funext fun j ↦ ?_⟩)
    rcases eq_or_ne j i with rfl | hj
    · simp [word, hi]
    · simp [word, hj, hone j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)]

/-- **Geometric offspring.** With the geometric offspring law `ν {k} = (1 - p)^k p`, `p ≠ 0`, the
BGW tree has `n ≥ 1` vertices with probability `catalan (n - 1) (1 - p)^(n - 1) p^n`: each of the
`catalan (n - 1)` plane trees with `n` vertices has probability `(1 - p)^(n - 1) p^n`. -/
theorem bgwLaw_geometricMeasure_vertexCount {p : unitInterval} (hp : p ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    bgwLaw (geometricMeasure p) {T : LocallyFiniteTree | T.vertexCount = n} =
      catalan (n - 1) * ENNReal.ofReal (1 - p) ^ (n - 1) * ENNReal.ofReal p ^ n := by
  have hw : (fun k ↦ geometricMeasure p {k}) =
      fun k ↦ ENNReal.ofReal p * ENNReal.ofReal (1 - p) ^ k * 1 := by
    simp only [Probability.geometricMeasure_singleton_eq_ofReal_mul_pow hp, mul_one]
  rw [bgwLaw_vertexCount, hw, PlaneTree.partitionFunction_tilt (fun _ ↦ 1),
    PlaneTree.partitionFunction_one hn]
  ring

/-- **Borel's law.** With Poisson offspring of mean `c`, the BGW tree has `n ≥ 1` vertices with
probability `e^{-cn} (cn)^(n - 1) / n!`. The hypothesis excludes `n = 0`, where the left side is `0`
and the right side is `1`. For `c = 0` the tree has one vertex: the right side is `1` at `n = 1` and
`0` for `n ≥ 2`. -/
theorem bgwLaw_poissonMeasure_vertexCount (c : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) :
    bgwLaw (poissonMeasure c) {T : LocallyFiniteTree | T.vertexCount = n} =
      ENNReal.ofReal (Real.exp (-(n * c)) * (n * c) ^ (n - 1) / n.factorial) := by
  -- the number of vertices is the total progeny of the process of generation sizes
  have h := isGaltonWatson_generationSize (poissonMeasure c)
  simpa only [Probability.totalProgeny_def, ← LocallyFiniteTree.vertexCount_eq_tsum_generationSize]
    using h.measure_totalProgeny_eq_of_poissonMeasure hn

/-- The BGW tree has `n` vertices with positive probability exactly when there are `n` values
charged by `ν` whose sum plus one is `n`. For `n = 0` both sides are false. -/
theorem bgwLaw_vertexCount_ne_zero_iff (ν : Measure ℕ) [IsProbabilityMeasure ν] {n : ℕ} :
    bgwLaw ν {T : LocallyFiniteTree | T.vertexCount = n} ≠ 0 ↔
      ∃ x : Fin n → ℕ, ∑ i, x i + 1 = n ∧ ∀ i, ν {x i} ≠ 0 := by
  have hn : PlaneTree.partitionFunction (fun k ↦ ν {k}) n ≠ 0 ↔
      (n : ℝ≥0∞) * PlaneTree.partitionFunction (fun k ↦ ν {k}) n ≠ 0 := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  rw [bgwLaw_vertexCount, hn, PlaneTree.mul_partitionFunction_eq_tsum_prod, ne_eq,
    tsum_eq_zero_iff]
  simp [Finset.prod_eq_zero_iff]

/-- A finite tree has a leaf, so the BGW tree has `n` vertices with probability `0` when the
offspring law does not charge `0`. -/
theorem bgwLaw_vertexCount_eq_zero_of_apply_zero {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (h0 : ν {0} = 0) (n : ℕ) :
    bgwLaw ν {T : LocallyFiniteTree | T.vertexCount = n} = 0 := by
  by_contra h
  obtain ⟨x, hx, hxν⟩ := (bgwLaw_vertexCount_ne_zero_iff ν).1 h
  have hle : ∑ _i : Fin n, 1 ≤ ∑ i, x i :=
    Finset.sum_le_sum fun i _ ↦ Nat.one_le_iff_ne_zero.2 fun hi ↦ hxν i (hi ▸ h0)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
  omega

/-- **The span condition, necessity.** If the BGW tree has `n` vertices with positive probability,
then `n ≡ 1` modulo the span of the offspring law (Janson, Corollary 14.6). When `ν` is not a
probability measure, `bgwLaw ν` is the zero measure and the hypothesis fails. -/
theorem modEq_offspringSpan_of_bgwLaw_vertexCount_ne_zero {ν : Measure ℕ} {n : ℕ}
    (h : bgwLaw ν {T : LocallyFiniteTree | T.vertexCount = n} ≠ 0) :
    n ≡ 1 [MOD ν.offspringSpan] := by
  have : IsProbabilityMeasure ν := by
    by_contra hν
    simp [bgwLaw_of_not_isProbabilityMeasure hν] at h
  rw [bgwLaw_vertexCount] at h
  exact PlaneTree.modEq_one_of_partitionFunction_ne_zero (fun _ hk ↦ offspringSpan_dvd hk) h

/-- **The span condition, sufficiency.** If `ν {0} ≠ 0`, then the BGW tree has `d * j + 1` vertices
with positive probability for all large `j`, where `d` is the span of the offspring law `ν`
(Janson, Corollary 14.6). The hypothesis is necessary: a finite tree has a leaf. When `ν = δ₀`, the
span is `0` and the size `1` has probability one. -/
theorem eventually_bgwLaw_vertexCount_ne_zero {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (h0 : ν {0} ≠ 0) :
    ∀ᶠ j : ℕ in Filter.atTop,
      bgwLaw ν {T : LocallyFiniteTree | T.vertexCount = (ν.offspringSpan * j + 1 : ℕ)} ≠ 0 := by
  filter_upwards [eventually_convolutionPower_offspringSpan_mul_ne_zero h0] with j hj h
  -- `d * j` numbers of sum `d * j` followed by a zero are `d * j + 1` numbers of the same sum.
  have hle := convolutionPower_apply_singleton_mul_convolutionPower_apply_singleton_le ν
    (ν.offspringSpan * j) 1 (ν.offspringSpan * j) 0
  have hK := natCast_mul_bgwLaw_vertexCount ν (n := ν.offspringSpan * j + 1) (by omega)
  rw [h, mul_zero, Nat.add_sub_cancel] at hK
  rw [convolutionPower_one, add_zero, ← hK] at hle
  exact mul_ne_zero hj h0 (nonpos_iff_eq_zero.1 hle)

/-- When the BGW tree is almost surely finite, its large sizes of positive probability are among the
numbers `d * j + 1` with `j` large, where `d` is the span of the offspring law `ν`. So a limit along
`j ↦ d * j + 1` is a limit along all sizes of positive probability. The tree has to be finite: an
infinite size of positive probability is not of this form. -/
theorem nhds_top_inf_principal_bgwLaw_vertexCount_ne_zero_le_map {ν : Measure ℕ}
    (hfin : ∀ᵐ T ∂bgwLaw ν, T.IsFinite) :
    𝓝 (⊤ : ℕ∞) ⊓ Filter.principal {n | bgwLaw ν {T : LocallyFiniteTree | T.vertexCount = n} ≠ 0} ≤
      Filter.map (fun j : ℕ ↦ ((ν.offspringSpan * j + 1 : ℕ) : ℕ∞)) Filter.atTop := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [bgwLaw_of_not_isProbabilityMeasure hν]
  intro S hS
  obtain ⟨J, hJ⟩ := Filter.mem_atTop_sets.1 (Filter.mem_map.1 hS)
  rw [Filter.mem_inf_principal]
  filter_upwards [lt_mem_nhds (ENat.natCast_lt_top (ν.offspringSpan * J + 1))] with n hn hn0
  induction n with
  | top =>
    refine absurd ?_ hn0
    simpa [← LocallyFiniteTree.vertexCount_ne_top_iff, ae_iff] using hfin
  | coe n =>
    have hlt := Nat.cast_lt.1 hn
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' (by omega)).1
      (modEq_offspringSpan_of_bgwLaw_vertexCount_ne_zero hn0).symm
    obtain rfl : n = ν.offspringSpan * j + 1 := by omega
    exact hJ j (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right hlt)).le

/-- If the offspring mean is not zero, then the BGW tree has at least `n` vertices with positive
probability, for every `n`. The mean may be infinite. For the point mass at `0` the tree has one
vertex. -/
theorem bgwLaw_setOf_le_vertexCount_ne_zero {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hm : ν.offspringMean ≠ 0) (n : ℕ) :
    bgwLaw ν {T : LocallyFiniteTree | (n : ℕ∞) ≤ T.vertexCount} ≠ 0 := fun h ↦
  hm (bgwLaw_setOf_generationSize_ne_zero_eq_zero_iff.1 (measure_mono_null (fun _ hT ↦
    (LocallyFiniteTree.lt_vertexCount_of_generationSize_ne_zero hT).le) h)).2

end MeasureTheory.Measure
