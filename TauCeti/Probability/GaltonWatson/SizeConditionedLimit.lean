/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.WeakConvergence
public import TauCeti.Probability.GaltonWatson.ConditionedTree
public import TauCeti.Probability.GaltonWatson.KestenTree.Basic
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Basic
import TauCeti.Probability.GaltonWatson.CylinderFormula
import TauCeti.Probability.GaltonWatson.Extinction
import TauCeti.Probability.GaltonWatson.Graft
import TauCeti.Probability.GaltonWatson.OffspringSum.Conditioning
import TauCeti.Probability.GaltonWatson.SpatialMarkov

/-!
# The local limit of size-conditioned critical trees

Let `ν` be an offspring law on `ℕ` of mean one other than the point mass at `1`, and let `d` be its
span, the largest integer dividing every number of children of positive probability. Let `T_n` be
the Bienaymé–Galton–Watson (BGW) tree of `ν` conditioned to have `n` vertices. As `n → ∞` along
`n ≡ 1` modulo `d`, the only sizes that can have positive probability, `T_n` converges in
distribution, for the local topology, to Kesten's tree `MeasureTheory.Measure.kestenLaw ν`: the
size-biased tree with one infinite spine. No moment of `ν` beyond the mean is assumed.

The same limit holds for the tree conditioned to have at least `n` vertices, as `n → ∞` along all
integers, and more generally for the tree conditioned to have its number of vertices in a set `A`,
when `A` tends to infinity and this event has positive probability.

There are two proofs. The one for `T_n` goes through the truncation cylinders. Let `t` be a plane
tree of height at most `h`, with `r` vertices at depth `h`, and let `d_1, …, d_ℓ` be the numbers of
children of its vertices of depth less than `h`. For `n > ℓ`, by the cylinder formula, which rests
on the cycle lemma, `P(truncate h T_n = t)` is `r n / (n - ℓ)` times the probability that `n`
independent offspring numbers conditioned on adding up to `n - 1` start with `d_1, …, d_ℓ`. These
first conditioned numbers become independent of law `ν` in the limit, so the cylinder probability
tends to `r ∏ ν {d_i} = P(truncate h T* = t)`, with `T*` Kesten's tree. Convergence of every
cylinder probability is convergence in distribution.

The proof for sets of sizes goes through the sets `𝕋(t, x)` of trees that agree with a finite tree
`t` off the subtree at a leaf `x`. For a tree with a single infinite line of descent, as is Kesten's
tree, convergence in distribution follows from that of the probabilities of these sets and of the
single finite trees. As `n → ∞` along `n ≡ 1` modulo `d`, the probability that `T_n` lies in
`𝕋(t, x)` converges to `P(T* ∈ 𝕋(t, x))`. When the number of vertices is conditioned to lie in `A`,
the probability of `𝕋(t, x)` is an average of these over `n ∈ A`, so it has the same limit, and a
given finite tree has probability zero once all elements of `A` exceed its size. For `A = {n}` this
is a second proof of the convergence of `T_n`.

The trees `T_n` depend on `ν` only up to exponential tilting, so the theorem gives the local limit
of the simply generated trees of every weight sequence that has a critical tilt other than the point
mass at `1`. The limit is Kesten's tree of the tilted law. This is why the mean has to be one in the
theorem: a subcritical or supercritical law with a critical tilt has the same trees `T_n` as this
tilt, and their limit is Kesten's tree of the tilt.

## Main statements

* `MeasureTheory.Measure.tendsto_sizeConditionedLaw_truncate_kestenLaw`: the cylinder form,
  `P(truncate h T_n = t) → P(truncate h T* = t)`.
* `MeasureTheory.Measure.tendsto_integral_sizeConditionedLaw`: **the local limit theorem**, the
  convergence in distribution of `T_n` to Kesten's tree.
* `MeasureTheory.Measure.tendsto_sizeConditionedLaw_preimage_toLocallyFinite`: the convergence of
  the probabilities of the clopen sets of trees.
* `MeasureTheory.Measure.tendsto_integral_cond_vertexCount_mem`: the same limit for the BGW tree
  conditioned to have its number of vertices in a set of sizes that tends to infinity.
* `MeasureTheory.Measure.tendsto_integral_cond_vertexCount` and
  `MeasureTheory.Measure.tendsto_integral_cond_le_vertexCount`: the cases of the BGW tree
  conditioned to have exactly `n` and at least `n` vertices.
* `MeasureTheory.Measure.tendsto_sizeConditionedLaw_length_children_eq`: the root of `T_n` has `k`
  children with probability tending to `k ν {k}`, the size-biased offspring law.
* `TauCeti.Probability.tendsto_integral_simplyGeneratedLaw`: the local limit of simply generated
  trees whose weights have a critical tilt other than the point mass at `1`.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), Theorem 7.1 (i), p. 20, and case (a) of its proof in
  §15, pp. 67–69.
* R. Abraham, J.-F. Delmas, *An introduction to Bienaymé–Galton–Watson trees and their local
  limits*, arXiv:1506.05571v3, Corollary 3.21, p. 23, for the sizes `n` and at least `n`, and
  Theorem 3.7 (iii), p. 18, for the sizes in `[n, n + n₁)`. The proof through the sets `𝕋(t, x)`
  follows theirs (p. 20), with the ratios of the probabilities of the conditioning events replaced
  by the averaging over sizes of Remark 3.9, p. 19.
* I. Kortchemski, *random-trees-lean* v1.0.1: an earlier Lean formalization of the convergence of
  the truncations of size-conditioned trees, for critical laws of finite variance
  (`BGW.Spine.tendsto_cond_sizeEvent_truncate_of_finiteVariance`) or in the domain of attraction of
  a stable law (`BGW.Spine.tendsto_cond_sizeEvent_truncate_of_stableDomain`). The proof here is
  different and needs neither assumption.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal Topology BoundedContinuousFunction

namespace MeasureTheory.Measure

/-- **Local limit of size-conditioned critical trees, cylinder form** (Janson, §15). Let `ν` be an
offspring law of mean one other than the point mass at `1`, of span `d`. The probability that the
BGW tree conditioned to have `n` vertices has truncation `t` at height `h` converges, as `n → ∞`
along `n ≡ 1` modulo `d`, to the probability that Kesten's tree has truncation `t` at height `h`.
If `t` has height larger than `h`, both probabilities are `0`. -/
theorem tendsto_sizeConditionedLaw_truncate_kestenLaw (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1) (h : ℕ) (t : PlaneTree Unit) :
    Tendsto (fun j : ℕ ↦ ν.sizeConditionedLaw (ν.offspringSpan * j + 1)
        {s | s.toLocallyFinite.truncate h = t}) atTop
      (𝓝 (kestenLaw ν {T : LocallyFiniteTree | T.truncate h = t})) := by
  by_cases ht : t.height ≤ h
  · have hkesten : kestenLaw ν {T : LocallyFiniteTree | T.truncate h = t} =
        t.generationSize h * ((t.degreesDepthLT h).map fun k ↦ ν {k}).prod := by
      rw [kestenLaw_truncate (by simp [hcrit]) (by simp [hcrit]), bgwLaw_truncate ν ht, hcrit,
        one_pow, div_one]
      simp [PlaneTree.degreesDepthLT_def, Function.comp_def]
    rw [hkesten]
    refine tendsto_sizeConditionedLaw_truncate ν ht
      (tendsto_offspringSpan_mul_add_one (by simp [hcrit])) ?_
    have hprefix := tendsto_cond_offspring_prefix ν hcrit h1 (t.degreesDepthLT h).get
    rw [← PiNat.wordCylinder_ofFn, List.ofFn_get] at hprefix
    simpa only [List.get_eq_getElem, Fin.prod_univ_fun_getElem _ fun k ↦ ν {k}] using hprefix
  · have hne (T : LocallyFiniteTree) : T.truncate h ≠ t := by
      rintro rfl
      exact ht (LocallyFiniteTree.height_truncate_le h T)
    simp [hne]

/-- **Local limit of size-conditioned critical trees** (Janson, Theorem 7.1 (i); Abraham–Delmas,
Corollary 3.21). Let `ν` be an offspring law of mean one other than the point mass at `1`, of
span `d`. The BGW tree conditioned to have `n` vertices converges in distribution, for the local
topology, to Kesten's tree as `n → ∞` along `n ≡ 1` modulo `d`. No moment beyond the mean is
assumed. For the finitely many such `n` of probability `0`, the conditioned law is `0`. For the
point mass at `1` the statement fails: every conditioned law is `0`, while Kesten's tree is the
ray. -/
theorem tendsto_integral_sizeConditionedLaw (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1) (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun j : ℕ ↦
        ∫ t, g t.toLocallyFinite ∂ν.sizeConditionedLaw (ν.offspringSpan * j + 1)) atTop
      (𝓝 (∫ T, g T ∂kestenLaw ν)) := by
  have hmeas : Measurable (PlaneTree.toLocallyFinite : PlaneTree Unit → _) := measurable_from_top
  -- The conditioned laws are probability measures only for large sizes, from `d * J + 1` on.
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (eventually_bgwLaw_vertexCount_ne_zero
    (apply_singleton_zero_ne_zero_of_offspringMean_le_one hcrit.le h1))
  have (j : ℕ) : IsProbabilityMeasure (ν.sizeConditionedLaw (ν.offspringSpan * (j + J) + 1)) :=
    (isProbabilityMeasure_sizeConditionedLaw_iff ν).2 (hJ _ (Nat.le_add_left J j))
  have (j : ℕ) : IsProbabilityMeasure
      ((ν.sizeConditionedLaw (ν.offspringSpan * (j + J) + 1)).map PlaneTree.toLocallyFinite) :=
    (isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (kestenLaw ν) :=
    isProbabilityMeasure_kestenLaw_iff.2 (by simp [hcrit])
  rw [← tendsto_add_atTop_iff_nat J]
  simp_rw [← integral_map hmeas.aemeasurable g.continuous.aestronglyMeasurable]
  refine (tendsto_integral_iff_truncate _ _).2 (fun h t ↦ ?_) g
  simp_rw [map_apply hmeas (LocallyFiniteTree.measurableSet_setOf_truncate_eq h t)]
  exact (tendsto_add_atTop_iff_nat J).2
    (tendsto_sizeConditionedLaw_truncate_kestenLaw ν hcrit h1 h t)

/-- **Local limit of size-conditioned critical trees, on clopen sets.** Let `ν` be an offspring law
of mean one other than the point mass at `1`, of span `d`. For a set `A` of trees that is clopen for
the local topology, the probability that the BGW tree conditioned to have `n` vertices lies in `A`
converges, as `n → ∞` along `n ≡ 1` modulo `d`, to the probability that Kesten's tree lies in `A`.
The convergence can fail for a set that is only open: the set of the finite trees has probability
`0` for Kesten's tree. For the point mass at `1` every conditioned law is `0`, so it fails for the
set of all trees. -/
theorem tendsto_sizeConditionedLaw_preimage_toLocallyFinite (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1)
    {A : Set LocallyFiniteTree} (hA : IsClopen A) :
    Tendsto (fun j : ℕ ↦ ν.sizeConditionedLaw (ν.offspringSpan * j + 1)
      (PlaneTree.toLocallyFinite ⁻¹' A)) atTop (𝓝 (kestenLaw ν A)) := by
  have hmeas : Measurable (PlaneTree.toLocallyFinite : PlaneTree Unit → _) := measurable_from_top
  have : IsProbabilityMeasure (kestenLaw ν) :=
    isProbabilityMeasure_kestenLaw_iff.2 (by simp [hcrit])
  have h := tendsto_measure_of_isClopen_of_forall_integral_tendsto
    (μ := fun j ↦ (ν.sizeConditionedLaw (ν.offspringSpan * j + 1)).map PlaneTree.toLocallyFinite)
    (fun g ↦ by
      simpa only [integral_map hmeas.aemeasurable g.continuous.aestronglyMeasurable] using
        tendsto_integral_sizeConditionedLaw ν hcrit h1 g) hA
  simpa only [map_apply hmeas hA.1.measurableSet] using h

/-- **Local limit of critical trees conditioned on a large number of vertices** (Abraham–Delmas,
Theorem 3.7 (iii) and Corollary 3.21). Let `ν` be an offspring law of mean one, and let `A i` be
sets of sizes that tend to infinity: for every `n`, eventually all elements of `A i` are at least
`n`. The BGW tree conditioned on the event that its number of vertices belongs to `A i`, assumed to
have positive probability eventually, converges in distribution, for the local topology, to Kesten's
tree. No moment beyond the mean is assumed, and the span of `ν` plays no role.

The sets `A i` may contain `∞`. This only matters when `ν` is the point mass at `1`: then the tree
and Kesten's tree are both the ray. When `ν` is not a probability measure, `bgwLaw ν` is `0`, so no
event has positive probability. -/
theorem tendsto_integral_cond_vertexCount_mem (ν : Measure ℕ) (hcrit : ν.offspringMean = 1)
    {ι : Type*} {l : Filter ι} {A : ι → Set ℕ∞} (hA : Tendsto A l (𝓝 ⊤).smallSets)
    (hpos : ∀ᶠ i in l, bgwLaw ν {T : LocallyFiniteTree | T.vertexCount ∈ A i} ≠ 0)
    (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ T, g T ∂(bgwLaw ν)[|{T : LocallyFiniteTree | T.vertexCount ∈ A i}]) l
      (𝓝 (∫ T, g T ∂kestenLaw ν)) := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · -- Both sides are integrals for the zero measure.
    simp [bgwLaw_of_not_isProbabilityMeasure hν, kestenLaw_of_not_isProbabilityMeasure hν,
      ProbabilityTheory.cond_eq_zero_of_meas_eq_zero, tendsto_const_nhds]
  -- The conditioned tree has more vertices than any given finite tree.
  have hfin (t : PlaneTree Unit) : Tendsto (fun i ↦ (bgwLaw ν)[{t.toLocallyFinite} |
      {T : LocallyFiniteTree | T.vertexCount ∈ A i}]) l (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hA.eventually (eventually_smallSets_subset.2
      (lt_mem_nhds (ENat.natCast_lt_top t.size)))] with i hi
    have hdisj : {T : LocallyFiniteTree | T.vertexCount ∈ A i} ∩ {t.toLocallyFinite} = ∅ :=
      Set.inter_singleton_eq_empty.2 fun ht ↦ by simpa using hi ht
    have hmeas : MeasurableSet {T : LocallyFiniteTree | T.vertexCount ∈ A i} :=
      LocallyFiniteTree.measurable_vertexCount .of_discrete
    rw [cond_apply hmeas, hdisj, measure_empty, mul_zero]
  -- Restrict to the indices for which the conditioned law is a probability measure.
  let I := {i | bgwLaw ν {T : LocallyFiniteTree | T.vertexCount ∈ A i} ≠ 0}
  have (i : I) : IsProbabilityMeasure
      (bgwLaw ν)[|{T : LocallyFiniteTree | T.vertexCount ∈ A i}] :=
    cond_isProbabilityMeasure i.property
  refine (tendsto_comap'_iff (i := ((↑) : I → ι)) (by rwa [Subtype.range_coe])).1 ?_
  refine (tendsto_integral_kestenLaw_iff_graftSet (by simp [hcrit]) hcrit.le _).2
    ⟨fun t ↦ (hfin t).comp tendsto_comap, fun t x hx _ ↦ ?_⟩ g
  rw [hcrit, one_pow, div_one]
  exact (tendsto_cond_vertexCount_mem_bgwLaw_graftSet ν hcrit hA hpos hx).comp tendsto_comap

/-- **Local limit of critical trees conditioned on their number of vertices.** For an offspring law
`ν` of mean one other than the point mass at `1`, of span `d`, the BGW tree, a random locally finite
tree, conditioned on the event that it has `n` vertices converges in distribution, for the local
topology, to Kesten's tree as `n → ∞` along `n ≡ 1` modulo `d`. When `ν` is not a probability
measure, `bgwLaw ν` and `kestenLaw ν` are both `0` and the statement is trivial. -/
theorem tendsto_integral_cond_vertexCount (ν : Measure ℕ) (hcrit : ν.offspringMean = 1)
    (h1 : ν {1} ≠ 1) (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun j : ℕ ↦ ∫ T, g T ∂(bgwLaw ν)[|{T : LocallyFiniteTree |
        T.vertexCount = (ν.offspringSpan * j + 1 : ℕ)}]) atTop
      (𝓝 (∫ T, g T ∂kestenLaw ν)) := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · -- Both sides are integrals for the zero measure.
    simp [bgwLaw_of_not_isProbabilityMeasure hν, kestenLaw_of_not_isProbabilityMeasure hν,
      ProbabilityTheory.cond_eq_zero_of_meas_eq_zero]
  have hsize : Tendsto (fun j : ℕ ↦ ((ν.offspringSpan * j + 1 : ℕ) : ℕ∞)) atTop (𝓝 ⊤) :=
    ENat.tendsto_natCast_nhds_top.comp (tendsto_offspringSpan_mul_add_one (by simp [hcrit]))
  have hpos := eventually_bgwLaw_vertexCount_ne_zero
    (apply_singleton_zero_ne_zero_of_offspringMean_le_one hcrit.le h1)
  simp only [← Set.mem_singleton_iff (a := LocallyFiniteTree.vertexCount _)] at hpos ⊢
  exact tendsto_integral_cond_vertexCount_mem ν hcrit
    ((hsize.Icc hsize).congr fun _ ↦ Set.Icc_self _) hpos g

/-- **Local limit of critical trees conditioned to have many vertices** (Abraham–Delmas,
Corollary 3.21). For an offspring law `ν` of mean one, the BGW tree conditioned to have at least `n`
vertices converges in distribution, for the local topology, to Kesten's tree as `n → ∞`. The limit
is along all `n`, whatever the span of `ν`. The point mass at `1` is not excluded: both trees are
then the ray. -/
theorem tendsto_integral_cond_le_vertexCount (ν : Measure ℕ) (hcrit : ν.offspringMean = 1)
    (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ T, g T ∂(bgwLaw ν)[|{T : LocallyFiniteTree |
        (n : ℕ∞) ≤ T.vertexCount}]) atTop (𝓝 (∫ T, g T ∂kestenLaw ν)) := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · -- Both sides are integrals for the zero measure.
    simp [bgwLaw_of_not_isProbabilityMeasure hν, kestenLaw_of_not_isProbabilityMeasure hν,
      ProbabilityTheory.cond_eq_zero_of_meas_eq_zero]
  simpa only [Set.mem_Ici] using tendsto_integral_cond_vertexCount_mem ν hcrit
    (A := fun n : ℕ ↦ Set.Ici (n : ℕ∞))
    ((ENat.tendsto_natCast_nhds_top.Icc tendsto_const_nhds).congr fun n ↦ Set.Icc_top)
    (.of_forall (bgwLaw_setOf_le_vertexCount_ne_zero (by simp [hcrit]))) g

/-- **The root degree of large size-conditioned critical trees.** For an offspring law `ν` of mean
one other than the point mass at `1`, of span `d`, the root of the BGW tree conditioned to have `n`
vertices has `k` children with probability tending to `k ν {k}`, as `n → ∞` along `n ≡ 1` modulo
`d`. This is the size-biased offspring law, the law of the root degree of Kesten's tree. -/
theorem tendsto_sizeConditionedLaw_length_children_eq (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1) (k : ℕ) :
    Tendsto (fun j : ℕ ↦ ν.sizeConditionedLaw (ν.offspringSpan * j + 1)
      {s | s.children.length = k}) atTop (𝓝 (k * ν {k})) := by
  have hroot : kestenLaw ν {T : LocallyFiniteTree | T.rootDegree = k} = k * ν {k} := by
    have h := map_rootDegree_kestenLaw_singleton ν k
    rwa [map_apply LocallyFiniteTree.measurable_rootDegree (measurableSet_singleton k), hcrit,
      div_one, Set.preimage_singleton] at h
  have hlim := tendsto_sizeConditionedLaw_preimage_toLocallyFinite ν hcrit h1
    ((isClopen_discrete {k}).preimage LocallyFiniteTree.continuous_rootDegree)
  simpa [← hroot, ← Set.preimage_comp, Function.comp_def, Set.preimage] using hlim

end MeasureTheory.Measure

namespace TauCeti.Probability

/-- **Local limit of simply generated trees with a critical tilt** (Janson, Theorem 7.1 (i)). Let
`w` be a weight sequence whose tilted law at `τ`, with mass proportional to `w k * τ ^ k` at `k`,
has mean one and is not the point mass at `1`. Then the simply generated tree of `w` with `n`
vertices converges in distribution, for the local topology, to Kesten's tree of this tilted law, as
`n → ∞` along `n ≡ 1` modulo its span. When `w 0 ≠ 0` and `w k ≠ 0` for some `k ≥ 2`, such a `τ`
exists exactly when the supremum of the means of the tilted laws of `w` is at least one, by
`TauCeti.Probability.exists_offspringMean_tiltedLaw_eq_one_iff`. -/
theorem tendsto_integral_simplyGeneratedLaw {w : ℕ → ℝ≥0∞} {τ : ℝ≥0∞}
    (hcrit : (tiltedLaw w τ).offspringMean = 1) (h1 : tiltedLaw w τ {1} ≠ 1)
    (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun j : ℕ ↦ ∫ t, g t.toLocallyFinite
        ∂PlaneTree.simplyGeneratedLaw w ((tiltedLaw w τ).offspringSpan * j + 1)) atTop
      (𝓝 (∫ T, g T ∂(tiltedLaw w τ).kestenLaw)) := by
  have hlaw := sizeConditionedLaw_tiltedLaw_of_offspringMean_ne_zero (hcrit.trans_ne one_ne_zero)
  have := (hlaw 0).1
  simpa only [(hlaw _).2] using Measure.tendsto_integral_sizeConditionedLaw _ hcrit h1 g

end TauCeti.Probability
