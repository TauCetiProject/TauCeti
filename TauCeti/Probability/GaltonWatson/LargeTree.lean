/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.HeightFunction
public import TauCeti.Probability.GaltonWatson.ConditionedTree
import TauCeti.Data.Finset.Max
import TauCeti.Probability.GaltonWatson.PrefixDomination
import TauCeti.Probability.GaltonWatson.Regeneration
import TauCeti.Probability.GaltonWatson.TailBounds
import TauCeti.Probability.ProductMeasure

/-!
# A tree with at least `n` vertices inside a forest

Let `ν` be an offspring law and let `x 0, x 1, …` be independent of law `ν`. The walk `S` with steps
`x i - 1` codes a forest of independent Bienaymé–Galton–Watson (BGW) trees in depth-first order. A
tree starts at time `m` when `S m < S j` for every `j < m`, and it has at least `n` vertices when
moreover `S m ≤ S (m + j)` for every `j < n`. This file transfers estimates for the forest to one
tree `T` conditioned to have at least `n` vertices, that is, to `x` conditioned on `S ≥ 0` before
time `n`. For every event `E`,

`n P(|T| ≥ n, x ∈ E) ≤ E[min |T| n] P(for some m < n, a tree with at least n vertices starts at
time m, and its offspring sequence from time m on is in E)`,

for every offspring law. If `ν` has mean at least `1` and finite variance, then `E[min |T| n]` is at
most `C n P(|T| ≥ n)`, so for `n ≥ 1` the probability of `E` for the conditioned tree is at most `C`
times the last probability, with a constant `C` that does not depend on `n` or `E`.

This is applied to the height process `H` of the forest. If a tree starts at time `m`, then from
this time on `H` is the height process of the remaining offspring sequence, and `S` minus its
running minimum `I` is the walk of the tree as long as it is explored. Hence, for all real `c` and
`δ`, the probability that `|H k - c S k| > δ` for some `k < n`, for the tree conditioned to have at
least `n` vertices, is at most `C` times the probability that `|H k - c (S k - I k)| > δ` for some
`k < 2 n`, for the forest. For critical `ν` of finite variance the same holds, up to time `a n` with
`a < 1`, for the tree conditioned to have exactly `n` vertices.

The proof of the first bound decomposes the walk at its first minimum on `[0, i]`, for each `i < n`:
at this time a tree starts, and it has more vertices than there are steps left. Duquesne and Le Gall
use instead the scaling limit of the walk and the height process, and the first tree of the forest
that reaches a given height; they remark that the method applies to a tree with at least `n`
vertices. This case is Theorem 2 of Kortchemski, whose Lemma 4 is about exactly `n` vertices.

## Main results

* `MeasureTheory.Measure.natCast_mul_infinitePi_forall_nonneg_inter_le`: the displayed bound.
* `MeasureTheory.Measure.exists_cond_forall_nonneg_forestWalk_le`: a tree with at least `n` vertices
  is dominated by the forest.
* `MeasureTheory.Measure.exists_cond_forestHeight_sub_le`: the height process against the walk, for
  a tree with at least `n` vertices.
* `MeasureTheory.Measure.exists_sizeConditionedLaw_heights_sub_le`: the same for a tree with exactly
  `n` vertices, up to time `a n`.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching processes*,
  Astérisque 281 (2002), Proposition 2.5.2, its proof and the remark after it.
* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, arXiv:1109.4138v3, Theorem 2 and Lemma 4, pp. 10–11.
-/

public section

open Finset ProbabilityTheory TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable (ν : Measure ℕ)

/-- Whether the walk at time `m` is strictly below its earlier values depends only on the first `m`
offspring numbers. -/
private theorem mem_setOf_forall_forestWalk_lt_iff {m : ℕ} {x y : ℕ → ℕ} (h : ∀ k < m, x k = y k) :
    x ∈ {x | ∀ j < m, forestWalk x m < forestWalk x j} ↔
      y ∈ {x | ∀ j < m, forestWalk x m < forestWalk x j} :=
  forall₂_congr fun j hj ↦ by
    have hj' : forestWalk x j = forestWalk y j := dependsOn_forestWalk hj.le h
    have hm : forestWalk x m = forestWalk y m := dependsOn_forestWalk le_rfl h
    rw [hj', hm]

/-- Decomposition at the first minimum `m` of the walk on `[0, n]`: the walk at time `m` is strictly
below its earlier values, and the walk coded by the following offspring numbers is nonnegative up to
time `n - m`. -/
private theorem one_le_sum_range_mul [IsProbabilityMeasure ν] (n : ℕ) :
    1 ≤ ∑ m ∈ range (n + 1),
      infinitePi (fun _ : ℕ ↦ ν) {x | ∀ j < m, forestWalk x m < forestWalk x j} *
        infinitePi (fun _ : ℕ ↦ ν) {x | ∀ j < n - m + 1, 0 ≤ forestWalk x j} := by
  simp only [← infinitePi_inter_preimage_shift_eq_mul
    fun _ _ h ↦ mem_setOf_forall_forestWalk_lt_iff h]
  rw [← measure_univ (μ := infinitePi fun _ : ℕ ↦ ν)]
  refine (measure_mono fun x _ ↦ ?_).trans (measure_biUnion_finset_le _ _)
  obtain ⟨m, hm, hmin⟩ := exists_lexMin (range (n + 1)) nonempty_range_add_one (forestWalk x) id
  rw [mem_range] at hm
  simp only [Set.mem_iUnion]
  refine ⟨m, mem_range.2 hm, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · exact lt_of_not_ge fun h ↦ hj.not_ge ((hmin j (mem_range.2 (by omega))).2 h)
  · have := (hmin (m + j) (mem_range.2 (by omega))).1
    rwa [forestWalk_add, le_add_iff_nonneg_right] at this

/-- The events that a tree starts at time `m` and has at least `n` vertices are disjoint for
`m < n`, so their traces on any set have total mass at most that of the set. -/
private theorem sum_range_mul_le (n : ℕ) (E : Set (ℕ → ℕ)) :
    ∑ m ∈ range n, infinitePi (fun _ : ℕ ↦ ν) {x | ∀ j < m, forestWalk x m < forestWalk x j} *
        infinitePi (fun _ : ℕ ↦ ν) ({x | ∀ j < n, 0 ≤ forestWalk x j} ∩ E) ≤
      infinitePi (fun _ : ℕ ↦ ν) {x | ∃ m < n, (∀ j < m, forestWalk x m < forestWalk x j) ∧
        (∀ j < n, forestWalk x m ≤ forestWalk x (m + j)) ∧ (fun j ↦ x (m + j)) ∈ E} := by
  set P := infinitePi fun _ : ℕ ↦ ν
  set U := {x : ℕ → ℕ | ∃ m < n, (∀ j < m, forestWalk x m < forestWalk x j) ∧
    (∀ j < n, forestWalk x m ≤ forestWalk x (m + j)) ∧ (fun j ↦ x (m + j)) ∈ E}
  let B (m : ℕ) : Set (ℕ → ℕ) := {x | (∀ j < m, forestWalk x m < forestWalk x j) ∧
    ∀ j < n, forestWalk x m ≤ forestWalk x (m + j)}
  have hB (m : ℕ) : MeasurableSet (B m) := by
    have (j : ℕ) : Measurable fun x ↦ forestWalk x j := by fun_prop
    measurability
  -- If trees start at the times `m < m' < n`, the first one has at most `m' - m < n` vertices.
  have hlt {m m' : ℕ} (hm' : m' < n) (h : m < m') : Disjoint (B m) (B m') :=
    Set.disjoint_left.2 fun x hx hx' ↦ by
      have h1 := hx.2 (m' - m) (by omega)
      rw [Nat.add_sub_cancel' h.le] at h1
      exact h1.not_gt (hx'.1 m h)
  have hdisj : Set.Pairwise (range n : Set ℕ) (Function.onFun (AEDisjoint (P.restrict U)) B) :=
    fun m hm m' hm' hne ↦ by
      rcases hne.lt_or_gt with h | h
      · exact (hlt (mem_range.1 hm') h).aedisjoint
      · exact (hlt (mem_range.1 hm) h).symm.aedisjoint
  calc _ ≤ ∑ m ∈ range n, P.restrict U (B m) := by
        refine sum_le_sum fun m hm ↦ ?_
        rw [← infinitePi_inter_preimage_shift_eq_mul
          fun _ _ h ↦ mem_setOf_forall_forestWalk_lt_iff h, restrict_apply (hB m)]
        refine measure_mono fun x hx ↦ ?_
        obtain ⟨h1, h2, h3⟩ := hx
        have h2' : ∀ j < n, forestWalk x m ≤ forestWalk x (m + j) := fun j hj ↦ by
          rw [forestWalk_add, le_add_iff_nonneg_right]
          exact h2 j hj
        exact ⟨⟨h1, h2'⟩, m, mem_range.1 hm, h1, h2', h3⟩
    _ ≤ P.restrict U Set.univ :=
        sum_measure_le_measure_univ (fun m _ ↦ (hB m).nullMeasurableSet) hdisj
    _ = P U := restrict_apply_univ U

/-- **A large tree inside a forest.** Let `x` be a sequence of independent offspring numbers of law
`ν`, let `S` be the walk with steps `x i - 1`, and let `|T|` be the number of vertices of one BGW
tree. For every `n` and every set `E` of sequences, `n` times the probability that `S` is
nonnegative before time `n` and `x ∈ E` is at most the mean of `min |T| n`, written as the sum of
`P(|T| ≥ k + 1)` over `k < n`, times the probability that, for some `m < n`, a tree with at least
`n` vertices starts at time `m` and the sequence `x` read from time `m` on is in `E`. The set `E`
need not be measurable. -/
theorem natCast_mul_infinitePi_forall_nonneg_inter_le (n : ℕ) (E : Set (ℕ → ℕ)) :
    n * infinitePi (fun _ : ℕ ↦ ν) ({x | ∀ j < n, 0 ≤ forestWalk x j} ∩ E) ≤
      (∑ k ∈ range n, bgwLaw ν {T | ((k + 1 : ℕ) : ℕ∞) ≤ T.vertexCount}) *
        infinitePi (fun _ : ℕ ↦ ν) {x | ∃ m < n, (∀ j < m, forestWalk x m < forestWalk x j) ∧
          (∀ j < n, forestWalk x m ≤ forestWalk x (m + j)) ∧ (fun j ↦ x (m + j)) ∈ E} := by
  by_cases hP : IsProbabilityMeasure ν
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ ν) fun h ↦ hP (h 0)]
  simp only [bgwLaw_setOf_le_vertexCount]
  set P := infinitePi fun _ : ℕ ↦ ν
  set u : ℕ → ℝ≥0∞ := fun m ↦ P {x | ∀ j < m, forestWalk x m < forestWalk x j}
  set p : ℕ → ℝ≥0∞ := fun k ↦ P {x | ∀ j < k, 0 ≤ forestWalk x j}
  have hn : (n : ℝ≥0∞) ≤ (∑ k ∈ range n, p (k + 1)) * ∑ m ∈ range n, u m := by
    calc (n : ℝ≥0∞) = ∑ _i ∈ range n, 1 := by simp
      _ ≤ ∑ i ∈ range n, ∑ m ∈ range (i + 1), u m * p (i - m + 1) :=
          sum_le_sum fun i _ ↦ one_le_sum_range_mul ν i
      _ = ∑ m ∈ range n, ∑ k ∈ range (n - m), u m * p (k + 1) :=
          sum_range_diag_flip n fun m k ↦ u m * p (k + 1)
      _ ≤ ∑ m ∈ range n, ∑ k ∈ range n, u m * p (k + 1) := by
          gcongr
          exact Nat.sub_le n _
      _ = _ := by rw [mul_comm, sum_mul_sum]
  refine (mul_le_mul_left hn _).trans ?_
  rw [mul_assoc, sum_mul (range n) u]
  exact mul_le_mul_right (sum_range_mul_le ν n E) _

variable {ν}

/-- **A tree with at least `n` vertices is dominated by the forest.** Let `ν` be an offspring law of
mean at least `1` and finite variance, let `x` be a sequence of independent letters of law `ν` and
let `S` be the walk with steps `x i - 1`. There is a constant `C` such that, for all `n ≠ 0` and
every set `E` of sequences, the probability of `x ∈ E` conditionally on `S` being nonnegative before
time `n` is at most `C` times the probability that, for some `m < n`, a tree with at least `n`
vertices starts at time `m` and the sequence `x` read from time `m` on is in `E`. For `n = 0` the
second event is empty. -/
theorem exists_cond_forall_nonneg_forestWalk_le (hmean : 1 ≤ ν.offspringMean)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    ∃ C : ℝ≥0, ∀ n ≠ 0, ∀ E : Set (ℕ → ℕ),
      (infinitePi fun _ : ℕ ↦ ν)[|{x | ∀ j < n, 0 ≤ forestWalk x j}] E ≤
        C * infinitePi (fun _ : ℕ ↦ ν) {x | ∃ m < n, (∀ j < m, forestWalk x m < forestWalk x j) ∧
          (∀ j < n, forestWalk x m ≤ forestWalk x (m + j)) ∧ (fun j ↦ x (m + j)) ∈ E} := by
  by_cases hP : IsProbabilityMeasure ν
  swap
  · exact ⟨0, fun n _ E ↦ by simp [ProbabilityTheory.cond,
      TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
        (μ := fun _ : ℕ ↦ ν) fun h ↦ hP (h 0)]⟩
  obtain ⟨C, hC⟩ := exists_sum_range_bgwLaw_setOf_le_vertexCount_le hmean hν
  refine ⟨C, fun n hn E ↦ ?_⟩
  have h := (natCast_mul_infinitePi_forall_nonneg_inter_le ν n E).trans (mul_le_mul_left (hC n) _)
  rw [bgwLaw_setOf_le_vertexCount] at h
  set P := infinitePi fun _ : ℕ ↦ ν
  set F := {x : ℕ → ℕ | ∀ j < n, 0 ≤ forestWalk x j}
  have hF : MeasurableSet F := by
    have (j : ℕ) : Measurable fun x ↦ forestWalk x j := by fun_prop
    measurability
  have h' : P (F ∩ E) ≤ P F * (C * P {x | ∃ m < n, (∀ j < m, forestWalk x m < forestWalk x j) ∧
      (∀ j < n, forestWalk x m ≤ forestWalk x (m + j)) ∧ (fun j ↦ x (m + j)) ∈ E}) :=
    (ENNReal.mul_le_mul_iff_right (by simpa using hn) (ENNReal.natCast_ne_top n)).1
      (h.trans_eq (by ring))
  rw [cond_apply hF, ← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_le_of_le_mul' h'

/-- **The height process against the walk, for a tree with at least `n` vertices.** Let `ν` be an
offspring law of mean at least `1` and finite variance, let `S` be the walk of a sequence of
independent letters of law `ν`, `I` its running minimum and `H` its height process. There is a
constant `C` such that, for all `n`, `c` and `δ`, the probability that `|H k - c S k| > δ` for some
`k < n`, conditionally on `S` being nonnegative before time `n`, is at most `C` times the
probability that `|H k - c (S k - I k)| > δ` for some `k < 2 n`, without conditioning. -/
theorem exists_cond_forestHeight_sub_le (hmean : 1 ≤ ν.offspringMean)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    ∃ C : ℝ≥0, ∀ (n : ℕ) (c δ : ℝ),
      (infinitePi fun _ : ℕ ↦ ν)[|{x | ∀ j < n, 0 ≤ forestWalk x j}]
          {x | ∃ k < n, δ < |forestHeight x k - c * forestWalk x k|} ≤
        C * infinitePi (fun _ : ℕ ↦ ν) {x | ∃ k < 2 * n, δ < |forestHeight x k - c *
          (forestWalk x k - (range (k + 1)).inf' nonempty_range_add_one (forestWalk x))|} := by
  obtain ⟨C, hC⟩ := exists_cond_forall_nonneg_forestWalk_le hmean hν
  refine ⟨C, fun n c δ ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  refine (hC n hn _).trans (mul_le_mul_right (measure_mono ?_) _)
  rintro x ⟨m, hm, hlt, hle, k, hk, hδ⟩
  refine ⟨m + k, by omega, ?_⟩
  -- The minimum of the walk up to time `m + k` is its value at the time `m`.
  have hinf : (range (m + k + 1)).inf' nonempty_range_add_one (forestWalk x) = forestWalk x m := by
    refine le_antisymm (inf'_le _ (mem_range.2 (by omega))) (le_inf' _ _ fun j hj ↦ ?_)
    rcases lt_or_ge j m with hjm | hjm
    · exact (hlt j hjm).le
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjm
      exact hle i (by rw [mem_range] at hj; omega)
  rwa [hinf, forestHeight_add_of_forall_lt hlt, forestWalk_add, Int.cast_add, add_sub_cancel_left]

/-- **The height function against the Łukasiewicz path, for a tree with `n` vertices.** Let `ν` be a
critical offspring law of finite variance and let `a < 1`. There is a constant `C` such that, for
all `n`, `c` and `δ`, the probability that the height function `h` and the Łukasiewicz path `W` of
the tree conditioned to have `n` vertices satisfy `|h k - c W k| > δ` for some `k ≤ a n` is at most
`C` times the probability that, for the height process `H`, the walk `S` and its running minimum `I`
of a sequence of independent letters of law `ν`, `|H k - c (S k - I k)| > δ` for some `k < 2 n`.
The left side is `0` when the BGW tree has `n` vertices with probability `0`. -/
theorem exists_sizeConditionedLaw_heights_sub_le [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) {a : ℝ} (ha : a < 1) :
    ∃ C : ℝ≥0, ∀ (n : ℕ) (c δ : ℝ),
      ν.sizeConditionedLaw n {t | ∃ k : ℕ, (k : ℝ) ≤ a * n ∧
          δ < |(t.heights.getD k 0 : ℝ) - c * t.degrees.lukasiewiczPath k|} ≤
        C * infinitePi (fun _ : ℕ ↦ ν) {x | ∃ k < 2 * n, δ < |forestHeight x k - c *
          (forestWalk x k - (range (k + 1)).inf' nonempty_range_add_one (forestWalk x))|} := by
  obtain ⟨C₁, hC₁⟩ := exists_cond_forestHeight_sub_le hcrit.ge hν
  obtain ⟨C₂, hC₂⟩ := exists_sizeConditionedLaw_take_le hcrit hν ha
  refine ⟨C₂ * C₁, fun n c δ ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases lt_or_ge a 0 with ha0 | ha0
  · have hempty (k : ℕ) : ¬(k : ℝ) ≤ a * n :=
      not_le.2 ((mul_neg_of_neg_of_pos ha0 hn').trans_le k.cast_nonneg)
    simp [hempty]
  set K := ⌊a * n⌋₊
  have hK : (K : ℝ) ≤ a * n := Nat.floor_le (by positivity)
  have hKn : K < n := by exact_mod_cast hK.trans_lt (mul_lt_of_lt_one_left hn' ha)
  have hle {k : ℕ} : (k : ℝ) ≤ a * n ↔ k ≤ K := (Nat.le_floor_iff (by positivity)).symm
  let A : Set (List ℕ) := {w | ∃ k ≤ K,
    δ < |(forestHeight (fun j ↦ w.getD j 0) k : ℝ) - c * w.lukasiewiczPath k|}
  rw [ENNReal.coe_mul, mul_assoc]
  calc _ ≤ ν.sizeConditionedLaw n {t | t.degrees.take K ∈ A} := by
        refine measure_mono_ae ?_
        filter_upwards [ae_size_eq_sizeConditionedLaw ν n] with t ht
        rintro ⟨k, hk, hδ⟩
        rw [hle] at hk
        refine ⟨k, hk, ?_⟩
        have hH : forestHeight (fun j ↦ (t.degrees.take K).getD j 0) k = t.heights.getD k 0 := by
          rw [← t.forestHeight_degrees (by omega)]
          exact dependsOn_forestHeight k fun j hj ↦ by
            simp [List.getD_eq_getElem?_getD, (Set.mem_Iio.1 hj).trans_le hk]
        have hW : (t.degrees.take K).lukasiewiczPath k = t.degrees.lukasiewiczPath k := by
          rw [List.lukasiewiczPath_def, List.take_take, min_eq_left hk, ← List.lukasiewiczPath_def]
        rwa [hH, hW]
    _ ≤ C₂ * _ := hC₂ n K hK A
    _ ≤ _ := by
        gcongr
        refine (measure_mono ?_).trans (hC₁ n c δ)
        rintro x ⟨k, hk, hδ⟩
        refine ⟨k, hk.trans_lt hKn, ?_⟩
        have hH : forestHeight (fun j ↦ ((List.range K).map x).getD j 0) k = forestHeight x k :=
          dependsOn_forestHeight k fun j hj ↦ by
            simp [List.getD_eq_getElem?_getD, (Set.mem_Iio.1 hj).trans_le hk]
        rwa [hH, lukasiewiczPath_eq_forestWalk (x := x) (PiNat.mem_wordCylinder_map_range _ _)
          (by simpa using hk)] at hδ

end MeasureTheory.Measure
