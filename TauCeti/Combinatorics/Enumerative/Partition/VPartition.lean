/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import TauCeti.Combinatorics.Enumerative.Partition.BoundedGenFun
public import TauCeti.Combinatorics.Young.Diagram
public import TauCeti.Combinatorics.Young.Staircase

import TauCeti.Combinatorics.Enumerative.Partition.WeightedGenFun
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.Data.Nat.Triangle

/-!
# Double partitions, V-partitions and Stanley's sieve

A *double partition* of `n` is a pair of partitions of total size `n`, and a *V-partition* of `n` is
a root `c` together with two partitions, all of whose parts are at most `c`, of total size `n`.
V-partitions are unimodal sequences with a marked largest entry. Partitions are represented by their
Young diagrams.

Attaching the larger of the two first rows of a double partition as a root gives a surjection onto
V-partitions that is not injective. Its defect is measured by the V-partitions whose left branch
starts with a strict descent below the root, and repeating the argument with staircases added to the
left diagram gives a sieve. The number `v(n)` of V-partitions is therefore an alternating sum of
numbers `d(m)` of double partitions,

`v(n) = d(n) - d(n - 1) + d(n - 3) - d(n - 6) + ⋯`,

in which the subtracted numbers are the triangular numbers `(i + 1).choose 2 = i (i + 1) / 2`.
Equivalently `∑ v(n) qⁿ = θ(q) P(q)²`, where `P` is the partition series and
`θ(q) = ∑ (-1)^i q^(i (i + 1) / 2)`.

## Main definitions

* `TauCeti.doublePartitions n`: pairs of Young diagrams with `n` cells in total.
* `TauCeti.vPartitions n`: V-partitions of `n`, as triples `(c, μ, ν)`.
* `TauCeti.strictVPartitions i n`: V-partitions of `n` whose root and first `i` left rows strictly
  decrease.
* `TauCeti.vPartitionMap i`: the sieve map from double partitions to V-partitions, which adds a
  staircase to the first `i + 1` rows of the left diagram and makes the larger first row the root.
  For `i = 0` no cells are added.
* `TauCeti.triangularSignSeries R`: the series `∑ (-1)^i X^(i (i + 1) / 2)`.

## Main results

* `TauCeti.ncard_vPartitionMap_fiber_eq_two` and `TauCeti.ncard_vPartitionMap_fiber_eq_one`: the
  fibres of the sieve maps.
* `TauCeti.ncard_vPartitions_eq_sum`: the sieve formula for `v(n)`.
* `TauCeti.mk_ncard_doublePartitions`: `∑ d(n) qⁿ = P(q)²`.
* `TauCeti.ncard_vPartitions_eq_sum_coeff`: `∑ v(n) qⁿ = ∑ q^k P_k(q)²`, where `P_k` is the series
  of partitions with parts at most `k`.
* `TauCeti.mk_ncard_vPartitions`: `∑ v(n) qⁿ = θ(q) P(q)²`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Cambridge University Press,
  2012, Section 2.5, (2.26)--(2.29) and Proposition 2.5.1.
* F. C. Auluck, *On some new types of partitions associated with generalized Ferrers graphs*,
  Proc. Cambridge Philos. Soc. 47 (1951), 679--686.
* C. Defant, the Axiom formalization of Stanley's *Enumerative Combinatorics* in Lean 4,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0:
  `EnumerativeCombinatorics/Partition/UnimodalSequence.lean`, with `DoublePartition.lean` and
  `GammaFiber.lean` in the same directory, also proves Proposition 2.5.1 by this sieve, for
  partitions as multisets and series over `ℚ`. Here the partitions are Young diagrams, and the
  series have coefficients in any commutative ring.
-/

public section

open Finset PowerSeries

namespace TauCeti

/-! ### Double partitions and V-partitions -/

/-- The double partitions of `n`: pairs of Young diagrams with `n` cells in total. -/
def doublePartitions (n : ℕ) : Set (YoungDiagram × YoungDiagram) :=
  {p | p.1.card + p.2.card = n}

/-- The V-partitions of `n`: triples `(c, μ, ν)` of a root `c` and two Young diagrams whose rows
have length at most `c`, with `c + μ.card + ν.card = n`. -/
def vPartitions (n : ℕ) : Set (ℕ × YoungDiagram × YoungDiagram) :=
  {v | v.2.1.rowLen 0 ≤ v.1 ∧ v.2.2.rowLen 0 ≤ v.1 ∧ v.1 + v.2.1.card + v.2.2.card = n}

/-- The V-partitions `(c, μ, ν)` of `n` whose root and first `i` left rows strictly decrease:
`c > μ.rowLen 0 > ⋯ > μ.rowLen (i - 1)`. For `i = 0` this is no condition. -/
def strictVPartitions (i n : ℕ) : Set (ℕ × YoungDiagram × YoungDiagram) :=
  {v ∈ vPartitions n | (0 < i → v.2.1.rowLen 0 < v.1) ∧ StrictAntiOn v.2.1.rowLen (Set.Iio i)}

variable {i n : ℕ} {p : YoungDiagram × YoungDiagram} {v : ℕ × YoungDiagram × YoungDiagram}

@[simp]
theorem mem_doublePartitions_iff : p ∈ doublePartitions n ↔ p.1.card + p.2.card = n :=
  Iff.rfl

@[simp]
theorem mem_vPartitions_iff :
    v ∈ vPartitions n ↔
      v.2.1.rowLen 0 ≤ v.1 ∧ v.2.2.rowLen 0 ≤ v.1 ∧ v.1 + v.2.1.card + v.2.2.card = n :=
  Iff.rfl

@[simp]
theorem mem_strictVPartitions_iff :
    v ∈ strictVPartitions i n ↔ v ∈ vPartitions n ∧ (0 < i → v.2.1.rowLen 0 < v.1) ∧
      StrictAntiOn v.2.1.rowLen (Set.Iio i) :=
  Iff.rfl

theorem strictVPartitions_subset_vPartitions (i n : ℕ) : strictVPartitions i n ⊆ vPartitions n :=
  fun _ h ↦ h.1

/-- With no strict descent required, every V-partition is allowed. -/
@[simp]
theorem strictVPartitions_zero (n : ℕ) : strictVPartitions 0 n = vPartitions n := by
  ext v
  simp [StrictAntiOn]

/-- Requiring more strict descents leaves fewer V-partitions. -/
theorem strictVPartitions_antitone (n : ℕ) : Antitone fun i ↦ strictVPartitions i n :=
  fun _ _ hij _ h ↦
    ⟨h.1, fun hi ↦ h.2.1 (hi.trans_le hij), h.2.2.mono (Set.Iio_subset_Iio hij)⟩

/-! ### The sieve maps -/

/-- The sieve map with index `i`. It adds `i - k` cells to row `k` of the left diagram for `k ≤ i`,
and then removes the larger of the two first rows and makes it the root, preferring the left one
when they are equal. This is Stanley's `Γ_(i + 1)`. -/
def vPartitionMap (i : ℕ) (p : YoungDiagram × YoungDiagram) : ℕ × YoungDiagram × YoungDiagram :=
  let μ := p.1.addStaircase (i + 1)
  if p.2.rowLen 0 ≤ μ.rowLen 0 then (μ.rowLen 0, μ.dropRows 1, p.2)
  else (p.2.rowLen 0, μ, p.2.dropRows 1)

/-- The sieve map when the root comes from the left diagram. -/
theorem vPartitionMap_of_le (h : p.2.rowLen 0 ≤ p.1.rowLen 0 + i) :
    vPartitionMap i p =
      (p.1.rowLen 0 + i, (p.1.addStaircase (i + 1)).dropRows 1, p.2) := by
  simp [vPartitionMap, YoungDiagram.betaNumber_def, h]

/-- The sieve map when the root comes from the right diagram. -/
theorem vPartitionMap_of_lt (h : p.1.rowLen 0 + i < p.2.rowLen 0) :
    vPartitionMap i p = (p.2.rowLen 0, p.1.addStaircase (i + 1), p.2.dropRows 1) := by
  simp [vPartitionMap, YoungDiagram.betaNumber_def, h.not_ge]

/-- The sieve map with index `0` adds no cells: when the root comes from the left diagram, it takes
off the first row of that diagram. -/
@[simp]
theorem vPartitionMap_zero_of_le (h : p.2.rowLen 0 ≤ p.1.rowLen 0) :
    vPartitionMap 0 p = (p.1.rowLen 0, p.1.dropRows 1, p.2) := by
  simpa using vPartitionMap_of_le (i := 0) h

/-- The sieve map with index `0` adds no cells: when the root comes from the right diagram, it takes
off the first row of that diagram. -/
@[simp]
theorem vPartitionMap_zero_of_lt (h : p.1.rowLen 0 < p.2.rowLen 0) :
    vPartitionMap 0 p = (p.2.rowLen 0, p.1, p.2.dropRows 1) := by
  simpa using vPartitionMap_of_lt (i := 0) h

private theorem surjOn_vPartitionMap_of_le (i n : ℕ) :
    Set.SurjOn (vPartitionMap i) {p ∈ doublePartitions n | p.2.rowLen 0 ≤ p.1.rowLen 0 + i}
      (strictVPartitions i (n + (i + 1).choose 2)) := by
  rintro ⟨c, α, β⟩ ⟨⟨hα, hβ, hn⟩, h0, hanti⟩
  dsimp only at hα hβ hn h0 hanti
  obtain ⟨ρ, ⟨hρ0, hρ⟩, -⟩ := YoungDiagram.existsUnique_rowLen_zero_eq_and_dropRows_one_eq hα
  have hrow (k : ℕ) : ρ.rowLen (k + 1) = α.rowLen k := by
    rw [← hρ, YoungDiagram.rowLen_dropRows, Nat.add_comm]
  obtain ⟨μ, rfl⟩ : ρ ∈ Set.range fun μ ↦ YoungDiagram.addStaircase μ (i + 1) := by
    refine YoungDiagram.mem_range_addStaircase_iff.mpr fun a ha b hb hab ↦ ?_
    rw [Set.mem_Iio] at ha hb
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hab)
    cases a with
    | zero =>
      rw [hrow, hρ0]
      exact (α.rowLen_anti 0 b b.zero_le).trans_lt (h0 (by omega))
    | succ a =>
      rw [hrow, hrow]
      exact hanti (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) (by omega)
  have hcard := (μ.addStaircase (i + 1)).card_eq_sum_range_rowLen_add_card_dropRows 1
  rw [sum_range_one] at hcard
  have hc : μ.rowLen 0 + i = c := by simpa [YoungDiagram.betaNumber_def] using hρ0
  simp only [hρ, hρ0, YoungDiagram.card_addStaircase] at hcard
  have hle : β.rowLen 0 ≤ μ.rowLen 0 + i := by rw [hc]; exact hβ
  refine ⟨(μ, β), ⟨?_, hle⟩, ?_⟩
  · simp only [mem_doublePartitions_iff]
    omega
  · rw [vPartitionMap_of_le hle, hc]
    exact congrArg (fun x ↦ (c, x, β)) hρ

/-- **The sieve map on pairs whose left diagram provides the root.** It is a bijection onto the
V-partitions whose root and first `i` left rows strictly decrease. -/
theorem bijOn_vPartitionMap_of_le (i n : ℕ) :
    Set.BijOn (vPartitionMap i) {p ∈ doublePartitions n | p.2.rowLen 0 ≤ p.1.rowLen 0 + i}
      (strictVPartitions i (n + (i + 1).choose 2)) := by
  refine ⟨?_, ?_, surjOn_vPartitionMap_of_le i n⟩
  · rintro ⟨μ, ν⟩ ⟨hn, h⟩
    have hcard := (μ.addStaircase (i + 1)).card_eq_sum_range_rowLen_add_card_dropRows 1
    rw [sum_range_one] at hcard
    have hrow : μ.rowLen 1 ≤ μ.rowLen 0 := μ.rowLen_anti _ _ (Nat.zero_le _)
    rw [vPartitionMap_of_le h]
    simp only [mem_doublePartitions_iff] at hn h
    simp only [YoungDiagram.card_addStaircase, YoungDiagram.rowLen_addStaircase,
      YoungDiagram.betaNumber_def] at hcard
    simp only [mem_strictVPartitions_iff, mem_vPartitions_iff, YoungDiagram.rowLen_dropRows,
      YoungDiagram.rowLen_addStaircase, YoungDiagram.betaNumber_def, Nat.add_zero]
    refine ⟨⟨by omega, h, by omega⟩, fun hi ↦ by omega, fun a _ b hb hab ↦ ?_⟩
    simp only [YoungDiagram.rowLen_dropRows, YoungDiagram.rowLen_addStaircase]
    rw [Set.mem_Iio] at hb
    exact μ.betaNumber_lt_betaNumber (by omega) (by omega)
  · rintro ⟨μ, ν⟩ ⟨-, h⟩ ⟨μ', ν'⟩ ⟨-, h'⟩ heq
    rw [vPartitionMap_of_le h, vPartitionMap_of_le h'] at heq
    simp only [Prod.mk.injEq] at heq ⊢
    refine ⟨YoungDiagram.addStaircase_injective (i + 1)
      (YoungDiagram.eq_of_rowLen_zero_eq_of_dropRows_one_eq ?_ heq.2.1), heq.2.2⟩
    simpa [YoungDiagram.betaNumber_def] using heq.1

/-- **The sieve map on pairs whose right diagram provides the root.** It is a bijection onto the
V-partitions whose root and first `i + 1` left rows strictly decrease. -/
theorem bijOn_vPartitionMap_of_lt (i n : ℕ) :
    Set.BijOn (vPartitionMap i) {p ∈ doublePartitions n | p.1.rowLen 0 + i < p.2.rowLen 0}
      (strictVPartitions (i + 1) (n + (i + 1).choose 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨μ, ν⟩ ⟨hn, h⟩
    have hcard := ν.card_eq_sum_range_rowLen_add_card_dropRows 1
    rw [sum_range_one] at hcard
    have hrow : (μ.addStaircase (i + 1)).rowLen 0 < ν.rowLen 0 := by
      simpa [YoungDiagram.betaNumber_def] using h
    rw [vPartitionMap_of_lt h]
    simp only [mem_doublePartitions_iff] at hn
    refine ⟨⟨hrow.le, ?_, ?_⟩, fun _ ↦ hrow, YoungDiagram.mem_range_addStaircase_iff.mp ⟨μ, rfl⟩⟩
    · simpa using ν.rowLen_anti 0 1 (Nat.zero_le _)
    · simp only [YoungDiagram.card_addStaircase]
      omega
  · rintro ⟨μ, ν⟩ ⟨-, h⟩ ⟨μ', ν'⟩ ⟨-, h'⟩ heq
    rw [vPartitionMap_of_lt h, vPartitionMap_of_lt h'] at heq
    simp only [Prod.mk.injEq] at heq ⊢
    exact ⟨YoungDiagram.addStaircase_injective (i + 1) heq.2.1,
      YoungDiagram.eq_of_rowLen_zero_eq_of_dropRows_one_eq heq.1 heq.2.2⟩
  · rintro ⟨c, α, β⟩ ⟨⟨hα, hβ, hn⟩, h0, hanti⟩
    dsimp only at hα hβ hn h0 hanti
    obtain ⟨ν, ⟨hν0, hν⟩, -⟩ := YoungDiagram.existsUnique_rowLen_zero_eq_and_dropRows_one_eq hβ
    obtain ⟨μ, rfl⟩ := YoungDiagram.mem_range_addStaircase_iff.mpr hanti
    have hcard := ν.card_eq_sum_range_rowLen_add_card_dropRows 1
    rw [sum_range_one] at hcard
    have hlt : μ.rowLen 0 + i < ν.rowLen 0 := by
      simpa [YoungDiagram.betaNumber_def, hν0] using h0 i.succ_pos
    refine ⟨(μ, ν), ⟨?_, hlt⟩, ?_⟩
    · simp only [YoungDiagram.card_addStaircase] at hn
      rw [hν0, hν] at hcard
      simp only [mem_doublePartitions_iff]
      omega
    · rw [vPartitionMap_of_lt hlt]
      dsimp only
      rw [hν0, hν]

/-! ### Finiteness and the fibres of the sieve maps -/

open Classical in
/-- The double partitions of `n` whose rows have length at most `k`, listed by the sizes of the two
diagrams. -/
private theorem setOf_doublePartitions_rowLen_le_eq (k n : ℕ) :
    {p ∈ doublePartitions n | p.1.rowLen 0 ≤ k ∧ p.2.rowLen 0 ≤ k} =
      ((antidiagonal n).biUnion fun a ↦
        (Nat.Partition.restricted a.1 (· ≤ k)).image YoungDiagram.ofPartition ×ˢ
          (Nat.Partition.restricted a.2 (· ≤ k)).image YoungDiagram.ofPartition :
        Finset (YoungDiagram × YoungDiagram)) := by
  ext ⟨μ, ν⟩
  simp only [Set.mem_ofPred_eq, mem_doublePartitions_iff, coe_biUnion, Set.mem_iUnion, mem_coe,
    mem_product, mem_image, exists_prop, Prod.exists, HasAntidiagonal.mem_antidiagonal,
    Nat.Partition.mem_restricted_le_iff_rowLen_zero_ofPartition_le]
  constructor
  · rintro ⟨hn, hμ, hν⟩
    exact ⟨_, _, hn, ⟨μ.toPartition rfl, by simpa using hμ, by simp⟩,
      ν.toPartition rfl, by simpa using hν, by simp⟩
  · rintro ⟨a, b, hn, ⟨x, hx, rfl⟩, y, hy, rfl⟩
    exact ⟨by simpa using hn, hx, hy⟩

/-- Every row of a double partition of `n` has length at most `n`. -/
private theorem doublePartitions_eq_setOf (n : ℕ) :
    doublePartitions n = {p ∈ doublePartitions n | p.1.rowLen 0 ≤ n ∧ p.2.rowLen 0 ≤ n} := by
  refine (Set.sep_eq_self_iff_mem_true.mpr fun p hp ↦ ?_).symm
  have h₁ := p.1.rowLen_le_card 0
  have h₂ := p.2.rowLen_le_card 0
  rw [mem_doublePartitions_iff] at hp
  omega

/-- There are finitely many double partitions of `n`. -/
theorem finite_doublePartitions (n : ℕ) : (doublePartitions n).Finite := by
  classical
  rw [doublePartitions_eq_setOf, setOf_doublePartitions_rowLen_le_eq]
  exact Finset.finite_toSet _

/-- There are finitely many V-partitions of `n`. -/
theorem finite_vPartitions (n : ℕ) : (vPartitions n).Finite := by
  have h := (bijOn_vPartitionMap_of_le 0 n).image_eq
  rw [strictVPartitions_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.add_zero] at h
  rw [← h]
  exact ((finite_doublePartitions n).subset (Set.sep_subset _ _)).image _

theorem finite_strictVPartitions (i n : ℕ) : (strictVPartitions i n).Finite :=
  (finite_vPartitions n).subset (strictVPartitions_subset_vPartitions i n)

/-- The sieve map with index `i` sends double partitions of `n` to V-partitions of
`n + (i + 1).choose 2` whose root and first `i` left rows strictly decrease. -/
theorem mapsTo_vPartitionMap (i n : ℕ) :
    Set.MapsTo (vPartitionMap i) (doublePartitions n)
      (strictVPartitions i (n + (i + 1).choose 2)) := by
  intro p hp
  rcases le_or_gt (p.2.rowLen 0) (p.1.rowLen 0 + i) with h | h
  · exact (bijOn_vPartitionMap_of_le i n).mapsTo ⟨hp, h⟩
  · exact strictVPartitions_antitone _ i.le_succ ((bijOn_vPartitionMap_of_lt i n).mapsTo ⟨hp, h⟩)

/-- **The two-element fibres of the sieve map.** A V-partition whose root and first `i + 1` left
rows strictly decrease comes from exactly two double partitions. -/
theorem ncard_vPartitionMap_fiber_eq_two
    (hv : v ∈ strictVPartitions (i + 1) (n + (i + 1).choose 2)) :
    {p ∈ doublePartitions n | vPartitionMap i p = v}.ncard = 2 := by
  obtain ⟨p, ⟨hp, hple⟩, rfl⟩ := (bijOn_vPartitionMap_of_le i n).surjOn
    (strictVPartitions_antitone _ i.le_succ hv)
  obtain ⟨q, ⟨hq, hqlt⟩, hqp⟩ := (bijOn_vPartitionMap_of_lt i n).surjOn hv
  refine Set.ncard_eq_two.mpr ⟨p, q, fun h ↦ (h ▸ hple).not_gt hqlt, Set.ext fun r ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hr, hrp⟩
    rcases le_or_gt (r.2.rowLen 0) (r.1.rowLen 0 + i) with h | h
    · exact .inl ((bijOn_vPartitionMap_of_le i n).injOn ⟨hr, h⟩ ⟨hp, hple⟩ hrp)
    · exact .inr ((bijOn_vPartitionMap_of_lt i n).injOn ⟨hr, h⟩ ⟨hq, hqlt⟩ (hrp.trans hqp.symm))
  · rintro (rfl | rfl)
    exacts [⟨hp, rfl⟩, ⟨hq, hqp⟩]

/-- **The one-element fibres of the sieve map.** A V-partition whose root and first `i` left rows
strictly decrease, but not its first `i + 1` left rows, comes from exactly one double partition. -/
theorem ncard_vPartitionMap_fiber_eq_one (hv : v ∈ strictVPartitions i (n + (i + 1).choose 2))
    (hv' : v ∉ strictVPartitions (i + 1) (n + (i + 1).choose 2)) :
    {p ∈ doublePartitions n | vPartitionMap i p = v}.ncard = 1 := by
  obtain ⟨p, ⟨hp, hple⟩, rfl⟩ := (bijOn_vPartitionMap_of_le i n).surjOn hv
  refine Set.ncard_eq_one.mpr ⟨p, Set.ext fun r ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hr, hrp⟩
    rcases le_or_gt (r.2.rowLen 0) (r.1.rowLen 0 + i) with h | h
    · exact (bijOn_vPartitionMap_of_le i n).injOn ⟨hr, h⟩ ⟨hp, hple⟩ hrp
    · exact absurd (hrp ▸ (bijOn_vPartitionMap_of_lt i n).mapsTo ⟨hr, h⟩) hv'
  · rintro rfl
    exact ⟨hp, rfl⟩

/-! ### The sieve formula -/

/-- One step of the sieve: double partitions of `n` are counted by V-partitions of
`n + (i + 1).choose 2` with `i` and with `i + 1` strict descents. -/
theorem ncard_strictVPartitions_add_ncard_strictVPartitions_succ (i n : ℕ) :
    (strictVPartitions i (n + (i + 1).choose 2)).ncard +
        (strictVPartitions (i + 1) (n + (i + 1).choose 2)).ncard =
      (doublePartitions n).ncard := by
  rw [← (bijOn_vPartitionMap_of_le i n).ncard_eq, ← (bijOn_vPartitionMap_of_lt i n).ncard_eq,
    ← Set.ncard_inter_add_ncard_sdiff_eq_ncard (doublePartitions n)
      {p | p.2.rowLen 0 ≤ p.1.rowLen 0 + i} (finite_doublePartitions n)]
  congr 2
  ext p
  simp

/-- A V-partition whose root and first `i` left rows strictly decrease has size at least the
triangular number `(i + 1).choose 2`. -/
theorem strictVPartitions_eq_empty (h : n < (i + 1).choose 2) : strictVPartitions i n = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun v ⟨⟨_, _, hn⟩, h0, hanti⟩ ↦ ?_
  cases i with
  | zero => simp at h
  | succ i =>
    obtain ⟨μ, hμ⟩ := YoungDiagram.mem_range_addStaircase_iff.mpr hanti
    have hcard : v.2.1.card = μ.card + (i + 1).choose 2 := by simp [← hμ]
    have hrow : i < v.1 := by
      refine lt_of_le_of_lt ?_ (h0 i.succ_pos)
      simp [← hμ, YoungDiagram.betaNumber_def]
    rw [Nat.succ_choose_two (i + 1)] at h
    omega

/-- The partial sieve: `N` steps leave an error term counting V-partitions with `N` descents. -/
private theorem ncard_vPartitions_eq_sum_add (n N : ℕ) :
    ((vPartitions n).ncard : ℤ) =
      ∑ i ∈ range N, (if (i + 1).choose 2 ≤ n then
        (-1) ^ i * ((doublePartitions (n - (i + 1).choose 2)).ncard : ℤ) else 0) +
      (-1) ^ N * ((strictVPartitions N n).ncard : ℤ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, sum_range_succ]
    split_ifs with h
    · have hstep := ncard_strictVPartitions_add_ncard_strictVPartitions_succ N
        (n - (N + 1).choose 2)
      rw [Nat.sub_add_cancel h] at hstep
      rw [← hstep]
      push_cast
      ring
    · have hlt := not_le.mp h
      rw [strictVPartitions_eq_empty hlt, strictVPartitions_eq_empty (i := N + 1)
        (hlt.trans_le (Nat.choose_le_choose 2 (N + 1).le_succ))]
      simp

/-- **The sieve formula for V-partitions**: `v(n) = d(n) - d(n - 1) + d(n - 3) - d(n - 6) + ⋯`, the
sum running over the triangular numbers `(i + 1).choose 2` that are at most `n`. -/
theorem ncard_vPartitions_eq_sum (n : ℕ) :
    ((vPartitions n).ncard : ℤ) =
      ∑ i ∈ range (n + 1) with (i + 1).choose 2 ≤ n,
        (-1) ^ i * ((doublePartitions (n - (i + 1).choose 2)).ncard : ℤ) := by
  rw [ncard_vPartitions_eq_sum_add n (n + 1), sum_filter,
    strictVPartitions_eq_empty (n.lt_succ_self.trans_le (Nat.le_succ_choose_two _))]
  simp

/-! ### Generating functions -/

section Series

variable (R : Type*)

/-- The number of double partitions of `n` with all rows of length at most `k` is the coefficient
of `X ^ n` in the square of the series of partitions with parts at most `k`. -/
theorem ncard_doublePartitions_rowLen_le_eq_coeff [Semiring R] (k n : ℕ) :
    ({p ∈ doublePartitions n | p.1.rowLen 0 ≤ k ∧ p.2.rowLen 0 ≤ k}.ncard : R) =
      coeff n (Nat.Partition.boundedPartGenFun (1 : R) k ^ 2) := by
  classical
  rw [setOf_doublePartitions_rowLen_le_eq, Set.ncard_coe_finset, card_biUnion, sq, coeff_mul]
  · simp [card_product, card_image_of_injective _ YoungDiagram.ofPartition_injective]
  · -- The sizes of the two diagrams are determined by the pair.
    refine fun a _ b _ hab ↦ disjoint_left.mpr fun p hpa hpb ↦ hab ?_
    simp only [mem_product, mem_image] at hpa hpb
    obtain ⟨⟨x, -, hx⟩, y, -, hy⟩ := hpa
    obtain ⟨⟨x', -, hx'⟩, y', -, hy'⟩ := hpb
    ext
    · rw [← YoungDiagram.card_ofPartition x, hx, ← hx', YoungDiagram.card_ofPartition]
    · rw [← YoungDiagram.card_ofPartition y, hy, ← hy', YoungDiagram.card_ofPartition]

/-- **The generating function of double partitions** is the square of the partition series. -/
theorem mk_ncard_doublePartitions [CommSemiring R] :
    PowerSeries.mk (fun n ↦ ((doublePartitions n).ncard : R)) =
      Nat.Partition.genFun (fun _ _ ↦ (1 : R)) ^ 2 := by
  ext n
  have h (m : ℕ) (hm : m ≤ n) : coeff m (Nat.Partition.genFun fun _ _ ↦ (1 : R)) =
      coeff m (Nat.Partition.boundedPartGenFun (1 : R) n) := by
    rw [← Nat.Partition.coeff_partCountGenFun_eq_coeff_boundedPartGenFun 1 hm]
    simp [Finsupp.prod]
  rw [coeff_mk, doublePartitions_eq_setOf, ncard_doublePartitions_rowLen_le_eq_coeff, sq, sq,
    coeff_mul, coeff_mul]
  refine sum_congr rfl fun a ha ↦ ?_
  have ha' := mem_antidiagonal.mp ha
  rw [h a.1 (by omega), h a.2 (by omega)]

/-- **V-partitions by their root.** The number of V-partitions of `n` is the coefficient of `X ^ n`
in `∑ k, X ^ k * P_k ^ 2`, where `P_k` is the series of partitions with parts at most `k`; only the
roots `k ≤ n` contribute. -/
theorem ncard_vPartitions_eq_sum_coeff [Semiring R] (n : ℕ) :
    ((vPartitions n).ncard : R) =
      ∑ k ∈ range (n + 1), coeff n (X ^ k * Nat.Partition.boundedPartGenFun (1 : R) k ^ 2) := by
  classical
  have hmaps : ∀ v ∈ (finite_vPartitions n).toFinset, v.1 ∈ range (n + 1) := by
    intro v hv
    have := (mem_vPartitions_iff.mp ((finite_vPartitions n).mem_toFinset.mp hv)).2.2
    exact mem_range.mpr (by omega)
  rw [Set.ncard_eq_toFinset_card _ (finite_vPartitions n), card_eq_sum_card_fiberwise hmaps,
    Nat.cast_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hfib : ({v ∈ (finite_vPartitions n).toFinset | v.1 = k} : Set _) = Prod.mk k ''
      {p ∈ doublePartitions (n - k) | p.1.rowLen 0 ≤ k ∧ p.2.rowLen 0 ≤ k} := by
    ext ⟨c, μ, ν⟩
    simp only [Set.Finite.mem_toFinset, mem_vPartitions_iff, Set.mem_ofPred_eq,
      Set.mem_image, mem_doublePartitions_iff, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨⟨hμ, hν, hn⟩, rfl⟩
      exact ⟨μ, ν, ⟨by omega, hμ, hν⟩, rfl, rfl, rfl⟩
    · rintro ⟨_, _, ⟨hn, hμ, hν⟩, rfl, rfl, rfl⟩
      exact ⟨⟨hμ, hν, by omega⟩, rfl⟩
  rw [coeff_X_pow_mul', ite_eq_left hk', ← ncard_doublePartitions_rowLen_le_eq_coeff,
    ← Set.ncard_coe_finset, coe_filter, hfib,
    Set.ncard_image_of_injective _ (Prod.mk_right_injective k)]

/-- The series `θ(X) = ∑ (-1)^i X^(i (i + 1) / 2)` of signed triangular powers. -/
def triangularSignSeries [Ring R] : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ ∑ i ∈ range (m + 1) with (i + 1).choose 2 = m, (-1) ^ i

variable {R}

/-- The coefficients of the signed triangular series, summed over any long enough range. -/
theorem coeff_triangularSignSeries_eq_sum [Ring R] {m N : ℕ} (h : m < N) :
    coeff m (triangularSignSeries R) =
      ∑ i ∈ range N with (i + 1).choose 2 = m, (-1) ^ i := by
  rw [triangularSignSeries, coeff_mk]
  refine sum_congr (ext fun i ↦ ?_) fun _ _ ↦ rfl
  have := Nat.le_succ_choose_two i
  simp only [mem_filter, mem_range]
  omega

/-- The signed triangular series has coefficient `(-1)^i` at the triangular number
`(i + 1).choose 2`. -/
@[simp]
theorem coeff_triangularSignSeries_choose_two [Ring R] (i : ℕ) :
    coeff ((i + 1).choose 2) (triangularSignSeries R) = (-1) ^ i := by
  rw [coeff_triangularSignSeries_eq_sum (Nat.lt_succ_self _),
    sum_eq_single_of_mem i (by simpa [Nat.lt_succ_iff] using Nat.le_succ_choose_two i)]
  intro j hj hji
  refine absurd (Nat.strictMono_mul_succ_div_two.injective ?_) hji
  simpa [Nat.choose_two_right, Nat.mul_comm] using (mem_filter.mp hj).2

/-- The signed triangular series has no other coefficients than those at triangular numbers. -/
theorem coeff_triangularSignSeries_of_forall_ne [Ring R] {m : ℕ}
    (h : ∀ i : ℕ, (i + 1).choose 2 ≠ m) : coeff m (triangularSignSeries R) = 0 := by
  rw [coeff_triangularSignSeries_eq_sum m.lt_succ_self, filter_false_of_mem fun i _ ↦ h i,
    sum_empty]

variable (R)

/-- **Stanley's Proposition 2.5.1**: the generating function of V-partitions is
`θ(X) P(X)²`, where `θ` is the signed triangular series and `P` is the partition series. -/
theorem mk_ncard_vPartitions [CommRing R] :
    PowerSeries.mk (fun n ↦ ((vPartitions n).ncard : R)) =
      triangularSignSeries R * Nat.Partition.genFun (fun _ _ ↦ (1 : R)) ^ 2 := by
  ext n
  have hsieve := congrArg (Int.cast : ℤ → R) (ncard_vPartitions_eq_sum n)
  rw [Int.cast_natCast] at hsieve
  rw [coeff_mk, hsieve, ← mk_ncard_doublePartitions, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hθ (m : ℕ) (hm : m ∈ range n.succ) : coeff m (triangularSignSeries R) =
      ∑ i ∈ range (n + 1), if (i + 1).choose 2 = m then (-1) ^ i else 0 := by
    rw [coeff_triangularSignSeries_eq_sum (mem_range.mp hm), sum_filter]
  refine Eq.trans ?_ (sum_congr rfl fun m hm ↦ (congrArg (· * _) (hθ m hm)).symm)
  simp only [coeff_mk, sum_mul]
  rw [sum_comm, sum_filter, Int.cast_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_range, Nat.lt_succ_iff]
  split_ifs <;> simp

end Series

end TauCeti
