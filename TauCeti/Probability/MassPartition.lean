/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Real
-- Public: `ENNReal.tsum_ofReal_le_one_iff_sum_range_le_one` rewrites the domain of `rankMass`.
public import TauCeti.Topology.Algebra.InfiniteSum.ENNReal.OfReal
public import TauCeti.Topology.Order.DecreasingRearrangement.Measurable
-- Proof-only: measurability of countable sums.
import Mathlib.MeasureTheory.Constructions.Polish.Basic
-- Proof-only: rearrangement preserves the sum of the positive parts.
import TauCeti.Analysis.Normed.Lp.DecreasingRearrangement

/-!
# Mass partitions and ranking

A *mass partition* is a nonincreasing sequence `s₀ ≥ s₁ ≥ ⋯ ≥ 0` of reals with `∑ sᵢ ≤ 1`. It
records the masses of the pieces of a unit mass broken into countably many pieces, listed by size
with multiplicities and padded by zeros, and the *dust* `1 - ∑ sᵢ` is the mass that is not in any
piece. Mass partitions are the asymptotic frequencies of exchangeable random partitions of `ℕ`
(Kingman's paintbox representation) and the states of the ranked masses of a fragmentation.

`TauCeti.IsMassPartition s` is this condition on `s : ℕ → ℝ`, with the bound on the sum stated for
the finite partial sums, and `TauCeti.MassPartition` is the subtype of such sequences. It carries
the product topology and its Borel σ-algebra. It is a closed subset of the compact cube
`[0, 1]^ℕ`, so it is a compact metrizable space (`TauCeti.isCompact_setOf_isMassPartition`).

`TauCeti.rankMass w` ranks a family `w : ι → ℝ` whose *total positive mass*
`∑ᵢ ENNReal.ofReal (w i)`, the sum of the positive parts, is at most one: it is the decreasing
rearrangement `TauCeti.decreasingRearrangement w`, listing the positive entries of `w` by size with
multiplicities and padded by zeros, and the mass partition `0` of pure dust outside this domain.
Negative entries are ignored. For a nonnegative sequence, in any order, the domain is the condition
that every partial sum is at most one (`ENNReal.tsum_ofReal_le_one_iff_sum_range_le_one`). For
example, the masses of the blocks of a partition, listed by any countable index, are ranked into a
mass partition.

## Main declarations

* `TauCeti.MassPartition.dust`: the dust of a mass partition, a measurable function.
* `TauCeti.lt_rankMass_iff`: for `t > 0`, the `k`-th ranked mass exceeds `t` exactly when more than
  `k` entries of `w` exceed `t` (`TauCeti.lt_rankMass_iff_lt_encard` allows `t = 0`, counting in
  `ℕ∞`).
* `TauCeti.tsum_rankMass`, `TauCeti.dust_rankMass`: ranking a nonnegative family preserves its
  total mass, hence its dust.
* `TauCeti.rankMass_coe`: ranking a mass partition returns it.
* `TauCeti.measurable_rankMass`: for countably many indices, ranking is measurable for the product
  σ-algebra.

## References

* J. Bertoin, *Random Fragmentation and Coagulation Processes*, Cambridge Studies in Advanced
  Mathematics **102**, Cambridge University Press, 2006, Section 2.1.1 (the space of mass
  partitions).
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- A sequence `s : ℕ → ℝ` is a *mass partition* when it is nonincreasing and nonnegative, with
total sum at most one, stated for the finite partial sums. -/
structure IsMassPartition (s : ℕ → ℝ) : Prop where
  /-- The masses are listed in nonincreasing order. -/
  antitone : Antitone s
  /-- The masses are nonnegative. -/
  nonneg (i : ℕ) : 0 ≤ s i
  /-- The partial sums are at most one. -/
  sum_range_le_one (n : ℕ) : ∑ i ∈ range n, s i ≤ 1

/-- The space of mass partitions: nonincreasing sequences of nonnegative reals with sum at most
one, with the product topology and its Borel σ-algebra. -/
abbrev MassPartition := {s : ℕ → ℝ // IsMassPartition s}

namespace IsMassPartition

variable {s : ℕ → ℝ}

/-- A mass partition is summable. -/
theorem summable (hs : IsMassPartition s) : Summable s :=
  summable_of_sum_range_le hs.nonneg hs.sum_range_le_one

/-- The total mass of a mass partition is at most one. -/
theorem tsum_le_one (hs : IsMassPartition s) : ∑' i, s i ≤ 1 :=
  Real.tsum_le_of_sum_range_le hs.nonneg hs.sum_range_le_one

/-- Each mass is at most one. -/
theorem le_one (hs : IsMassPartition s) (i : ℕ) : s i ≤ 1 :=
  (hs.summable.le_tsum i fun j _ ↦ hs.nonneg j).trans hs.tsum_le_one

/-- The total mass of a mass partition, computed in `ℝ≥0∞`, is at most one. -/
theorem tsum_ofReal_le_one (hs : IsMassPartition s) : ∑' i, ENNReal.ofReal (s i) ≤ 1 :=
  (ENNReal.tsum_ofReal_le_one_iff_sum_range_le_one hs.nonneg).2 hs.sum_range_le_one

/-- A nonincreasing nonnegative sequence whose total mass, computed in `ℝ≥0∞`, is at most one is a
mass partition. -/
theorem of_tsum_ofReal_le_one (ha : Antitone s) (h₀ : ∀ i, 0 ≤ s i)
    (h : ∑' i, ENNReal.ofReal (s i) ≤ 1) : IsMassPartition s where
  antitone := ha
  nonneg := h₀
  sum_range_le_one := (ENNReal.tsum_ofReal_le_one_iff_sum_range_le_one h₀).1 h

end IsMassPartition

/-- A sequence is a mass partition exactly when it is nonincreasing and nonnegative with total
mass at most one, computed in `ℝ≥0∞`. -/
theorem isMassPartition_iff {s : ℕ → ℝ} : IsMassPartition s ↔
    Antitone s ∧ (∀ i, 0 ≤ s i) ∧ ∑' i, ENNReal.ofReal (s i) ≤ 1 :=
  ⟨fun hs ↦ ⟨hs.antitone, hs.nonneg, hs.tsum_ofReal_le_one⟩,
    fun ⟨ha, h₀, h⟩ ↦ .of_tsum_ofReal_le_one ha h₀ h⟩

/-- The mass partitions form a closed set of sequences. -/
theorem isClosed_setOf_isMassPartition : IsClosed {s : ℕ → ℝ | IsMassPartition s} := by
  have h : {s : ℕ → ℝ | IsMassPartition s} = {s | Antitone s} ∩ (⋂ i, {s | 0 ≤ s i}) ∩
      ⋂ n, {s | ∑ i ∈ range n, s i ≤ 1} := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun hs ↦ ⟨⟨hs.antitone, hs.nonneg⟩, hs.sum_range_le_one⟩,
      fun ⟨⟨ha, h₀⟩, h⟩ ↦ ⟨ha, h₀, h⟩⟩
  rw [h]
  exact (isClosed_antitone.inter (isClosed_iInter fun i ↦
    isClosed_le continuous_const (continuous_apply i))).inter
    (isClosed_iInter fun n ↦ isClosed_le (continuous_finsetSum _ fun i _ ↦ continuous_apply i)
      continuous_const)

/-- **The mass partitions form a compact set**, inside the cube `[0, 1]^ℕ`. -/
theorem isCompact_setOf_isMassPartition : IsCompact {s : ℕ → ℝ | IsMassPartition s} :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset isClosed_setOf_isMassPartition
    fun _ hs i _ ↦ ⟨hs.nonneg i, hs.le_one i⟩

/-- The space of mass partitions is compact. -/
instance : CompactSpace MassPartition :=
  isCompact_iff_compactSpace.1 isCompact_setOf_isMassPartition

/-- The space of mass partitions is metrizable, as a subspace of the countable product
`ℕ → ℝ`. -/
instance : TopologicalSpace.MetrizableSpace MassPartition :=
  Topology.IsEmbedding.subtypeVal.metrizableSpace

/-- The space of mass partitions is second countable, as a subspace of the countable product
`ℕ → ℝ`. -/
instance : SecondCountableTopology MassPartition :=
  TopologicalSpace.secondCountableTopology_induced _ _ Subtype.val

/-- The mass partitions form a measurable set of sequences. -/
@[measurability]
theorem measurableSet_setOf_isMassPartition : MeasurableSet {s : ℕ → ℝ | IsMassPartition s} :=
  isClosed_setOf_isMassPartition.measurableSet

namespace MassPartition

/-- The mass partition of pure dust, with all masses zero. -/
instance : Zero MassPartition :=
  ⟨⟨0, antitone_const, fun _ ↦ le_rfl, fun _ ↦ by simp⟩⟩

/-- The masses of the mass partition of pure dust are zero. -/
@[simp]
theorem coe_zero : ((0 : MassPartition) : ℕ → ℝ) = 0 :=
  (rfl)

/-- The *dust* of a mass partition: the part `1 - ∑ sᵢ` of the unit mass outside the masses. -/
noncomputable def dust (s : MassPartition) : ℝ :=
  1 - ∑' i, (s : ℕ → ℝ) i

/-- The dust is one minus the total mass. -/
theorem dust_def (s : MassPartition) : s.dust = 1 - ∑' i, (s : ℕ → ℝ) i :=
  (rfl)

/-- The dust is nonnegative. -/
theorem dust_nonneg (s : MassPartition) : 0 ≤ s.dust :=
  sub_nonneg.2 s.property.tsum_le_one

/-- The dust is at most one. -/
theorem dust_le_one (s : MassPartition) : s.dust ≤ 1 :=
  sub_le_self _ (tsum_nonneg s.property.nonneg)

/-- The mass partition of pure dust has dust one. -/
@[simp]
theorem dust_zero : (0 : MassPartition).dust = 1 := by
  simp [dust_def]

/-- **The dust is measurable.** -/
@[fun_prop]
theorem measurable_dust : Measurable dust :=
  measurable_const.sub <| Measurable.tsum fun i ↦
    (measurable_pi_apply i).comp measurable_subtypeVal

end MassPartition

/-! ### Ranking -/

section rankMass

variable {ι : Type*} {w : ι → ℝ}

/-- The decreasing rearrangement of a family of total positive mass at most one, computed in
`ℝ≥0∞`, is a mass partition. -/
theorem isMassPartition_decreasingRearrangement (h : ∑' i, ENNReal.ofReal (w i) ≤ 1) :
    IsMassPartition (decreasingRearrangement w) := by
  refine .of_tsum_ofReal_le_one antitone_decreasingRearrangement decreasingRearrangement_nonneg ?_
  have hsum := (ENNReal.bddAbove_range_of_tsum_ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top h)).tsum_ofReal_rpow_decreasingRearrangement one_pos
  simp only [ENNReal.rpow_one] at hsum
  exact hsum.trans_le h

open scoped Classical in
/-- The *ranked masses* of a family `w : ι → ℝ` whose positive parts have sum at most one,
computed in `ℝ≥0∞`: its positive entries in nonincreasing order with multiplicities, padded by
zeros. Outside this domain the result is the mass partition `0` of pure dust. -/
noncomputable def rankMass (w : ι → ℝ) : MassPartition :=
  if h : ∑' i, ENNReal.ofReal (w i) ≤ 1 then
    ⟨decreasingRearrangement w, isMassPartition_decreasingRearrangement h⟩
  else 0

/-- On its domain, ranking is the decreasing rearrangement. -/
theorem coe_rankMass (h : ∑' i, ENNReal.ofReal (w i) ≤ 1) :
    (rankMass w : ℕ → ℝ) = decreasingRearrangement w := by
  simp [rankMass, h]

/-- Outside its domain, ranking gives pure dust. -/
theorem rankMass_of_one_lt (h : 1 < ∑' i, ENNReal.ofReal (w i)) : rankMass w = 0 := by
  simp [rankMass, h.not_ge]

/-- **Threshold counts of the ranked masses.** For a family of total positive mass at most one and
a nonnegative threshold `t`, the `k`-th ranked mass exceeds `t` exactly when more than `k` entries
exceed `t`, counted in `ℕ∞`. -/
theorem lt_rankMass_iff_lt_encard (h : ∑' i, ENNReal.ofReal (w i) ≤ 1) {t : ℝ} (ht : 0 ≤ t)
    (k : ℕ) : t < (rankMass w : ℕ → ℝ) k ↔ (k : ℕ∞) < {i | t < w i}.encard := by
  rw [coe_rankMass h]
  exact (ENNReal.bddAbove_range_of_tsum_ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top h)).lt_decreasingRearrangement_iff_lt_encard ht k

/-- **Ranking lists the positive entries with multiplicities.** For a family of total positive
mass at most one and a positive threshold `t`, the `k`-th ranked mass exceeds `t` exactly when
more than `k` entries exceed `t`. -/
theorem lt_rankMass_iff (h : ∑' i, ENNReal.ofReal (w i) ≤ 1) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    t < (rankMass w : ℕ → ℝ) k ↔ k < {i | t < w i}.ncard := by
  rw [lt_rankMass_iff_lt_encard h ht.le, ← (ENNReal.finite_setOf_lt_of_tsum_ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top h) ht).cast_ncard_eq, Nat.cast_lt]

/-- Ranking preserves the total positive mass, computed in `ℝ≥0∞`. -/
theorem tsum_ofReal_rankMass (h : ∑' i, ENNReal.ofReal (w i) ≤ 1) :
    ∑' k, ENNReal.ofReal ((rankMass w : ℕ → ℝ) k) = ∑' i, ENNReal.ofReal (w i) := by
  simpa only [coe_rankMass h, ENNReal.rpow_one] using
    (ENNReal.bddAbove_range_of_tsum_ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top h)).tsum_ofReal_rpow_decreasingRearrangement one_pos

/-- **Ranking preserves the total mass** of a nonnegative family of total mass at most one. -/
theorem tsum_rankMass (hw : ∀ i, 0 ≤ w i) (h : ∑' i, ENNReal.ofReal (w i) ≤ 1) :
    ∑' k, (rankMass w : ℕ → ℝ) k = ∑' i, w i := by
  have h' := congrArg ENNReal.toReal (tsum_ofReal_rankMass h)
  rwa [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top,
    ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top,
    tsum_congr fun k ↦ ENNReal.toReal_ofReal ((rankMass w).property.nonneg k),
    tsum_congr fun i ↦ ENNReal.toReal_ofReal (hw i)] at h'

/-- The dust of the ranked masses of a nonnegative family of total mass at most one is the mass
it misses. -/
theorem dust_rankMass (hw : ∀ i, 0 ≤ w i) (h : ∑' i, ENNReal.ofReal (w i) ≤ 1) :
    (rankMass w).dust = 1 - ∑' i, w i := by
  rw [MassPartition.dust_def, tsum_rankMass hw h]

/-- Ranking the zero family gives pure dust. -/
@[simp]
theorem rankMass_zero : rankMass (0 : ι → ℝ) = 0 :=
  Subtype.ext <| funext fun n ↦ by simp [coe_rankMass (w := (0 : ι → ℝ)) (by simp)]

/-- **Ranking a mass partition returns it.** -/
@[simp]
theorem rankMass_coe (s : MassPartition) : rankMass (s : ℕ → ℝ) = s :=
  Subtype.ext <| by
    rw [coe_rankMass s.property.tsum_ofReal_le_one,
      s.property.antitone.decreasingRearrangement_eq s.property.nonneg]

/-- **Ranking is measurable.** For countably many indices, the ranked masses are a measurable
function of the family, for the product σ-algebra. -/
@[fun_prop]
theorem measurable_rankMass [Countable ι] : Measurable (rankMass : (ι → ℝ) → MassPartition) := by
  have hD : MeasurableSet {w : ι → ℝ | ∑' i, ENNReal.ofReal (w i) ≤ 1} :=
    measurableSet_le (Measurable.tsum fun i ↦ (measurable_pi_apply i).ennreal_ofReal)
      measurable_const
  have hval : Measurable fun w : ι → ℝ ↦ (rankMass w : ℕ → ℝ) := by
    refine measurable_pi_iff.2 fun k ↦ ?_
    have h : (fun w : ι → ℝ ↦ (rankMass w : ℕ → ℝ) k) =
        {w | ∑' i, ENNReal.ofReal (w i) ≤ 1}.piecewise (decreasingRearrangement · k) 0 := by
      ext w
      by_cases hw : ∑' i, ENNReal.ofReal (w i) ≤ 1
      · simp [hw, coe_rankMass hw]
      · simp [hw, rankMass_of_one_lt (not_le.1 hw)]
    rw [h]
    exact (measurable_decreasingRearrangement k).piecewise hD measurable_const
  exact hval.subtype_mk

end rankMass

end TauCeti
