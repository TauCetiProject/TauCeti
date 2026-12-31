/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import TauCeti.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Data.Multiset.Replicate
import TauCeti.GroupTheory.GroupAction.Orbit.Card

/-!
# Cycle types that count fixed points

`Equiv.Perm.cycleType σ` lists the lengths of the cycles of `σ` that are at least two, so it
forgets the fixed points and is a partition of `σ.support.card` rather than of the ambient
cardinality. The factorization type of a polynomial modulo a prime is, by contrast, a partition
of the degree that keeps its parts equal to one. The corrected invariant

`σ.cycleType + Multiset.replicate (Fintype.card α - σ.support.card) 1`

is already in Mathlib: it is `(Equiv.Perm.partition σ).parts`, the multiset of parts of
`Equiv.Perm.partition`, and `Equiv.Perm.parts_partition` is its defining equation. This file adds
the API that a comparison with a multiset of factor degrees needs, on that multiset.

## Main results

* `fullCycleType` is the canonical name for the complete cycle-length multiset; its bridge to
  Mathlib's partition API and its sum, identity, conjugacy, and transport lemmas are included.
* `Equiv.Perm.count_one_parts_partition`, `Equiv.Perm.count_parts_partition_of_ne_one`: the parts
  equal to one are the fixed points of `σ`, and at every value other than one the multiset counts a
  part as often as `Equiv.Perm.cycleType` does. Together with Mathlib's
  `Equiv.Perm.filter_parts_partition_eq_cycleType` these say that no information is gained or
  lost.
* `Equiv.Perm.parts_partition_eq_cycleType_iff`: the correction is trivial exactly for a
  permutation with no fixed point.
* `Equiv.Perm.parts_partition_conj`: the multiset is constant on conjugacy classes.
* `Equiv.Perm.lcm_parts_partition`, `Equiv.Perm.sign_of_parts_partition`: the order and the sign
  of a permutation, read off the corrected multiset. These are the two invariants that a single
  exhibited factorization type contributes to the group that exhibits it.
* `Equiv.Perm.exists_orderOf_eq_iff`: the orders of the permutations of a finite type are exactly
  the least common multiples of the partitions of its cardinality.
* `Equiv.Perm.parts_partition_permCongr`: transport along an equivalence `α ≃ β` of the underlying
  types leaves it unchanged. Its ingredient `Equiv.Perm.cycleType_permCongr` is proved here too,
  since Mathlib records only `Equiv.Perm.sign_permCongr`. The form for `Equiv.permCongrHom`, the
  group isomorphism a relabelling induces, needs no separate lemma: Mathlib's `simp` lemma
  `Equiv.permCongrHom_coe` rewrites it to `Equiv.permCongr`.
* `Equiv.Perm.parts_partition_of_isCycle`, `Equiv.Perm.parts_partition_swap`: the values on a cycle
  and on a transposition, which are the two shapes the low-degree recognition theorems read.
* `Equiv.Perm.cycleType_eq_singleton_iff`: a single cycle length `n` characterizes a cycle moving
  `n` points; through `Equiv.Perm.filter_fullCycleType_eq_cycleType` this reads a cycle off a full
  cycle type.
* `Equiv.Perm.fullCycleType_eq_map_card_filter`: the full cycle type is the multiset of orbit
  sizes, read through any function whose fibres are the orbits.
* `Equiv.Perm.fullCycleType_eq_sum_subtypePerm`: the full cycle type is additive over the fibres
  of any function that `σ` preserves; `Equiv.Perm.fullCycleType_eq_add_subtypePerm` is the form
  for a `σ`-stable predicate and its complement.
* `Equiv.Perm.fullCycleType_eq_map_univ`: the full cycle type is the multiset of the cycle
  lengths, read through any finite type labelling the cycles.
* `Equiv.Perm.orbitQuotientEquivCycleFactorsSumFixedPoints`: the classes of `Equiv.Perm.SameCycle`
  are the nontrivial cycle factors together with the fixed points, via the point-level map
  `Equiv.Perm.cycleFactorOrFixedPoint`.
* `Equiv.Perm.card_fullCycleType`: the full cycle type has one part for each class of
  `Equiv.Perm.SameCycle`.
* `Equiv.Perm.fullCycleType_eq_singleton_iff`: a permutation has full cycle type `{n}` exactly when
  its action has exactly one orbit, counting a fixed point as a one-element orbit, and the carrier
  has `n` points.
* `Equiv.Perm.fullCycleType_addRight_eq_singleton_of_zmultiples_eq_top`: translation by an
  additive generator of a finite group has full cycle type consisting of the group order.
* `Equiv.Perm.fullCycleType_eq_map_card_orbit`: the full cycle type is the multiset of the sizes
  of the orbits of `⟨σ⟩` on the carrier, with `Equiv.Perm.sameCycle_iff_mem_orbit_zpowers`,
  `Equiv.Perm.coe_support_cycleOf_eq_orbit_zpowers` and `Equiv.Perm.orbit_zpowers_eq_singleton`
  identifying those orbits with the cycle supports and the fixed points.
* `Equiv.Perm.fullCycleType_eq_map_minimalPeriod_out`: the full cycle type is the multiset of the
  minimal periods of representatives of the cycles.
* `Equiv.Perm.mem_fullCycleType_iff`: the parts of the full cycle type are exactly the lengths
  of the cycles, the minimal periods of the points.
* `Equiv.Perm.cycleType_eq_replicate_of_forall_minimalPeriod_eq`: if every moved point has
  minimal period `k`, the cycle type consists of `#σ.support / k` parts equal to `k`.
* `Equiv.Perm.count_one_fullCycleType_eq_card_filter`: the parts equal to one in the full cycle
  type count the fixed points.
* `Equiv.Perm.card_filter_inv_apply_eq_self`: a permutation and its inverse have the same number
  of fixed points.
* `Equiv.Perm.fullCycleType_of_pow_prime_eq_one`: if `σ ^ p = 1` for a prime `p`, and `σ` has `f`
  fixed points among `n` letters, then it has `f` cycles of length `1` and `(n - f) / p` cycles of
  length `p`.

## Implementation notes

The definition `fullCycleType σ` below uses the same `[Fintype α] [DecidableEq α]` arguments as
`Equiv.Perm.partition`, so the invariant is a wrapper around its defining expression. The
public `pos_of_mem_fullCycleType` lemma exposes the positivity of its parts
(`Nat.Partition.parts_pos`),
and `count_fullCycleType_of_ne_one` exposes the non-one count comparison. The filter lemma
(`Equiv.Perm.filter_parts_partition_eq_cycleType`) and the completeness of the conjugacy invariant
(`Equiv.Perm.partition_eq_of_isConj`) remain stated for `partition.parts` and are available through
the defining bridge. Downstream statements use `(Equiv.Perm.partition σ).parts`, which is a bare
`Multiset ℕ` and so can be compared with a multiset of factor degrees directly; it is the bundled
`σ.partition`, whose type `Nat.Partition n` is indexed by the ambient cardinality, that cannot.

Since `Equiv.Perm.partition` takes the `DecidableEq α` of its carrier as an instance argument and
is not `noncomputable`, the multiset below is written at the carrier's own instance rather than at
`Classical.propDecidable`, which is what the downstream comparison with a factorization type is
stated with. The invariant and its API are in the `Equiv.Perm` namespace, so permutation
expressions can use dot notation and the statements sit alongside the partition lemmas they
refine.
-/

public section

open scoped Finset

namespace Equiv.Perm

open Equiv Equiv.Perm

variable {α β : Type*}

section

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The cycle lengths of `σ`, including one part for each fixed point.

Unlike `Equiv.Perm.cycleType`, this is a partition of the cardinality of the whole carrier. It
is the permutation-side cycle invariant used to compare a Galois action with factor degrees. -/
def fullCycleType (σ : Equiv.Perm α) : Multiset ℕ :=
  σ.cycleType + Multiset.replicate (Fintype.card α - σ.supportFinset.card) 1

/-! ### The two halves of the multiset -/

/-- The parts of `Equiv.Perm.partition` equal to one are the fixed points of `σ`. Together with
`Equiv.Perm.filter_parts_partition_eq_cycleType`, which recovers the cycle lengths, this says that
the correction neither gains nor loses information. -/
@[simp]
theorem count_one_parts_partition (σ : Equiv.Perm α) :
    σ.partition.parts.count 1 = Fintype.card α - σ.supportFinset.card := by
  rw [parts_partition, Multiset.count_add, Multiset.count_replicate_self,
    Multiset.count_eq_zero_of_notMem fun h => (one_lt_of_mem_cycleType h).false, zero_add]

/-- At every value other than one, `Equiv.Perm.partition` counts a part as often as
`Equiv.Perm.cycleType` does. -/
@[simp]
theorem count_parts_partition_of_ne_one (σ : Equiv.Perm α) {n : ℕ} (hn : n ≠ 1) :
    σ.partition.parts.count n = σ.cycleType.count n := by
  simp [parts_partition, Multiset.count_replicate, hn.symm]

/-- The number of parts of `Equiv.Perm.partition` is the number of cycles of `σ` of length at
least two together with its fixed points. -/
@[simp]
theorem card_parts_partition (σ : Equiv.Perm α) :
    Multiset.card σ.partition.parts =
      Multiset.card σ.cycleType + (Fintype.card α - σ.supportFinset.card) := by
  rw [parts_partition, Multiset.card_add, Multiset.card_replicate]

/-! ### The correction term -/

/-- The correction is trivial exactly when the permutation has no fixed point. This is the one
place where the parts of `Equiv.Perm.partition` and `Equiv.Perm.cycleType` may be exchanged, and
the hypothesis is about `σ`, not about the ambient type. -/
theorem parts_partition_eq_cycleType_iff {σ : Equiv.Perm α} :
    σ.partition.parts = σ.cycleType ↔ σ.supportFinset = Finset.univ := by
  constructor
  · intro h
    have hsum := σ.partition.parts_sum
    rw [h, sum_cycleType] at hsum
    exact Finset.eq_univ_of_card _ hsum
  · intro h
    rw [parts_partition, h, Finset.card_univ, Nat.sub_self, Multiset.replicate_zero, add_zero]

/-- For a permutation with no fixed point, the parts of `Equiv.Perm.partition` are
`Equiv.Perm.cycleType`. -/
theorem parts_partition_eq_cycleType {σ : Equiv.Perm α}
    (hσ : σ.supportFinset = Finset.univ) : σ.partition.parts = σ.cycleType :=
  parts_partition_eq_cycleType_iff.2 hσ

/-! ### Special values -/

/-- The parts of the identity permutation are all one, with one part for each element of the
underlying finite type. -/
@[simp]
theorem parts_partition_one :
    (1 : Equiv.Perm α).partition.parts = Multiset.replicate (Fintype.card α) 1 := by
  rw [parts_partition, cycleType_one, supportFinset_one, Finset.card_empty, Nat.sub_zero, zero_add]

/-- The identity is the only permutation all of whose parts are one. -/
@[simp]
theorem parts_partition_eq_replicate_one_iff {σ : Equiv.Perm α} :
    σ.partition.parts = Multiset.replicate (Fintype.card α) 1 ↔ σ = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, parts_partition_one]⟩
  rw [← cycleType_eq_zero, ← filter_parts_partition_eq_cycleType, h, Multiset.filter_eq_nil]
  exact fun n hn => by rw [Multiset.eq_of_mem_replicate hn]; omega

/-- The cycle type of a cycle, with its fixed points restored. -/
theorem parts_partition_of_isCycle {σ : Equiv.Perm α} (hσ : σ.IsCycle) :
    σ.partition.parts =
      σ.supportFinset.card ::ₘ Multiset.replicate (Fintype.card α - σ.supportFinset.card) 1 := by
  rw [parts_partition, hσ.cycleType, Multiset.singleton_add]

/-- The cycle type of a transposition, with its fixed points restored: on a type with `n` points
a transposition has parts `{2, 1, …, 1}` with `n - 2` parts equal to one. -/
theorem parts_partition_swap {x y : α} (hxy : x ≠ y) :
    (swap x y).partition.parts = 2 ::ₘ Multiset.replicate (Fintype.card α - 2) 1 := by
  rw [parts_partition_of_isCycle (isCycle_swap hxy), card_supportFinset_swap hxy]

/-- On an empty type there is nothing to partition. -/
@[simp]
theorem parts_partition_of_isEmpty [IsEmpty α] (σ : Equiv.Perm α) :
    σ.partition.parts = 0 := by
  have hσ : σ = 1 := Equiv.ext fun x => isEmptyElim x
  rw [hσ, parts_partition_one, Fintype.card_eq_zero, Multiset.replicate_zero]

/-! ### Conjugacy -/

/-- The parts of `Equiv.Perm.partition` are constant on conjugacy classes. This is the unbundled
form of Mathlib's `Equiv.Perm.partition_eq_of_isConj`, which also gives the converse. -/
@[simp]
theorem parts_partition_conj (g σ : Equiv.Perm α) :
    (g * σ * g⁻¹).partition.parts = σ.partition.parts :=
  congrArg Nat.Partition.parts (partition_eq_of_isConj.1 (isConj_iff.2 ⟨g, rfl⟩)).symm

/-- Inverting a permutation does not change the parts of its partition. -/
@[simp]
theorem parts_partition_inv (σ : Equiv.Perm α) :
    σ⁻¹.partition.parts = σ.partition.parts := by
  rw [parts_partition, parts_partition, cycleType_inv, supportFinset_inv]

/-! ### Order and parity

The two invariants that a single exhibited factorization type contributes: the order of the
permutation it exhibits, which divides the order of any group containing it, and its sign. -/

/-- The order of a permutation is the least common multiple of the parts of
`Equiv.Perm.partition`. The parts equal to one contribute nothing, so this agrees with
`Equiv.Perm.lcm_cycleType`; stating it here means that a factorization type can be read as a lower
bound on the order of a group directly, without first discarding its fixed points. -/
@[simp]
theorem lcm_parts_partition (σ : Equiv.Perm α) :
    σ.partition.parts.lcm = orderOf σ := by
  have h1 : (Multiset.replicate (Fintype.card α - σ.supportFinset.card) 1).lcm = 1 :=
    Nat.dvd_one.1 <| Multiset.lcm_dvd.2 fun _ hb => dvd_of_eq (Multiset.eq_of_mem_replicate hb)
  simp [parts_partition, Multiset.lcm_add, lcm_cycleType, h1]

/-- Every part of a permutation's partition divides the order of the permutation. -/
theorem dvd_of_mem_parts_partition {σ : Equiv.Perm α} {n : ℕ}
    (hn : n ∈ σ.partition.parts) : n ∣ orderOf σ := by
  rw [← lcm_parts_partition]
  exact Multiset.dvd_lcm hn

/-- The sign of a permutation, read off the parts of `Equiv.Perm.partition`: it is the parity of
the number of parts, corrected by the ambient cardinality. This is `Equiv.Perm.sign_of_cycleType`
in the convention that keeps the fixed points, and the parity invariant of a Galois image is
computed from it. -/
theorem sign_of_parts_partition (σ : Equiv.Perm α) :
    sign σ = (-1 : ℤˣ) ^ (Fintype.card α + Multiset.card σ.partition.parts) := by
  have hle : σ.supportFinset.card ≤ Fintype.card α := by
    simpa using σ.supportFinset.card_le_univ
  have h : Fintype.card α + Multiset.card σ.partition.parts =
      σ.cycleType.sum + Multiset.card σ.cycleType +
        2 * (Fintype.card α - σ.supportFinset.card) := by
    rw [card_parts_partition, sum_cycleType]
    omega
  rw [h, pow_add, pow_mul, sign_of_cycleType]
  simp

end

/-- A finite type carries a permutation of order `k` exactly when `k` is the least common multiple
of the parts of some partition of its cardinality. A partition is realized by a permutation whose
cycles have its parts of size at least two as lengths, by `Equiv.Perm.exists_with_cycleType_iff`;
the parts equal to one do not change the least common multiple. -/
theorem exists_orderOf_eq_iff [Finite α] {k : ℕ} :
    (∃ σ : Equiv.Perm α, orderOf σ = k) ↔
      ∃ p : (Nat.card α).Partition, p.parts.lcm = k := by
  classical
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ.partition, by rw [lcm_parts_partition, hσ]⟩, fun ⟨p, hp⟩ ↦ ?_⟩
  -- The parts below two are ones, so dropping them changes neither the order nor the lcm.
  have hlcm : p.parts.lcm = (p.parts.filter (2 ≤ ·)).lcm := by
    have h1 : (p.parts.filter (¬2 ≤ ·)).lcm = 1 :=
      Nat.dvd_one.1 <| Multiset.lcm_dvd.2 fun i hi ↦ dvd_of_eq <| by
        obtain ⟨hi, hi2⟩ := Multiset.mem_filter.1 hi
        have := p.parts_pos hi
        omega
    conv_lhs => rw [← Multiset.filter_add_not (2 ≤ ·) p.parts]
    rw [Multiset.lcm_add, h1]
    simp
  have hsum : (p.parts.filter (2 ≤ ·)).sum ≤ Fintype.card α :=
    calc _ ≤ (p.parts.filter (2 ≤ ·)).sum + (p.parts.filter (¬2 ≤ ·)).sum := le_self_add
      _ = Fintype.card α := by rw [← Multiset.sum_add, Multiset.filter_add_not, p.parts_sum]
  obtain ⟨σ, hσ⟩ := (exists_with_cycleType_iff α (m := p.parts.filter (2 ≤ ·))).2
    ⟨hsum, fun i hi ↦ (Multiset.mem_filter.1 hi).2⟩
  exact ⟨σ, by rw [← lcm_cycleType, hσ, ← hlcm, hp]⟩

section

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-! ### Transport along an equivalence of the underlying types -/

/-- The cycle type of a permutation does not change when the underlying type is relabelled.
Mathlib has this for `Equiv.Perm.sign` as `Equiv.Perm.sign_permCongr`, and for the extension of a
permutation to a larger type as `Equiv.Perm.cycleType_extendDomain`; relabelling is the case of
the latter in which the predicate cut out is `True`. -/
@[simp]
theorem cycleType_permCongr (e : α ≃ β) (σ : Equiv.Perm α) :
    (e.permCongr σ).cycleType = σ.cycleType := by
  have h : e.permCongr σ =
      σ.extendDomain (e.trans (Equiv.subtypeUnivEquiv (fun _ : β => trivial)).symm) := by
    ext b
    rw [Perm.extendDomain_apply_subtype _ _ trivial]
    simp
  rw [h, cycleType_extendDomain]

/-- Relabelling the underlying type does not change the number of points that a permutation
moves. -/
@[simp]
theorem card_support_permCongr (e : α ≃ β) (σ : Equiv.Perm α) :
    (e.permCongr σ).supportFinset.card = σ.supportFinset.card := by
  rw [← sum_cycleType, ← sum_cycleType, cycleType_permCongr]

/-- The parts of `Equiv.Perm.partition` are natural in the underlying type: a relabelling
`e : α ≃ β` leaves them unchanged. This is what lets a statement about the roots of a polynomial,
which form a type with no chosen numbering, be compared with a statement about `Fin n`. -/
@[simp]
theorem parts_partition_permCongr (e : α ≃ β) (σ : Equiv.Perm α) :
    (e.permCongr σ).partition.parts = σ.partition.parts := by
  rw [parts_partition, parts_partition, cycleType_permCongr, card_support_permCongr,
    Fintype.card_congr e]

/-! ### The canonical full cycle type API -/

/-- `fullCycleType` is the unbundled parts of Mathlib's permutation partition. -/
theorem fullCycleType_def (σ : Equiv.Perm α) :
    fullCycleType σ = σ.partition.parts := by
  rw [fullCycleType, parts_partition]

/-! The filter and conjugacy forms of the partition API. -/

/-- Filtering the full cycle type to parts of length at least two recovers the cycle type. -/
@[simp]
theorem filter_fullCycleType_eq_cycleType {σ : Equiv.Perm α} :
    (fullCycleType σ).filter (fun n => 2 ≤ n) = σ.cycleType := by
  rw [fullCycleType_def]
  exact filter_parts_partition_eq_cycleType

/-- A permutation has a single cycle length `n`, and no other, exactly when it is a cycle
moving `n` points. -/
@[simp]
theorem cycleType_eq_singleton_iff {σ : Equiv.Perm α} {n : ℕ} :
    σ.cycleType = {n} ↔ σ.IsCycle ∧ σ.supportFinset.card = n := by
  refine ⟨fun h => ⟨card_cycleType_eq_one.mp (by rw [h, Multiset.card_singleton]), ?_⟩,
    fun h => by rw [h.1.cycleType, h.2]⟩
  rw [← sum_cycleType, h, Multiset.sum_singleton]

/-- Conjugate permutations have equal full cycle types. -/
theorem fullCycleType_eq_of_isConj {σ τ : Equiv.Perm α}
    (hστ : IsConj σ τ) : fullCycleType σ = fullCycleType τ := by
  rw [fullCycleType_def, fullCycleType_def]
  exact congrArg Nat.Partition.parts (partition_eq_of_isConj.1 hστ)

/-- The full cycle lengths of a permutation sum to the cardinality of its carrier. -/
@[simp]
theorem sum_fullCycleType (σ : Equiv.Perm α) :
    (fullCycleType σ).sum = Fintype.card α := by
  rw [fullCycleType_def]
  exact σ.partition.parts_sum

/-- Every part of a permutation's full cycle type is positive. -/
theorem pos_of_mem_fullCycleType {σ : Equiv.Perm α} {n : ℕ}
    (hn : n ∈ fullCycleType σ) : 0 < n := by
  rw [fullCycleType_def] at hn
  exact σ.partition.parts_pos hn

/-- At every value other than one, `fullCycleType` counts a part as often as
`Equiv.Perm.cycleType` does. -/
@[simp]
theorem count_fullCycleType_of_ne_one (σ : Equiv.Perm α) {n : ℕ} (hn : n ≠ 1) :
    (fullCycleType σ).count n = σ.cycleType.count n := by
  rw [fullCycleType_def]
  exact count_parts_partition_of_ne_one σ hn

/-- The identity has one full cycle-type part for every point of the carrier. -/
@[simp]
theorem fullCycleType_one :
    fullCycleType (1 : Equiv.Perm α) = Multiset.replicate (Fintype.card α) 1 := by
  rw [fullCycleType_def, parts_partition_one]

/-- The identity is the only permutation all of whose full cycle lengths are one. -/
@[simp]
theorem forall_mem_fullCycleType_eq_one_iff {σ : Equiv.Perm α} :
    (∀ k ∈ fullCycleType σ, k = 1) ↔ σ = 1 := by
  refine ⟨fun h => ?_, fun h k hk => ?_⟩
  · rw [← cycleType_eq_zero, ← filter_fullCycleType_eq_cycleType, Multiset.filter_eq_nil]
    exact fun k hk => by rw [h k hk]; omega
  · rw [h, fullCycleType_one] at hk
    exact Multiset.eq_of_mem_replicate hk

/-- On an empty finite carrier, the full cycle type is empty. -/
@[simp]
theorem fullCycleType_of_isEmpty [IsEmpty α] (σ : Equiv.Perm α) :
    fullCycleType σ = 0 := by
  rw [fullCycleType_def, parts_partition_of_isEmpty]

/-- The full cycle type is empty exactly when the carrier is empty; in particular it does not
vanish on the identity of a nonempty type, unlike `Equiv.Perm.cycleType`. -/
@[simp]
theorem fullCycleType_eq_zero_iff {σ : Equiv.Perm α} :
    fullCycleType σ = 0 ↔ Fintype.card α = 0 := by
  rw [fullCycleType_def]
  exact σ.partition.parts_eq_zero_iff

/-- The full cycle type agrees with the cycle type exactly when there are no fixed points. -/
theorem fullCycleType_eq_cycleType_iff {σ : Equiv.Perm α} :
    fullCycleType σ = σ.cycleType ↔ σ.supportFinset = Finset.univ := by
  simpa only [fullCycleType_def] using
    (parts_partition_eq_cycleType_iff (σ := σ))

/-- A fixed-point-free permutation has no one-parts in its full cycle type. -/
theorem fullCycleType_eq_cycleType {σ : Equiv.Perm α}
    (hσ : σ.supportFinset = Finset.univ) :
    fullCycleType σ = σ.cycleType :=
  fullCycleType_eq_cycleType_iff.2 hσ

/-- Conjugating a permutation does not change its full cycle type. -/
@[simp]
theorem fullCycleType_conj (g σ : Equiv.Perm α) :
    fullCycleType (g * σ * g⁻¹) = fullCycleType σ := by
  rw [fullCycleType_def, fullCycleType_def, parts_partition_conj]

/-- Inverting a permutation does not change its full cycle type. -/
@[simp]
theorem fullCycleType_inv (σ : Equiv.Perm α) :
    fullCycleType σ⁻¹ = fullCycleType σ := by
  rw [fullCycleType_def, fullCycleType_def, parts_partition_inv]

/-- Relabelling the carrier does not change a permutation's full cycle type. -/
@[simp]
theorem fullCycleType_permCongr (e : α ≃ β) (σ : Equiv.Perm α) :
    fullCycleType (e.permCongr σ) = fullCycleType σ := by
  rw [fullCycleType_def, fullCycleType_def, parts_partition_permCongr]

/-- The parts equal to one in the full cycle type are precisely the fixed points. -/
@[simp]
theorem count_one_fullCycleType (σ : Equiv.Perm α) :
    (fullCycleType σ).count 1 = Fintype.card α - σ.supportFinset.card := by
  rw [fullCycleType_def]
  exact count_one_parts_partition σ

open scoped Classical in
/-- The fibres of `m` meeting the support of `σ` have the sizes of the cycles of `σ`. -/
private theorem map_card_filter_image_eq_cycleType {γ : Type*}
    (σ : Equiv.Perm α) (m : α → γ) (hm : ∀ x y, σ.SameCycle x y ↔ m x = m y) :
    (((Finset.univ.image m).filter fun c => ∃ x ∈ σ.supportFinset, m x = c).val.map fun c =>
      (Finset.univ.filter fun x => m x = c).card) = σ.cycleType := by
  set T := Finset.univ.image m
  set R : γ → Prop := fun c => ∃ x ∈ σ.supportFinset, m x = c
  rw [cycleType_def, Function.comp_def]
  refine (Multiset.map_eq_map_of_bij_of_nodup _ _ σ.cycleFactorsFinset.nodup
    (T.filter R).nodup
    (fun c hc => m (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_supportFinset.choose)
    ?_ ?_ ?_ ?_).symm
  · intro c hc
    have hx := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_supportFinset.choose_spec
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      _, mem_cycleFactorsFinset_supportFinset_le hc hx, rfl⟩
  · intro c hc d hd hcd
    have hx := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_supportFinset.choose_spec
    have hy := (mem_cycleFactorsFinset_iff.mp hd).1.nonempty_supportFinset.choose_spec
    rw [cycle_is_cycleOf hx hc, cycle_is_cycleOf hy hd]
    exact ((hm _ _).mpr hcd).cycleOf_eq
  · intro c hc
    obtain ⟨-, x, hx, rfl⟩ := Finset.mem_filter.mp hc
    have hmem : σ.cycleOf x ∈ σ.cycleFactorsFinset :=
      cycleOf_mem_cycleFactorsFinset_iff.mpr hx
    refine ⟨_, hmem, ?_⟩
    have hy := (mem_cycleFactorsFinset_iff.mp hmem).1.nonempty_supportFinset.choose_spec
    exact ((hm _ _).mp ((mem_supportFinset_cycleOf_iff' (mem_supportFinset_iff.mp hx)).mp hy)).symm
  · intro c hc
    have hx := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_supportFinset.choose_spec
    set x := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_supportFinset.choose
    have hxs : σ x ≠ x := mem_supportFinset_iff.mp (mem_cycleFactorsFinset_supportFinset_le hc hx)
    rw [cycle_is_cycleOf hx hc]
    congr 1
    ext y
    rw [mem_supportFinset_cycleOf_iff' hxs, hm]
    simp [eq_comm]

open scoped Classical in
/-- The fibres of `m` missing the support of `σ` are singletons, one for each fixed point. -/
private theorem map_card_filter_image_not_eq_replicate {γ : Type*}
    (σ : Equiv.Perm α) (m : α → γ) (hm : ∀ x y, σ.SameCycle x y ↔ m x = m y) :
    (((Finset.univ.image m).filter fun c => ¬ ∃ x ∈ σ.supportFinset, m x = c).val.map fun c =>
      (Finset.univ.filter fun x => m x = c).card) =
      Multiset.replicate (Fintype.card α - σ.supportFinset.card) 1 := by
  set T := Finset.univ.image m
  set R : γ → Prop := fun c => ∃ x ∈ σ.supportFinset, m x = c
  have himage : T.filter (fun c => ¬ R c) = σ.supportFinsetᶜ.image m := by
    ext c
    simp only [T, R, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_compl, not_exists, not_and]
    constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, fun h => hx x h rfl, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, fun y hy hxy => mem_supportFinset_iff.mp hy
        (((hm y x).mpr hxy).apply_eq_self_iff.mpr (notMem_supportFinset_iff.mp hx))⟩
  rw [himage, Multiset.eq_replicate]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [Multiset.card_map, Finset.card_val, Finset.card_image_of_injOn, Finset.card_compl]
    intro x hx y _ hxy
    exact ((hm x y).mpr hxy).eq_of_left (notMem_supportFinset_iff.mp (Finset.mem_compl.mp hx))
  · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    refine Finset.card_eq_one.mpr ⟨x, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hxy => ?_, fun h => h ▸ rfl⟩
    exact (((hm x y).mpr hxy.symm).eq_of_left
      (notMem_supportFinset_iff.mp (Finset.mem_compl.mp hx))).symm

open scoped Classical in
/-- If the fibres of `m : α → γ` are the orbits of `σ`, then the full cycle type of `σ` is the
multiset of the sizes of those fibres, one for each value of `m`. -/
theorem fullCycleType_eq_map_card_filter {γ : Type*}
    (σ : Equiv.Perm α) (m : α → γ) (hm : ∀ x y, σ.SameCycle x y ↔ m x = m y) :
    fullCycleType σ =
      (Finset.univ.image m).val.map fun c => (Finset.univ.filter fun x => m x = c).card := by
  rw [fullCycleType, ← map_card_filter_image_eq_cycleType σ m hm,
    ← map_card_filter_image_not_eq_replicate σ m hm, ← Multiset.map_add, Finset.filter_val,
    Finset.filter_val, Multiset.filter_add_not]

/-- If a surjection `q : α → γ` onto a finite type has the orbits of `σ` as its fibres and
`d c = Nat.card {x : α // q x = c}`, then `fullCycleType σ` is the multiset of values of `d`. -/
theorem fullCycleType_eq_map_degree {γ : Type*} [Fintype γ]
    (σ : Equiv.Perm α) (q : α → γ) (hq : Function.Surjective q)
    (hm : ∀ x y, σ.SameCycle x y ↔ q x = q y) (d : γ → ℕ)
    (hd : ∀ c, d c = Nat.card {x : α // q x = c}) :
    fullCycleType σ = (Finset.univ : Finset γ).val.map d := by
  classical
  rw [fullCycleType_eq_map_card_filter σ q hm]
  refine Multiset.map_congr (congrArg Finset.val (by convert Finset.image_univ_of_surjective hq))
    fun c _ => ?_
  rw [hd c, Nat.card_eq_fintype_card, Fintype.card_subtype]

open scoped Classical in
/-- If `σ` preserves the fibres of `π : α → ι`, then the full cycle type of `σ` is the sum, over
the fibres, of the full cycle types of the restrictions of `σ` to them. -/
theorem fullCycleType_eq_sum_subtypePerm {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm α) (π : α → ι) (hπ : ∀ x, π (σ x) = π x) :
    σ.fullCycleType =
      ∑ i, (σ.subtypePerm (p := fun x => π x = i) fun x => by rw [hπ]).fullCycleType := by
  -- `π` is constant along every cycle of `σ`.
  have hpow : ∀ k : ℤ, ∀ x, π ((σ ^ k) x) = π x := by
    intro k
    induction k using Int.induction_on with
    | zero => exact fun _ => rfl
    | succ k ih => intro x; rw [zpow_add_one, Perm.mul_apply, ih, hπ]
    | pred k ih =>
      intro x
      rw [zpow_sub_one, Perm.mul_apply, ih]
      simpa using (hπ (σ⁻¹ x)).symm
  -- The cycle classes of `σ`; each lies in a single fibre of `π`.
  let c : α → Quotient (SameCycle.setoid σ) := Quotient.mk _
  have hc : ∀ x y, c x = c y ↔ σ.SameCycle x y := fun x y => Quotient.eq
  have hπc : ∀ x y, c x = c y → π x = π y := by
    intro x y hxy
    obtain ⟨k, rfl⟩ := (hc x y).mp hxy
    exact (hpow k x).symm
  -- The full cycle type of each restriction lists the sizes of the classes inside its fibre.
  have hτ : ∀ i, (σ.subtypePerm (p := fun x => π x = i) fun x => by rw [hπ]).fullCycleType =
      (Finset.univ.image fun x : {x // π x = i} => c x).val.map
        fun q => (Finset.univ.filter fun x => c x = q).card := by
    intro i
    rw [fullCycleType_eq_map_card_filter _ (fun x : {x // π x = i} => c x)
      fun x y => by rw [sameCycle_subtypePerm, hc]]
    refine Multiset.map_congr (by congr!) fun q hq => ?_
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hq
    refine Finset.card_bij (fun x _ => x.val) (by simp) (fun _ _ _ _ h => Subtype.ext h) ?_
    intro x hx
    have hxy := (Finset.mem_filter.mp hx).2
    exact ⟨⟨x, (hπc x y hxy).trans y.property⟩, by simpa using hxy, rfl⟩
  have hdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
      fun i => Finset.univ.image fun x : {x // π x = i} => c x := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun q hi hj => hij ?_
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y, -, hxy⟩ := Finset.mem_image.mp hj
    exact (y.property.symm.trans ((hπc y x hxy).trans x.property)).symm
  have hval : (Finset.univ.disjiUnion _ hdisj).val =
      ∑ i, (Finset.univ.image fun x : {x // π x = i} => c x).val := by
    rw [Finset.disjiUnion_val, Multiset.bind, Multiset.join, Finset.sum_eq_multiset_sum]
  rw [fullCycleType_eq_map_card_filter σ c fun x y => (hc x y).symm, Finset.sum_congr rfl
    fun i _ => hτ i]
  simp only [← Multiset.coe_mapAddMonoidHom, ← map_sum, ← hval]
  congr 2
  · ext q
    congr 1
    exact Finset.filter_congr_decidable _ _ _
  ext q
  simp only [Finset.mem_disjiUnion, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨fun ⟨x, hx⟩ => ⟨π x, ⟨x, rfl⟩, hx⟩, fun ⟨_, x, hx⟩ => ⟨x, hx⟩⟩

/-- If `σ` preserves a predicate `p`, then the full cycle type of `σ` is the sum of the full cycle
types of its restrictions to `p` and to its complement. -/
theorem fullCycleType_eq_add_subtypePerm (σ : Equiv.Perm α) (p : α → Prop) [DecidablePred p]
    (h : ∀ x, p (σ x) ↔ p x) :
    σ.fullCycleType = (σ.subtypePerm h).fullCycleType +
      (σ.subtypePerm (p := fun x => ¬ p x) fun x => not_congr (h x)).fullCycleType := by
  rw [fullCycleType_eq_sum_subtypePerm σ (fun x => decide (p x)) (by simp [h]), Fintype.sum_bool]
  -- The fibres of `decide ∘ p` carry classical `Fintype` instances; `convert` absorbs them.
  congr 1
  · convert fullCycleType_permCongr
      (Equiv.subtypeEquivRight fun x => (by simp : p x ↔ decide (p x) = true)) (σ.subtypePerm h)
      using 2
    ext
    simp
  · convert fullCycleType_permCongr
      (Equiv.subtypeEquivRight fun x => (by simp : ¬ p x ↔ decide (p x) = false))
      (σ.subtypePerm (p := fun x => ¬ p x) fun x => not_congr (h x)) using 2
    ext
    simp

end

/-! ### Orbit sizes -/

section OrbitSizes

open MulAction

section

variable (σ : Equiv.Perm α)

/-- The orbit relation of `⟨σ⟩` is the same-cycle relation of `σ`. -/
theorem orbitRel_zpowers_apply {x y : α} :
    orbitRel (Subgroup.zpowers σ) α x y ↔ σ.SameCycle x y := by
  rw [orbitRel_apply, ← sameCycle_iff_mem_orbit_zpowers]
  exact ⟨SameCycle.symm, SameCycle.symm⟩

/-- The `⟨σ⟩`-orbit of a fixed point is a singleton. -/
theorem orbit_zpowers_eq_singleton {x : α} (hx : σ x = x) :
    orbit (Subgroup.zpowers σ) x = {x} := by
  ext y
  rw [← sameCycle_iff_mem_orbit_zpowers, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact zpow_apply_eq_self_of_apply_eq_self hx i
  · rintro rfl
    exact SameCycle.refl σ y

end

variable [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)

/-- The `⟨σ⟩`-orbit of a moved point is the support of its cycle. -/
theorem coe_support_cycleOf_eq_orbit_zpowers {x : α} (hx : x ∈ σ.supportFinset) :
    ((σ.cycleOf x).supportFinset : Set α) = orbit (Subgroup.zpowers σ) x := by
  ext y
  rw [Finset.mem_coe, mem_supportFinset_cycleOf_iff, ← sameCycle_iff_mem_orbit_zpowers]
  exact and_iff_left hx

open scoped Classical in
/-- If the cycles of `σ` are labelled by a finite type `γ` through
`e : Quotient (SameCycle.setoid σ) ≃ γ`, and `f : γ → ℕ` gives the cycle of `x` the length
`Function.minimalPeriod σ x`, then the full cycle type of `σ` is the multiset of the values of
`f`. -/
theorem fullCycleType_eq_map_univ {γ : Type*} [Fintype γ] (e : Quotient (SameCycle.setoid σ) ≃ γ)
    {f : γ → ℕ} (hf : ∀ x, f (e (Quotient.mk _ x)) = Function.minimalPeriod σ x) :
    fullCycleType σ = (Finset.univ : Finset γ).val.map f := by
  -- `Quotient.eq` produces the relation of `SameCycle.setoid σ`, which is `σ.SameCycle` by
  -- definition.
  have hm (x y : α) : σ.SameCycle x y ↔ e (Quotient.mk _ x) = e (Quotient.mk _ y) :=
    (e.injective.eq_iff.trans Quotient.eq).symm
  have hs : Function.Surjective fun x => e (Quotient.mk _ x) :=
    e.surjective.comp Quotient.mk_surjective
  refine fullCycleType_eq_map_degree σ (fun x => e (Quotient.mk _ x)) hs hm f fun c => ?_
  obtain ⟨x, rfl⟩ := hs c
  rw [hf, ← ncard_setOf_sameCycle, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun y => by simp [hm, eq_comm])

/-- The parts equal to one in the full cycle type of `σ` count its fixed points. -/
theorem count_one_fullCycleType_eq_card_filter :
    (fullCycleType σ).count 1 = #{x | σ x = x} := by
  calc
    (fullCycleType σ).count 1 = Fintype.card (Function.fixedPoints σ) := by
      rw [count_one_fullCycleType, card_fixedPoints, sum_cycleType]
    _ = #{x | σ x = x} := by
      rw [Fintype.card_subtype]
      simp only [Function.mem_fixedPoints_iff]

/-- A permutation and its inverse have the same number of fixed points. -/
theorem card_filter_inv_apply_eq_self : #{x | σ⁻¹ x = x} = #{x | σ x = x} := by
  simp only [inv_eq_iff_eq.trans eq_comm]

/-- **The cycle type of a permutation of prime exponent, fixed points included.** If `σ ^ p = 1` for
a prime `p`, then `σ` has a cycle of length `1` for each of its fixed points, and its other cycles
have length `p`. -/
theorem fullCycleType_of_pow_prime_eq_one {p : ℕ} [Fact p.Prime] {σ : Equiv.Perm α}
    (hσ : σ ^ p = 1) :
    σ.fullCycleType = Multiset.replicate #{x | σ x = x} 1 +
      Multiset.replicate ((Fintype.card α - #{x | σ x = x}) / p) p := by
  have h := Multiset.eq_replicate_sum_div_of_forall_eq (pow_prime_eq_one_iff.mp hσ)
    fun h0 ↦ absurd (one_lt_of_mem_cycleType h0) (by simp)
  have hfix : #{x | σ x = x} = Fintype.card α - #σ.supportFinset := by
    rw [← count_one_fullCycleType_eq_card_filter, count_one_fullCycleType]
  rw [fullCycleType_def, parts_partition, add_comm, hfix,
    Nat.sub_sub_self (Finset.card_le_univ _), ← σ.sum_cycleType, ← h]

/-- The cycle factor of a moved point, or the point itself as a member of
`Function.fixedPoints σ` when it is fixed: the point-level map underlying
`Equiv.Perm.orbitQuotientEquivCycleFactorsSumFixedPoints`. -/
def cycleFactorOrFixedPoint (x : α) :
    σ.cycleFactorsFinset ⊕ Function.fixedPoints σ :=
  if hx : σ x = x then Sum.inr ⟨x, hx⟩
  else Sum.inl ⟨σ.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_supportFinset_iff.mpr hx)⟩

/-- At a fixed point `x`, `cycleFactorOrFixedPoint` returns `x` in the right summand. -/
@[simp]
theorem cycleFactorOrFixedPoint_of_apply_eq {x : α} (hx : σ x = x) :
    σ.cycleFactorOrFixedPoint x = Sum.inr ⟨x, hx⟩ :=
  dite_eq_left hx

/-- At a moved point `x`, `cycleFactorOrFixedPoint` returns `σ.cycleOf x` in the left summand. -/
@[simp]
theorem cycleFactorOrFixedPoint_of_apply_ne {x : α} (hx : σ x ≠ x) :
    σ.cycleFactorOrFixedPoint x =
      Sum.inl ⟨σ.cycleOf x,
        cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_supportFinset_iff.mpr hx)⟩ :=
  dite_eq_right hx

/-- The orbits of a permutation are its nontrivial cycle factors together with its fixed points.
This is the set-level decomposition underlying the full cycle partition: a nontrivial orbit is
sent to the unique cycle factor whose support is that orbit, while a singleton orbit is sent to its
fixed point, as a member of `Function.fixedPoints σ`. -/
noncomputable def orbitQuotientEquivCycleFactorsSumFixedPoints :
    Quotient (SameCycle.setoid σ) ≃ σ.cycleFactorsFinset ⊕ Function.fixedPoints σ where
  toFun := Quotient.lift σ.cycleFactorOrFixedPoint fun x y hxy => by
    have hfixed : σ x = x ↔ σ y = y := SameCycle.apply_eq_self_iff hxy
    by_cases hx : σ x = x
    · rw [cycleFactorOrFixedPoint_of_apply_eq σ hx,
        cycleFactorOrFixedPoint_of_apply_eq σ (hfixed.mp hx)]
      exact congrArg Sum.inr (Subtype.ext (hxy.eq_of_left hx))
    · rw [cycleFactorOrFixedPoint_of_apply_ne σ hx,
        cycleFactorOrFixedPoint_of_apply_ne σ (mt hfixed.mpr hx)]
      exact congrArg Sum.inl (Subtype.ext hxy.cycleOf_eq)
  invFun := Sum.elim
    (fun c => Quotient.mk (SameCycle.setoid σ)
      (IsCycle.nonempty_supportFinset (mem_cycleFactorsFinset_iff.mp c.property).1).choose)
    (fun x => Quotient.mk (SameCycle.setoid σ) x.val)
  left_inv q := by
    induction q using Quotient.ind with
    | _ x =>
      by_cases hx : σ x = x
      · rw [Quotient.lift_mk, cycleFactorOrFixedPoint_of_apply_eq σ hx, Sum.elim_inr]
      · rw [Quotient.lift_mk, cycleFactorOrFixedPoint_of_apply_ne σ hx, Sum.elim_inl]
        exact Quotient.sound ((mem_supportFinset_cycleOf_iff' hx).mp (IsCycle.nonempty_supportFinset
          (mem_cycleFactorsFinset_iff.mp (cycleOf_mem_cycleFactorsFinset_iff.mpr
            (mem_supportFinset_iff.mpr hx))).1).choose_spec).symm
  right_inv := by
    rintro (c | x)
    · have hc :=
        (IsCycle.nonempty_supportFinset (mem_cycleFactorsFinset_iff.mp c.property).1).choose_spec
      rw [Sum.elim_inl, Quotient.lift_mk, cycleFactorOrFixedPoint_of_apply_ne σ
        (mem_supportFinset_iff.mp (mem_cycleFactorsFinset_supportFinset_le c.property hc))]
      exact congrArg Sum.inl (Subtype.ext (cycle_is_cycleOf hc c.property).symm)
    · rw [Sum.elim_inr, Quotient.lift_mk, cycleFactorOrFixedPoint_of_apply_eq σ x.property]

/-- On the class of `x`, `orbitQuotientEquivCycleFactorsSumFixedPoints` computes as
`cycleFactorOrFixedPoint x`. -/
@[simp]
theorem orbitQuotientEquivCycleFactorsSumFixedPoints_mk (x : α) :
    σ.orbitQuotientEquivCycleFactorsSumFixedPoints (Quotient.mk (SameCycle.setoid σ) x) =
      σ.cycleFactorOrFixedPoint x :=
  (rfl)

/-- The full cycle type has one part for each orbit of `σ`, a fixed point counting as an orbit of
its own: its number of parts is the number of classes of `Equiv.Perm.SameCycle σ`. -/
theorem card_fullCycleType :
    Multiset.card σ.fullCycleType = Nat.card (Quotient (SameCycle.setoid σ)) := by
  classical
  -- Label each class by itself; its part is the common minimal period of its points.
  rw [fullCycleType_eq_map_univ σ (Equiv.refl _)
      (f := Quotient.lift (Function.minimalPeriod σ) fun _ _ h => h.minimalPeriod_eq) fun _ => rfl]
  simp [Nat.card_eq_fintype_card]

/-- A permutation has full cycle type `{n}` exactly when its action has exactly one orbit,
counting a fixed point as a one-element orbit, and the carrier has `n` points. -/
@[simp]
theorem fullCycleType_eq_singleton_iff {n : ℕ} :
    σ.fullCycleType = {n} ↔ (∃ x, ∀ y, σ.SameCycle x y) ∧ Fintype.card α = n := by
  have hcard : Multiset.card σ.fullCycleType = 1 ↔ ∃ x, ∀ y, σ.SameCycle x y := by
    rw [card_fullCycleType, Nat.card_eq_one_iff_exists]
    refine ⟨fun ⟨q, hq⟩ => ?_, fun ⟨x, hx⟩ =>
      ⟨Quotient.mk _ x, fun q => Quotient.inductionOn q fun y => Quotient.sound (hx y).symm⟩⟩
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    exact ⟨x, fun y => SameCycle.symm (Quotient.exact (hq (Quotient.mk _ y)))⟩
  rw [← hcard, Multiset.card_eq_one]
  refine ⟨fun h => ⟨⟨n, h⟩, by rw [← sum_fullCycleType, h, Multiset.sum_singleton]⟩, ?_⟩
  rintro ⟨⟨a, ha⟩, rfl⟩
  rw [ha, ← sum_fullCycleType σ, ha, Multiset.sum_singleton]

/-- Translation by a generator `b` of a finite additive group `G` has full cycle type
`{Fintype.card G}`. -/
theorem fullCycleType_addRight_eq_singleton_of_zmultiples_eq_top {G : Type*}
    [AddGroup G] [Fintype G] [DecidableEq G] {b : G} (hb : AddSubgroup.zmultiples b = ⊤) :
    (Equiv.addRight b).fullCycleType = {Fintype.card G} := by
  have hcycle : (Equiv.addRight b).IsCycleOn _root_.Set.univ :=
    Equiv.isCycleOn_addRight_univ_iff.mpr hb
  exact (fullCycleType_eq_singleton_iff (Equiv.addRight b)).mpr
    ⟨⟨0, fun y => hcycle.2 (_root_.Set.mem_univ 0) (_root_.Set.mem_univ y)⟩, rfl⟩

open scoped Classical in
/-- The full cycle type of `σ` is the multiset of the sizes of the orbits of `⟨σ⟩` on the
carrier: the cycles of length at least two are the orbits of the moved points, and each fixed
point is an orbit of size one. -/
theorem fullCycleType_eq_map_card_orbit :
    fullCycleType σ =
      (Finset.univ : Finset (orbitRel.Quotient (Subgroup.zpowers σ) α)).val.map
        (fun ω => Nat.card ω.orbit) := by
  -- The `⟨σ⟩`-orbit classes are the cycle classes: the relation of `SameCycle.setoid σ` is
  -- `σ.SameCycle` by definition, whence the `Iff.rfl`.
  let e : Quotient (SameCycle.setoid σ) ≃ orbitRel.Quotient (Subgroup.zpowers σ) α :=
    Quotient.congrRight fun _ _ => ((orbitRel_zpowers_apply σ).trans Iff.rfl).symm
  have he (x : α) : e (Quotient.mk _ x) = Quotient.mk'' x := rfl
  refine fullCycleType_eq_map_univ σ e fun x => ?_
  rw [he, orbitRel.Quotient.orbit_mk]
  exact natCard_orbit_zpowers σ x

/-- The full cycle type of `σ` is the multiset of the lengths of its cycles, fixed points included:
the length of a cycle is the minimal period of its representative `Quotient.out`. -/
theorem fullCycleType_eq_map_minimalPeriod_out
    [Fintype (orbitRel.Quotient (Subgroup.zpowers σ) α)] :
    fullCycleType σ =
      (Finset.univ : Finset (orbitRel.Quotient (Subgroup.zpowers σ) α)).val.map
        (fun ω => Function.minimalPeriod σ ω.out) := by
  rw [fullCycleType_eq_map_card_orbit]
  refine Multiset.map_congr (by congr!) fun ω _ => ?_
  rw [orbitRel.Quotient.orbit_eq_orbit_out ω Quotient.out_eq']
  exact natCard_orbit_zpowers σ ω.out

/-- The parts of the full cycle type of `σ` are exactly the lengths of its cycles, the minimal
periods of the points of `α`. -/
theorem mem_fullCycleType_iff {σ : Equiv.Perm α} {k : ℕ} :
    k ∈ fullCycleType σ ↔ ∃ x, Function.minimalPeriod σ x = k := by
  classical
  rw [fullCycleType_eq_map_card_orbit, Multiset.mem_map]
  constructor
  · rintro ⟨ω, -, rfl⟩
    obtain ⟨x, rfl⟩ := Quotient.mk''_surjective ω
    refine ⟨x, ?_⟩
    rw [orbitRel.Quotient.orbit_mk]
    exact (natCard_orbit_zpowers σ x).symm
  · rintro ⟨x, rfl⟩
    refine ⟨Quotient.mk'' x, Finset.mem_univ _, ?_⟩
    rw [orbitRel.Quotient.orbit_mk]
    exact natCard_orbit_zpowers σ x

/-- The length of the cycle of `σ` through `x`, its minimal period, is a part of the full cycle
type of `σ`. -/
theorem minimalPeriod_mem_fullCycleType (x : α) :
    Function.minimalPeriod σ x ∈ fullCycleType σ :=
  mem_fullCycleType_iff.mpr ⟨x, rfl⟩

/-- If every point moved by `σ` has minimal period `k`, then every cycle of `σ` has length `k`:
the cycle type of `σ` consists of `#σ.support / k` parts equal to `k`. -/
theorem cycleType_eq_replicate_of_forall_minimalPeriod_eq {σ : Equiv.Perm α} {k : ℕ}
    (h : ∀ x ∈ σ.supportFinset, Function.minimalPeriod σ x = k) :
    σ.cycleType = Multiset.replicate (#σ.supportFinset / k) k := by
  have hmem : ∀ n ∈ σ.cycleType, n = k := by
    intro n hn
    rw [← filter_fullCycleType_eq_cycleType, Multiset.mem_filter, mem_fullCycleType_iff] at hn
    obtain ⟨⟨x, rfl⟩, h2⟩ := hn
    refine h x (mem_supportFinset_iff.mpr fun hx => ?_)
    rw [Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hx] at h2
    omega
  rw [← sum_cycleType]
  exact Multiset.eq_replicate_sum_div_of_forall_eq hmem fun h0 => by
    have := two_le_of_mem_cycleType h0
    omega

end OrbitSizes

/-! ### Worked examples

The three shapes that the degree-four recognition theorems read off a factorization type. -/

example : fullCycleType (1 : Equiv.Perm (Fin 4)) = {1, 1, 1, 1} := by
  rw [fullCycleType_one]
  rfl

example : fullCycleType (swap 0 1 : Equiv.Perm (Fin 4)) = {2, 1, 1} := by
  have h : (0 : Fin 4) ≠ 1 := by decide
  simp only [fullCycleType, supportFinset_swap h, Finset.card_pair h,
    Fintype.card_fin, isSwap_iff_cycleType.mp (swap_isSwap_iff.mpr h)]
  rfl

example : fullCycleType (finRotate 4) = {4} := by
  rw [fullCycleType_eq_cycleType (supportFinset_finRotate_of_le (by norm_num)),
    cycleType_finRotate_of_le (by norm_num)]

end Equiv.Perm
