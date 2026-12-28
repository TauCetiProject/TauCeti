/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Preorder.Chain
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Order.Partition.Finpartition

import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.Order.Hom.Set
import TauCeti.Order.Interval.Set.Basic
import TauCeti.Order.Interval.Set.OrdConnected
import TauCeti.Order.Interval.Set.Pi
import TauCeti.Order.Partition.Fin
import TauCeti.Order.Partition.MaxChain
import TauCeti.Order.Pi

/-!
# Exponential structures

Let `Π_n` be the lattice of partitions of `Fin n`, ordered by refinement. An *exponential structure*
is a sequence `Q_0, Q_1, Q_2, …` of finite partially ordered sets that looks like the sequence of
the `Π_n` from above and from below: every upper interval of `Q_n` is a partition lattice, and every
principal ideal of `Q_n` is a product `Q_{b_1} × ⋯ × Q_{b_m}` with `b_1 + ⋯ + b_m = n`. Unlike
`Π_n`, the poset `Q_n` may have many minimal elements; their number is the *denominator* `M(n)`.
Exponential structures are the posets to which the exponential formula for set partitions extends,
with `xⁿ / (n! M(n))` in place of `xⁿ / n!`.

For an element `π` of `Q_n`, a choice of such numbers `b_1, …, b_m` is a partition of `n`, the
*type* of `π`. It plays the role of the block sizes of a set partition: the exponential formula
weights `π` by a product over the parts of its type.

## Main definitions

* `TauCeti.IsExponentialStructure Q`: the sequence `Q` of posets is an exponential structure.
* `TauCeti.ExponentialStructure.denom Q n`: the number `M(n)` of minimal elements of `Q n`.
* `TauCeti.IsExponentialStructure.type`: the type of an element of `Q n`, a partition of `n`.

## Main results

* `TauCeti.IsExponentialStructure.nonempty_orderIso_Ici_of_isMin`: above a minimal element, `Q n` is
  the partition lattice `Π_n`. For each isomorphism `e : Set.Ici ρ ≃o Π_n` and each `π` above `ρ`,
  `OrderIso.nonempty_orderIso_Icc_fin` and `OrderIso.nonempty_orderIso_Ici_fin` then describe
  `[ρ, π]` and the elements above `π` by the parts of the partition `e π`.
* `TauCeti.isExponentialStructure_iff`: in the definition it is enough to decompose the principal
  ideals; the decomposition of the intervals `[ρ, π]` need not be assumed.
* `TauCeti.isExponentialStructure_finpartition`: the partition lattices `Π_n` form an exponential
  structure, with denominators `1` (`TauCeti.ExponentialStructure.denom_finpartition`).
* `TauCeti.IsExponentialStructure.nonempty_orderIso_Iic`,
  `TauCeti.IsExponentialStructure.nonempty_orderIso_Icc`: the elements below `π`, and the interval
  `[ρ, π]` for every minimal `ρ ≤ π`, decompose along the parts of the type of `π`.
* `TauCeti.IsExponentialStructure.nonempty_orderIso_Ici`: the elements above `π` form the partition
  lattice `Π_k`, where `k` is the number of parts of the type of `π`.
* `TauCeti.IsExponentialStructure.type_eq_ones_iff`,
  `TauCeti.IsExponentialStructure.type_eq_indiscrete_iff`: the minimal elements are those of type
  `(1, …, 1)`, and the greatest element is the one of type `(n)`.
* `TauCeti.IsExponentialStructure.natCard_isMin_and_le`: the number of minimal elements below `π` is
  the product of the denominators `M(i)` over the parts `i` of the type of `π`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Definition 5.5.1, the discussion after
  it, and, for `natCard_isMin_and_le`, the proof of Lemma 5.5.3.
* R. P. Stanley, *Exponential structures*, Studies in Applied Mathematics 59 (1978), Section 2.
* The definitions and most results are adapted from
  https://github.com/AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`:
  * `IsExponentialStructure`, `ExponentialStructure.denom` and `IsExponentialStructure.type` from
    `IsExponentialStructure`, `denomSeq` and `expType` in
    `EnumerativeCombinatorics/Definitions.lean`;
  * `nonempty_orderIso_Ici_of_isMin`, `nonempty_orderIso_Iic` and `nonempty_orderIso_Ici` from
    `IsExponentialStructure.nonempty_orderIso_Icc_of_isMin`,
    `IsExponentialStructure.exists_realization_expType` and
    `IsExponentialStructure.nonempty_orderIso_Icc_expRank` in
    `EnumerativeCombinatorics/ExponentialFormula/ExponentialStructure.lean`;
  * `isExponentialStructure_iff` and `nonempty_orderIso_Icc` from
    `IsExponentialStructure.nonempty_orderIso_Icc_of_orderIso_Iic` in
    `EnumerativeCombinatorics/ExponentialFormula/ExponentialStructureType.lean`;
  * `natCard_isMin_and_le` from `IsExponentialStructure.card_isMin_Iic_eq_prod_denomSeq` in
    `EnumerativeCombinatorics/ExponentialFormula/ExponentialStructureFormula.lean`.
-/

public section

open Finset

namespace TauCeti

/-- A sequence `Q` of posets is an *exponential structure* when each `Q n` is finite with a greatest
element, `Q 0` has one element, the maximal chains of `Q n` have `n` elements for `n ≠ 0`, the
elements above any `π` in `Q n` form the lattice of partitions of some `Fin k`, and for every
minimal `ρ ≤ π` in `Q n` there are positive numbers `b j` with sum `n` such that the interval
`[ρ, π]` is the product of the lattices of partitions of `Fin (b j)` and the elements below `π` form
the product of the `Q (b j)`. -/
structure IsExponentialStructure (Q : ℕ → Type*) [∀ n, PartialOrder (Q n)] : Prop where
  /-- Every member of the sequence is finite. -/
  finite (n : ℕ) : Finite (Q n)
  /-- The member of index zero is a single point. -/
  card_zero : Nat.card (Q 0) = 1
  /-- Every member of the sequence has a greatest element. -/
  exists_isTop (n : ℕ) : ∃ t : Q n, IsTop t
  /-- All maximal chains of `Q n` have `n` elements, for `n ≠ 0`. -/
  ncard_of_isMaxChain ⦃n : ℕ⦄ (hn : n ≠ 0) ⦃C : Set (Q n)⦄ (hC : IsMaxChain (· ≤ ·) C) :
    C.ncard = n
  /-- The elements above a given one form a partition lattice. -/
  exists_orderIso_Ici ⦃n : ℕ⦄ (π : Q n) :
    ∃ k, Nonempty (Set.Ici π ≃o Finpartition (univ : Finset (Fin k)))
  /-- The elements below `π`, and those between a minimal element and `π`, decompose in parallel as
  products of members of the sequence and of partition lattices. -/
  exists_orderIso_pi ⦃n : ℕ⦄ ⦃π ρ : Q n⦄ (hρ : IsMin ρ) (hρπ : ρ ≤ π) :
    ∃ (m : ℕ) (b : Fin m → ℕ), (∀ j, 0 < b j) ∧ ∑ j, b j = n ∧
      Nonempty (Set.Icc ρ π ≃o ((j : Fin m) → Finpartition (univ : Finset (Fin (b j))))) ∧
      Nonempty (Set.Iic π ≃o ((j : Fin m) → Q (b j)))

/-- The *denominator* `M(n)` of a sequence `Q` of ordered sets: the number of minimal elements of
`Q n`, as a `Nat.card`. So it is `0` when `Q n` has infinitely many minimal elements, which does not
happen in an exponential structure. -/
noncomputable def ExponentialStructure.denom (Q : ℕ → Type*) [∀ n, LE (Q n)] (n : ℕ) : ℕ :=
  Nat.card {ρ : Q n // IsMin ρ}

/-- The denominator `M(n)` is the number of minimal elements of `Q n` if there are finitely many,
and `0` otherwise, by the convention of `Nat.card`. -/
theorem ExponentialStructure.denom_def (Q : ℕ → Type*) [∀ n, LE (Q n)] (n : ℕ) :
    denom Q n = Nat.card {ρ : Q n // IsMin ρ} :=
  (rfl)

variable {Q : ℕ → Type*} [∀ n, PartialOrder (Q n)]

namespace IsExponentialStructure

variable {n : ℕ} {π ρ : Q n}

/-- The member of index one of an exponential structure is a single point. -/
theorem card_one (hQ : IsExponentialStructure Q) : Nat.card (Q 1) = 1 := by
  obtain ⟨t, ht⟩ := hQ.exists_isTop 1
  refine Nat.card_eq_one_iff_exists.2 ⟨t, fun x => ?_⟩
  obtain ⟨C, hC, hsub⟩ := (IsChain.pair (r := (· ≤ ·)) (ht x)).exists_maxChain
  have := hQ.finite 1
  exact (Set.ncard_le_one_iff C.toFinite).1 (hQ.ncard_of_isMaxChain one_ne_zero hC).le
    (hsub (by simp)) (hsub (by simp))

/-- The member of index `n` of an exponential structure is a single point exactly when `n ≤ 1`. -/
theorem subsingleton_iff (hQ : IsExponentialStructure Q) : Subsingleton (Q n) ↔ n ≤ 1 := by
  refine ⟨fun _ => ?_, fun hn => ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · exact zero_le_one
    · obtain ⟨C, hC, -⟩ := (IsChain.empty (α := Q n) (r := (· ≤ ·))).exists_maxChain
      exact (hQ.ncard_of_isMaxChain hn hC).ge.trans (Set.ncard_le_one_of_subsingleton C)
  · obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 hn
    · exact (Nat.card_eq_one_iff_unique.1 hQ.card_zero).1
    · exact (Nat.card_eq_one_iff_unique.1 hQ.card_one).1

/-- Every element of a member of an exponential structure lies above a minimal element. -/
theorem exists_isMin_le (hQ : IsExponentialStructure Q) (π : Q n) : ∃ ρ, IsMin ρ ∧ ρ ≤ π := by
  have := hQ.finite n
  obtain ⟨ρ, hρπ, hρ⟩ := Finite.exists_le_minimal (p := fun _ : Q n => True) (a := π) trivial
  exact ⟨ρ, minimal_true.1 hρ, hρπ⟩

/-- In an exponential structure, the elements of `Q n` above a minimal element form the lattice of
partitions of `Fin n`. -/
theorem nonempty_orderIso_Ici_of_isMin (hQ : IsExponentialStructure Q) (hρ : IsMin ρ) :
    Nonempty (Set.Ici ρ ≃o Finpartition (univ : Finset (Fin n))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have := (Nat.card_eq_one_iff_unique.1 hQ.card_zero).1
    have := Finpartition.subsingleton_of_card_le_one (s := (univ : Finset (Fin 0))) (by simp)
    have := uniqueOfSubsingleton (⊥ : Finpartition (univ : Finset (Fin 0)))
    have := uniqueOfSubsingleton (⟨ρ, le_rfl⟩ : Set.Ici ρ)
    exact ⟨.ofUnique _ _⟩
  · obtain ⟨k, ⟨e⟩⟩ := hQ.exists_orderIso_Ici ρ
    exact e.nonempty_orderIso_Ici_of_ncard_eq hρ fun _ hC => hQ.ncard_of_isMaxChain hn hC

end IsExponentialStructure

/-- Suppose that the elements above every minimal element of each `Q (b j)` form the lattice of
partitions of `Fin (b j)`. If the elements below `π` form the product of the `Q (b j)`, then the
elements between a minimal element `ρ ≤ π` and `π` form the product of these partition lattices. -/
private theorem nonempty_orderIso_Icc_of_orderIso_Iic {n : ℕ} {π ρ : Q n} {ι : Type*} {b : ι → ℕ}
    (h : ∀ j, ∀ σ : Q (b j), IsMin σ →
      Nonempty (Set.Ici σ ≃o Finpartition (univ : Finset (Fin (b j)))))
    (f : Set.Iic π ≃o ((j : ι) → Q (b j))) (hρ : IsMin ρ) (hρπ : ρ ≤ π) :
    Nonempty (Set.Icc ρ π ≃o ((j : ι) → Finpartition (univ : Finset (Fin (b j))))) := by
  -- the image of `ρ` in the product has minimal coordinates, above which each factor is known
  have hfρ : IsMin (f ⟨ρ, hρπ⟩) := (OrderIso.isMin_apply f).2 (Set.Iic.isMin_coe.1 hρ)
  exact ⟨(((OrderIso.iciSubtypeIic ⟨ρ, hρπ⟩).symm.trans
    (f.subtypeEquiv fun _ => f.le_iff_le.symm)).trans (Pi.iciOrderIso _)).trans
    (.piCongrRight fun j => (h j _ (hfρ.apply j)).some)⟩

/-- A sequence `Q` is an exponential structure exactly when it satisfies the other axioms and the
elements below each `π` in `Q n` form a product of members `Q (b j)` with positive `b j` of sum `n`.
The decomposition of the intervals `[ρ, π]` with `ρ` minimal need not be assumed. -/
theorem isExponentialStructure_iff :
    IsExponentialStructure Q ↔
      (∀ n, Finite (Q n)) ∧ Nat.card (Q 0) = 1 ∧ (∀ n, ∃ t : Q n, IsTop t) ∧
      (∀ n, n ≠ 0 → ∀ C : Set (Q n), IsMaxChain (· ≤ ·) C → C.ncard = n) ∧
      (∀ n, ∀ π : Q n, ∃ k, Nonempty (Set.Ici π ≃o Finpartition (univ : Finset (Fin k)))) ∧
      ∀ n, ∀ π : Q n, ∃ (m : ℕ) (b : Fin m → ℕ), (∀ j, 0 < b j) ∧ ∑ j, b j = n ∧
        Nonempty (Set.Iic π ≃o ((j : Fin m) → Q (b j))) := by
  constructor
  · refine fun hQ => ⟨hQ.finite, hQ.card_zero, hQ.exists_isTop, fun n hn C hC =>
      hQ.ncard_of_isMaxChain hn hC, fun n π => hQ.exists_orderIso_Ici π, fun n π => ?_⟩
    obtain ⟨ρ, hρ, hρπ⟩ := hQ.exists_isMin_le π
    obtain ⟨m, b, hb, hsum, -, he⟩ := hQ.exists_orderIso_pi hρ hρπ
    exact ⟨m, b, hb, hsum, he⟩
  · rintro ⟨hfin, h0, htop, hchain, hupper, hlower⟩
    refine ⟨hfin, h0, htop, fun n hn C hC => hchain n hn C hC, fun n π => hupper n π,
      fun n π ρ hρ hρπ => ?_⟩
    obtain ⟨m, b, hb, hsum, ⟨f⟩⟩ := hlower n π
    refine ⟨m, b, hb, hsum, nonempty_orderIso_Icc_of_orderIso_Iic (fun j σ hσ => ?_) f hρ hρπ, ⟨f⟩⟩
    obtain ⟨k, ⟨e⟩⟩ := hupper (b j) σ
    exact e.nonempty_orderIso_Ici_of_ncard_eq hσ (hchain (b j) (hb j).ne')

/-- The lattices of partitions of `Fin n`, ordered by refinement, form an exponential structure. -/
theorem isExponentialStructure_finpartition :
    IsExponentialStructure fun n => Finpartition (univ : Finset (Fin n)) := by
  refine isExponentialStructure_iff.2 ⟨fun _ => inferInstance, ?_, fun _ => ⟨⊤, isTop_top⟩,
    fun n hn C hC => ?_, fun n σ => ⟨_, σ.nonempty_orderIso_Ici_fin⟩, fun n σ => ?_⟩
  · have := Finpartition.subsingleton_of_card_le_one (s := (univ : Finset (Fin 0))) (by simp)
    exact Nat.card_eq_one_iff_unique.2 ⟨this, inferInstance⟩
  · have : NeZero n := ⟨hn⟩
    rw [hC.ncard_eq_card_of_finpartition univ_nonempty, card_fin]
  · -- the factors are indexed by the parts of `σ`, enumerated by `Fin #σ.parts`
    obtain ⟨e⟩ := σ.nonempty_orderIso_Iic_fin
    refine ⟨#σ.parts, fun j => #(σ.parts.equivFin.symm j).val,
      fun j => card_pos.2 (σ.nonempty_of_mem_parts (σ.parts.equivFin.symm j).property), ?_,
      ⟨e.trans (.piCongrLeft' _ σ.parts.equivFin)⟩⟩
    rw [Equiv.sum_comp σ.parts.equivFin.symm fun B : σ.parts => #B.val,
      sum_coe_sort σ.parts card, σ.sum_card_parts, card_fin]

namespace IsExponentialStructure

/-! ### Types -/

variable {n : ℕ} {π ρ : Q n}

/-- The numbers `b j` in the definition of an exponential structure, for a minimal element below
`π`, form a partition of `n`. -/
private theorem exists_partition (hQ : IsExponentialStructure Q) (π : Q n) :
    ∃ (p : n.Partition) (m : ℕ) (b : Fin m → ℕ), univ.val.map b = p.parts ∧
      Nonempty (Set.Iic π ≃o ((j : Fin m) → Q (b j))) := by
  obtain ⟨ρ, hρ, hρπ⟩ := hQ.exists_isMin_le π
  obtain ⟨m, b, hb, hsum, -, he⟩ := hQ.exists_orderIso_pi hρ hρπ
  exact ⟨⟨univ.val.map b, by simpa using hb, hsum⟩, m, b, rfl, he⟩

/-- The *type* `λ(π)` of an element `π` of the member `Q n` of an exponential structure: the
partition of `n` whose parts are the numbers `b j` that the definition of an exponential structure
provides for `π` and a minimal element below `π`. Both the minimal element and the numbers `b j` are
chosen. In terms of the parts `b j` of the type, the elements below `π` form the product of the
`Q (b j)` (`TauCeti.IsExponentialStructure.nonempty_orderIso_Iic`), and for every minimal `ρ ≤ π`
the interval `[ρ, π]` is the product of the lattices of partitions of `Fin (b j)`
(`TauCeti.IsExponentialStructure.nonempty_orderIso_Icc`). -/
noncomputable def type (hQ : IsExponentialStructure Q) (π : Q n) : n.Partition :=
  (hQ.exists_partition π).choose

/-- If the numbers `b j` are the parts of the type of `π`, in any order, then the elements below `π`
form the product of the `Q (b j)`. -/
theorem nonempty_orderIso_Iic (hQ : IsExponentialStructure Q) {ι : Type*} [Fintype ι] {b : ι → ℕ}
    (hb : univ.val.map b = (hQ.type π).parts) :
    Nonempty (Set.Iic π ≃o ((j : ι) → Q (b j))) := by
  obtain ⟨m, c, hc, ⟨f⟩⟩ := (hQ.exists_partition π).choose_spec
  obtain ⟨σ, rfl⟩ := Function.exists_equiv_of_map_univ_eq (hb.trans hc.symm)
  exact ⟨f.trans (.piCongrLeft' _ σ.symm)⟩

/-- If the numbers `b j` are the parts of the type of `π`, in any order, and `ρ ≤ π` is minimal,
then the interval `[ρ, π]` is the product of the lattices of partitions of `Fin (b j)`. -/
theorem nonempty_orderIso_Icc (hQ : IsExponentialStructure Q) (hρ : IsMin ρ) (hρπ : ρ ≤ π)
    {ι : Type*} [Fintype ι] {b : ι → ℕ} (hb : univ.val.map b = (hQ.type π).parts) :
    Nonempty (Set.Icc ρ π ≃o ((j : ι) → Finpartition (univ : Finset (Fin (b j))))) := by
  obtain ⟨f⟩ := hQ.nonempty_orderIso_Iic hb
  exact nonempty_orderIso_Icc_of_orderIso_Iic (fun _ _ => hQ.nonempty_orderIso_Ici_of_isMin)
    f hρ hρπ

/-- The elements above `π` form the lattice of partitions of `Fin k`, where `k` is the number of
parts of the type of `π`. -/
theorem nonempty_orderIso_Ici (hQ : IsExponentialStructure Q) (π : Q n) :
    Nonempty (Set.Ici π ≃o
      Finpartition (univ : Finset (Fin (Multiset.card (hQ.type π).parts)))) := by
  obtain ⟨ρ, hρ, hρπ⟩ := hQ.exists_isMin_le π
  obtain ⟨e⟩ := hQ.nonempty_orderIso_Ici_of_isMin hρ
  obtain ⟨i⟩ := e.nonempty_orderIso_Ici_fin hρπ
  obtain ⟨f⟩ := e.nonempty_orderIso_Icc_fin hρπ
  obtain ⟨g⟩ := hQ.nonempty_orderIso_Icc hρ hρπ (Multiset.map_univ_coe _)
  generalize e ⟨π, hρπ⟩ = σ at i f
  suffices h : #σ.parts = Multiset.card (hQ.type π).parts from h ▸ ⟨i⟩
  -- compare the ranks of the two decompositions of the interval `[ρ, π]`
  have hrank := (f.symm.trans g).sum_card_sub_one_eq_of_pi_finpartition
  simp only [card_fin] at hrank
  have hσ : ∑ B : σ.parts, (#B.val - 1) = n - #σ.parts := by
    rw [sum_coe_sort σ.parts fun B => #B - 1, σ.sum_card_sub_one, card_fin]
  have hπ : ∑ i : (hQ.type π).parts, ((i : ℕ) - 1) = n - Multiset.card (hQ.type π).parts := by
    rw [sum_tsub_distrib _ fun i _ => (hQ.type π).parts_pos Multiset.coe_mem,
      ← Multiset.sum_eq_sum_coe, (hQ.type π).parts_sum]
    simp
  have hσn : #σ.parts ≤ n := σ.card_parts_le_card.trans_eq (card_fin n)
  have hπn := (hQ.type π).card_parts_le
  omega

/-- For `n ≠ 0`, if the elements above `π` in `Q n` form the lattice of partitions of `Fin k` with
`k ≠ 0`, then the type of `π` has `k` parts. -/
theorem card_parts_type_eq (hQ : IsExponentialStructure Q) (hn : n ≠ 0) {k : ℕ} (hk : k ≠ 0)
    (e : Set.Ici π ≃o Finpartition (univ : Finset (Fin k))) :
    Multiset.card (hQ.type π).parts = k := by
  obtain ⟨f⟩ := hQ.nonempty_orderIso_Ici π
  have : NeZero k := ⟨hk⟩
  have : NeZero (Multiset.card (hQ.type π).parts) :=
    ⟨fun h => (hQ.type π).parts_ne_zero hn (Multiset.card_eq_zero.1 h)⟩
  simpa using OrderIso.card_eq_of_finpartition univ_nonempty univ_nonempty (f.symm.trans e)

/-- The elements of type `(n)` are the greatest elements of `Q n`. -/
@[simp]
theorem type_eq_indiscrete_iff (hQ : IsExponentialStructure Q) :
    hQ.type π = .indiscrete n ↔ IsTop π := by
  obtain ⟨t, ht⟩ := hQ.exists_isTop n
  obtain ⟨e⟩ := hQ.nonempty_orderIso_Ici π
  rw [← Nat.Partition.card_parts_le_one_iff, ← isExponentialStructure_finpartition.subsingleton_iff,
    ← e.toEquiv.subsingleton_congr, Set.subsingleton_coe, Set.subsingleton_Ici_iff]
  exact ⟨fun h => ht.mono (h (ht π)), IsTop.isMax⟩

/-- The elements of type `(1, …, 1)` are the minimal elements of `Q n`. -/
@[simp]
theorem type_eq_ones_iff (hQ : IsExponentialStructure Q) :
    hQ.type π = Nat.Partition.ones n ↔ IsMin π := by
  obtain ⟨f⟩ := hQ.nonempty_orderIso_Iic (π := π) (Multiset.map_univ_coe _)
  rw [_root_.Nat.Partition.eq_ones_iff, ← Set.subsingleton_Iic_iff, ← Set.subsingleton_coe]
  refine ⟨fun h => ?_, fun _ x hx => ?_⟩
  · have (i : (hQ.type π).parts) : Subsingleton (Q i) :=
      hQ.subsingleton_iff.2 (h i Multiset.coe_mem).le
    exact f.injective.subsingleton
  · rw [← Multiset.map_univ_coe (hQ.type π).parts] at hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    have (j : (hQ.type π).parts) : Nonempty (Q j) := ⟨(hQ.exists_isTop j).choose⟩
    have := f.symm.injective.subsingleton
    have := (Function.surjective_eval (β := fun j : (hQ.type π).parts => Q j) i).subsingleton
    exact (hQ.subsingleton_iff.1 this).antisymm ((hQ.type π).parts_pos Multiset.coe_mem)

/-- The number of minimal elements below `π` is the product of the denominators `M(i)` over the
parts `i` of the type of `π`. -/
theorem natCard_isMin_and_le (hQ : IsExponentialStructure Q) (π : Q n) :
    Nat.card {ρ : Q n // IsMin ρ ∧ ρ ≤ π} =
      ((hQ.type π).parts.map (ExponentialStructure.denom Q)).prod := by
  obtain ⟨f⟩ := hQ.nonempty_orderIso_Iic (π := π) (Multiset.map_univ_coe _)
  have e : {ρ : Q n // IsMin ρ ∧ ρ ≤ π} ≃ {x : (i : (hQ.type π).parts) → Q i // IsMin x} :=
    ((Equiv.subtypeEquivRight fun _ => and_comm).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ≤ π) IsMin).symm).trans
      (f.toEquiv.subtypeEquiv fun _ => Set.Iic.isMin_coe.trans (OrderIso.isMin_apply f).symm)
  rw [Nat.card_congr e, Pi.card_isMin, ← Multiset.map_univ, prod_map_val]
  simp only [ExponentialStructure.denom_def]

end IsExponentialStructure

namespace ExponentialStructure

/-- The denominators of an exponential structure are positive. -/
theorem denom_pos (hQ : IsExponentialStructure Q) (n : ℕ) : 0 < denom Q n := by
  have := hQ.finite n
  obtain ⟨t, -⟩ := hQ.exists_isTop n
  obtain ⟨ρ, hρ, -⟩ := hQ.exists_isMin_le t
  have : Nonempty {ρ : Q n // IsMin ρ} := ⟨ρ, hρ⟩
  exact Nat.card_pos

/-- A denominator is `1` when the poset has a least element. -/
theorem denom_eq_one_of_isBot {n : ℕ} {x : Q n} (hx : IsBot x) : denom Q n = 1 := by
  simp [denom_def, hx.isMin_iff]

/-- A denominator is `1` when the poset is a single point. -/
private theorem denom_eq_one_of_card_eq_one {n : ℕ} (h : Nat.card (Q n) = 1) : denom Q n = 1 := by
  obtain ⟨hsub, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.1 h
  exact denom_eq_one_of_isBot (Subsingleton.isBot x)

/-- The denominator of index zero of an exponential structure is `1`. -/
@[simp]
theorem denom_zero (hQ : IsExponentialStructure Q) : denom Q 0 = 1 :=
  denom_eq_one_of_card_eq_one hQ.card_zero

/-- The denominator of index one of an exponential structure is `1`. -/
@[simp]
theorem denom_one (hQ : IsExponentialStructure Q) : denom Q 1 = 1 :=
  denom_eq_one_of_card_eq_one hQ.card_one

/-- The denominators of the exponential structure of partition lattices are `1`. -/
@[simp]
theorem denom_finpartition (n : ℕ) :
    denom (fun n => Finpartition (univ : Finset (Fin n))) n = 1 :=
  denom_eq_one_of_isBot isBot_bot

end ExponentialStructure

end TauCeti
