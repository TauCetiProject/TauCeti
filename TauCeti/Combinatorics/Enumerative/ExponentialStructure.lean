/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Preorder.Chain
public import TauCeti.Order.Partition.Finpartition

import TauCeti.Order.Chain.Maximal
import TauCeti.Order.Hom.Set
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

## Main definitions

* `TauCeti.IsExponentialStructure Q`: the sequence `Q` of posets is an exponential structure.
* `TauCeti.ExponentialStructure.denom Q n`: the number `M(n)` of minimal elements of `Q n`.

## Main results

* `TauCeti.IsExponentialStructure.nonempty_orderIso_Ici_of_isMin`: above a minimal element, `Q n` is
  the partition lattice `Π_n`.
* `TauCeti.IsExponentialStructure.exists_finpartition_orderIso`: for a minimal `ρ ≤ π` in
  `Q n` there is a partition `σ` of `Fin n` such that `[ρ, π]` is the product of the `Π_{#B}` over
  the parts `B` of `σ`, and the elements above `π` form `Π_k` with `k` the number of parts of `σ`.
* `TauCeti.isExponentialStructure_iff`: in the definition it is enough to decompose the principal
  ideals; the decomposition of the intervals `[ρ, π]` with the same `b_j` follows.
* `TauCeti.isExponentialStructure_finpartition`: the partition lattices `Π_n` form an exponential
  structure, with denominators `1` (`TauCeti.ExponentialStructure.denom_finpartition`).

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Definition 5.5.1 and the discussion after
  it.
* R. P. Stanley, *Exponential structures*, Studies in Applied Mathematics 59 (1978), Section 2.
* The definitions are adapted from `IsExponentialStructure` and `denomSeq` in
  `EnumerativeCombinatorics/Definitions.lean`, and `nonempty_orderIso_Ici_of_isMin` and
  `isExponentialStructure_iff` from `IsExponentialStructure.nonempty_orderIso_Icc_of_isMin` in
  `EnumerativeCombinatorics/ExponentialFormula/ExponentialStructure.lean` and
  `IsExponentialStructure.nonempty_orderIso_Icc_of_orderIso_Iic` in
  `EnumerativeCombinatorics/ExponentialFormula/ExponentialStructureType.lean`, of
  https://github.com/AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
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

/-- The *denominator* `M(n)` of a sequence `Q` of posets: the number of minimal elements of
`Q n`. -/
noncomputable def ExponentialStructure.denom (Q : ℕ → Type*) [∀ n, PartialOrder (Q n)] (n : ℕ) :
    ℕ :=
  Nat.card {ρ : Q n // IsMin ρ}

/-- If all maximal chains of a poset `P` have `n` elements, and the elements above a minimal
element `ρ` form some partition lattice, then they form the lattice of partitions of `Fin n`. -/
private theorem nonempty_orderIso_Ici_of_ncard_eq {P : Type*} [PartialOrder P] {n k : ℕ}
    (hP : ∀ C : Set P, IsMaxChain (· ≤ ·) C → C.ncard = n) {ρ : P} (hρ : IsMin ρ)
    (e : Set.Ici ρ ≃o Finpartition (univ : Finset (Fin k))) :
    Nonempty (Set.Ici ρ ≃o Finpartition (univ : Finset (Fin n))) := by
  obtain ⟨C, hC, -⟩ := (IsChain.empty (α := Set.Iic ρ) (r := (· ≤ ·))).exists_maxChain
  obtain ⟨D, hD, -⟩ := (IsChain.empty (α := Set.Ici ρ) (r := (· ≤ ·))).exists_maxChain
  -- as `ρ` is minimal, a maximal chain `D` above `ρ` is a maximal chain of `P`
  have hCD : Subtype.val '' C ⊆ Subtype.val '' D := by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨⟨ρ, le_rfl⟩, hD.bot_mem, (hρ.eq_of_le x.property).symm⟩
  have hcard := hP _ (hC.image_val_union_image_val hD)
  rw [Set.union_eq_self_of_subset_left hCD,
    Set.ncard_image_of_injective _ Subtype.val_injective] at hcard
  rw [← Set.ncard_image_of_injective D e.injective] at hcard
  rcases eq_or_ne k 0 with rfl | hk
  · -- `Π_0` is a point, like `Π_1`
    have := Finpartition.subsingleton_of_card_le_one (s := (univ : Finset (Fin 0))) (by simp)
    have hn1 : n ≤ 1 := hcard ▸ Set.ncard_le_one_of_subsingleton _
    have := Finpartition.subsingleton_of_card_le_one (s := (univ : Finset (Fin n))) (by simpa)
    have := uniqueOfSubsingleton (⊥ : Finpartition (univ : Finset (Fin 0)))
    have := uniqueOfSubsingleton (⊥ : Finpartition (univ : Finset (Fin n)))
    exact ⟨e.trans (.ofUnique _ _)⟩
  · have : NeZero k := ⟨hk⟩
    rw [(hD.image e).ncard_eq_card_of_finpartition univ_nonempty, card_fin] at hcard
    exact hcard ▸ ⟨e⟩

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

/-- In an exponential structure, the elements of `Q n` above a minimal element form the lattice of
partitions of `Fin n`. -/
theorem nonempty_orderIso_Ici_of_isMin (hQ : IsExponentialStructure Q) (hρ : IsMin ρ) :
    Nonempty (Set.Ici ρ ≃o Finpartition (univ : Finset (Fin n))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have := (Nat.card_eq_one_iff_unique.1 hQ.card_zero).1
    have := Finpartition.subsingleton_of_card_le_one (s := (univ : Finset (Fin 0))) (by simp)
    have := uniqueOfSubsingleton (⊥ : Finpartition (univ : Finset (Fin 0)))
    have : Unique (Set.Ici ρ) := ⟨⟨⟨ρ, le_rfl⟩⟩, fun _ => Subsingleton.elim _ _⟩
    exact ⟨.ofUnique _ _⟩
  · obtain ⟨k, ⟨e⟩⟩ := hQ.exists_orderIso_Ici ρ
    exact nonempty_orderIso_Ici_of_ncard_eq (fun _ hC => hQ.ncard_of_isMaxChain hn hC) hρ e

/-- Let `ρ ≤ π` in the member `Q n` of an exponential structure, with `ρ` minimal. Then there is a
partition `σ` of `Fin n` such that the interval `[ρ, π]` is the product over the parts `B` of `σ` of
the lattices of partitions of `Fin #B`, and the elements above `π` form the lattice of partitions of
`Fin k`, where `k` is the number of parts of `σ`. -/
theorem exists_finpartition_orderIso (hQ : IsExponentialStructure Q) (hρ : IsMin ρ) (hρπ : ρ ≤ π) :
    ∃ σ : Finpartition (univ : Finset (Fin n)),
      Nonempty (Set.Icc ρ π ≃o
        ((B : σ.parts) → Finpartition (univ : Finset (Fin #B.val)))) ∧
      Nonempty (Set.Ici π ≃o Finpartition (univ : Finset (Fin #σ.parts))) := by
  obtain ⟨e⟩ := hQ.nonempty_orderIso_Ici_of_isMin hρ
  let π' : Set.Ici ρ := ⟨π, hρπ⟩
  obtain ⟨f⟩ := (e π').nonempty_orderIso_Iic_fin
  obtain ⟨g⟩ := (e π').nonempty_orderIso_Ici_fin
  -- intervals of `Q n` above `ρ` are intervals of `Set.Ici ρ`, which `e` maps to those of `Π_n`
  let i : Set.Icc ρ π ≃o Set.Iic π' :=
    { toFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun x := ⟨x.val.val, x.val.property, x.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }
  let j : Set.Ici π ≃o Set.Ici π' :=
    { toFun x := ⟨⟨x.val, hρπ.trans x.property⟩, x.property⟩
      invFun x := ⟨x.val.val, x.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨e π', ⟨(i.trans (e.subtypeEquiv fun _ => e.le_iff_le.symm)).trans f⟩,
    ⟨(j.trans (e.subtypeEquiv fun _ => e.le_iff_le.symm)).trans g⟩⟩

end IsExponentialStructure

/-- In the definition of an exponential structure, it is enough to ask that the elements below each
`π` in `Q n` form a product of members `Q (b j)` with positive `b j` of sum `n`. Then for every
minimal `ρ ≤ π` the interval `[ρ, π]` is the product of the lattices of partitions of `Fin (b j)`
for the same numbers `b j`. -/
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
    have := hQ.finite n
    obtain ⟨ρ, hρπ, hρ⟩ := Finite.exists_le_minimal (p := fun _ : Q n => True) (a := π) trivial
    obtain ⟨m, b, hb, hsum, -, he⟩ :=
      hQ.exists_orderIso_pi (fun x hx => hρ.2 trivial hx) hρπ
    exact ⟨m, b, hb, hsum, he⟩
  · rintro ⟨hfin, h0, htop, hchain, hupper, hlower⟩
    refine ⟨hfin, h0, htop, fun n hn C hC => hchain n hn C hC, fun n π => hupper n π,
      fun n π ρ hρ hρπ => ?_⟩
    obtain ⟨m, b, hb, hsum, ⟨f⟩⟩ := hlower n π
    let ρ' : Set.Iic π := ⟨ρ, hρπ⟩
    -- the image of `ρ` in the product has minimal coordinates, above which each factor is known
    have hfρ : IsMin (f ρ') := (OrderIso.isMin_apply f).2 fun x hx => hρ hx
    have key (j : Fin m) :
        Nonempty (Set.Ici (f ρ' j) ≃o Finpartition (univ : Finset (Fin (b j)))) := by
      obtain ⟨k, ⟨e⟩⟩ := hupper (b j) (f ρ' j)
      exact nonempty_orderIso_Ici_of_ncard_eq (hchain (b j) (hb j).ne') (hfρ.apply j) e
    let i : Set.Icc ρ π ≃o Set.Ici ρ' :=
      { toFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
        invFun x := ⟨x.val.val, x.property, x.val.property⟩
        left_inv _ := rfl
        right_inv _ := rfl
        map_rel_iff' := Iff.rfl }
    let p : Set.Ici (f ρ') ≃o ((j : Fin m) → Set.Ici (f ρ' j)) :=
      { toFun x j := ⟨x.val j, x.property j⟩
        invFun x := ⟨fun j => (x j).val, fun j => (x j).property⟩
        left_inv _ := rfl
        right_inv _ := rfl
        map_rel_iff' := Iff.rfl }
    exact ⟨m, b, hb, hsum, ⟨((i.trans (f.subtypeEquiv fun _ => f.le_iff_le.symm)).trans p).trans
      (.piCongrRight fun j => (key j).some)⟩, ⟨f⟩⟩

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

namespace ExponentialStructure

variable (Q) in
/-- The denominator `M(n)` counts the minimal elements of `Q n`. -/
theorem denom_def (n : ℕ) : denom Q n = Nat.card {ρ : Q n // IsMin ρ} :=
  (rfl)

/-- The denominators of an exponential structure are positive. -/
theorem denom_pos (hQ : IsExponentialStructure Q) (n : ℕ) : 0 < denom Q n := by
  have := hQ.finite n
  obtain ⟨t, -⟩ := hQ.exists_isTop n
  obtain ⟨ρ, -, hρ⟩ := Finite.exists_le_minimal (p := fun _ : Q n => True) (a := t) trivial
  have : Nonempty {ρ : Q n // IsMin ρ} := ⟨ρ, fun x hx => hρ.2 trivial hx⟩
  exact Nat.card_pos

/-- A denominator is `1` when the poset is a single point. -/
private theorem denom_eq_one_of_card_eq_one {n : ℕ} (h : Nat.card (Q n) = 1) : denom Q n = 1 := by
  obtain ⟨hsub, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.1 h
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨x, fun y _ => (Subsingleton.elim x y).le⟩⟩

/-- The denominator of index zero of an exponential structure is `1`. -/
theorem denom_zero (hQ : IsExponentialStructure Q) : denom Q 0 = 1 :=
  denom_eq_one_of_card_eq_one hQ.card_zero

/-- The denominator of index one of an exponential structure is `1`. -/
theorem denom_one (hQ : IsExponentialStructure Q) : denom Q 1 = 1 :=
  denom_eq_one_of_card_eq_one hQ.card_one

/-- The denominators of the exponential structure of partition lattices are `1`. -/
@[simp]
theorem denom_finpartition (n : ℕ) :
    denom (fun n => Finpartition (univ : Finset (Fin n))) n = 1 :=
  Nat.card_eq_one_iff_unique.2 ⟨⟨fun ρ σ => Subtype.ext <|
    (isMin_iff_eq_bot.1 ρ.property).trans (isMin_iff_eq_bot.1 σ.property).symm⟩,
    ⟨⊥, isMin_bot⟩⟩

end ExponentialStructure

end TauCeti
