/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PerfectMatching
public import TauCeti.Order.Partition.Finpartition
public import TauCeti.Order.Partition.Pairing
public import TauCeti.Order.Partition.Perm

/-!
# Perfect matchings and pair partitions

A fixed-point-free involution and a partition into two-element blocks encode the same
matching. `TauCeti.PerfectMatching.pairingEquiv` converts between these encodings on any
finite type. Its forward map is the orbit partition, with block `{a, D.val a}` at `a`;
its inverse sends a point to the unique other point of its block.
`TauCeti.PerfectMatching.parts_toFinpartition` lists all the blocks.
`TauCeti.PerfectMatching.toFinpartition_congr` describes how this orbit partition
pulls back along the inverse of a relabelling equivalence. For a permutation `σ` this is the
action of `σ` on partitions (`TauCeti.PerfectMatching.toFinpartition_congr_perm`), so `σ` fixes as
many partitions into pairs as perfect matchings
(`Equiv.Perm.natCard_partCardSubMulAction_two_smul_eq_self_eq_natCard_perfectMatching`), and there
are `(2 * m - 1)‼` partitions of `2 * m` points into pairs
(`Finpartition.natCard_partCardSubMulAction_two`).

The conversion and its characteristic block formulas require no order on the underlying
finite type. Noncrossing compatibility is developed in
`TauCeti/Combinatorics/NoncrossingPartition/PerfectMatching.lean`.
-/

public section

open Finset
open scoped Nat

namespace Finpartition

variable {α : Type*} [Fintype α] [DecidableEq α] {P : Finpartition (univ : Finset α)}

/-- The perfect matching associated to a pair partition sends each point to the other
point of its block. The unique-partner search is computable. -/
def IsPairing.toPerfectMatching (hP : P.IsPairing) : TauCeti.PerfectMatching α := by
  let f (a : α) := (P.part a).choose (· ≠ a) (hP.existsUnique_mem_part_ne (mem_univ a))
  have hf (a : α) : f a ∈ P.part a ∧ f a ≠ a :=
    choose_spec _ _ _
  have hinv : Function.Involutive f := by
    intro a
    have hpart : P.part (f a) = P.part a :=
      (P.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)).mp (hf a).1
    exact (hP.existsUnique_mem_part_ne (mem_univ (f a))).unique
      (hf (f a)) ⟨hpart ▸ P.mem_part (mem_univ a), (hf a).2.symm⟩
  exact ⟨Function.Involutive.toPerm f hinv,
    TauCeti.isPerfectMatching_iff.mpr ⟨hinv, fun a => (hf a).2⟩⟩

/-- The partner determined by a pair partition is characterized by distinct membership
in the same block. -/
@[simp]
theorem IsPairing.toPerfectMatching_apply_eq_iff (hP : P.IsPairing) (a b : α) :
    hP.toPerfectMatching.val a = b ↔ b ∈ P.part a ∧ b ≠ a := by
  exact choose_eq_iff (· ≠ a) (P.part a) _

/-- The block through a point consists of that point and its partner. -/
theorem IsPairing.part_eq_pair (hP : P.IsPairing) (a : α) :
    P.part a = {a, hP.toPerfectMatching.val a} := by
  ext b
  have hf := (hP.toPerfectMatching_apply_eq_iff a _).mp rfl
  by_cases hba : b = a
  · simp [hba]
  · simp only [mem_insert, mem_singleton]
    exact ⟨fun hb => Or.inr ((hP.toPerfectMatching_apply_eq_iff a b).mpr ⟨hb, hba⟩).symm,
      fun hb => hb.elim (fun h => (hba h).elim) (fun h => h ▸ hf.1)⟩

end Finpartition

namespace TauCeti.PerfectMatching

section Finite

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The partition into the two-element orbits of a perfect matching. -/
def toFinpartition (D : PerfectMatching α) : Finpartition (univ : Finset α) :=
  letI : DecidableRel (Equiv.Perm.SameCycle.setoid D.val) :=
    inferInstanceAs (DecidableRel D.val.SameCycle)
  Finpartition.ofSetoid (Equiv.Perm.SameCycle.setoid D.val)

/-- Two points are in the same block precisely when they are equal or matched. -/
theorem mem_part_toFinpartition (D : PerfectMatching α) (a b : α) :
    b ∈ D.toFinpartition.part a ↔ a = b ∨ a = D.val b := by
  simp only [toFinpartition, Finpartition.mem_part_ofSetoid_iff_rel]
  exact D.prop.involutive.sameCycle_iff a b

/-- The matching partition is its orbit partition for any orbit decision procedure. -/
theorem toFinpartition_eq_ofSetoid (D : PerfectMatching α)
    [DecidableRel (Equiv.Perm.SameCycle.setoid D.val)] :
    D.toFinpartition = Finpartition.ofSetoid (Equiv.Perm.SameCycle.setoid D.val) := by
  apply Finpartition.ext_of_part
  intro a _
  ext b
  simp only [mem_part_toFinpartition, Finpartition.mem_part_ofSetoid_iff_rel]
  exact (D.prop.involutive.sameCycle_iff a b).symm

/-- The block through `a` is the pair consisting of `a` and its partner. -/
@[simp]
theorem part_toFinpartition (D : PerfectMatching α) (a : α) :
    D.toFinpartition.part a = {a, D.val a} := by
  ext b
  rw [mem_part_toFinpartition]
  simp only [mem_insert, mem_singleton]
  constructor <;> rintro (h | h)
  · exact Or.inl h.symm
  · exact Or.inr ((D.apply_eq_comm).mpr h.symm).symm
  · exact Or.inl h.symm
  · exact Or.inr ((D.apply_eq_comm).mp h.symm).symm

/-- The blocks of the orbit partition of a perfect matching are its arcs `{a, D.val a}`. -/
@[simp]
theorem parts_toFinpartition (D : PerfectMatching α) :
    D.toFinpartition.parts = univ.image fun a ↦ {a, D.val a} := by
  ext B
  simp only [mem_image, mem_univ, true_and, ← part_toFinpartition]
  constructor
  · intro hB
    obtain ⟨a, -, rfl⟩ := D.toFinpartition.part_surjOn hB
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact D.toFinpartition.part_mem.2 (mem_univ a)

/-- Relabelling a perfect matching by `e` pulls its pair partition back along `e.symm`. -/
theorem toFinpartition_congr {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (D : PerfectMatching α) :
    (congr e D).toFinpartition =
      (D.toFinpartition.copy (image_univ_equiv e.symm).symm).comap e.symm := by
  apply Finpartition.ext_of_part
  intro b _
  simp only [Finpartition.part_comap_copy_equiv, part_toFinpartition, congr_val_apply,
    Equiv.symm_symm, map_insert, map_singleton, Equiv.toEmbedding_apply, Equiv.apply_symm_apply]

/-- Relabelling a perfect matching by a permutation moves its pair partition by that permutation. -/
theorem toFinpartition_congr_perm (σ : Equiv.Perm α) (D : PerfectMatching α) :
    (congr σ D).toFinpartition = σ • D.toFinpartition :=
  -- a permutation acts on partitions by pulling them back along its inverse
  toFinpartition_congr σ D

/-- Every block of the orbit partition of a perfect matching has two elements. -/
theorem isPairing_toFinpartition (D : PerfectMatching α) : D.toFinpartition.IsPairing := by
  rw [Finpartition.isPairing_iff_part]
  intro a _
  simp [Ne.symm (D.apply_ne a)]

/-- Reconstructing the partners of the orbit partition recovers the matching. -/
@[simp]
theorem toPerfectMatching_toFinpartition (D : PerfectMatching α) :
    D.isPairing_toFinpartition.toPerfectMatching = D := by
  ext a
  exact (D.isPairing_toFinpartition.toPerfectMatching_apply_eq_iff a _).mpr
    ⟨by simp, D.apply_ne a⟩

/-- Taking the orbit partition of the matching of a pair partition recovers the partition. -/
@[simp]
theorem _root_.Finpartition.IsPairing.toFinpartition_toPerfectMatching
    {P : Finpartition (univ : Finset α)} (hP : P.IsPairing) :
    hP.toPerfectMatching.toFinpartition = P := by
  apply Finpartition.ext_of_part
  intro a _
  rw [part_toFinpartition, hP.part_eq_pair]

/-- Perfect matchings are equivalent to partitions into pairs, with no ordering required
on the finite underlying type. -/
def pairingEquiv : PerfectMatching α ≃ {P : Finpartition (univ : Finset α) // P.IsPairing} where
  toFun D := ⟨D.toFinpartition, D.isPairing_toFinpartition⟩
  invFun P := P.property.toPerfectMatching
  left_inv := toPerfectMatching_toFinpartition
  right_inv P := Subtype.ext P.property.toFinpartition_toPerfectMatching

/-- The forward conversion of the equivalence is the orbit partition. -/
@[simp]
theorem pairingEquiv_apply_coe (D : PerfectMatching α) :
    (pairingEquiv D).val = D.toFinpartition := (rfl)

/-- The inverse conversion sends each point to its distinct block partner. -/
@[simp]
theorem pairingEquiv_symm_apply (P : {P : Finpartition (univ : Finset α) // P.IsPairing}) :
    pairingEquiv.symm P = P.property.toPerfectMatching := (rfl)

/-- Perfect matchings are equivalent to the partitions all of whose parts have two elements, as
elements of `Finpartition.partCardSubMulAction`. -/
def partCardSubMulActionEquiv : PerfectMatching α ≃ Finpartition.partCardSubMulAction α 2 :=
  pairingEquiv.trans (Equiv.subtypeEquivRight fun _ ↦
    Finpartition.isPairing_iff.trans Finpartition.mem_partCardSubMulAction.symm)

/-- The forward conversion of the equivalence is the orbit partition. -/
@[simp]
theorem partCardSubMulActionEquiv_apply_coe (D : PerfectMatching α) :
    (partCardSubMulActionEquiv D).val = D.toFinpartition := (rfl)

/-- The inverse conversion sends each point to its distinct block partner. -/
@[simp]
theorem partCardSubMulActionEquiv_symm_apply (P : Finpartition.partCardSubMulAction α 2) :
    partCardSubMulActionEquiv.symm P =
      (Finpartition.isPairing_iff.2
        (Finpartition.mem_partCardSubMulAction.1 P.property)).toPerfectMatching := (rfl)

/-- The equivalence between perfect matchings and partitions into pairs is compatible with the
actions of the permutations: relabelling a perfect matching by `σ` acts by `σ` on its partition. -/
theorem partCardSubMulActionEquiv_congr (σ : Equiv.Perm α) (D : PerfectMatching α) :
    partCardSubMulActionEquiv (congr σ D) = σ • partCardSubMulActionEquiv D :=
  Subtype.ext <| by simp [toFinpartition_congr_perm]

/-- **The number of partitions into pairs**: a type with `2 * m` elements has exactly
`(2 * m - 1)‼ = 1 · 3 · 5 ⋯ (2 * m - 1)` partitions into two-element blocks. -/
theorem _root_.Finpartition.natCard_partCardSubMulAction_two {m : ℕ}
    (hα : Fintype.card α = 2 * m) :
    Nat.card (Finpartition.partCardSubMulAction α 2) = (2 * m - 1)‼ := by
  rw [← Nat.card_congr partCardSubMulActionEquiv, Nat.card_eq_fintype_card,
    card_perfectMatching α hα]

/-- A permutation fixes as many partitions into pairs as perfect matchings. -/
theorem _root_.Equiv.Perm.natCard_partCardSubMulAction_two_smul_eq_self_eq_natCard_perfectMatching
    (σ : Equiv.Perm α) :
    Nat.card {P : Finpartition.partCardSubMulAction α 2 // σ • P = P} =
      Nat.card {D : PerfectMatching α // congr σ D = D} := by
  refine (Nat.card_congr (partCardSubMulActionEquiv.subtypeEquiv fun D ↦ ?_)).symm
  rw [← partCardSubMulActionEquiv_congr, EmbeddingLike.apply_eq_iff_eq]

end Finite

end TauCeti.PerfectMatching
