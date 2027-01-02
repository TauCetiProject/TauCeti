/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import TauCeti.Combinatorics.Enumerative.RPartition.Basic
public import TauCeti.Order.Partition.Fibre
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.GroupTheory.Perm.Basic

/-!
# Minimal `r`-partitions

A family `w` of `r` permutations of a finite type `α` matches the `r` copies of `α` in `Fin r × α`
with each other: the point `y` of the `j`-th copy is matched with the point `x` of the `i`-th copy
when `w j y = w i x`. The classes of matched points are the parts of an `r`-partition
`TauCeti.RPartition.ofPerm w`, each of whose parts has exactly one point in every slice. These are
the minimal `r`-partitions: there is one below every `r`-partition. Two families `w` and `w'` give
the same `r`-partition exactly when they differ by one permutation applied after all the `w i`, so
the minimal `(r + 1)`-partitions correspond to the families of `r` permutations, and there are
`(#α)! ^ (r - 1)` minimal `r`-partitions of `α`.

For `r ≥ 1` and `α = Fin n`, this number is the denominator `M(n) = n! ^ (r - 1)` of the exponential
structure formed by the `r`-partitions, in the sense of Stanley. For `r = 2` it is the number `n!`
of bijections between the rows and the columns of an `n × n` matrix.

## Main declarations

* `TauCeti.RPartition.ofPerm`: the `r`-partition of a family of `r` permutations.
* `TauCeti.RPartition.exists_ofPerm_le`: every `r`-partition is coarser than one of these.
* `TauCeti.RPartition.isMin_iff_forall_card_prodSlice_eq_one`,
  `TauCeti.RPartition.isMin_iff_forall_slicePartition_eq_bot`,
  `TauCeti.RPartition.isMin_iff_card_parts_eq` and
  `TauCeti.RPartition.isMin_iff_exists_ofPerm_eq`: characterizations of the minimal `r`-partitions.
* `TauCeti.RPartition.slicePartitionOrderIso`: coarsenings of a minimal `r`-partition correspond
  to partitions of `α` by taking any one slice.
* `TauCeti.RPartition.piPermEquivIsMin`: the minimal `(r + 1)`-partitions are the families of `r`
  permutations.
* `TauCeti.RPartition.natCard_isMin`: the number of minimal `r`-partitions.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press, 1999,
  Example 5.5.2(d).
* R. P. Stanley, *Exponential structures*, Studies in Applied Mathematics 59 (1978), 73–82,
  Example 2.5.
* `TauCeti.RPartition.ofPerm`, `TauCeti.RPartition.isMin_ofPerm`,
  `TauCeti.RPartition.ofPerm_eq_ofPerm_iff`, `TauCeti.RPartition.isMin_iff_exists_ofPerm_eq`,
  `TauCeti.RPartition.piPermEquivIsMin` and `TauCeti.RPartition.natCard_isMin` follow
  `EnumerativeCombinatorics.permRPartition`, `EnumerativeCombinatorics.isMin_permRPartition`,
  `EnumerativeCombinatorics.eq_of_permRPartition_eq`,
  `EnumerativeCombinatorics.exists_permRPartition_eq_of_isMin` and
  `EnumerativeCombinatorics.RPartition.ncard_setOf_isMin` of
  `EnumerativeCombinatorics/ExponentialFormula/RPartition.lean`, with the inverse permutations.
  The characterizations by the sizes of the slices and by the number of parts follow
  `EnumerativeCombinatorics.RPartition.isMin_iff` and
  `EnumerativeCombinatorics.RPartition.card_parts_of_isMin` of
  `EnumerativeCombinatorics/ExponentialFormula/RPartitionBasic.lean`. All are by Colin Defant, in
  the formalization of Stanley's book by Axiom Math (Apache-2.0),
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
-/

public section

open Finset
open Equiv (Perm)

namespace TauCeti

namespace RPartition

variable {r : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- The slices of the fibres of a family of permutations are singletons. -/
private theorem prodSlice_part_fibrePartition (w : Fin r → Perm α) (p : Fin r × α) (j : Fin r) :
    ((fibrePartition fun q : Fin r × α => w q.1 q.2).part p).prodSlice j =
      {(w j).symm (w p.1 p.2)} := by
  ext x
  simp [part_fibrePartition, Equiv.eq_symm_apply]

/-- The `r`-partition of a family `w` of `r` permutations of `α`: two points `(i, x)` and `(j, y)`
lie in the same part when `w i x = w j y`. -/
def ofPerm (w : Fin r → Perm α) : RPartition r α :=
  ⟨fibrePartition fun p : Fin r × α => w p.1 p.2, Finpartition.isBalanced_def.2 fun B hB i j => by
    obtain ⟨p, -, rfl⟩ := (fibrePartition fun p : Fin r × α => w p.1 p.2).part_surjOn hB
    simp only [prodSlice_part_fibrePartition, card_singleton]⟩

/-- The partition underlying `ofPerm w` is the partition into the fibres of `(i, x) ↦ w i x`. -/
theorem coe_ofPerm (w : Fin r → Perm α) :
    (ofPerm w : Finpartition (univ : Finset (Fin r × α))) =
      fibrePartition fun p : Fin r × α => w p.1 p.2 :=
  (rfl)

@[simp]
theorem mem_part_ofPerm {w : Fin r → Perm α} {p q : Fin r × α} :
    q ∈ (ofPerm w).val.part p ↔ w q.1 q.2 = w p.1 p.2 := by
  simp [coe_ofPerm, part_fibrePartition]

/-- The `j`-th slice of the part of `ofPerm w` through `(i, x)` is the point `y` with
`w j y = w i x`. -/
@[simp]
theorem prodSlice_part_ofPerm (w : Fin r → Perm α) (p : Fin r × α) (j : Fin r) :
    ((ofPerm w).val.part p).prodSlice j = {(w j).symm (w p.1 p.2)} := by
  rw [coe_ofPerm, prodSlice_part_fibrePartition]

/-- The slice partitions of `ofPerm w` are the partitions into singletons. -/
@[simp]
theorem slicePartition_ofPerm (w : Fin r → Perm α) (j : Fin r) :
    (ofPerm w).slicePartition j = ⊥ :=
  Finpartition.ext_of_part fun x hx => by simp [Finpartition.part_bot hx]

/-- Two families of permutations give the same `r`-partition exactly when they differ by one
permutation applied after all of them. -/
theorem ofPerm_eq_ofPerm_iff {w w' : Fin r → Perm α} :
    ofPerm w = ofPerm w' ↔ ∃ g : Perm α, ∀ i, w' i = g * w i := by
  rw [Subtype.ext_iff, coe_ofPerm, coe_ofPerm, fibrePartition_eq_blocks_ker,
    fibrePartition_eq_blocks_ker, Setoid.blocks_inj, Setoid.ker_eq_ker_iff_exists_perm_comp_eq]
  exact exists_congr fun g => by simp [funext_iff, Equiv.ext_iff, eq_comm]

/-- **Every `r`-partition is coarser than the `r`-partition of a family of permutations.** -/
theorem exists_ofPerm_le (π : RPartition r α) : ∃ w : Fin r → Perm α, ofPerm w ≤ π := by
  rcases isEmpty_or_nonempty (Fin r) with _ | ⟨⟨i₀⟩⟩
  · exact ⟨isEmptyElim, Finpartition.le_iff_forall_part_subset.2 isEmptyElim⟩
  -- The slices of a part at `i` and at `i₀` are its fibres under the maps `f i` and `f i₀`.
  let f (j : Fin r) (x : α) : π.val.parts := π.val.partOf (mem_univ (j, x))
  have hf (j : Fin r) (B : π.val.parts) : Function.occCount (f j) B = #(B.val.prodSlice j) := by
    rw [Function.occCount_eq_card_filter]
    congr 1
    ext x
    simp [f, Finpartition.partOf_eq_iff]
  choose w hw using fun i => Function.exists_perm_of_occCount_eq (u := f i) (v := f i₀) fun B => by
    rw [hf, hf, Finpartition.isBalanced_def.1 π.property B B.property]
  have hpart (p : Fin r × α) : π.val.part (i₀, w p.1 p.2) = π.val.part p := by
    simpa only [f, Function.comp_apply, Finpartition.coe_partOf] using
      congrArg Subtype.val (congrFun (hw p.1) p.2)
  refine ⟨w, Finpartition.le_iff_forall_part_subset.2 fun p q hq => ?_⟩
  refine π.val.mem_part_of_part_eq_part (mem_univ _) ?_
  rw [← hpart p, ← hpart q, mem_part_ofPerm.1 hq]

/-- An `r`-partition is minimal exactly when all its slice partitions are partitions into
singletons. -/
theorem isMin_iff_forall_slicePartition_eq_bot {π : RPartition r α} :
    IsMin π ↔ ∀ j, π.slicePartition j = ⊥ := by
  refine ⟨fun h j => ?_, fun h σ hσ => ?_⟩
  · obtain ⟨w, hw⟩ := π.exists_ofPerm_le
    rw [h.eq_of_ge hw, slicePartition_ofPerm]
  · rcases isEmpty_or_nonempty (Fin r) with _ | ⟨⟨j⟩⟩
    · exact Finpartition.le_iff_forall_part_subset.2 isEmptyElim
    · refine (Subtype.ext (Finpartition.eq_of_le_of_card_parts_le hσ ?_)).ge
      rw [← σ.card_parts_slicePartition j, ← π.card_parts_slicePartition j, h j]
      exact Finpartition.card_mono bot_le

/-- The `r`-partition of a family of permutations is minimal. -/
@[simp]
theorem isMin_ofPerm (w : Fin r → Perm α) : IsMin (ofPerm w) :=
  isMin_iff_forall_slicePartition_eq_bot.2 (slicePartition_ofPerm w)

/-- The minimal `r`-partitions are the `r`-partitions of the families of permutations. -/
theorem isMin_iff_exists_ofPerm_eq {π : RPartition r α} :
    IsMin π ↔ ∃ w : Fin r → Perm α, ofPerm w = π :=
  ⟨fun h => π.exists_ofPerm_le.imp fun _ hw => (h.eq_of_ge hw).symm,
    fun ⟨w, hw⟩ => hw ▸ isMin_ofPerm w⟩

/-- An `r`-partition is minimal exactly when every part has one point in every slice. -/
theorem isMin_iff_forall_card_prodSlice_eq_one {π : RPartition r α} :
    IsMin π ↔ ∀ B ∈ π.val.parts, ∀ j, #(B.prodSlice j) = 1 := by
  simp_rw [isMin_iff_forall_slicePartition_eq_bot, Finpartition.eq_bot_iff_forall_card_eq_one,
    parts_slicePartition, forall_mem_image]
  exact ⟨fun h B hB j => h j hB, fun h j B hB => h B hB j⟩

/-- For `r ≠ 0`, an `r`-partition of `α` is minimal exactly when it has as many parts as `α` has
elements. -/
theorem isMin_iff_card_parts_eq [NeZero r] {π : RPartition r α} :
    IsMin π ↔ #π.val.parts = Fintype.card α := by
  rw [isMin_iff_forall_slicePartition_eq_bot]
  refine ⟨fun h => ?_, fun h j => ?_⟩
  · rw [← π.card_parts_slicePartition 0, h, Finpartition.card_bot, card_univ]
  · refine (Finpartition.eq_of_le_of_card_parts_le bot_le ?_).symm
    rw [Finpartition.card_bot, card_parts_slicePartition, h, card_univ]

variable {ρ : RPartition r α}

/-- Above a minimal `r`-partition, taking the `j`-th slice partition is an order isomorphism
onto the lattice of partitions of `α`. -/
noncomputable def slicePartitionOrderIso (hρ : IsMin ρ) (j : Fin r) :
    Set.Ici ρ ≃o Finpartition (univ : Finset α) := by
  let f : Set.Ici ρ ↪o Finpartition (univ : Finset α) :=
    .ofMapLEIff (fun π => π.val.slicePartition j) fun π σ =>
      slicePartition_le_slicePartition_iff π.property σ.property j
  -- The interval and the target have the same size by relabelling the parts of ρ.
  have hc : #(univ : Finset ρ.val.parts) = #(univ : Finset α) := by
    have := j.neZero
    rw [card_univ, Fintype.card_coe, isMin_iff_card_parts_eq.1 hρ, card_univ]
  let e := (ρ.iciOrderIso.trans ρ.val.iciOrderIso).trans
    (Finpartition.congr (equivOfCardEq hc))
  exact RelIso.ofSurjective f (f.injective.surjective_of_finite e.toEquiv)

@[simp]
theorem slicePartitionOrderIso_apply (hρ : IsMin ρ) (j : Fin r) (π : Set.Ici ρ) :
    slicePartitionOrderIso hρ j π = π.val.slicePartition j :=
  (rfl)

/-- The unique coarsening of a minimal `r`-partition with prescribed slice partition `P`
has `P` as its `j`-th slice partition. -/
@[simp]
theorem slicePartition_slicePartitionOrderIso_symm (hρ : IsMin ρ) (j : Fin r)
    (P : Finpartition (univ : Finset α)) :
    ((slicePartitionOrderIso hρ j).symm P).val.slicePartition j = P := by
  rw [← slicePartitionOrderIso_apply hρ, OrderIso.apply_symm_apply]

/-- **The minimal `(r + 1)`-partitions of `α` correspond to the families of `r` permutations of
`α`**: the family `v` gives the `(r + 1)`-partition in which `(0, x)` and `(i.succ, y)` lie in the
same part when `x = v i y`. -/
noncomputable def piPermEquivIsMin (r : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    (Fin r → Perm α) ≃ {π : RPartition (r + 1) α // IsMin π} :=
  Equiv.ofBijective (fun v => ⟨ofPerm (Fin.cons 1 v : Fin (r + 1) → Perm α), isMin_ofPerm _⟩) <| by
    refine ⟨fun v v' h => ?_, fun ⟨π, hπ⟩ => ?_⟩
    · obtain ⟨g, hg⟩ := ofPerm_eq_ofPerm_iff.1 (Subtype.ext_iff.1 h)
      have hg₀ : g = 1 := by simpa using (hg 0).symm
      exact funext fun i => by simpa [hg₀] using (hg i.succ).symm
    · obtain ⟨w, rfl⟩ := isMin_iff_exists_ofPerm_eq.1 hπ
      refine ⟨fun i => (w 0)⁻¹ * w i.succ, Subtype.ext (ofPerm_eq_ofPerm_iff.2 ⟨w 0, ?_⟩)⟩
      exact Fin.cases (by simp) (by simp)

@[simp]
theorem coe_piPermEquivIsMin_apply (v : Fin r → Perm α) :
    (piPermEquivIsMin r α v : RPartition (r + 1) α) = ofPerm (Fin.cons 1 v) :=
  (rfl)

/-- The `i`-th permutation of the family of a minimal `(r + 1)`-partition `π` sends `x` to the point
of the first copy of `α` in the part of `π` through `(i.succ, x)`. -/
@[simp]
theorem part_zero_piPermEquivIsMin_symm_apply (π : {π : RPartition (r + 1) α // IsMin π})
    (i : Fin r) (x : α) :
    π.val.val.part (0, (piPermEquivIsMin r α).symm π i x) = π.val.val.part (i.succ, x) := by
  obtain ⟨v, rfl⟩ := (piPermEquivIsMin r α).surjective π
  rw [Equiv.symm_apply_apply, coe_piPermEquivIsMin_apply]
  refine (Finpartition.mem_part_iff_part_eq_part _ (mem_univ _) (mem_univ _)).1 ?_
  simp

/-- **There are `(#α)! ^ (r - 1)` minimal `r`-partitions of `α`.** -/
theorem natCard_isMin (r : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    Nat.card {π : RPartition r α // IsMin π} = (Fintype.card α).factorial ^ (r - 1) := by
  cases r with
  | zero =>
    have (π : {π : RPartition 0 α // IsMin π}) : π = ⟨ofPerm isEmptyElim, isMin_ofPerm _⟩ :=
      Subtype.ext (Subtype.ext (Finpartition.ext_of_part isEmptyElim))
    rw [Nat.card_eq_one_iff_exists.2 ⟨_, this⟩, zero_tsub, pow_zero]
  | succ r =>
    rw [← Nat.card_congr (piPermEquivIsMin r α), Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_perm, Fintype.card_fin, Nat.add_sub_cancel]

end RPartition

end TauCeti
