/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Order.Directed

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Lattice.Bounded

/-!
# Indexed unions and intersections of sets

A set defined by a condition `Φ` on the tuple of values of a family of functions is the union,
over the tuples satisfying `Φ`, of the fibres of the family over those tuples.

The union of the binary family `![U, V]` is `U ∪ V`.

For pairwise disjoint sets `C`, the union `⋃ j, C j` splits into the earlier sets, the `k`-th set
and the later sets, and these pieces are disjoint.

## Main results

* `Set.iUnion_vecCons_pair`: the union of a family of two sets.
* `TauCeti.setOf_apply_eq_biUnion_iInter`:
  `{x | Φ (g · x)} = ⋃ ε ∈ {ε | Φ ε}, ⋂ i, {x | g i x = ε i}`.
* `TauCeti.exists_notMem_succ_of_notMem_iInter`: a point outside the intersection of a decreasing
  sequence of sets lies outside `K (k + 1)` for some `k`.
* `TauCeti.exists_map_eq_of_notMem`: a map taking the eventual value of maps which stabilize outside
  a decreasing sequence of sets, with a prescribed value on the intersection.
* `TauCeti.exists_forall_of_antitone`: along a decreasing sequence of sets with empty
  intersection, one value at each point meets, at every stage containing the point, each
  condition that can be met together with the earlier ones.
* `TauCeti.iUnion_eq_union_of_pairwise_disjoint`: the decomposition of `⋃ j, C j` for pairwise
  disjoint `C` and the disjointness of its three pieces.
* `TauCeti.sUnion_sep_subset_eq_inter`: for a family of sets each contained in or disjoint from `s`,
  the union of those contained in `s` is `s ∩ ⋃₀ 𝒞`.
* `TauCeti.preimage_iUnion_eq_of_ne`: a map missing every `Z j` with `j ≠ i` has the same preimage
  of `⋃ j, Z j` as of `Z i`.
* `Monotone.subset_iUnion_and_iUnion_subset_union`: for a monotone family over a directed preorder,
  if new elements added after stage `s` lie in `R s`, then `F s ⊆ ⋃ t, F t ⊆ F s ∪ R s`.
-/

public section

open Function Set

/-- The union of the binary family `![U, V]` is `U ∪ V`. -/
@[simp]
theorem Set.iUnion_vecCons_pair {X : Type*} (U V : Set X) : ⋃ i, ![U, V] i = U ∪ V := by
  simp only [Matrix.vecCons, Set.iUnion_cons, Set.iUnion_of_empty, Set.union_empty]

namespace Monotone

/-- For a monotone family `F` indexed by a directed preorder, if every element added at a later
stage `t ≥ s` lies in `R s`, then `F s ⊆ ⋃ t, F t ⊆ F s ∪ R s`. -/
theorem subset_iUnion_and_iUnion_subset_union {α ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    {F R : ι → Set α} (hmono : Monotone F)
    (hnew : ∀ ⦃s t⦄, s ≤ t → ∀ x ∈ F t, x ∉ F s → x ∈ R s) (s : ι) :
    F s ⊆ ⋃ t, F t ∧ (⋃ t, F t) ⊆ F s ∪ R s := by
  refine ⟨Set.subset_iUnion F s, fun x hx => ?_⟩
  obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hx
  by_cases hs : x ∈ F s
  · exact Or.inl hs
  · obtain ⟨u, hsu, htu⟩ := exists_ge_ge s t
    exact Or.inr (hnew hsu x (hmono htu ht) hs)

end Monotone

namespace TauCeti

/-- The set of points where a family of functions `g i` satisfies a condition `Φ` on its tuple of
values is the union, over the tuples `ε` satisfying `Φ`, of the sets where `g i = ε i` for all
`i`. -/
theorem setOf_apply_eq_biUnion_iInter {α ι : Type*} {β : ι → Type*} (g : (i : ι) → α → β i)
    (Φ : ((i : ι) → β i) → Prop) :
    {x | Φ fun i => g i x} = ⋃ ε ∈ {ε | Φ ε}, ⋂ i, {x | g i x = ε i} := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop]
  exact ⟨fun h => ⟨_, h, fun _ => rfl⟩, fun ⟨ε, hε, h⟩ => (funext h).symm ▸ hε⟩

/-- A point outside the intersection of a decreasing sequence of sets lies outside `K (k + 1)` for
some `k`. -/
theorem exists_notMem_succ_of_notMem_iInter {α : Type*} {K : ℕ → Set α}
    (hKsucc : ∀ i, K (i + 1) ⊆ K i) {x : α} (hx : x ∉ ⋂ i, K i) : ∃ k, x ∉ K (k + 1) := by
  obtain ⟨i, hi⟩ : ∃ i, x ∉ K i := by simpa using hx
  exact ⟨i, fun h ↦ hi (hKsucc i h)⟩

/-- Let `K₀ ⊇ K₁ ⊇ ⋯` be a decreasing sequence of sets, and `G k` maps such that `G m = G k` outside
`K (k + 1)` whenever `k ≤ m`. For every `q` there is a map `g` with value `q` on `⋂ i, K i` which
agrees with `G k` outside `K (k + 1)` for every `k`. -/
theorem exists_map_eq_of_notMem {α β : Type*} {K : ℕ → Set α} (hKsucc : ∀ i, K (i + 1) ⊆ K i)
    {G : ℕ → α → β} (hGstab : ∀ k m, k ≤ m → ∀ x ∉ K (k + 1), G m x = G k x) (q : β) :
    ∃ g : α → β, (∀ x ∈ ⋂ i, K i, g x = q) ∧ ∀ k x, x ∉ K (k + 1) → g x = G k x := by
  classical
  have hex (x : α) (hx : x ∉ ⋂ i, K i) := exists_notMem_succ_of_notMem_iInter hKsucc hx
  refine ⟨fun x ↦ if hx : x ∈ ⋂ i, K i then q else G (hex x hx).choose x,
    fun x hx ↦ dite_eq_left hx, fun k x hx ↦ ?_⟩
  have hxX : x ∉ ⋂ i, K i := fun h ↦ hx (mem_iInter.1 h _)
  have hj := (hex x hxX).choose_spec
  dsimp only
  rw [dite_eq_right hxX]
  rcases le_total (hex x hxX).choose k with hjk | hkj
  · exact (hGstab _ k hjk x hj).symm
  · exact hGstab k _ hkj x hx

/-- For pairwise disjoint sets `C` indexed by a linear order, the union `⋃ j, C j` splits into the
earlier sets, the `k`-th set and the later sets, and these three pieces are disjoint. -/
theorem iUnion_eq_union_of_pairwise_disjoint {α ι : Type*} [LinearOrder ι] {C : ι → Set α}
    (hC : Pairwise (Disjoint on C)) (k : ι) :
    ⋃ j, C j = (⋃ i < k, C i) ∪ (C k ∪ ⋃ i, ⋃ (_ : k < i), C i) ∧
    Disjoint (⋃ i < k, C i) (C k ∪ ⋃ i, ⋃ (_ : k < i), C i) ∧
    Disjoint (C k) (⋃ i, ⋃ (_ : k < i), C i) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [not_lt, Set.biUnion_ge, Set.iSup_eq_iUnion] using iSup_split C (· < k)
  · simp only [disjoint_union_right, disjoint_iUnion_left, disjoint_iUnion_right]
    exact ⟨fun i hi ↦ hC hi.ne, fun i hi i' hi' ↦ hC (hi'.trans hi).ne⟩
  · simp only [disjoint_iUnion_right]
    exact fun i hi ↦ hC hi.ne

/-- If every member of a family `𝒞` of sets is either contained in `s` or disjoint from `s`, then
the union of the members contained in `s` equals `s ∩ ⋃₀ 𝒞`. -/
theorem sUnion_sep_subset_eq_inter {α : Type*} {s : Set α} {𝒞 : Set (Set α)}
    (h : ∀ t ∈ 𝒞, t ⊆ s ∨ Disjoint t s) :
    ⋃₀ {t ∈ 𝒞 | t ⊆ s} = s ∩ ⋃₀ 𝒞 := by
  ext x
  simp only [mem_sUnion, mem_sep_iff, mem_inter_iff]
  refine ⟨fun ⟨t, ⟨ht𝒞, hts⟩, hxt⟩ ↦ ⟨hts hxt, ⟨t, ht𝒞, hxt⟩⟩, fun ⟨hxs, t, ht𝒞, hxt⟩ ↦ ?_⟩
  exact ⟨t, ⟨ht𝒞, (h t ht𝒞).resolve_right fun hd ↦ disjoint_left.1 hd hxt hxs⟩, hxt⟩

/-- A map missing every `Z j` with `j ≠ i` has the same preimage of `⋃ j, Z j` as of `Z i`. -/
theorem preimage_iUnion_eq_of_ne {α β ι : Type*} {Z : ι → Set β} (g : α → β) {i : ι}
    (hg : ∀ j ≠ i, ∀ a, g a ∉ Z j) : g ⁻¹' ⋃ j, Z j = g ⁻¹' Z i := by
  ext a
  simp only [mem_preimage, mem_iUnion]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun h ↦ ⟨i, h⟩⟩
  obtain rfl | hji := eq_or_ne j i
  · exact hj
  · exact (hg j hji a hj).elim

/-- Removing an indexed family of sets from `s` only requires the members that meet `s`. -/
theorem sdiff_iUnion_subtype_inter_nonempty {α ι : Type*} (s : Set α) (t : ι → Set α) :
    s \ (⋃ i : {i | (t i ∩ s).Nonempty}, t i) = s \ ⋃ i, t i := by
  ext x
  simp only [mem_sdiff, mem_iUnion]
  constructor
  · rintro ⟨hx, havoid⟩
    exact ⟨hx, fun ⟨i, hi⟩ => havoid ⟨⟨i, x, hi, hx⟩, hi⟩⟩
  · rintro ⟨hx, havoid⟩
    exact ⟨hx, fun ⟨i, hi⟩ => havoid ⟨i.val, hi⟩⟩

/-- Let `J` be a decreasing sequence of sets with empty intersection, and `R k i` a condition on
elements of `Y i`. Then a single choice `y i` at each index satisfies `R k i` whenever `i ∈ J k`
and the conditions `R 0 i, …, R k i` can be met together: take `y i` meeting `R 0 i, …, R n i`
for the largest `n` it can, below the first time `i` leaves `J`. -/
theorem exists_forall_of_antitone {ι : Type*} {J : ℕ → Set ι} (hJa : Antitone J)
    (hJe : ⋂ n, J n = ∅) {Y : ι → Type*} [∀ i, Nonempty (Y i)] (R : ℕ → ∀ i, Y i → Prop) :
    ∃ y : ∀ i, Y i, ∀ k i, i ∈ J k → (∃ z, ∀ j ≤ k, R j i z) → R k i (y i) := by
  classical
  have hJex (i : ι) : ∃ m, i ∉ J m := by
    by_contra! h
    exact (eq_empty_iff_forall_notMem.1 hJe) i (mem_iInter.2 h)
  -- `m i` is the first time `i` leaves `J`, and `n i` the largest feasible stage below it.
  let m : ι → ℕ := fun i => Nat.find (hJex i)
  have hm {i : ι} {k : ℕ} (hk : i ∈ J k) : k ≤ m i := by
    by_contra! h
    exact Nat.find_spec (hJex i) (hJa h.le hk)
  let n : ι → ℕ := fun i => Nat.findGreatest (fun k => ∃ z, ∀ j ≤ k, R j i z) (m i)
  refine ⟨fun i => if h : ∃ z, ∀ j ≤ n i, R j i z then h.choose else Classical.arbitrary _,
    fun k i hJ hk => ?_⟩
  have hn : ∃ z, ∀ j ≤ n i, R j i z :=
    Nat.findGreatest_spec (P := fun k => ∃ z, ∀ j ≤ k, R j i z) (hm hJ) hk
  simp only [hn, ↓reduceDIte]
  exact hn.choose_spec k (Nat.le_findGreatest (hm hJ) hk)

end TauCeti
