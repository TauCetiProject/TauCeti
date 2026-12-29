/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.SimpleGraph.BalancedSeparator.Flap
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Combinatorics.SimpleGraph.BalancedSeparator.ConnectingLemma
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Maps

/-!
# Havens and coveys

A *haven of order `κ`* in a graph chooses, for each set `X` of at most `κ` vertices, an `X`-flap
`β X`, so that `β Y ⊆ β X` whenever `X ⊆ Y`. A *covey* is a finite family of pairwise disjoint
connected sets of vertices, any two of them joined by an edge. A covey with `h` members is the same
as a system of branch sets of a complete minor on `h` vertices.

This file proves the theorem of Alon, Seymour and Thomas that a graph on `n` vertices with a haven
of order `h ^ (3 / 2) * n ^ (1 / 2)` has a covey with `h` members.

## Main definitions

* `SimpleGraph.IsHaven`: a haven of a given order.
* `SimpleGraph.IsCovey`: a covey.

## Main results

* `SimpleGraph.exists_isCovey_card_eq_iff`: a graph has a covey with `h` members if and only if it
  has a system of branch sets, indexed by `Fin h`, of a complete minor on `h` vertices.
* `SimpleGraph.IsHaven.exists_isCovey_card_eq`: a haven of order `h ^ (3 / 2) * n ^ (1 / 2)` gives
  a covey with `h` members.

## Implementation notes

The proof follows Section 3 of Alon, Seymour and Thomas. Put `s = √(h * n)`. Consider a set `X` and
a covey `𝒞` such that `X ⊆ ⋃ 𝒞`, each member of `𝒞` contains at most `s` vertices of `X`, and no
member meets `β X`; the pair `X = ∅`, `𝒞 = ∅` is one. While `𝒞` has fewer than `h` members, the
connecting lemma in `β X` produces another such pair with a smaller value of
`#𝒞 + 2 * (#(β X) + #(X ∪ β X))`, so eventually `𝒞` has `h` members.

## References

* N. Alon, P. Seymour and R. Thomas, *A separator theorem for nonplanar graphs*,
  J. Amer. Math. Soc. 3 (1990), 801-808, <https://doi.org/10.1090/S0894-0347-1990-1065053-0>,
  Theorem 1.5 and Section 3.
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {β : Set V → Set V} {κ : ℝ}

/-! ### Havens -/

/-- A haven of order `κ` in `G` assigns to each finite set `X` of at most `κ` vertices an `X`-flap
`β X`, in such a way that `β Y ⊆ β X` whenever `X ⊆ Y`. The values of `β` on other sets are
irrelevant. -/
structure IsHaven (G : SimpleGraph V) (κ : ℝ) (β : Set V → Set V) : Prop where
  /-- The haven chooses an `X`-flap for each finite set `X` of at most `κ` vertices. -/
  isFlap ⦃X : Set V⦄ : X.Finite → (X.ncard : ℝ) ≤ κ → G.IsFlap X (β X)
  /-- The chosen flap shrinks when the deleted set grows. -/
  anti ⦃X Y : Set V⦄ : X ⊆ Y → Y.Finite → (Y.ncard : ℝ) ≤ κ → β Y ⊆ β X

/-- A haven of order `κ` is a haven of every smaller order. -/
theorem IsHaven.mono {κ' : ℝ} (hβ : G.IsHaven κ β) (h : κ' ≤ κ) : G.IsHaven κ' β where
  isFlap _ hX hXκ := hβ.isFlap hX (hXκ.trans h)
  anti _ _ hXY hY hYκ := hβ.anti hXY hY (hYκ.trans h)

/-! ### Coveys -/

/-- A covey in `G` is a finite set of pairwise disjoint connected sets of vertices, any two of them
joined by an edge. -/
structure IsCovey (G : SimpleGraph V) (𝒞 : Finset (Set V)) : Prop where
  /-- The members are connected. -/
  connected ⦃B : Set V⦄ : B ∈ 𝒞 → (G.induce B).Connected
  /-- Distinct members are disjoint. -/
  disjoint ⦃B B' : Set V⦄ : B ∈ 𝒞 → B' ∈ 𝒞 → B ≠ B' → Disjoint B B'
  /-- Distinct members are joined by an edge. -/
  exists_adj ⦃B B' : Set V⦄ : B ∈ 𝒞 → B' ∈ 𝒞 → B ≠ B' → ∃ x ∈ B, ∃ y ∈ B', G.Adj x y

namespace IsCovey

variable {𝒞 𝒟 : Finset (Set V)} {B D : Set V}

/-- The empty family is a covey. -/
@[simp]
protected theorem empty : G.IsCovey ∅ := by constructor <;> simp

/-- The members of a covey are nonempty. -/
theorem nonempty (h𝒞 : G.IsCovey 𝒞) (hB : B ∈ 𝒞) : B.Nonempty :=
  nonempty_coe_sort.mp (h𝒞.connected hB).nonempty

/-- A subfamily of a covey is a covey. -/
theorem subset (h𝒞 : G.IsCovey 𝒞) (h : 𝒟 ⊆ 𝒞) : G.IsCovey 𝒟 where
  connected _ hB := h𝒞.connected (h hB)
  disjoint _ _ hB hB' := h𝒞.disjoint (h hB) (h hB')
  exists_adj _ _ hB hB' := h𝒞.exists_adj (h hB) (h hB')

/-- Adding to a covey a connected set that is disjoint from every member and joined to every member
by an edge gives a covey. -/
theorem insert [DecidableEq (Set V)] (h𝒞 : G.IsCovey 𝒞) (hD : (G.induce D).Connected)
    (hdis : ∀ B ∈ 𝒞, Disjoint D B) (hadj : ∀ B ∈ 𝒞, ∃ x ∈ D, ∃ y ∈ B, G.Adj x y) :
    G.IsCovey (insert D 𝒞) where
  connected := by simpa using ⟨hD, h𝒞.connected⟩
  disjoint B B' hB hB' hne := by
    rw [Finset.mem_insert] at hB hB'
    obtain rfl | hB := hB <;> obtain rfl | hB' := hB'
    exacts [absurd rfl hne, hdis _ hB', (hdis _ hB).symm, h𝒞.disjoint hB hB' hne]
  exists_adj B B' hB hB' hne := by
    rw [Finset.mem_insert] at hB hB'
    obtain rfl | hB := hB <;> obtain rfl | hB' := hB'
    · exact absurd rfl hne
    · exact hadj _ hB'
    · obtain ⟨x, hx, y, hy, hxy⟩ := hadj _ hB
      exact ⟨y, hy, x, hx, hxy.symm⟩
    · exact h𝒞.exists_adj hB hB' hne

end IsCovey

/-- A graph has a covey with `h` members if and only if it has `h` pairwise disjoint connected sets
of vertices `branch i`, any two of them joined by an edge. The latter are the branch sets of a
complete minor on `h` vertices. -/
theorem exists_isCovey_card_eq_iff {h : ℕ} : (∃ 𝒞, G.IsCovey 𝒞 ∧ 𝒞.card = h) ↔
    ∃ branch : Fin h → Set V, Pairwise (Function.onFun Disjoint branch) ∧
      (∀ i, (G.induce (branch i)).Connected) ∧
      ∀ i j, i ≠ j → ∃ x ∈ branch i, ∃ y ∈ branch j, G.Adj x y := by
  classical
  constructor
  · rintro ⟨𝒞, h𝒞, hcard⟩
    let e := (𝒞.equivFinOfCardEq hcard).symm
    have hne {i j : Fin h} (hij : i ≠ j) : (e i : Set V) ≠ e j :=
      fun h ↦ hij (e.injective (Subtype.ext h))
    exact ⟨fun i ↦ e i, fun i j hij ↦ h𝒞.disjoint (e i).property (e j).property (hne hij),
      fun i ↦ h𝒞.connected (e i).property,
      fun i j hij ↦ h𝒞.exists_adj (e i).property (e j).property (hne hij)⟩
  · rintro ⟨branch, hdis, hconn, hadj⟩
    have hinj : Function.Injective branch := fun i j hij ↦ by
      by_contra hne
      have := hdis hne
      rw [Function.onFun, hij, disjoint_self] at this
      exact (nonempty_coe_sort.mp (hconn j).nonempty).ne_empty this
    refine ⟨Finset.univ.image branch, ⟨by simpa using hconn, ?_, ?_⟩,
      by simp [Finset.card_image_of_injective _ hinj]⟩ <;>
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ hij
      first | exact hdis (ne_of_apply_ne _ hij) | exact hadj i j (ne_of_apply_ne _ hij)

/-! ### From havens to coveys -/

/-- The pairs `(X, 𝒞)` occurring in the proof that havens give coveys. -/
private structure IsNest (G : SimpleGraph V) (β : Set V → Set V) (s : ℝ) (X : Set V)
    (𝒞 : Finset (Set V)) : Prop where
  isCovey : G.IsCovey 𝒞
  subset : ∀ x ∈ X, ∃ B ∈ 𝒞, x ∈ B
  ncard_le : ∀ B ∈ 𝒞, ((X ∩ B).ncard : ℝ) ≤ s
  disjoint : ∀ B ∈ 𝒞, Disjoint B (β X)

/-- The quantity that decreases in the proof that havens give coveys. -/
private noncomputable def nestSize (β : Set V → Set V) (X : Set V) (𝒞 : Finset (Set V)) : ℕ :=
  𝒞.card + 2 * ((β X).ncard + (X ∪ β X).ncard)

variable {s : ℝ} {X T Z B : Set V} {𝒞 : Finset (Set V)}

private theorem IsNest.ncard_le_mul [Finite V] (hX : IsNest G β s X 𝒞) :
    (X.ncard : ℝ) ≤ 𝒞.card * s := by
  have hsub : X ⊆ ⋃ B ∈ 𝒞, X ∩ B := fun x hx ↦ by
    obtain ⟨B, hB, hxB⟩ := hX.subset x hx
    exact mem_biUnion (x := B) hB ⟨hx, hxB⟩
  calc (X.ncard : ℝ) ≤ ∑ B ∈ 𝒞, ((X ∩ B).ncard : ℝ) := by
        exact_mod_cast (ncard_le_ncard hsub).trans (𝒞.set_ncard_biUnion_le fun B ↦ X ∩ B)
    _ ≤ 𝒞.card * s := by simpa using Finset.sum_le_card_nsmul _ _ _ hX.ncard_le

/-- A connected set `T` in `β X` of at most `s` vertices that is joined to every member can be added
to `X` and to the covey if `X ∪ T` has at most `κ` vertices, and this decreases the size. -/
private theorem IsNest.isNest_insert [Finite V] [DecidableEq (Set V)] (hβ : G.IsHaven κ β)
    (hX : IsNest G β s X 𝒞) (hT : (G.induce T).Connected) (hTs : (T.ncard : ℝ) ≤ s)
    (hTβ : T ⊆ β X) (hadj : ∀ B ∈ 𝒞, ∃ x ∈ T, ∃ y ∈ B, G.Adj x y)
    (hκ : ((X ∪ T).ncard : ℝ) ≤ κ) :
    IsNest G β s (X ∪ T) (insert T 𝒞) ∧ nestSize β (X ∪ T) (insert T 𝒞) < nestSize β X 𝒞 := by
  have hdis (B) (hB : B ∈ 𝒞) : Disjoint T B := ((hX.disjoint B hB).mono_right hTβ).symm
  have hanti : β (X ∪ T) ⊆ β X := hβ.anti subset_union_left (toFinite _) hκ
  have hTflap : Disjoint T (β (X ∪ T)) :=
    (hβ.isFlap (toFinite _) hκ).disjoint.mono_left subset_union_right
  refine ⟨⟨hX.isCovey.insert hT hdis hadj, ?_, ?_, ?_⟩, ?_⟩
  · rintro x (hx | hx)
    · obtain ⟨B, hB, hxB⟩ := hX.subset x hx
      exact ⟨B, Finset.mem_insert_of_mem hB, hxB⟩
    · exact ⟨T, Finset.mem_insert_self .., hx⟩
  · refine Finset.forall_mem_insert .. |>.mpr ⟨?_, fun B hB ↦ ?_⟩
    · exact (Nat.cast_le.mpr (ncard_le_ncard inter_subset_right)).trans hTs
    · rw [union_inter_distrib_right, (hdis B hB).inter_eq, union_empty]
      exact hX.ncard_le B hB
  · exact Finset.forall_mem_insert .. |>.mpr
      ⟨hTflap, fun B hB ↦ (hX.disjoint B hB).mono_right hanti⟩
  · have h₁ : (β (X ∪ T)).ncard < (β X).ncard := by
      obtain ⟨t, ht⟩ := nonempty_coe_sort.mp hT.nonempty
      exact ncard_lt_ncard ⟨hanti, fun h ↦ hTflap.notMem_of_mem_left ht (h (hTβ ht))⟩
    have h₂ : (X ∪ T ∪ β (X ∪ T)).ncard ≤ (X ∪ β X).ncard :=
      ncard_le_ncard (union_subset (union_subset_union_right _ hTβ)
        (hanti.trans subset_union_right))
    have h₃ := Finset.card_insert_le T 𝒞
    simp only [nestSize]
    lia

/-- A member that `X` does not meet can be dropped, and this decreases the size. -/
private theorem IsNest.isNest_erase [DecidableEq (Set V)] (hX : IsNest G β s X 𝒞) (hB : B ∈ 𝒞)
    (hXB : Disjoint X B) :
    IsNest G β s X (𝒞.erase B) ∧ nestSize β X (𝒞.erase B) < nestSize β X 𝒞 := by
  refine ⟨⟨hX.isCovey.subset (𝒞.erase_subset B), fun x hx ↦ ?_,
    fun C hC ↦ hX.ncard_le C (Finset.mem_of_mem_erase hC),
    fun C hC ↦ hX.disjoint C (Finset.mem_of_mem_erase hC)⟩, ?_⟩
  · obtain ⟨C, hC, hxC⟩ := hX.subset x hx
    exact ⟨C, Finset.mem_erase.mpr
      ⟨fun h ↦ hXB.notMem_of_mem_left hx (h ▸ hxC), hC⟩, hxC⟩
  · have := Finset.card_erase_lt_of_mem hB
    simp only [nestSize]
    lia

/-- Suppose that no edge joins `B` to `β (X ∪ Z)`, and let `D` contain `B` and be a maximal
connected set avoiding `β (X ∪ Z)` and the members other than `B`. Then the flap chosen for
`Z ∩ D ∪ X \ B` lies in `β X` and avoids `D`. -/
private theorem IsNest.haven_replace [Finite V] {D X' : Set V} (hβ : G.IsHaven κ β)
    (hX : IsNest G β s X 𝒞) (hκ : ((X ∪ Z).ncard : ℝ) ≤ κ)
    (hBadj : ∀ x ∈ β (X ∪ Z), ∀ y ∈ B, ¬G.Adj x y)
    (hD : Maximal (fun D ↦ (G.induce D).Connected ∧ Disjoint D (β (X ∪ Z)) ∧
      ∀ C ∈ 𝒞, C ≠ B → Disjoint D C) D) (hBD : B ⊆ D) (hX' : X' = Z ∩ D ∪ X \ B) :
    β X' ⊆ β X ∧ Disjoint D (β X') := by
  have hX'Y : X' ⊆ X ∪ Z := hX' ▸ union_subset (inter_subset_left.trans subset_union_right)
    (sdiff_subset.trans subset_union_left)
  have hX'κ : (X'.ncard : ℝ) ≤ κ := (Nat.cast_le.mpr (ncard_le_ncard hX'Y)).trans hκ
  have hXκ : (X.ncard : ℝ) ≤ κ :=
    (Nat.cast_le.mpr (ncard_le_ncard subset_union_left)).trans hκ
  have hflap := hβ.isFlap (toFinite X) hXκ
  have hflapY := hβ.isFlap (toFinite _) hκ
  have hflap' := hβ.isFlap (toFinite X') hX'κ
  have hmem (x) (hx : x ∈ Z ∩ D ∪ X \ B) : x ∈ X' := hX'.symm.subset hx
  obtain ⟨u, hu⟩ := hflapY.nonempty
  -- The vertices of `β X ∖ D` in `β X'` are closed under adjacency in `β X'`.
  have key (v) (hv : v ∈ β X') : v ∈ β X ∧ v ∉ D := by
    refine (hflap'.connected.preconnected ⟨u, hβ.anti hX'Y (toFinite _) hκ hu⟩ ⟨v, hv⟩).imp_of_adj
      (p := fun w : β X' ↦ w.val ∈ β X ∧ w.val ∉ D) (fun a b hab ⟨ha, haD⟩ ↦ ?_)
      ⟨hβ.anti subset_union_left (toFinite _) hκ hu, hD.prop.2.1.notMem_of_mem_right hu⟩
    have hab : G.Adj a b := induce_adj.mp hab
    have hbX' : b.val ∉ X' := hflap'.disjoint.notMem_of_mem_right b.property
    have hbD : b.val ∉ D := fun hbD ↦ by
      -- By maximality of `D`, the vertex `a` lies in `β (X ∪ Z)`.
      have haY : a.val ∈ β (X ∪ Z) := by
        by_contra haY
        refine haD (hD.le_of_ge (y := D ∪ {a.val}) ⟨?_, ?_, fun C hC hCB ↦ ?_⟩
          subset_union_left (.inr rfl))
        · exact connected_induce_union hD.prop.1.preconnected .of_subsingleton hbD rfl hab.symm
        · exact disjoint_union_left.mpr ⟨hD.prop.2.1, disjoint_singleton_left.mpr haY⟩
        · exact disjoint_union_left.mpr ⟨hD.prop.2.2 C hC hCB,
            disjoint_singleton_left.mpr ((hX.disjoint C hC).notMem_of_mem_right ha)⟩
      have hbY : b.val ∈ X ∪ Z := by_contra fun hbY ↦
        hD.prop.2.1.notMem_of_mem_left hbD (hflapY.mem_of_adj haY hab hbY)
      obtain hbX | hbZ := hbY
      · exact hbX' (hmem _ (.inr ⟨hbX, fun hbB ↦ hBadj _ haY _ hbB hab⟩))
      · exact hbX' (hmem _ (.inl ⟨hbZ, hbD⟩))
    refine ⟨hflap.mem_of_adj ha hab fun hbX ↦ hbX' ?_, hbD⟩
    exact hmem _ (.inr ⟨hbX, fun hbB ↦ hbD (hBD hbB)⟩)
  exact ⟨fun v hv ↦ (key v hv).1, disjoint_right.mpr fun v hv ↦ (key v hv).2⟩

/-- Suppose that `X` meets the member `B`, that `Z ⊆ β X` has at most `s` vertices, and that no edge
joins `B` to `β (X ∪ Z)`. Let `D` contain `B` and be a maximal connected set avoiding `β (X ∪ Z)`
and the other members. Then replacing `X` by `Z ∩ D ∪ X \ B` and `B` by `D` decreases the size. -/
private theorem IsNest.replace [Finite V] [DecidableEq (Set V)] {D : Set V}
    (hβ : G.IsHaven κ β) (hX : IsNest G β s X 𝒞) (hκ : ((X ∪ Z).ncard : ℝ) ≤ κ) (hB : B ∈ 𝒞)
    (hZβ : Z ⊆ β X) (hZs : (Z.ncard : ℝ) ≤ s) (hBadj : ∀ x ∈ β (X ∪ Z), ∀ y ∈ B, ¬G.Adj x y)
    (hD : Maximal (fun D ↦ (G.induce D).Connected ∧ Disjoint D (β (X ∪ Z)) ∧
      ∀ C ∈ 𝒞, C ≠ B → Disjoint D C) D) (hBD : B ⊆ D) (hXB : ¬Disjoint X B) :
    IsNest G β s (Z ∩ D ∪ X \ B) (insert D (𝒞.erase B)) ∧
      nestSize β (Z ∩ D ∪ X \ B) (insert D (𝒞.erase B)) < nestSize β X 𝒞 := by
  obtain ⟨hanti, hDβ⟩ := hX.haven_replace hβ hκ hBadj hD hBD rfl
  have hdis (C) (hC : C ∈ 𝒞.erase B) : Disjoint D C :=
    hD.prop.2.2 C (Finset.mem_of_mem_erase hC) (Finset.ne_of_mem_erase hC)
  refine ⟨⟨(hX.isCovey.subset (𝒞.erase_subset B)).insert hD.prop.1 hdis fun C hC ↦ ?_,
    ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨x, hx, h⟩ := hX.isCovey.exists_adj hB (Finset.mem_of_mem_erase hC)
      (Finset.ne_of_mem_erase hC).symm
    exact ⟨x, hBD hx, h⟩
  · rintro x (⟨-, hxD⟩ | ⟨hxX, hxB⟩)
    · exact ⟨D, Finset.mem_insert_self .., hxD⟩
    · obtain ⟨C, hC, hxC⟩ := hX.subset x hxX
      exact ⟨C, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ hxB (h ▸ hxC), hC⟩), hxC⟩
  · refine Finset.forall_mem_insert .. |>.mpr ⟨?_, fun C hC ↦ ?_⟩
    · refine (Nat.cast_le.mpr (ncard_le_ncard ?_)).trans hZs
      rintro x ⟨⟨hxZ, -⟩ | ⟨hxX, hxB⟩, hxD⟩
      · exact hxZ
      · obtain ⟨C, hC, hxC⟩ := hX.subset x hxX
        exact absurd hxC
          ((hD.prop.2.2 C hC fun h ↦ hxB (h ▸ hxC)).notMem_of_mem_left hxD)
    · refine (Nat.cast_le.mpr (ncard_le_ncard ?_)).trans
        (hX.ncard_le C (Finset.mem_of_mem_erase hC))
      rintro x ⟨⟨-, hxD⟩ | ⟨hxX, -⟩, hxC⟩
      exacts [absurd hxC ((hdis C hC).notMem_of_mem_left hxD), ⟨hxX, hxC⟩]
  · exact Finset.forall_mem_insert .. |>.mpr
      ⟨hDβ, fun C hC ↦ (hX.disjoint C (Finset.mem_of_mem_erase hC)).mono_right hanti⟩
  · have hXκ : (X.ncard : ℝ) ≤ κ :=
      (Nat.cast_le.mpr (ncard_le_ncard subset_union_left)).trans hκ
    have h₁ : (Z ∩ D ∪ X \ B ∪ β (Z ∩ D ∪ X \ B)).ncard < (X ∪ β X).ncard := by
      obtain ⟨x, hxX, hxB⟩ := not_disjoint_iff.mp hXB
      refine ncard_lt_ncard ⟨union_subset (union_subset ?_ ?_) ?_, fun h ↦ ?_⟩
      · exact inter_subset_left.trans (hZβ.trans subset_union_right)
      · exact sdiff_subset.trans subset_union_left
      · exact hanti.trans subset_union_right
      · obtain (⟨hxZ, -⟩ | ⟨-, hxB'⟩) | hxβ := h (.inl hxX)
        · exact (hβ.isFlap (toFinite X) hXκ).disjoint.notMem_of_mem_left hxX (hZβ hxZ)
        · exact hxB' hxB
        · exact hDβ.notMem_of_mem_left (hBD hxB) hxβ
    have h₂ := ncard_le_ncard hanti
    have h₃ := Finset.card_insert_le D (𝒞.erase B)
    have h₄ := Finset.card_erase_add_one hB
    simp only [nestSize]
    lia

/-- If `Z ⊆ β X` has at most `s` vertices and no edge joins the member `B` to `β (X ∪ Z)`, then
there is a smaller nest whose covey has no more members. -/
private theorem IsNest.exists_lt_of_separator [Finite V] (hβ : G.IsHaven κ β)
    (hX : IsNest G β s X 𝒞) (hκ : ((X ∪ Z).ncard : ℝ) ≤ κ) (hB : B ∈ 𝒞) (hZβ : Z ⊆ β X)
    (hZs : (Z.ncard : ℝ) ≤ s) (hBadj : ∀ x ∈ β (X ∪ Z), ∀ y ∈ B, ¬G.Adj x y) :
    ∃ X' 𝒞', IsNest G β s X' 𝒞' ∧ 𝒞'.card ≤ 𝒞.card ∧ nestSize β X' 𝒞' < nestSize β X 𝒞 := by
  classical
  by_cases hXB : Disjoint X B
  · obtain ⟨h, hlt⟩ := hX.isNest_erase hB hXB
    exact ⟨X, 𝒞.erase B, h, Finset.card_erase_le, hlt⟩
  obtain ⟨D, hBD, hD⟩ := (toFinite {D : Set V | (G.induce D).Connected ∧
    Disjoint D (β (X ∪ Z)) ∧ ∀ C ∈ 𝒞, C ≠ B → Disjoint D C}).exists_le_maximal
      ⟨hX.isCovey.connected hB, (hX.disjoint B hB).mono_right
        (hβ.anti subset_union_left (toFinite _) hκ),
        fun C hC hne ↦ hX.isCovey.disjoint hB hC hne.symm⟩
  obtain ⟨h, hlt⟩ := hX.replace hβ hκ hB hZβ hZs hBadj hD hBD hXB
  refine ⟨_, _, h, (Finset.card_insert_le ..).trans ?_, hlt⟩
  rw [Finset.card_erase_add_one hB]

/-- If every `Z`-flap of the graph induced on `β X` avoids the neighbours of some member, then so
does `β (X ∪ Z)`. -/
private theorem IsHaven.exists_forall_not_adj [Finite V] (hβ : G.IsHaven κ β) {Z : Set (β X)}
    (hκ : ((X ∪ Subtype.val '' Z).ncard : ℝ) ≤ κ)
    (hA : ∀ C, (G.induce (β X)).IsFlap Z C →
      ∃ B : 𝒞, Disjoint {v : β X | ∃ y ∈ B.val, G.Adj v y} C) :
    ∃ B ∈ 𝒞, ∀ x ∈ β (X ∪ Subtype.val '' Z), ∀ y ∈ B, ¬G.Adj x y := by
  have hflap := hβ.isFlap (toFinite _) hκ
  obtain ⟨S, hS⟩ : ∃ S : Set (β X), Subtype.val '' S = β (X ∪ Subtype.val '' Z) :=
    ⟨_, Subtype.image_preimage_coe .. |>.trans
      (inter_eq_right.mpr (hβ.anti subset_union_left (toFinite _) hκ))⟩
  rw [← hS] at hflap ⊢
  obtain ⟨C, hC, hSC⟩ := exists_isFlap_superset (G := G.induce (β X)) (X := Z) (S := S)
    (((Embedding.induce (β X)).isoInduceImage S).connected_iff.mpr hflap.connected)
    ((disjoint_image_iff Subtype.val_injective).mp (hflap.disjoint.mono_left subset_union_right))
  obtain ⟨B, hB⟩ := hA C hC
  refine ⟨B, B.property, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ y hy hxy
  exact hB.notMem_of_mem_left ⟨y, hy, hxy⟩ (hSC hx)

/-- While the covey has fewer than `h` members, there is a smaller nest whose covey has at most `h`
members. -/
private theorem IsNest.exists_lt [Finite V] {h : ℕ} (hs : 1 ≤ s) (hhs : h * Nat.card V ≤ s * s)
    (hβ : G.IsHaven (h * s) β) (hX : IsNest G β s X 𝒞) (hcard : 𝒞.card < h) :
    ∃ X' 𝒞', IsNest G β s X' 𝒞' ∧ 𝒞'.card ≤ h ∧ nestSize β X' 𝒞' < nestSize β X 𝒞 := by
  classical
  have hs₀ : 0 < s := one_pos.trans_le hs
  -- A set of at most `s` further vertices stays below the order of the haven.
  have hκ {T : Set V} (hT : (T.ncard : ℝ) ≤ s) : ((X ∪ T).ncard : ℝ) ≤ h * s := by
    calc ((X ∪ T).ncard : ℝ) ≤ X.ncard + T.ncard := by exact_mod_cast ncard_union_le X T
      _ ≤ 𝒞.card * s + s := add_le_add hX.ncard_le_mul hT
      _ = (𝒞.card + 1 : ℕ) * s := by push_cast; ring
      _ ≤ h * s := by gcongr; exact hcard
  have hXκ : (X.ncard : ℝ) ≤ h * s := by simpa using hκ (T := ∅) (by simpa using hs₀.le)
  have hsmall {T : Set V} (hT : (G.induce T).Connected) (hTs : (T.ncard : ℝ) ≤ s)
      (hTβ : T ⊆ β X) (hadj : ∀ B ∈ 𝒞, ∃ x ∈ T, ∃ y ∈ B, G.Adj x y) :
      ∃ X' 𝒞', IsNest G β s X' 𝒞' ∧ 𝒞'.card ≤ h ∧ nestSize β X' 𝒞' < nestSize β X 𝒞 :=
    have := hX.isNest_insert hβ hT hTs hTβ hadj (hκ hTs)
    ⟨_, _, this.1, (Finset.card_insert_le ..).trans hcard, this.2⟩
  obtain rfl | hne := 𝒞.eq_empty_or_nonempty
  · obtain ⟨v, hv⟩ := (hβ.isFlap (toFinite X) hXκ).nonempty
    exact hsmall (T := {v}) .of_subsingleton (by simpa using hs) (singleton_subset_iff.mpr hv)
      (by simp)
  have : Nonempty 𝒞 := hne.to_subtype
  obtain ⟨U, hU, hUs, hA⟩ | ⟨Z, hZ, hA⟩ :=
    (G.induce (β X)).exists_connected_or_exists_forall_isFlap_disjoint
      (fun B : 𝒞 ↦ {v | ∃ y ∈ B.val, G.Adj v y}) hs₀ fun _ ↦ hs
  · refine hsmall (T := Subtype.val '' U)
      (((Embedding.induce (β X)).isoInduceImage U).connected_iff.mp hU)
      (by rwa [ncard_image_of_injective _ Subtype.val_injective])
      (Subtype.coe_image_subset _ _) fun B hB ↦ ?_
    obtain ⟨x, ⟨y, hy, hxy⟩, hxU⟩ := hA ⟨B, hB⟩
    exact ⟨x, mem_image_of_mem _ hxU, y, hy, hxy⟩
  · have hZs : ((Subtype.val '' Z).ncard : ℝ) ≤ s := by
      rw [ncard_image_of_injective _ Subtype.val_injective]
      refine hZ.trans ((div_le_iff₀ hs₀).mpr (le_trans ?_ hhs))
      have h₁ : (𝒞.card : ℝ) ≤ h := by exact_mod_cast hcard.le
      have h₂ : (Nat.card (β X) : ℝ) ≤ Nat.card V := by
        exact_mod_cast Finite.card_subtype_le _
      rw [Fintype.card_coe]
      gcongr
      linarith
    obtain ⟨B, hB, hBadj⟩ := hβ.exists_forall_not_adj (hκ hZs) hA
    obtain ⟨X', 𝒞', h', hle, hlt⟩ :=
      hX.exists_lt_of_separator hβ (hκ hZs) hB (Subtype.coe_image_subset _ _) hZs hBadj
    exact ⟨X', 𝒞', h', hle.trans hcard.le, hlt⟩

/-- **The haven theorem of Alon, Seymour and Thomas**. If a graph on `n` vertices has a haven of
order `h ^ (3 / 2) * n ^ (1 / 2)`, then it has a covey with `h` members, that is, a complete minor
on `h` vertices. -/
theorem IsHaven.exists_isCovey_card_eq [Finite V] {h : ℕ}
    (hβ : G.IsHaven ((h : ℝ) ^ (3 / 2 : ℝ) * √(Nat.card V)) β) :
    ∃ 𝒞, G.IsCovey 𝒞 ∧ 𝒞.card = h := by
  obtain rfl | hh := h.eq_zero_or_pos
  · exact ⟨∅, .empty, rfl⟩
  have hκ : (h : ℝ) ^ (3 / 2 : ℝ) * √(Nat.card V) = h * √(h * Nat.card V) := by
    rw [Real.sqrt_mul h.cast_nonneg, ← mul_assoc, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by exact_mod_cast hh), Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hκ] at hβ
  have hV : 1 ≤ Nat.card V := by
    obtain ⟨v, -⟩ := (hβ.isFlap (X := ∅) finite_empty
      (by rw [ncard_empty, Nat.cast_zero]; positivity)).nonempty
    exact Nat.card_pos_iff.mpr ⟨⟨v⟩, inferInstance⟩
  have hs : 1 ≤ √(h * Nat.card V : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Nat.mul_pos hh hV)
  -- Descend from the empty nest until the covey has `h` members.
  suffices H : ∀ N X 𝒞, IsNest G β √(h * Nat.card V) X 𝒞 → 𝒞.card ≤ h → nestSize β X 𝒞 = N →
      ∃ 𝒞, G.IsCovey 𝒞 ∧ 𝒞.card = h from
    H _ ∅ ∅ ⟨.empty, by simp, by simp, by simp⟩ (by simp) rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rintro X 𝒞 hX hcard rfl
    obtain hlt | heq := hcard.lt_or_eq
    · obtain ⟨X', 𝒞', hX', hcard', hsize⟩ :=
        hX.exists_lt hs (Real.mul_self_sqrt (by positivity)).ge hβ hlt
      exact ih _ hsize X' 𝒞' hX' hcard' rfl
    · exact ⟨𝒞, hX.isCovey, heq⟩

end SimpleGraph
