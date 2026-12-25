/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Order.Filter.Extr

import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Data.Set.Card

/-!
# Minimum vertex covers and Gallai’s identity

A *minimum vertex cover* of a simple graph `G` is a vertex cover whose extended cardinality
`Set.encard` in `ℕ∞` is at most that of every vertex cover of `G`. Formulating cardinality
optimality through `Set.encard` avoids the degeneracy of `Set.ncard` on infinite sets and aligns
directly with Mathlib's `ℕ∞`-valued `SimpleGraph.vertexCoverNum`: a vertex cover is minimum if and
only if its `Set.encard` equals `G.vertexCoverNum`, and every simple graph admits a minimum vertex
cover without any finiteness hypothesis. Note that in `ℕ∞` all infinite covers count as `⊤`
(infinite cardinalities are not distinguished, so when `G.vertexCoverNum = ⊤`, every infinite
vertex cover is minimum). A finite vertex cover is minimum if and only if its `Set.ncard` is at
most that of every finite vertex cover (and, on a finite vertex type, at most that of every vertex
cover). This file also relates vertex covers to independent sets via Gallai’s identity.

## Main definitions

* `SimpleGraph.IsMinimumVertexCover G c`: `c` is a vertex cover of `G` minimizing `c.encard`.

## Main results

* `SimpleGraph.isMinimumVertexCover_iff_encard_eq`: a vertex cover is minimum if and only if its
  `encard` equals `G.vertexCoverNum`.
* `SimpleGraph.exists_isMinimumVertexCover`: every simple graph has a minimum vertex cover.
* `SimpleGraph.IsMinimumVertexCover.minimal`: every finite minimum vertex cover is minimal.
* `SimpleGraph.Iso.isMinimumVertexCover_preimage_iff` and
  `SimpleGraph.Iso.isMinimumVertexCover_image_iff`: graph isomorphisms preserve minimum vertex
  covers.
* `SimpleGraph.isMinimumVertexCover_iff_ncard_le`: a finite vertex cover is minimum if and only
  if its `Set.ncard` is at most that of every finite vertex cover (and at most that of every vertex
  cover on a finite vertex type via `SimpleGraph.isMinimumVertexCover_iff_ncard_le_of_finite`).
* `SimpleGraph.exists_isNIndepSet_iff_exists_isVertexCover` relates independent sets of size
  `n` to vertex covers leaving `n` vertices uncovered.
* `SimpleGraph.isMinimumVertexCover_coe_iff_isMaximumIndepSet_compl`: on a finite vertex type, a
  finset is a minimum vertex cover exactly when its complement is a maximum independent set.
* `SimpleGraph.indepNum_add_vertexCoverNum_eq_enatCard`: for finite `V`,
  `(G.indepNum : ℕ∞) + G.vertexCoverNum = ENat.card V`, and its form
  `SimpleGraph.vertexCoverNum_eq_natCard_sub_indepNum`, `τ(G) = n - α(G)`.

## References

* [Mathlib PR #33032](https://github.com/leanprover-community/mathlib4/pull/33032) for the design
  precedent of `SimpleGraph.IsMinimumVertexCover` and its characteristic API.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, §3.1, (1) and
  Theorem 3.1, p. 39 (Gallai’s identities).
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {c c' : Set V}

/-- A vertex set `c` is a *minimum vertex cover* of `G` if it is a vertex cover whose extended
cardinality `Set.encard` in `ℕ∞` is at most that of every vertex cover of `G` (with every infinite
cover counting as `⊤`). -/
def IsMinimumVertexCover (G : SimpleGraph V) (c : Set V) : Prop :=
  G.IsVertexCover c ∧ IsMinOn Set.encard {s | G.IsVertexCover s} c

theorem isMinimumVertexCover_def :
    G.IsMinimumVertexCover c ↔
      G.IsVertexCover c ∧ ∀ ⦃c' : Set V⦄, G.IsVertexCover c' → c.encard ≤ c'.encard := by
  simp [IsMinimumVertexCover, isMinOn_iff]

/-- Every minimum vertex cover is a vertex cover. -/
@[grind →]
theorem IsMinimumVertexCover.isVertexCover (hc : G.IsMinimumVertexCover c) : G.IsVertexCover c :=
  hc.1

/-- A minimum vertex cover has `Set.encard` at most that of any vertex cover. -/
theorem IsMinimumVertexCover.encard_le (hc : G.IsMinimumVertexCover c) (hc' : G.IsVertexCover c') :
    c.encard ≤ c'.encard :=
  (isMinimumVertexCover_def.mp hc).2 hc'

/-- A finite minimum vertex cover is a minimal vertex cover. -/
theorem IsMinimumVertexCover.minimal (hc : G.IsMinimumVertexCover c) (hfin : c.Finite) :
    Minimal G.IsVertexCover c :=
  ⟨hc.1, fun _ hc' hsub ↦ (hfin.eq_of_subset_of_encard_le' hsub (hc.encard_le hc')).ge⟩

/-- A vertex cover is minimum if and only if its `Set.encard` equals the vertex cover number. -/
theorem isMinimumVertexCover_iff_encard_eq :
    G.IsMinimumVertexCover c ↔ G.IsVertexCover c ∧ c.encard = G.vertexCoverNum := by
  refine ⟨fun ⟨hc, hmin⟩ ↦ ⟨hc, ?_⟩, fun ⟨hc, h⟩ ↦
    isMinimumVertexCover_def.2 ⟨hc, fun _ hc' ↦ h.trans_le hc'.vertexCoverNum_le⟩⟩
  unfold vertexCoverNum
  exact (IsMinOn.iInf_eq hc hmin).symm.trans iInf_subtype

/-- Every minimum vertex cover has `Set.encard` equal to the vertex cover number. -/
@[grind →]
theorem IsMinimumVertexCover.encard_eq (hc : G.IsMinimumVertexCover c) :
    c.encard = G.vertexCoverNum :=
  (isMinimumVertexCover_iff_encard_eq.mp hc).2

/-- The `Set.encard` of a minimum vertex cover is the least `Set.encard` among all vertex
covers. -/
theorem IsMinimumVertexCover.isLeast_encard (hc : G.IsMinimumVertexCover c) :
    IsLeast {n : ℕ∞ | ∃ s : Set V, G.IsVertexCover s ∧ s.encard = n} c.encard :=
  ⟨⟨c, hc.isVertexCover, rfl⟩, fun _ ⟨_, hs, hsn⟩ ↦ hsn ▸ hc.encard_le hs⟩

/-- Every simple graph admits a minimum vertex cover. -/
theorem exists_isMinimumVertexCover (G : SimpleGraph V) :
    ∃ c : Set V, G.IsMinimumVertexCover c := by
  obtain ⟨c, hc_eq, hc⟩ := G.vertexCoverNum_exists
  exact ⟨c, isMinimumVertexCover_iff_encard_eq.mpr ⟨hc, hc_eq⟩⟩

/-- The empty set is a minimum vertex cover if and only if the graph is empty. -/
@[simp]
theorem isMinimumVertexCover_empty_iff : G.IsMinimumVertexCover ∅ ↔ G = ⊥ := by
  rw [isMinimumVertexCover_iff_encard_eq, isVertexCover_empty, Set.encard_empty,
    eq_comm (a := (0 : ℕ∞)), vertexCoverNum_eq_zero, and_self]

/-- The unique minimum vertex cover of the empty graph is the empty set. -/
@[simp]
theorem isMinimumVertexCover_bot_iff : (⊥ : SimpleGraph V).IsMinimumVertexCover c ↔ c = ∅ := by
  rw [isMinimumVertexCover_iff_encard_eq, vertexCoverNum_bot]
  simp

/-- On a subsingleton vertex type, the unique minimum vertex cover is the empty set. -/
@[simp]
theorem isMinimumVertexCover_of_subsingleton_iff [Subsingleton V] :
    G.IsMinimumVertexCover c ↔ c = ∅ := by
  have hG : G = ⊥ := Subsingleton.elim G ⊥
  rw [hG, isMinimumVertexCover_bot_iff]

/-- Pulling a vertex set back along a graph isomorphism preserves minimum vertex covers. -/
@[simp]
theorem Iso.isMinimumVertexCover_preimage_iff (f : G ≃g H) {c : Set W} :
    G.IsMinimumVertexCover (f ⁻¹' c) ↔ H.IsMinimumVertexCover c := by
  rw [isMinimumVertexCover_iff_encard_eq, isMinimumVertexCover_iff_encard_eq,
    isVertexCover_preimage_iso, vertexCoverNum_congr f,
    Set.encard_preimage_of_bijective f.bijective c]

/-- Mapping a vertex set along a graph isomorphism preserves minimum vertex covers. -/
@[simp]
theorem Iso.isMinimumVertexCover_image_iff (f : G ≃g H) {c : Set V} :
    H.IsMinimumVertexCover (f '' c) ↔ G.IsMinimumVertexCover c := by
  rw [RelIso.image_eq_preimage_symm, Iso.isMinimumVertexCover_preimage_iff]

/-- If the vertex cover number is finite, then every minimum vertex cover is finite. -/
theorem IsMinimumVertexCover.finite_of_vertexCoverNum_ne_top (hc : G.IsMinimumVertexCover c)
    (h : G.vertexCoverNum ≠ ⊤) : c.Finite :=
  Set.encard_ne_top_iff.mp (hc.encard_eq.trans_ne h)

/-- A minimum vertex cover has `ncard` at most that of any finite vertex cover. -/
theorem IsMinimumVertexCover.ncard_le (hc : G.IsMinimumVertexCover c) (hc' : G.IsVertexCover c')
    (hfin : c'.Finite) : c.ncard ≤ c'.ncard := by
  have hle := hc.encard_le hc'
  exact (Set.encard_le_encard_iff_ncard_le_ncard (hfin.finite_of_encard_le hle) hfin).1 hle

/-- Every minimum vertex cover has `ncard` equal to `G.vertexCoverNum.toNat`. -/
theorem IsMinimumVertexCover.ncard_eq_toNat (hc : G.IsMinimumVertexCover c) :
    c.ncard = G.vertexCoverNum.toNat := by
  rw [Set.ncard_def, hc.encard_eq]

/-- A finite vertex cover is minimum if and only if its `ncard` equals the vertex cover number. -/
theorem isMinimumVertexCover_iff_ncard_eq (hfin : c.Finite) :
    G.IsMinimumVertexCover c ↔ G.IsVertexCover c ∧ (c.ncard : ℕ∞) = G.vertexCoverNum := by
  rw [isMinimumVertexCover_iff_encard_eq, hfin.cast_ncard_eq]

/-- A finite vertex cover is minimum if and only if its `ncard` is at most that of every finite
vertex cover. -/
theorem isMinimumVertexCover_iff_ncard_le (hfin : c.Finite) :
    G.IsMinimumVertexCover c ↔
      G.IsVertexCover c ∧ ∀ ⦃c' : Set V⦄, G.IsVertexCover c' → c'.Finite → c.ncard ≤ c'.ncard := by
  refine ⟨fun hc ↦ ⟨hc.isVertexCover, fun _ hc' hfin' ↦ hc.ncard_le hc' hfin'⟩,
    fun ⟨hc, h⟩ ↦ isMinimumVertexCover_def.2 ⟨hc, fun c' hc' ↦ ?_⟩⟩
  obtain hfin' | hinf' := c'.finite_or_infinite
  · exact (Set.encard_le_encard_iff_ncard_le_ncard hfin hfin').2 (h hc' hfin')
  · simp [hinf'.encard_eq]

/-- On a finite vertex type, a vertex cover is minimum if and only if it minimizes `ncard` among
all vertex covers. -/
theorem isMinimumVertexCover_iff_ncard_le_of_finite [Finite V] :
    G.IsMinimumVertexCover c ↔
      G.IsVertexCover c ∧ ∀ ⦃c' : Set V⦄, G.IsVertexCover c' → c.ncard ≤ c'.ncard := by
  rw [isMinimumVertexCover_iff_ncard_le c.toFinite]
  exact and_congr_right fun _ ↦ ⟨fun h c' hc' ↦ h hc' c'.toFinite, fun h c' hc' _ ↦ h hc'⟩

/-- A finite graph has an independent set of size `n` exactly when it has a vertex cover
leaving `n` vertices uncovered. -/
theorem exists_isNIndepSet_iff_exists_isVertexCover [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    (∃ s, G.IsNIndepSet n s) ↔
      ∃ c : Finset V, G.IsVertexCover (c : Set V) ∧ c.card + n = Fintype.card V := by
  classical
  rw [compl_surjective.exists]
  refine exists_congr fun c ↦ ?_
  rw [isNIndepSet_iff, Finset.coe_compl, isIndepSet_compl_iff_isVertexCover]
  exact and_congr_right fun _ ↦ by
    have := c.card_add_card_compl
    omega

/-- On a finite vertex type, a finset of vertices is a minimum vertex cover exactly when its
complement is a maximum independent set. -/
theorem isMinimumVertexCover_coe_iff_isMaximumIndepSet_compl [Fintype V] [DecidableEq V]
    {s : Finset V} : G.IsMinimumVertexCover (s : Set V) ↔ G.IsMaximumIndepSet sᶜ := by
  rw [isMinimumVertexCover_iff_ncard_le_of_finite, isMaximumIndepSet_iff, Finset.coe_compl,
    isIndepSet_compl_iff_isVertexCover]
  refine and_congr_right fun _ ↦ ⟨fun h t ht ↦ ?_, fun h c hc ↦ ?_⟩
  · have hle := h (c' := (t : Set V)ᶜ) (isVertexCover_compl.2 ht)
    rw [← Finset.coe_compl, Set.ncard_coe_finset, Set.ncard_coe_finset,
      Finset.card_compl] at hle
    have := Finset.card_le_univ t
    rw [Finset.card_compl]
    omega
  · obtain ⟨u, rfl⟩ : ∃ u : Finset V, (u : Set V) = c := ⟨c.toFinite.toFinset, by simp⟩
    have hle := h uᶜ (by rwa [Finset.coe_compl, isIndepSet_compl_iff_isVertexCover])
    rw [Finset.card_compl, Finset.card_compl] at hle
    have := Finset.card_le_univ s
    have := Finset.card_le_univ u
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
    omega

/-- The `ncard` of a finite minimum vertex cover is the least `ncard` among all finite vertex
covers. -/
theorem IsMinimumVertexCover.isLeast_ncard (hc : G.IsMinimumVertexCover c) (hfin : c.Finite) :
    IsLeast {n : ℕ | ∃ s : Set V, G.IsVertexCover s ∧ s.Finite ∧ s.ncard = n} c.ncard :=
  ⟨⟨c, hc.1, hfin, rfl⟩, fun _ ⟨_, hs, hsfin, hsn⟩ ↦ hsn ▸ hc.ncard_le hs hsfin⟩

/-- On a finite vertex type, the `ncard` of a minimum vertex cover is the least `ncard` among all
vertex covers. -/
theorem IsMinimumVertexCover.isLeast_ncard_of_finite [Finite V] (hc : G.IsMinimumVertexCover c) :
    IsLeast {n : ℕ | ∃ s : Set V, G.IsVertexCover s ∧ s.ncard = n} c.ncard :=
  let ⟨_, hmin⟩ := hc.isLeast_ncard c.toFinite
  ⟨⟨c, hc.1, rfl⟩, fun _ ⟨s, hs, hsn⟩ ↦ hmin ⟨s, hs, s.toFinite, hsn⟩⟩

/-- **Gallai's identity**: for a finite vertex type, the independence number plus the vertex cover
number equals the number of vertices in `ℕ∞`. See Schrijver, §3.1, (1) and Theorem 3.1, p. 39. -/
theorem indepNum_add_vertexCoverNum_eq_enatCard [Finite V] (G : SimpleGraph V) :
    (G.indepNum : ℕ∞) + G.vertexCoverNum = ENat.card V := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨c, hc, hcover⟩ := G.vertexCoverNum_exists
  have hscover : G.IsVertexCover (s : Set V)ᶜ := isVertexCover_compl.mpr hs.isIndepSet
  have hscard : (s : Set V).encard = (G.indepNum : ℕ∞) := by
    simp only [Set.encard_coe_eq_coe_finsetCard, hs.card_eq]
  have hcIndep : G.IsIndepSet cᶜ := isIndepSet_compl_iff_isVertexCover.mpr hcover
  have hcard : cᶜ.encard ≤ (G.indepNum : ℕ∞) := hcIndep.encard_le_indepNum
  apply le_antisymm
  · calc
      (G.indepNum : ℕ∞) + G.vertexCoverNum ≤ (s : Set V).encard + (s : Set V)ᶜ.encard := by
        rw [hscard]
        exact add_le_add le_rfl hscover.vertexCoverNum_le
      _ = ENat.card V := Set.encard_add_encard_compl _
  · calc
      ENat.card V = c.encard + cᶜ.encard := (Set.encard_add_encard_compl c).symm
      _ ≤ (G.indepNum : ℕ∞) + G.vertexCoverNum := by
        rw [← hc, add_comm c.encard]
        exact add_le_add hcard le_rfl

/-- **Gallai's identity**, solved for the vertex cover number: on a finite vertex type,
`τ(G) = n - α(G)`. -/
theorem vertexCoverNum_eq_natCard_sub_indepNum [Finite V] (G : SimpleGraph V) :
    G.vertexCoverNum = (Nat.card V - G.indepNum : ℕ) := by
  have h := G.indepNum_add_vertexCoverNum_eq_enatCard
  rw [ENat.card_eq_coe_natCard] at h
  rw [ENat.natCast_sub]
  exact (ENat.addLECancellable_natCast _).eq_tsub_of_add_eq ((add_comm _ _).trans h)

end SimpleGraph
