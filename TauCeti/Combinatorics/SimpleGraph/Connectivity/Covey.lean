/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Minor.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Coveys

A *covey* in a graph is a finite family of pairwise disjoint connected sets of vertices, any two of
them joined by an edge. The members of a covey with `h` members are the branch sets of a complete
minor on `h` vertices.

## Main definitions

* `SimpleGraph.IsCovey`: a covey.

## Main results

* `SimpleGraph.exists_isCovey_card_eq_iff`: a graph has a covey with `h` members if and only if the
  complete graph on `h` vertices is a minor of it.
* `SimpleGraph.IsCovey.isMinor`: a graph with at most as many vertices as a covey has members is a
  minor.

## References

* N. Alon, P. Seymour and R. Thomas, *A separator theorem for nonplanar graphs*,
  J. Amer. Math. Soc. 3 (1990), 801-808, <https://doi.org/10.1090/S0894-0347-1990-1065053-0>,
  Section 3.
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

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

/-- A graph whose vertices embed into the members of a covey in `G` is a minor of `G`. -/
theorem isMinor {W : Type*} {H : SimpleGraph W} (h𝒞 : G.IsCovey 𝒞) (f : W ↪ 𝒞) : G.IsMinor H := by
  have hf {w w' : W} (h : w ≠ w') : (f w : Set V) ≠ f w' :=
    Subtype.val_injective.ne (f.injective.ne h)
  let M : G.MinorModel H :=
    { branch := fun w ↦ f w
      pairwise_disjoint := fun _ _ h ↦ h𝒞.disjoint (f _).property (f _).property (hf h)
      connected := fun w ↦ h𝒞.connected (f w).property
      exists_adj := fun _ _ h ↦ h𝒞.exists_adj (f _).property (f _).property (hf h.ne) }
  exact M.isMinor

end IsCovey

/-- A graph has a covey with `h` members if and only if the complete graph on `h` vertices is a
minor of it. -/
theorem exists_isCovey_card_eq_iff {h : ℕ} :
    (∃ 𝒞, G.IsCovey 𝒞 ∧ 𝒞.card = h) ↔ G.IsMinor (⊤ : SimpleGraph (Fin h)) := by
  classical
  constructor
  · rintro ⟨𝒞, h𝒞, hcard⟩
    exact h𝒞.isMinor (𝒞.equivFinOfCardEq hcard).symm.toEmbedding
  · intro hG
    obtain ⟨M⟩ := isMinor_iff_nonempty.mp hG
    have hinj : Function.Injective M.branch := fun i j hij ↦ by
      obtain ⟨x, hx⟩ := M.nonempty_branch i
      exact M.eq_of_mem_branch hx (hij ▸ hx)
    refine ⟨Finset.univ.image M.branch, ⟨by simpa using M.connected, ?_, ?_⟩,
      by simp [Finset.card_image_of_injective _ hinj]⟩ <;>
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ hij
      first
        | exact M.pairwise_disjoint (ne_of_apply_ne _ hij)
        | exact M.exists_adj i j (ne_of_apply_ne _ hij)

end SimpleGraph
