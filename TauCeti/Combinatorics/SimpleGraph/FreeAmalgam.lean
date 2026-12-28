/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic

/-!
# Free amalgams of graphs

Let `E` be a graph and `G i` a family of graphs, and let `F i` embed the part of `G i` induced on
a set `S i` of vertices in `E`. The *free amalgam* `SimpleGraph.freeAmalgam F` is the union of `E`
and the graphs `G i`, in which the part of `G i` on `S i` is identified with its image in `E`. The
graphs `G i` are disjoint outside `E`, and there are no edges between the vertices of different
`G i` outside `E`. For a single graph `G i` this is the free amalgam of `E` and `G i` over their
common induced subgraph.

A clique of the free amalgam lies in `E` or in one of the graphs `G i`, so amalgamating graphs
without `n`-cliques gives a graph without `n`-cliques.

## Main definitions

* `SimpleGraph.freeAmalgam F`: the free amalgam, a graph on `U ⊕ Σ i, ↥(S i)ᶜ`.
* `SimpleGraph.freeAmalgamGlue F i`: the map from the vertices of `G i` to those of the amalgam.
* `SimpleGraph.freeAmalgamInl F`, `SimpleGraph.freeAmalgamCopy F i`: the embeddings of `E` and
  `G i` in the free amalgam.

## Main results

* `SimpleGraph.freeAmalgamCopy_comp_induce`: the two embeddings agree on the part of `G i` on
  `S i`.
* `SimpleGraph.cliqueFree_freeAmalgam_iff`: the free amalgam has no `n`-clique if and only if `E`
  and all `G i` have none.
-/

public section

namespace SimpleGraph

variable {ι U : Type*} {W : ι → Type*} {S : ∀ i, Set (W i)} {E : SimpleGraph U}
  {G : ∀ i, SimpleGraph (W i)} (F : ∀ i, (G i).induce (S i) ↪g E)

/-- The map from the vertices of `G i` to those of the free amalgam: a vertex in `S i` goes to its
image in `E` under `F i`, and the other vertices are kept. -/
noncomputable def freeAmalgamGlue (i : ι) (w : W i) : U ⊕ Σ i, ↥(S i)ᶜ :=
  open Classical in if h : w ∈ S i then .inl (F i ⟨w, h⟩) else .inr ⟨i, w, h⟩

theorem freeAmalgamGlue_of_mem {i : ι} {w : W i} (h : w ∈ S i) :
    freeAmalgamGlue F i w = .inl (F i ⟨w, h⟩) :=
  dite_eq_left h

theorem freeAmalgamGlue_of_notMem {i : ι} {w : W i} (h : w ∉ S i) :
    freeAmalgamGlue F i w = .inr ⟨i, w, h⟩ :=
  dite_eq_right h

theorem freeAmalgamGlue_eq_inl_iff {i : ι} {w : W i} {u : U} :
    freeAmalgamGlue F i w = .inl u ↔ ∃ h : w ∈ S i, F i ⟨w, h⟩ = u := by
  by_cases h : w ∈ S i <;> simp [freeAmalgamGlue, h]

theorem freeAmalgamGlue_eq_inr_iff {i : ι} {w : W i} {x : Σ i, ↥(S i)ᶜ} :
    freeAmalgamGlue F i w = .inr x ↔ (⟨i, w⟩ : Σ i, W i) = ⟨x.1, x.2⟩ := by
  obtain ⟨j, x, hx⟩ := x
  constructor
  · intro h
    by_cases hw : w ∈ S i
    · simp [freeAmalgamGlue_of_mem F hw] at h
    · rw [freeAmalgamGlue_of_notMem F hw] at h
      cases h
      rfl
  · intro h
    cases h
    exact freeAmalgamGlue_of_notMem F hx

theorem freeAmalgamGlue_injective (i : ι) : Function.Injective (freeAmalgamGlue F i) := by
  intro v w h
  by_cases hw : w ∈ S i
  · rw [freeAmalgamGlue_of_mem F hw, freeAmalgamGlue_eq_inl_iff] at h
    obtain ⟨hv, h⟩ := h
    exact congrArg Subtype.val ((F i).injective h)
  · rw [freeAmalgamGlue_of_notMem F hw, freeAmalgamGlue_eq_inr_iff] at h
    exact sigma_mk_injective h

/-- The *free amalgam* of a graph `E` and graphs `G i` along embeddings `F i` in `E` of the parts
of `G i` on `S i`: the union of `E` and the graphs `G i`, which are disjoint outside `E`. -/
def freeAmalgam : SimpleGraph (U ⊕ Σ i, ↥(S i)ᶜ) where
  Adj x y := (∃ u v, E.Adj u v ∧ x = .inl u ∧ y = .inl v) ∨
    ∃ i v w, (G i).Adj v w ∧ x = freeAmalgamGlue F i v ∧ y = freeAmalgamGlue F i w
  symm := ⟨by
    rintro x y (⟨u, v, h, hx, hy⟩ | ⟨i, v, w, h, hx, hy⟩)
    · exact .inl ⟨v, u, h.symm, hy, hx⟩
    · exact .inr ⟨i, w, v, h.symm, hy, hx⟩⟩
  loopless := ⟨by
    rintro x (⟨u, v, h, rfl, hy⟩ | ⟨i, v, w, h, rfl, hy⟩)
    · exact h.ne (Sum.inl_injective hy)
    · exact h.ne (freeAmalgamGlue_injective F i hy)⟩

/-- The edges of the free amalgam are those of `E` and those of the graphs `G i`. -/
theorem freeAmalgam_adj {x y : U ⊕ Σ i, ↥(S i)ᶜ} :
    (freeAmalgam F).Adj x y ↔ (∃ u v, E.Adj u v ∧ x = .inl u ∧ y = .inl v) ∨
      ∃ i v w, (G i).Adj v w ∧ x = freeAmalgamGlue F i v ∧ y = freeAmalgamGlue F i w :=
  Iff.rfl

@[simp]
theorem freeAmalgam_adj_inl_inl {u v : U} :
    (freeAmalgam F).Adj (.inl u) (.inl v) ↔ E.Adj u v := by
  refine ⟨?_, fun h ↦ .inl ⟨u, v, h, rfl, rfl⟩⟩
  rintro (⟨u', v', h, hu, hv⟩ | ⟨i, v', w', h, hu, hv⟩)
  · rwa [Sum.inl_injective hu, Sum.inl_injective hv]
  · obtain ⟨_, rfl⟩ := (freeAmalgamGlue_eq_inl_iff F).1 hu.symm
    obtain ⟨_, rfl⟩ := (freeAmalgamGlue_eq_inl_iff F).1 hv.symm
    exact (F i).map_adj_iff.2 h

/-- The neighbours of a vertex of `G i` outside `E` lie in `G i`. -/
theorem freeAmalgam_adj_inr {i : ι} {x : ↥(S i)ᶜ} {y : U ⊕ Σ i, ↥(S i)ᶜ} :
    (freeAmalgam F).Adj (.inr ⟨i, x⟩) y ↔ ∃ w, (G i).Adj x w ∧ y = freeAmalgamGlue F i w := by
  constructor
  · rintro (⟨u, v, -, h, -⟩ | ⟨j, v, w, h, hx, hy⟩)
    · exact absurd h (by simp)
    · cases (freeAmalgamGlue_eq_inr_iff F).1 hx.symm
      exact ⟨w, h, hy⟩
  · rintro ⟨w, h, rfl⟩
    exact .inr ⟨i, x, w, h, (freeAmalgamGlue_of_notMem F x.prop).symm, rfl⟩

@[simp]
theorem freeAmalgam_adj_glue_glue {i : ι} {v w : W i} :
    (freeAmalgam F).Adj (freeAmalgamGlue F i v) (freeAmalgamGlue F i w) ↔ (G i).Adj v w := by
  refine ⟨fun h ↦ ?_, fun h ↦ .inr ⟨i, v, w, h, rfl, rfl⟩⟩
  by_cases hv : v ∈ S i
  · by_cases hw : w ∈ S i
    · rw [freeAmalgamGlue_of_mem F hv, freeAmalgamGlue_of_mem F hw, freeAmalgam_adj_inl_inl] at h
      exact (F i).map_adj_iff.1 h
    · rw [freeAmalgamGlue_of_notMem F hw, adj_comm, freeAmalgam_adj_inr] at h
      obtain ⟨v', h, hv'⟩ := h
      exact freeAmalgamGlue_injective F i hv' ▸ h.symm
  · rw [freeAmalgamGlue_of_notMem F hv, freeAmalgam_adj_inr] at h
    obtain ⟨w', h, hw'⟩ := h
    exact freeAmalgamGlue_injective F i hw' ▸ h

/-- The embedding of `E` in the free amalgam. -/
def freeAmalgamInl : E ↪g freeAmalgam F :=
  ⟨⟨.inl, Sum.inl_injective⟩, freeAmalgam_adj_inl_inl F⟩

@[simp]
theorem freeAmalgamInl_apply (u : U) : freeAmalgamInl F u = .inl u := (rfl)

/-- The embedding of `G i` in the free amalgam. -/
noncomputable def freeAmalgamCopy (i : ι) : G i ↪g freeAmalgam F :=
  ⟨⟨freeAmalgamGlue F i, freeAmalgamGlue_injective F i⟩, freeAmalgam_adj_glue_glue F⟩

@[simp]
theorem freeAmalgamCopy_apply (i : ι) (w : W i) :
    freeAmalgamCopy F i w = freeAmalgamGlue F i w := (rfl)

/-- In the free amalgam, the part of `G i` on `S i` is identified with its image in `E`. -/
theorem freeAmalgamCopy_comp_induce (i : ι) :
    (freeAmalgamCopy F i).comp (Embedding.induce (S i)) = (freeAmalgamInl F).comp (F i) := by
  ext w : 1
  exact freeAmalgamGlue_of_mem F w.prop

/-- The free amalgam has no `n`-clique if and only if `E` and all the graphs `G i` have none: a
clique of the free amalgam lies in `E` or in one of the graphs `G i`. -/
theorem cliqueFree_freeAmalgam_iff {n : ℕ} :
    (freeAmalgam F).CliqueFree n ↔ E.CliqueFree n ∧ ∀ i, (G i).CliqueFree n := by
  refine ⟨fun h ↦ ⟨h.comap (freeAmalgamInl F).isContained,
    fun i ↦ h.comap (freeAmalgamCopy F i).isContained⟩, fun ⟨hE, hG⟩ ↦ ?_⟩
  simp only [cliqueFree_iff_isEmpty_copy_top_fin] at hE hG ⊢
  refine ⟨fun c ↦ ?_⟩
  have hc {i j : Fin n} (hij : i ≠ j) : (freeAmalgam F).Adj (c i) (c j) := c.toHom.map_adj hij
  by_cases h : ∃ k i x, c k = .inr ⟨i, x⟩
  · obtain ⟨k, i, x, hk⟩ := h
    have hex (j : Fin n) : ∃ w, c j = freeAmalgamGlue F i w := by
      obtain rfl | hkj := eq_or_ne k j
      · exact ⟨x, hk.trans (freeAmalgamGlue_of_notMem F x.prop).symm⟩
      · have := hc hkj
        rw [hk, freeAmalgam_adj_inr] at this
        exact this.imp fun _ ↦ And.right
    choose g hg using hex
    let φ : completeGraph (Fin n) →g G i :=
      ⟨g, fun {j k} hjk ↦ (freeAmalgam_adj_glue_glue F).1 (hg j ▸ hg k ▸ hc hjk)⟩
    exact (hG i).false ⟨φ, φ.injective_of_top_hom⟩
  · have hex (j : Fin n) : ∃ u, c j = .inl u := by
      cases hj : c j with
      | inl u => exact ⟨u, rfl⟩
      | inr x => exact absurd ⟨j, x.1, x.2, hj⟩ h
    choose g hg using hex
    let φ : completeGraph (Fin n) →g E :=
      ⟨g, fun {i j} hij ↦ (freeAmalgam_adj_inl_inl F).1 (hg i ▸ hg j ▸ hc hij)⟩
    exact hE.false ⟨φ, φ.injective_of_top_hom⟩

end SimpleGraph
