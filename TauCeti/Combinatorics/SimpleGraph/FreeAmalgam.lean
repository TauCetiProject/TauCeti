/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Logic.Equiv.Set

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
* `SimpleGraph.freeAmalgamInl F`, `SimpleGraph.freeAmalgamEmbedding F i`: the embeddings of `E` and
  `G i` in the free amalgam.
* `SimpleGraph.freeAmalgamLift F f g h`: the homomorphism from the free amalgam given by
  homomorphisms `f` from `E` and `g i` from `G i` which agree on the identified vertices.

## Main results

* `SimpleGraph.freeAmalgamEmbedding_comp_induce`: the two embeddings agree on the part of `G i` on
  `S i`.
* `SimpleGraph.freeAmalgam_hom_ext`: a homomorphism from the free amalgam is determined by its
  values on `E` and on the graphs `G i`.
* `SimpleGraph.cliqueFree_freeAmalgam_iff`: the free amalgam has no `n`-clique if and only if `E`
  and all `G i` have none.
-/

public section

namespace SimpleGraph

variable {ι U : Type*} {W : ι → Type*} {S : ∀ i, Set (W i)} {E : SimpleGraph U}
  {G : ∀ i, SimpleGraph (W i)} (F : ∀ i, (G i).induce (S i) ↪g E)

open Classical in
/-- The map from the vertices of `G i` to those of the free amalgam: a vertex in `S i` goes to its
image in `E` under `F i`, and the other vertices are kept. -/
noncomputable def freeAmalgamGlue (i : ι) (w : W i) : U ⊕ Σ i, ↥(S i)ᶜ :=
  (Sum.map (F i) (fun x : ↥(S i)ᶜ => (⟨i, x⟩ : Σ i, ↥(S i)ᶜ)) ∘
    (Equiv.Set.sumCompl (S i)).symm) w

theorem freeAmalgamGlue_of_mem {i : ι} {w : W i} (h : w ∈ S i) :
    freeAmalgamGlue F i w = .inl (F i ⟨w, h⟩) :=
  by
    classical
    rw [freeAmalgamGlue, Function.comp_apply, Equiv.Set.sumCompl_symm_apply_of_mem h,
      Sum.map_inl]

theorem freeAmalgamGlue_of_notMem {i : ι} {w : W i} (h : w ∉ S i) :
    freeAmalgamGlue F i w = .inr ⟨i, w, h⟩ :=
  by
    classical
    rw [freeAmalgamGlue, Function.comp_apply, Equiv.Set.sumCompl_symm_apply_of_notMem h,
      Sum.map_inr]

theorem freeAmalgamGlue_eq_inl_iff {i : ι} {w : W i} {u : U} :
    freeAmalgamGlue F i w = .inl u ↔ ∃ h : w ∈ S i, F i ⟨w, h⟩ = u := by
  by_cases h : w ∈ S i
  · simp [freeAmalgamGlue_of_mem F h, h]
  · simp [freeAmalgamGlue_of_notMem F h, h]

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

theorem freeAmalgamGlue_injective (i : ι) : Function.Injective (freeAmalgamGlue F i) :=
  by
    classical
    exact (Sum.map_injective.2
      ⟨(F i).injective, fun (x y : ↥(S i)ᶜ) (h : (⟨i, x⟩ : Σ i, ↥(S i)ᶜ) = ⟨i, y⟩) =>
        eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩).comp (Equiv.Set.sumCompl (S i)).symm.injective

/-- The first graph meets the image of another graph in the free amalgam exactly in the image of
the part that is glued. -/
theorem range_inl_inter_range_freeAmalgamGlue (i : ι) :
    Set.range (Sum.inl : U → U ⊕ Σ i, ↥(S i)ᶜ) ∩ Set.range (freeAmalgamGlue F i) =
      Set.range (fun x : S i => (Sum.inl (F i x) : U ⊕ Σ i, ↥(S i)ᶜ)) :=
  by
    classical
    have hr : Set.range (freeAmalgamGlue F i) =
        Set.range (Sum.map (F i) (fun x : ↥(S i)ᶜ => (⟨i, x⟩ : Σ i, ↥(S i)ᶜ))) :=
      EquivLike.range_comp _ _
    rw [hr]
    ext z
    constructor
    · rintro ⟨⟨u, rfl⟩, ⟨x | x, hx⟩⟩
      · exact ⟨x, hx⟩
      · cases hx
    · rintro ⟨x, rfl⟩
      exact ⟨⟨F i x, rfl⟩, ⟨.inl x, rfl⟩⟩

/-- The *free amalgam* of a graph `E` and graphs `G i` along embeddings `F i` in `E` of the parts
of `G i` on `S i`: the union of `E` and the graphs `G i`, which are disjoint outside `E`. -/
noncomputable def freeAmalgam : SimpleGraph (U ⊕ Σ i, ↥(S i)ᶜ) :=
  E.map Sum.inl ⊔ ⨆ i, (G i).map (freeAmalgamGlue F i)

/-- The edges of the free amalgam are those of `E` and those of the graphs `G i`. -/
theorem freeAmalgam_adj {x y : U ⊕ Σ i, ↥(S i)ᶜ} :
    (freeAmalgam F).Adj x y ↔ (∃ u v, E.Adj u v ∧ x = .inl u ∧ y = .inl v) ∨
      ∃ i v w, (G i).Adj v w ∧ x = freeAmalgamGlue F i v ∧ y = freeAmalgamGlue F i w := by
  have hE := map_adj ⟨Sum.inl, Sum.inl_injective⟩ E x y
  have hG (i : ι) := map_adj ⟨freeAmalgamGlue F i, freeAmalgamGlue_injective F i⟩ (G i) x y
  simp only [Function.Embedding.coeFn_mk] at hE hG
  simp only [freeAmalgam, sup_adj, iSup_adj, hE, hG, eq_comm]

@[simp]
theorem freeAmalgam_adj_inl_inl {u v : U} :
    (freeAmalgam F).Adj (.inl u) (.inl v) ↔ E.Adj u v := by
  rw [freeAmalgam_adj]
  refine ⟨?_, fun h ↦ .inl ⟨u, v, h, rfl, rfl⟩⟩
  rintro (⟨u', v', h, hu, hv⟩ | ⟨i, v', w', h, hu, hv⟩)
  · rwa [Sum.inl_injective hu, Sum.inl_injective hv]
  · obtain ⟨_, rfl⟩ := (freeAmalgamGlue_eq_inl_iff F).1 hu.symm
    obtain ⟨_, rfl⟩ := (freeAmalgamGlue_eq_inl_iff F).1 hv.symm
    exact (F i).map_adj_iff.2 h

/-- The neighbours of a vertex of `G i` outside `E` lie in `G i`. -/
theorem freeAmalgam_adj_inr {i : ι} {x : ↥(S i)ᶜ} {y : U ⊕ Σ i, ↥(S i)ᶜ} :
    (freeAmalgam F).Adj (.inr ⟨i, x⟩) y ↔ ∃ w, (G i).Adj x w ∧ y = freeAmalgamGlue F i w := by
  rw [freeAmalgam_adj]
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
  refine ⟨fun h ↦ ?_, fun h ↦ (freeAmalgam_adj F).2 (.inr ⟨i, v, w, h, rfl, rfl⟩)⟩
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
noncomputable def freeAmalgamEmbedding (i : ι) : G i ↪g freeAmalgam F :=
  ⟨⟨freeAmalgamGlue F i, freeAmalgamGlue_injective F i⟩, freeAmalgam_adj_glue_glue F⟩

@[simp]
theorem freeAmalgamEmbedding_apply (i : ι) (w : W i) :
    freeAmalgamEmbedding F i w = freeAmalgamGlue F i w := (rfl)

/-- In the free amalgam, the part of `G i` on `S i` is identified with its image in `E`. -/
theorem freeAmalgamEmbedding_comp_induce (i : ι) :
    (freeAmalgamEmbedding F i).comp (Embedding.induce (S i)) = (freeAmalgamInl F).comp (F i) := by
  ext w : 1
  exact freeAmalgamGlue_of_mem F w.prop

section Lift

variable {X : Type*} {H : SimpleGraph X}

/-- The universal property of the free amalgam: homomorphisms `f` from `E` and `g i` from the
graphs `G i` to a graph `H`, such that `g i` agrees with `f` on the vertices of `G i` identified
with vertices of `E`, define a homomorphism from the free amalgam to `H`. -/
def freeAmalgamLift (f : E →g H) (g : ∀ i, G i →g H) (h : ∀ i (w : S i), g i w = f (F i w)) :
    freeAmalgam F →g H where
  toFun := Sum.elim f fun x ↦ g x.1 x.2
  map_rel' {x y} hxy := by
    have hg (i : ι) (w : W i) :
        Sum.elim f (fun x : Σ i, ↥(S i)ᶜ ↦ g x.1 x.2) (freeAmalgamGlue F i w) = g i w := by
      by_cases hw : w ∈ S i
      · simpa [freeAmalgamGlue_of_mem F hw] using (h i ⟨w, hw⟩).symm
      · simp [freeAmalgamGlue_of_notMem F hw]
    obtain ⟨u, v, huv, rfl, rfl⟩ | ⟨i, v, w, hvw, rfl, rfl⟩ := (freeAmalgam_adj F).1 hxy
    · exact f.map_adj huv
    · simpa only [hg] using (g i).map_adj hvw

variable (f : E →g H) (g : ∀ i, G i →g H) (h : ∀ i (w : S i), g i w = f (F i w))

@[simp]
theorem freeAmalgamLift_inl (u : U) : freeAmalgamLift F f g h (.inl u) = f u := (rfl)

@[simp]
theorem freeAmalgamLift_inr (x : Σ i, ↥(S i)ᶜ) :
    freeAmalgamLift F f g h (.inr x) = g x.1 x.2 := (rfl)

@[simp]
theorem freeAmalgamLift_glue (i : ι) (w : W i) :
    freeAmalgamLift F f g h (freeAmalgamGlue F i w) = g i w := by
  by_cases hw : w ∈ S i
  · rw [freeAmalgamGlue_of_mem F hw, freeAmalgamLift_inl, ← h i ⟨w, hw⟩]
  · rw [freeAmalgamGlue_of_notMem F hw, freeAmalgamLift_inr]

variable {F} in
/-- Two homomorphisms from the free amalgam are equal if they agree on `E` and on all the graphs
`G i`. -/
@[ext]
theorem freeAmalgam_hom_ext {φ ψ : freeAmalgam F →g H} (hinl : ∀ u, φ (.inl u) = ψ (.inl u))
    (hglue : ∀ i w, φ (freeAmalgamGlue F i w) = ψ (freeAmalgamGlue F i w)) : φ = ψ := by
  refine RelHom.ext ?_
  rintro (u | ⟨i, w, hw⟩)
  · exact hinl u
  · simpa only [freeAmalgamGlue_of_notMem F hw] using hglue i w

end Lift

/-- The free amalgam has no `n`-clique if and only if `E` and all the graphs `G i` have none: a
clique of the free amalgam lies in `E` or in one of the graphs `G i`. -/
theorem cliqueFree_freeAmalgam_iff {n : ℕ} :
    (freeAmalgam F).CliqueFree n ↔ E.CliqueFree n ∧ ∀ i, (G i).CliqueFree n := by
  refine ⟨fun h ↦ ⟨h.comap (freeAmalgamInl F).isContained,
    fun i ↦ h.comap (freeAmalgamEmbedding F i).isContained⟩, fun ⟨hE, hG⟩ ↦ ?_⟩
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
