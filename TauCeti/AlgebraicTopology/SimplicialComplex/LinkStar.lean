/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
import Mathlib.Basic.Finite.Prod
public import TauCeti.AlgebraicTopology.SimplicialComplex.IsCone

/-!
# The closed star, link, and deletion of a simplex

For an abstract simplicial complex `K` and a simplex `σ`, this file builds the three local
subcomplexes that organise `K` around `σ`:

* the **closed star** `closedStar K σ`, the faces `ρ` whose union with `σ` is still a face of `K`
  (equivalently, the smallest subcomplex containing every face of `K` that contains `σ`);
* the **link** `link K σ`, the part of the closed star disjoint from `σ`;
* the **deletion** `deletion K σ` (the *anti-star*), the faces of `K` that do not contain `σ`.

Of the three, the link is the load-bearing one downstream: a combinatorial `n`-manifold
(`CombinatorialManifold.Basic`) is defined by the condition that the link of every vertex is a
combinatorial `(n-1)`-sphere or `(n-1)`-ball, so `link` is the primitive that condition is phrased
against. The definitions follow Rourke--Sanderson, *Introduction to Piecewise-Linear Topology*,
Chapter 3, and they work for `PreAbstractSimplicialComplex` (the singleton-free version), since
the link of a simplex need not contain every vertex even when `K` does.

## Main definitions

* `PreAbstractSimplicialComplex.closedStar K σ`: the closed star of `σ` in `K`.
* `PreAbstractSimplicialComplex.link K σ`: the link of `σ` in `K`.
* `PreAbstractSimplicialComplex.deletion K σ`: the deletion (anti-star) of `σ` in `K`.

## Main results

* `PreAbstractSimplicialComplex.closedStar_le` / `link_le` / `deletion_le`: each is a
  subcomplex of `K`, and `link_le_closedStar` places the link inside the closed star.
* `PreAbstractSimplicialComplex.mem_closedStar` / `mem_link`: membership in the
  closed star or link, phrased as membership in `K` plus the local condition.
* `PreAbstractSimplicialComplex.mem_closedStar_nonempty` / `mem_link_nonempty`: the
  introduction-friendly membership forms using only nonemptiness and the defining local data.
* `PreAbstractSimplicialComplex.erase_mem_link_singleton` / `link_link_singleton_erase`:
  peeling off a vertex `v ∈ σ` reduces `link K σ` to the link of `σ.erase v` inside `link K {v}`.
* `PreAbstractSimplicialComplex.closedStar_sup_deletion`: the closed star and the deletion
  cover `K`, i.e. `closedStar K σ ⊔ deletion K σ = K`; at a vertex `w` they meet in the link,
  `closedStar K {w} ⊓ deletion K {w} = link K {w}` (`closedStar_inf_deletion_singleton`).
* `PreAbstractSimplicialComplex.map_link`: an injective relabeling carries links to links.
* `PreAbstractSimplicialComplex.singleton_mem_link_iff` and
  `PreAbstractSimplicialComplex.ncard_setOf_singleton_mem_link`: the vertices of `link K σ` are
  the `v ∉ σ` with `insert v σ ∈ K`, so they are as many as the faces of `K` containing `σ` with
  one more vertex.
* `PreAbstractSimplicialComplex.link_eq_bot_of_notMem`: a nonempty set that is not a face has
  void link.
* `PreAbstractSimplicialComplex.link_le_deletion_of_nonempty`: for a nonempty `σ`, the
  link sits inside the deletion.
* `PreAbstractSimplicialComplex.closedStar_empty` / `link_empty` / `deletion_empty`: the
  values at the empty simplex (`K`, `K`, and `⊥`), pinning the conventions.
* `AbstractSimplicialComplex.link_bot_singleton`: every vertex link of the bottom abstract
  complex is void.
* `PreAbstractSimplicialComplex.isCone_closedStar` / `isCone_deletion`: the closed star of
  a face is a cone with apex any vertex of that face, and deleting a face missing the apex of a
  cone leaves a cone with the same apex.
* `PreAbstractSimplicialComplex.deletion_singleton_eq_of_forall_notMem`: deleting a vertex that
  lies in no face changes nothing.
* `PreAbstractSimplicialComplex.ncard_incident_deletion_lt`: deleting a face containing `v`
  strictly shrinks the finite set of faces containing `v`.
* `PreAbstractSimplicialComplex.insert_mem_deletion_of_notMem` and
  `PreAbstractSimplicialComplex.deletion_deletion_singleton_of_mem`: deleting a face `σ` preserves
  domination of `v` by a vertex `w ∉ σ`, and does not affect a later deletion of `v ∈ σ`.
* `PreAbstractSimplicialComplex.link_deletion_insert`: deleting the face `insert v σ`, for
  `v ∉ σ`, deletes `σ` from the link of `v`.
* `PreAbstractSimplicialComplex.closedStar_inf_deletion_singleton`,
  `PreAbstractSimplicialComplex.map_closedStar`, `PreAbstractSimplicialComplex.map_link`, and
  `PreAbstractSimplicialComplex.map_deletion`: the boundary of a vertex star is the vertex link, and
  injective relabelings commute with closed stars, links, and deletions.
  For closed stars, it suffices to separate starred vertices from vertices used by `K`;
  distinct vertices outside the starred set may have the same image.
* monotonicity of all three constructions in `K`.
* `PreAbstractSimplicialComplex.closedStar_eq_inf_of_isFullAt` and `link_eq_inf_of_isFullAt`:
  in a subcomplex `P ≤ K` full at a vertex `v` (`PreAbstractSimplicialComplex.IsFullAt`), the
  closed star and link of any face of `P` through `v` are those in `K` intersected with `P`.
  Without fullness this fails, already for the two endpoints of an edge.
-/

public section

open Finset

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι] (K L : PreAbstractSimplicialComplex ι) (σ : Finset ι)

/-- The **closed star** of a simplex `σ` in `K`: the faces `ρ` whose union with `σ` is a face of
`K`. Equivalently, this is the subcomplex of `K` generated by faces whose union with `σ` remains
in `K`. -/
def closedStar : PreAbstractSimplicialComplex ι where
  faces := {ρ | ρ.Nonempty ∧ ρ ∪ σ ∈ K}
  isRelLowerSet_faces := by
    rintro a ⟨hane, haK⟩
    refine ⟨hane, fun {b} hba hbne => ⟨hbne, ?_⟩⟩
    exact (K.isRelLowerSet_faces haK).2 (union_subset_union hba Subset.rfl)
      (hbne.mono subset_union_left)

/-- The **link** of a simplex `σ` in `K`: the part of the closed star disjoint from `σ`, i.e. the
faces `ρ` disjoint from `σ` with `ρ ∪ σ` a face of `K`. This is the primitive the combinatorial
`n`-manifold condition is phrased against: the link of every vertex should be a combinatorial
sphere or ball. -/
def link : PreAbstractSimplicialComplex ι where
  faces := {ρ | ρ.Nonempty ∧ Disjoint ρ σ ∧ ρ ∪ σ ∈ K}
  isRelLowerSet_faces := by
    rintro a ⟨hane, hdis, haK⟩
    refine ⟨hane, fun {b} hba hbne => ⟨hbne, hdis.mono_left hba, ?_⟩⟩
    exact (K.isRelLowerSet_faces haK).2 (union_subset_union hba Subset.rfl)
      (hbne.mono subset_union_left)

/-- The **deletion** (or *anti-star*) of a simplex `σ` in `K`: the faces of `K` that do not contain
`σ` as a subset. Together with the closed star it covers `K` (`closedStar_sup_deletion`). -/
def deletion : PreAbstractSimplicialComplex ι where
  faces := {ρ | ρ ∈ K ∧ ¬ σ ⊆ ρ}
  isRelLowerSet_faces := by
    rintro a ⟨haK, haσ⟩
    refine ⟨(K.isRelLowerSet_faces haK).1, fun {b} hba hbne => ⟨?_, ?_⟩⟩
    · exact (K.isRelLowerSet_faces haK).2 hba hbne
    · exact fun h => haσ (h.trans hba)

variable {K L σ}

/-- A nonempty finset belongs to the closed star exactly when adjoining `σ` gives a face of
`K`. This is the introduction-friendly form of closed-star membership. -/
theorem mem_closedStar_nonempty {ρ : Finset ι} :
    ρ ∈ closedStar K σ ↔ ρ.Nonempty ∧ ρ ∪ σ ∈ K :=
  Iff.rfl

/-- A nonempty finset belongs to the link exactly when it is disjoint from `σ` and adjoining
`σ` gives a face of `K`. This is the introduction-friendly form of link membership. -/
theorem mem_link_nonempty {ρ : Finset ι} :
    ρ ∈ link K σ ↔ ρ.Nonempty ∧ Disjoint ρ σ ∧ ρ ∪ σ ∈ K :=
  Iff.rfl

/-- A fresh vertex of a complex is absent from every vertex link. -/
theorem notMem_link_of_notMem (hv : ({v} : Finset ι) ∉ K) {w : ι} :
    ({v} : Finset ι) ∉ link K {w} := by
  intro h
  obtain ⟨-, -, hface⟩ := mem_link_nonempty.mp h
  apply hv
  exact (K.isRelLowerSet_faces hface).2 (by simp) (by simp)

omit [DecidableEq ι] in
@[simp]
theorem mem_deletion {ρ : Finset ι} : ρ ∈ deletion K σ ↔ ρ ∈ K ∧ ¬ σ ⊆ ρ := Iff.rfl

/-- A finset `ρ` belongs to the closed star exactly when `ρ` is a face of `K` and adjoining `σ`
still gives a face of `K`. -/
@[simp]
theorem mem_closedStar {ρ : Finset ι} :
    ρ ∈ closedStar K σ ↔ ρ ∈ K ∧ ρ ∪ σ ∈ K := by
  rw [mem_closedStar_nonempty]
  refine ⟨fun hρ => ⟨?_, hρ.2⟩, fun hρ => ⟨?_, hρ.2⟩⟩
  · exact (K.isRelLowerSet_faces hρ.2).2 subset_union_left hρ.1
  · exact (K.isRelLowerSet_faces hρ.1).1

/-- A finset `ρ` belongs to the link exactly when `ρ` is a face of `K`, is disjoint from `σ`, and
adjoining `σ` still gives a face of `K`. -/
@[simp]
theorem mem_link {ρ : Finset ι} :
    ρ ∈ link K σ ↔ ρ ∈ K ∧ Disjoint ρ σ ∧ ρ ∪ σ ∈ K := by
  rw [mem_link_nonempty]
  refine ⟨fun hρ => ⟨?_, hρ.2.1, hρ.2.2⟩, fun hρ => ⟨?_, hρ.2⟩⟩
  · exact (K.isRelLowerSet_faces hρ.2.2).2 subset_union_left hρ.1
  · exact (K.isRelLowerSet_faces hρ.1).1

/-- Taking the link of `τ` inside the link of a disjoint face `σ` is the link of their union. -/
@[simp]
theorem link_link {σ τ : Finset ι} (hστ : Disjoint σ τ) :
    link (link K σ) τ = link K (σ ∪ τ) := by
  ext ρ
  constructor
  · intro hρ
    obtain ⟨hρσ, hρτ, hρτσ⟩ := mem_link.mp hρ
    obtain ⟨hρK, hρσdis, _⟩ := mem_link.mp hρσ
    obtain ⟨_, _, hρτσK⟩ := mem_link.mp hρτσ
    refine mem_link.mpr ⟨hρK, disjoint_union_right.mpr ⟨hρσdis, hρτ⟩, ?_⟩
    simpa [union_assoc, union_left_comm, union_comm] using hρτσK
  · intro hρ
    obtain ⟨hρK, hρστdis, hρστK⟩ := mem_link.mp hρ
    have hρσdis : Disjoint ρ σ := (disjoint_union_right.mp hρστdis).1
    have hρτdis : Disjoint ρ τ := (disjoint_union_right.mp hρστdis).2
    have hρne : ρ.Nonempty := (K.isRelLowerSet_faces hρK).1
    have hρσK : ρ ∪ σ ∈ K :=
      (K.isRelLowerSet_faces hρστK).2
        (union_subset_union Subset.rfl subset_union_left) (hρne.mono subset_union_left)
    have hρτσK : ρ ∪ τ ∈ K :=
      (K.isRelLowerSet_faces hρστK).2
        (union_subset_union Subset.rfl subset_union_right) (hρne.mono subset_union_left)
    have hρσ : ρ ∈ link K σ := mem_link.mpr ⟨hρK, hρσdis, hρσK⟩
    have hρτσ : ρ ∪ τ ∈ link K σ := by
      refine mem_link.mpr ⟨hρτσK, disjoint_union_left.mpr ⟨hρσdis, hστ.symm⟩, ?_⟩
      simpa [union_assoc, union_left_comm, union_comm] using hρστK
    exact mem_link.mpr ⟨hρσ, hρτdis, hρτσ⟩

/-- An injective relabeling carries the link of `σ` to the link of the image of `σ`. -/
@[simp]
theorem map_link {κ : Type*} [DecidableEq κ] (f : ι → κ) (hf : Function.Injective f) :
    (link K σ).map f = link (K.map f) (σ.image f) := by
  refine SetLike.ext fun τ => ?_
  rw [mem_map_iff, mem_link_nonempty]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hne, hdis, hface⟩ := mem_link_nonempty.mp hρ
    exact ⟨hne.image f, (disjoint_image hf).mpr hdis,
      mem_map_iff.mpr ⟨ρ ∪ σ, hface, image_union ρ σ⟩⟩
  · rintro ⟨hne, hdis, hface⟩
    obtain ⟨η, hη, hητ⟩ := mem_map_iff.mp hface
    obtain ⟨ρ, -, rfl⟩ := subset_image_iff.mp (hητ ▸ subset_union_left : τ ⊆ η.image f)
    have hρη : ρ ∪ σ = η := image_injective hf (by rw [image_union, hητ])
    exact ⟨ρ, mem_link_nonempty.mpr ⟨image_nonempty.mp hne, (disjoint_image hf).mp hdis,
      hρη ▸ hη⟩, rfl⟩

/-- The link of a nonempty set that is not a face is void. -/
theorem link_eq_bot_of_notMem (hσ : σ.Nonempty) (hσK : σ ∉ K) : link K σ = ⊥ :=
  eq_bot_iff.mpr fun _ hρ =>
    absurd ((K.isRelLowerSet_faces (mem_link.mp hρ).2.2).2 subset_union_right hσ) hσK

/-- At a vertex, the part of the closed star not containing that vertex is its link. -/
@[simp]
theorem closedStar_inf_deletion_singleton {w : ι} :
    closedStar K {w} ⊓ deletion K {w} = link K {w} := by
  refine SetLike.ext fun ρ => ?_
  rw [mem_inf, mem_closedStar, mem_deletion, mem_link, singleton_subset_iff,
    disjoint_singleton_right]
  tauto

/-- Erasing a vertex `v ∈ σ` from a face `σ ∈ K` gives a face of `link K {v}` whenever the
remaining finset is nonempty. -/
theorem erase_mem_link_singleton {v : ι} (hσ : σ ∈ K) (hv : v ∈ σ)
    (hne : (σ.erase v).Nonempty) : σ.erase v ∈ link K {v} :=
  mem_link_nonempty.mpr ⟨hne, disjoint_singleton_right.mpr (notMem_erase v σ), by
    rwa [union_singleton, insert_erase hv]⟩

/-- Peeling off a vertex `v ∈ σ` identifies `link K σ` with the link of `σ.erase v` inside the
vertex link `link K {v}`. -/
theorem link_link_singleton_erase {v : ι} (hv : v ∈ σ) :
    link (link K {v}) (σ.erase v) = link K σ := by
  rw [link_link (disjoint_singleton_left.mpr (notMem_erase v σ)), singleton_union, insert_erase hv]

/-- The closed star of `σ` is a subcomplex of `K`. -/
theorem closedStar_le : closedStar K σ ≤ K := by
  rintro ρ (hρ : ρ ∈ closedStar K σ)
  obtain ⟨hne, hρ⟩ := mem_closedStar_nonempty.mp hρ
  exact (K.isRelLowerSet_faces hρ).2 subset_union_left hne

/-- The link of `σ` is a subcomplex of its closed star. -/
theorem link_le_closedStar : link K σ ≤ closedStar K σ :=
  fun _ hρ => by
    obtain ⟨hne, _, hρ⟩ := mem_link_nonempty.mp hρ
    exact mem_closedStar_nonempty.mpr ⟨hne, hρ⟩

/-- The link of `σ` is a subcomplex of `K`. -/
theorem link_le : link K σ ≤ K :=
  link_le_closedStar.trans closedStar_le

omit [DecidableEq ι] in
/-- The deletion of `σ` is a subcomplex of `K`. -/
theorem deletion_le : deletion K σ ≤ K :=
  fun _ hρ => (mem_deletion.mp hρ).1

/-- The closed star and the deletion of `σ` cover `K`: every face either survives in the deletion
(it does not contain `σ`) or lies in the closed star (it, hence its union with `σ`, is a face). -/
theorem closedStar_sup_deletion : closedStar K σ ⊔ deletion K σ = K := by
  refine le_antisymm (sup_le closedStar_le deletion_le) fun ρ hρ => ?_
  rcases em (σ ⊆ ρ) with h | h
  · exact Or.inl (mem_closedStar_nonempty.mpr
      ⟨(K.isRelLowerSet_faces hρ).1, by rwa [union_eq_left.mpr h]⟩)
  · exact Or.inr (mem_deletion.mpr ⟨hρ, h⟩)

/-- For a nonempty simplex `σ`, the link lies inside the deletion: a face disjoint from a nonempty
`σ` cannot contain it. -/
theorem link_le_deletion_of_nonempty (hσ : σ.Nonempty) : link K σ ≤ deletion K σ := by
  rintro ρ (hρ : ρ ∈ link K σ)
  obtain ⟨hne, hdis, hρ⟩ := mem_link_nonempty.mp hρ
  exact mem_deletion.mpr ⟨(K.isRelLowerSet_faces hρ).2 subset_union_left hne,
    fun hsub => hσ.ne_empty (disjoint_self_iff_empty σ |>.mp (hdis.mono_left hsub))⟩

/-- The closed star at the empty simplex is the whole complex. -/
@[simp]
theorem closedStar_empty : closedStar K ∅ = K := by
  refine SetLike.ext fun ρ => ?_
  simp only [mem_closedStar, union_empty, and_self]

/-- Taking the closed star of `τ` inside the closed star of `σ` gives the closed star of their
union. -/
@[simp]
theorem closedStar_closedStar {σ τ : Finset ι} :
    closedStar (closedStar K σ) τ = closedStar K (σ ∪ τ) := by
  refine SetLike.ext fun ρ => ?_
  rw [mem_closedStar_nonempty, mem_closedStar_nonempty, mem_closedStar_nonempty, union_assoc,
    union_comm τ σ]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.mono subset_union_left, h.2⟩⟩

/-- Restricting to the closed star of `σ` does not change the link of `σ`. -/
@[simp]
theorem link_closedStar_self : link (closedStar K σ) σ = link K σ := by
  refine SetLike.ext fun ρ => ?_
  simp only [mem_link, mem_closedStar, union_assoc, union_self]
  tauto

/-- The link at the empty simplex is the whole complex. -/
@[simp]
theorem link_empty : link K ∅ = K := by
  refine SetLike.ext fun ρ => ?_
  simp only [mem_link, disjoint_empty_right, union_empty, true_and, and_self]

omit [DecidableEq ι] in
/-- The deletion at the empty simplex is empty: every face contains `∅`. -/
@[simp]
theorem deletion_empty : deletion K ∅ = ⊥ :=
  eq_bot_iff.mpr fun ρ hρ => (hρ.2 (empty_subset ρ)).elim

/-- The closed star is monotone in the complex. -/
theorem closedStar_mono (h : K ≤ L) : closedStar K σ ≤ closedStar L σ :=
  fun _ hρ => by
    obtain ⟨hρ, hρσ⟩ := mem_closedStar.mp hρ
    exact mem_closedStar.mpr ⟨h hρ, h hρσ⟩

/-- The link is monotone in the complex. -/
theorem link_mono (h : K ≤ L) : link K σ ≤ link L σ :=
  fun _ hρ => by
    obtain ⟨hρ, hdis, hρσ⟩ := mem_link.mp hρ
    exact mem_link.mpr ⟨h hρ, hdis, h hρσ⟩

omit [DecidableEq ι] in
/-- The deletion is monotone in the complex. -/
theorem deletion_mono (h : K ≤ L) : deletion K σ ≤ deletion L σ :=
  fun _ hρ => by
    obtain ⟨hρ, hσ⟩ := mem_deletion.mp hρ
    exact mem_deletion.mpr ⟨h hρ, hσ⟩

omit [DecidableEq ι] in
/-- If no face contains `v`, deleting `v` changes nothing. -/
@[simp]
theorem deletion_singleton_eq_of_forall_notMem {v : ι}
    (hempty : ∀ σ ∈ K, v ∉ σ) : deletion K {v} = K := by
  apply SetLike.ext
  intro σ
  simp only [mem_deletion, Finset.singleton_subset_iff]
  exact ⟨And.left, fun hσ => ⟨hσ, hempty σ hσ⟩⟩

omit [DecidableEq ι] in
/-- Deleting a face `σ` containing `v` strictly decreases the set of faces containing `v`. -/
theorem ncard_incident_deletion_lt {v : ι} (hσ : σ ∈ K) (hvσ : v ∈ σ)
    (hfin : {τ : Finset ι | τ ∈ K ∧ v ∈ τ}.Finite) :
    {τ : Finset ι | τ ∈ deletion K σ ∧ v ∈ τ}.ncard < {τ : Finset ι | τ ∈ K ∧ v ∈ τ}.ncard := by
  refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
    ⟨fun _ h => ⟨deletion_le h.1, h.2⟩, ?_⟩) hfin
  intro heq
  have hσT : σ ∈ {τ : Finset ι | τ ∈ deletion K σ ∧ v ∈ τ} := by
    rw [heq]
    exact ⟨hσ, hvσ⟩
  exact (mem_deletion.mp hσT.1).2 Finset.Subset.rfl

/-- Domination of `v` by `w ∉ σ` survives deleting the face `σ`. -/
theorem insert_mem_deletion_of_notMem {v w : ι} (hwσ : w ∉ σ)
    (hdom : ∀ τ ∈ K, v ∈ τ → insert w τ ∈ K) :
    ∀ τ ∈ deletion K σ, v ∈ τ → insert w τ ∈ deletion K σ := by
  intro τ hτ hvτ
  obtain ⟨hτK, hστ⟩ := mem_deletion.mp hτ
  exact mem_deletion.mpr ⟨hdom τ hτK hvτ,
    fun hsub => hστ ((Finset.subset_insert_iff_of_notMem hwσ).mp hsub)⟩

omit [DecidableEq ι] in
/-- Deleting a face `σ` containing `v` does not affect a subsequent deletion of `v`. -/
@[simp]
theorem deletion_deletion_singleton_of_mem {v : ι} (hvσ : v ∈ σ) :
    deletion (deletion K σ) {v} = deletion K {v} := by
  apply SetLike.ext
  intro τ
  simp only [mem_deletion, Finset.singleton_subset_iff]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨hτ, hvτ⟩
    exact ⟨⟨hτ, fun hστ => hvτ (hστ hvσ)⟩, hvτ⟩

/-- Deleting the face `insert v σ` from `K`, for `v ∉ σ`, deletes `σ` from the link of `v`. -/
theorem link_deletion_insert {v : ι} (hvσ : v ∉ σ) :
    link (deletion K (insert v σ)) {v} = deletion (link K {v}) σ := by
  refine SetLike.ext fun ρ => ?_
  simp only [mem_link, mem_deletion, Finset.disjoint_singleton_right, Finset.union_singleton,
    Finset.insert_subset_iff, Finset.mem_insert_self, true_and,
    Finset.subset_insert_iff_of_notMem hvσ]
  constructor
  · rintro ⟨⟨hρ, -⟩, hvρ, hρv, hσρ⟩
    exact ⟨⟨hρ, hvρ, hρv⟩, hσρ⟩
  · rintro ⟨⟨hρ, hvρ, hρv⟩, hσρ⟩
    exact ⟨⟨hρ, fun h => hvρ h.1⟩, hvρ, hρv, hσρ⟩

variable {ρ : Finset ι}

private theorem sdiff_eq_empty_or_mem_link_of_mem_closedStar (hρ : ρ ∈ closedStar K σ) :
    ρ \ σ = ∅ ∨ ρ \ σ ∈ link K σ := by
  by_cases h : ρ \ σ = ∅
  · exact Or.inl h
  · exact Or.inr (mem_link_nonempty.mpr ⟨ne_empty_iff_nonempty.mp h,
      sdiff_disjoint, by simpa only [sdiff_union_self_eq_union] using
        (mem_closedStar_nonempty.mp hρ).2⟩)

/-- A closed-star face is characterized by its nonempty part outside the starred face being
a link face. An empty outside part is allowed. -/
theorem mem_closedStar_iff_sdiff (hσ : σ ∈ K) :
    ρ ∈ closedStar K σ ↔ ρ.Nonempty ∧ (ρ \ σ = ∅ ∨ ρ \ σ ∈ link K σ) := by
  constructor
  · intro hρ
    exact ⟨(mem_closedStar_nonempty.mp hρ).1,
      sdiff_eq_empty_or_mem_link_of_mem_closedStar hρ⟩
  · rintro ⟨hne, h | h⟩
    · exact mem_closedStar_nonempty.mpr ⟨hne, by
        rwa [union_eq_right.mpr (sdiff_eq_empty_iff_subset.mp h)]⟩
    · exact mem_closedStar_nonempty.mpr ⟨hne, by
        simpa only [sdiff_union_self_eq_union] using (mem_link_nonempty.mp h).2.2⟩

/-- The intersection of the closed star with the deletion consists of faces whose part in `σ`
is proper and whose nonempty part outside `σ` is in the link. -/
theorem mem_closedStar_inf_deletion_iff_sdiff (hσ : σ ∈ K) :
    ρ ∈ closedStar K σ ⊓ deletion K σ ↔
      ρ.Nonempty ∧ ρ ∩ σ ⊂ σ ∧ (ρ \ σ = ∅ ∨ ρ \ σ ∈ link K σ) := by
  rw [mem_inf, mem_closedStar_iff_sdiff hσ, mem_deletion]
  have hproper : ρ ∩ σ ⊂ σ ↔ ¬ σ ⊆ ρ := by
    simp [ssubset_iff_subset_ne]
  rw [hproper]
  constructor
  · rintro ⟨⟨hne, hlink⟩, -, hnot⟩
    exact ⟨hne, hnot, hlink⟩
  · rintro ⟨hne, hnot, hlink⟩
    have hstar := (mem_closedStar_iff_sdiff hσ).mpr ⟨hne, hlink⟩
    exact ⟨⟨hne, hlink⟩, closedStar_le hstar, hnot⟩

/-- A singleton `{v}` is a face of the link of `σ` exactly when `v ∉ σ` and adding `v` to `σ`
gives a face of `K`. -/
theorem singleton_mem_link_iff {v : ι} :
    ({v} : Finset ι) ∈ link K σ ↔ v ∉ σ ∧ insert v σ ∈ K := by
  rw [mem_link_nonempty, Finset.singleton_union, Finset.disjoint_singleton_left]
  exact ⟨fun h => h.2, fun h => ⟨Finset.singleton_nonempty v, h⟩⟩

/-- Adding one link vertex to `σ` gives exactly the faces of `K` that contain `σ` and have one
more vertex. -/
theorem image_insert_setOf_singleton_mem_link :
    (fun v => insert v σ) '' {v | ({v} : Finset ι) ∈ link K σ} =
      {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = σ.card + 1} := by
  refine Set.ext fun τ => ⟨?_, ?_⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hvσ, hvK⟩ := singleton_mem_link_iff.mp hv
    exact ⟨hvK, Finset.subset_insert v σ, Finset.card_insert_of_notMem hvσ⟩
  · rintro ⟨hτ, hστ, hcard⟩
    obtain ⟨v, hvσ, rfl⟩ := Finset.exists_eq_insert_iff.mpr ⟨hστ, hcard.symm⟩
    exact ⟨v, singleton_mem_link_iff.mpr ⟨hvσ, hτ⟩, rfl⟩

/-- The vertices of the link of `σ` are as many as the faces of `K` that contain `σ` and have
one more vertex. -/
theorem ncard_setOf_singleton_mem_link :
    {v | ({v} : Finset ι) ∈ link K σ}.ncard = {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = σ.card + 1}.ncard := by
  rw [← image_insert_setOf_singleton_mem_link]
  exact (Set.InjOn.ncard_image fun v hv w _ h =>
    (Finset.insert_inj (singleton_mem_link_iff.mp hv).1).mp h).symm

/-- A vertex map commutes with taking the closed star when it separates every starred vertex
from the vertices used by the complex. Vertices outside the starred set may be identified. -/
theorem map_closedStar {κ : Type*} [DecidableEq κ] (f : ι → κ)
    (hf : ∀ x ∈ σ, ∀ y, ({y} : Finset ι) ∈ K → f x = f y → x = y) :
    (closedStar K σ).map f = closedStar (K.map f) (σ.image f) := by
  refine SetLike.ext fun τ => ?_
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hne, hρσ⟩ := mem_closedStar_nonempty.mp hρ
    exact mem_closedStar_nonempty.mpr ⟨hne.image f,
      mem_map_iff.mpr ⟨ρ ∪ σ, hρσ, image_union ρ σ⟩⟩
  · intro hτ
    obtain ⟨hτne, hτσ⟩ := mem_closedStar_nonempty.mp hτ
    obtain ⟨η, hη, hητ⟩ := mem_map_iff.mp hτσ
    have hση : σ ⊆ η := by
      intro x hx
      have hfx : f x ∈ η.image f := hητ.symm ▸
        Finset.mem_union_right τ (Finset.mem_image_of_mem f hx)
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hfx
      exact (hf x hx y (singleton_mem_of_mem hη hy) hyx.symm).symm ▸ hy
    have hτη : τ ⊆ η.image f := by
      rw [hητ]
      exact Finset.subset_union_left
    obtain ⟨ρ, hρη, hρτ⟩ := Finset.subset_image_iff.mp hτη
    have hρne : ρ.Nonempty := Finset.image_nonempty.mp (hρτ.symm ▸ hτne)
    refine mem_map_iff.mpr ⟨ρ, mem_closedStar_nonempty.mpr ⟨hρne, ?_⟩, hρτ⟩
    exact (K.isRelLowerSet_faces hη).2 (Finset.union_subset hρη hση)
      (hρne.mono Finset.subset_union_left)

/-- An injective relabeling commutes with taking the closed star. This specialization is
registered for `simp`; the general separation theorem is used explicitly. -/
@[simp]
theorem map_closedStar_of_injective {κ : Type*} [DecidableEq κ] (f : ι → κ)
    (hf : Function.Injective f) :
    (closedStar K σ).map f = closedStar (K.map f) (σ.image f) :=
  map_closedStar f (fun _ _ _ _ hxy => hf hxy)

omit [DecidableEq ι] in
/-- An injective relabeling commutes with taking the deletion: a face contains the image of `σ`
exactly when its unique preimage face contains `σ`. -/
@[simp]
theorem map_deletion {κ : Type*} [DecidableEq κ] (f : ι → κ) (hf : Function.Injective f) :
    (deletion K σ).map f = deletion (K.map f) (σ.image f) := by
  refine SetLike.ext fun ω => ?_
  constructor
  · intro hω
    obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.mp hω
    obtain ⟨hρK, hσρ⟩ := mem_deletion.mp hρ
    refine mem_deletion.mpr ⟨mem_map_iff.mpr ⟨ρ, hρK, rfl⟩, fun h => hσρ ?_⟩
    exact (image_subset_image_iff hf).mp h
  · intro hω
    obtain ⟨hωK, hσρ⟩ := mem_deletion.mp hω
    obtain ⟨ρ, hρK, rfl⟩ := mem_map_iff.mp hωK
    exact mem_map_iff.mpr ⟨ρ, mem_deletion.mpr ⟨hρK, fun h => hσρ (image_subset_image h)⟩, rfl⟩

/-- Any nonempty finset whose link is nonvoid is a face of `K`. -/
theorem mem_of_link_ne_bot (hσne : σ.Nonempty) (hne : link K σ ≠ ⊥) : σ ∈ K :=
  by_contra fun hσ => hne (link_eq_bot_of_notMem hσne hσ)

/-- A closed star has finitely many faces exactly when its link does, for any finset `σ`. -/
theorem finite_faces_closedStar_iff :
    (closedStar K σ).faces.Finite ↔ (link K σ).faces.Finite := by
  constructor
  · intro hstar
    exact hstar.subset link_le_closedStar
  · intro hlink
    have hfin := (σ.powerset.finite_toSet.prod (hlink.insert ∅)).image
      (fun p : Finset ι × Finset ι => p.1 ∪ p.2)
    apply hfin.subset
    intro ρ hρ
    refine ⟨(ρ ∩ σ, ρ \ σ), ⟨?_, ?_⟩, ?_⟩
    · exact mem_powerset.mpr inter_subset_right
    · exact sdiff_eq_empty_or_mem_link_of_mem_closedStar hρ
    · exact sup_inf_sdiff ρ σ

section IsCone

variable {v : ι}

/-- The closed star of a face is a cone with apex any vertex of that face: adjoining `v ∈ σ` to
a face `ρ` of the closed star leaves the defining union `ρ ∪ σ` unchanged. -/
theorem isCone_closedStar (hσ : σ ∈ K) (hv : v ∈ σ) : IsCone (closedStar K σ) v where
  apex_mem := mem_closedStar_nonempty.mpr ⟨Finset.singleton_nonempty v, by
    rwa [Finset.singleton_union, Finset.insert_eq_self.mpr hv]⟩
  insert_mem ρ hρ := mem_closedStar_nonempty.mpr ⟨Finset.insert_nonempty v ρ, by
      rw [Finset.insert_union, Finset.insert_eq_self.mpr (Finset.mem_union_right _ hv)]
      exact (mem_closedStar_nonempty.mp hρ).2⟩

/-- Deleting a nonempty face that misses the apex of a cone leaves a cone with the same apex.
Note that the deletion of a face *containing* the apex need not be a cone: deleting `{v}` itself
destroys the apex. -/
theorem isCone_deletion (h : IsCone K v) (hσ : σ.Nonempty) (hv : v ∉ σ) :
    IsCone (deletion K σ) v where
  apex_mem := by
    refine mem_deletion.mpr ⟨h.apex_mem, fun hsub => ?_⟩
    rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
    · exact hσ.ne_empty rfl
    · exact hv (Finset.mem_singleton_self v)
  insert_mem ω hω := by
    rw [mem_deletion] at hω ⊢
    exact ⟨h.insert_mem hω.1, fun hsub =>
      hω.2 ((Finset.subset_insert_iff_of_notMem hv).mp hsub)⟩

end IsCone

section IsFullAt

variable {v : ι}

/-- **The closed star of a face in a subcomplex.** If `P ≤ K` is full at a vertex `v` of the
face `σ` of `P`, the closed star of `σ` in `P` is the part of the closed star of `σ` in `K` lying
in `P`.

Fullness cannot be dropped. Let `K` be the edge `{a, b}` with its two vertices, and `P` the two
vertices `{a}` and `{b}` alone. Then `{b}` lies in `P` and in the closed star of `a` in `K`, but
not in the closed star of `a` in `P`, which is just `{a}`. -/
theorem closedStar_eq_inf_of_isFullAt {P : PreAbstractSimplicialComplex ι} (hPK : P ≤ K)
    (hfull : IsFullAt P K v) (hσ : σ ∈ P) (hvσ : v ∈ σ) :
    closedStar P σ = closedStar K σ ⊓ P := by
  refine le_antisymm (le_inf (closedStar_mono hPK) closedStar_le) fun ρ hρ => ?_
  obtain ⟨hρK, hρP⟩ := mem_inf.mp hρ
  exact mem_closedStar.mpr ⟨hρP, hfull.union_mem hσ hvσ hρP (mem_closedStar.mp hρK).2⟩

/-- **The link of a face in a subcomplex.** If `P ≤ K` is full at a vertex `v` of the face `σ` of
`P`, the link of `σ` in `P` is the part of the link of `σ` in `K` lying in `P`. The edge `{a, b}`
and its two vertices show again that fullness is needed: `{b}` lies in the link of `a` in `K`
and in `P`, but the link of `a` in `P` is void. -/
theorem link_eq_inf_of_isFullAt {P : PreAbstractSimplicialComplex ι} (hPK : P ≤ K)
    (hfull : IsFullAt P K v) (hσ : σ ∈ P) (hvσ : v ∈ σ) :
    link P σ = link K σ ⊓ P := by
  refine le_antisymm (le_inf (link_mono hPK) link_le) fun ρ hρ => ?_
  obtain ⟨hρK, hρP⟩ := mem_inf.mp hρ
  obtain ⟨-, hdis, hρσ⟩ := mem_link.mp hρK
  exact mem_link.mpr ⟨hρP, hdis, hfull.union_mem hσ hvσ hρP hρσ⟩

end IsFullAt

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

open PreAbstractSimplicialComplex

/-- Every vertex link of the bottom abstract complex is void: a face `σ ∪ {v}` of the bottom
complex is a singleton, so a nonempty `σ` disjoint from `{v}` cannot occur. -/
@[simp]
theorem link_bot_singleton {ι : Type*} [DecidableEq ι] (v : ι) :
    link (⊥ : AbstractSimplicialComplex ι).toPreAbstractSimplicialComplex {v} = ⊥ := by
  refine bot_unique fun σ hσ => ?_
  obtain ⟨⟨u, hu⟩, hdis, hσv⟩ := mem_link_nonempty.mp hσ
  obtain ⟨w, hw⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hσv
  simp only [Finset.disjoint_singleton_right, Finset.ext_iff, Finset.mem_union,
    Finset.mem_singleton] at hdis hw
  grind

end AbstractSimplicialComplex
