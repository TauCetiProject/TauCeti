/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Delete
public import TauCeti.Combinatorics.SimpleGraph.BalancedSeparator.Haven
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Combinatorics.SimpleGraph.BalancedSeparator.Basic

/-!
# Balanced vertex separators in multigraphs

Give the vertices of a finite multigraph `G` nonnegative weights with total `W`. A set `X` of
vertices is a balanced vertex separator when every component of `G - X` has weight at most `W / 2`.
This file transfers the theorem of Alon, Seymour and Thomas on graphs without a complete minor from
simple graphs to multigraphs. Loops and parallel edges play no role, since the components of `G - X`
depend only on which vertices are adjacent.

## Main definitions

* `Graph.totalWeight`: the total weight of the vertices of a multigraph.
* `Graph.FlapsWeighAtMost`: every component of `G - X` has weight at most a given number.

## Main results

* `Graph.flapsWeighAtMost_iff`: the components of `G - X` have weight at most `a` if and only if the
  flaps of `X` in the simple graph underlying `G` do.
* `Graph.FlapsWeighAtMost.superset`: for nonnegative weights on a finite vertex set, the condition
  persists when the deleted set grows.
* `Graph.flapsWeighAtMost_iff_exists_separation`: for nonnegative weights with total `W` and a set
  `X` of vertices, every component of `G - X` has weight at most `2 * W / 3` if and only if
  `X = A ∩ B` for sets `A` and `B` of vertices that cover all vertices, have no edge between `A \ B`
  and `B \ A`, and leave weight at most `2 * W / 3` in each of these differences.
* `Graph.exists_balanced_vertex_separator`: a multigraph on `n` vertices without a complete minor
  on `h` vertices has a balanced vertex separator of at most `h ^ (3 / 2) * n ^ (1 / 2)` vertices.
* `Graph.exists_separation_finsum_le`: such a multigraph is covered by two sets `A` and `B` of
  vertices with at most `h ^ (3 / 2) * n ^ (1 / 2)` common vertices, with no edge between `A \ B`
  and `B \ A`, and with weight at most `2 * W / 3` in each of these differences.

## References

* N. Alon, P. Seymour and R. Thomas, *A separator theorem for nonplanar graphs*,
  J. Amer. Math. Soc. 3 (1990), 801-808, <https://doi.org/10.1090/S0894-0347-1990-1065053-0>,
  Theorem 1.2 and Proposition 1.3.
-/

public section

open Set

namespace Graph

variable {V E : Type*} {G : Graph V E} {w : V → ℝ} {X Y : Set V} {a b : ℝ}

/-- The total weight of the vertices of `G`. -/
noncomputable def totalWeight (G : Graph V E) (w : V → ℝ) : ℝ := ∑ᶠ v ∈ V(G), w v

/-- The defining formula of the total weight. -/
theorem totalWeight_def (G : Graph V E) (w : V → ℝ) : G.totalWeight w = ∑ᶠ v ∈ V(G), w v := (rfl)

/-- The total weight as a sum over the type of vertices. -/
theorem totalWeight_eq_finsum_coe (G : Graph V E) (w : V → ℝ) :
    G.totalWeight w = ∑ᶠ v : V(G), w v :=
  (finsum_set_coe_eq_finsum_mem _).symm

/-- The total weight is nonnegative when the weight of every vertex of `G` is. -/
theorem totalWeight_nonneg (hw : ∀ v ∈ V(G), 0 ≤ w v) : 0 ≤ G.totalWeight w :=
  finsum_nonneg fun v ↦ finsum_nonneg (hw v)

/-- Every component of `G - X` has weight at most `a`. The components are those of the simple graph
underlying `G - X`. -/
def FlapsWeighAtMost (G : Graph V E) (w : V → ℝ) (X : Set V) (a : ℝ) : Prop :=
  ∀ C : (G.deleteVerts X).toSimpleGraph.ConnectedComponent, ∑ᶠ v ∈ C.supp, w v ≤ a

/-- The defining description of `FlapsWeighAtMost` by the components of the simple graph underlying
`G - X`. -/
theorem flapsWeighAtMost_def : G.FlapsWeighAtMost w X a ↔
    ∀ C : (G.deleteVerts X).toSimpleGraph.ConnectedComponent, ∑ᶠ v ∈ C.supp, w v ≤ a :=
  .rfl

/-- The components of `G - X` have weight at most `a` if and only if the flaps of `X` in the simple
graph underlying `G` do. -/
theorem flapsWeighAtMost_iff : G.FlapsWeighAtMost w X a ↔
    ∀ C : Set V(G), G.toSimpleGraph.IsFlap (Subtype.val ⁻¹' X) C → ∑ᶠ v ∈ C, w v ≤ a := by
  let e : (G.deleteVerts X).toSimpleGraph ≃g G.toSimpleGraph.induce (Subtype.val ⁻¹' X)ᶜ :=
    G.toSimpleGraphDeleteVertsIso X
  have he (C : (G.deleteVerts X).toSimpleGraph.ConnectedComponent) :
      ∑ᶠ v ∈ Subtype.val '' (e.connectedComponentEquiv C).supp, w v = ∑ᶠ v ∈ C.supp, w v := by
    rw [finsum_mem_image Subtype.val_injective.injOn, ← finsum_set_coe_eq_finsum_mem,
      ← finsum_set_coe_eq_finsum_mem, ← finsum_comp_equiv (C.isoEquivSupp e)]
    exact finsum_congr fun v ↦ congrArg w (G.coe_toSimpleGraphDeleteVertsIso_apply X v)
  simp only [SimpleGraph.isFlap_iff_exists_connectedComponent, forall_exists_index,
    forall_apply_eq_imp_iff, e.connectedComponentEquiv.surjective.forall, he, FlapsWeighAtMost]

/-- The bound on the weights of the components can be increased. -/
theorem FlapsWeighAtMost.mono (h : G.FlapsWeighAtMost w X a) (hab : a ≤ b) :
    G.FlapsWeighAtMost w X b :=
  fun C ↦ (h C).trans hab

/-- For nonnegative weights on a finite vertex set, deleting more vertices does not increase the
greatest weight of a component. -/
theorem FlapsWeighAtMost.superset [Finite V(G)] (h : G.FlapsWeighAtMost w X a)
    (hw : ∀ v ∈ V(G), 0 ≤ w v) (hXY : X ⊆ Y) : G.FlapsWeighAtMost w Y a := by
  rw [flapsWeighAtMost_iff] at h ⊢
  intro C hC
  obtain ⟨D, hD, hCD⟩ := hC.exists_superset (preimage_mono hXY)
  exact (TauCeti.finsum_mem_le_finsum_mem_of_subset hCD (toFinite _)
    fun v _ ↦ hw v v.property).trans (h D hD)

/-- Deleting all vertices leaves no component. -/
@[simp]
theorem flapsWeighAtMost_vertexSet : G.FlapsWeighAtMost w V(G) a := by
  simp [flapsWeighAtMost_iff]

/-- For nonnegative weights on a finite vertex set and a set `X` of vertices of `G`, every component
of `G - X` has at most two thirds of the total weight if and only if `X = A ∩ B` for sets `A` and
`B` of vertices that cover all vertices, have no edge between `A \ B` and `B \ A`, and leave at most
two thirds of the total weight in each of these differences. -/
theorem flapsWeighAtMost_iff_exists_separation [Finite V(G)] (hw : ∀ v ∈ V(G), 0 ≤ w v)
    (hX : X ⊆ V(G)) : G.FlapsWeighAtMost w X (2 * G.totalWeight w / 3) ↔
      ∃ A B : Set V, A ∪ B = V(G) ∧ A ∩ B = X ∧ (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬G.Adj a b) ∧
        ∑ᶠ v ∈ A \ B, w v ≤ 2 * G.totalWeight w / 3 ∧
        ∑ᶠ v ∈ B \ A, w v ≤ 2 * G.totalWeight w / 3 := by
  have hinj : Function.Injective (Subtype.val : V(G) → V) := Subtype.val_injective
  obtain ⟨X, rfl⟩ : ∃ X' : Set V(G), Subtype.val '' X' = X :=
    ⟨Subtype.val ⁻¹' X, by simpa using hX⟩
  have hadj (A B : Set V(G)) : (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬G.toSimpleGraph.Adj a b) ↔
      ∀ a ∈ Subtype.val '' (A \ B), ∀ b ∈ Subtype.val '' (B \ A), ¬G.Adj a b := by
    simp only [forall_mem_image, toSimpleGraph_adj]
    exact forall₂_congr fun a ha ↦ forall₂_congr fun b hb ↦
      not_congr (and_iff_right fun h ↦ ha.2 (h ▸ hb.1))
  have hcover (A B : Set V(G)) :
      A ∪ B = univ ↔ (Subtype.val '' A ∪ Subtype.val '' B : Set V) = V(G) := by
    rw [← image_union, ← hinj.image_injective.eq_iff, image_univ, Subtype.range_coe]
  rw [flapsWeighAtMost_iff, preimage_image_eq _ hinj, totalWeight_eq_finsum_coe,
    SimpleGraph.forall_isFlap_finsum_le_iff_exists_separation (w := fun v : V(G) ↦ w v)
      fun v ↦ hw v v.property]
  simp only [hadj, hcover, ← hinj.image_injective.eq_iff (b := X), image_inter hinj,
    ← finsum_mem_image (f := w) hinj.injOn, image_sdiff hinj]
  constructor
  · rintro ⟨A, B, h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨A, B, hAB, h⟩
    refine ⟨Subtype.val ⁻¹' A, Subtype.val ⁻¹' B, ?_⟩
    have hA : A ⊆ V(G) := hAB ▸ subset_union_left
    have hB : B ⊆ V(G) := hAB ▸ subset_union_right
    rw [Subtype.image_preimage_coe, Subtype.image_preimage_coe, inter_eq_right.mpr hA,
      inter_eq_right.mpr hB]
    exact ⟨hAB, h⟩

/-- **The separator theorem of Alon, Seymour and Thomas** for multigraphs. Let `G` be a multigraph
on `n` vertices whose underlying simple graph has no covey of `h` members, that is, no complete
minor on `h` vertices. For every nonnegative weight on the vertices, at most
`h ^ (3 / 2) * n ^ (1 / 2)` vertices can be deleted so that every component of the remaining graph
contains at most half of the total weight. -/
theorem exists_balanced_vertex_separator (hV : V(G).Finite) {h : ℕ}
    (hG : ¬∃ 𝒞, G.toSimpleGraph.IsCovey 𝒞 ∧ 𝒞.card = h) (hw : ∀ v ∈ V(G), 0 ≤ w v) :
    ∃ X ⊆ V(G), (X.ncard : ℝ) ≤ (h : ℝ) ^ (3 / 2 : ℝ) * √V(G).ncard ∧
      G.FlapsWeighAtMost w X (G.totalWeight w / 2) := by
  have := hV.to_subtype
  obtain ⟨X, hcard, hX⟩ := SimpleGraph.exists_forall_isFlap_finsum_le_half (G := G.toSimpleGraph) hG
    (w := fun v : V(G) ↦ w v) fun v ↦ hw v v.property
  refine ⟨Subtype.val '' X, Subtype.coe_image_subset _ _, ?_, ?_⟩
  · rwa [ncard_image_of_injective _ Subtype.val_injective]
  · rwa [flapsWeighAtMost_iff, preimage_image_eq _ Subtype.val_injective,
      totalWeight_eq_finsum_coe]

/-- **The separator theorem of Alon, Seymour and Thomas** for separations of multigraphs. Let `G` be
a multigraph on `n` vertices whose underlying simple graph has no covey of `h` members, that is, no
complete minor on `h` vertices. For every nonnegative weight on the vertices, the vertices are
covered by two sets `A` and `B` with at most `h ^ (3 / 2) * n ^ (1 / 2)` common vertices, with no
edge between `A \ B` and `B \ A`, and with at most two thirds of the total weight in each of these
differences. -/
theorem exists_separation_finsum_le (hV : V(G).Finite) {h : ℕ}
    (hG : ¬∃ 𝒞, G.toSimpleGraph.IsCovey 𝒞 ∧ 𝒞.card = h) (hw : ∀ v ∈ V(G), 0 ≤ w v) :
    ∃ A B : Set V, A ∪ B = V(G) ∧ ((A ∩ B).ncard : ℝ) ≤ (h : ℝ) ^ (3 / 2 : ℝ) * √V(G).ncard ∧
      (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬G.Adj a b) ∧
      ∑ᶠ v ∈ A \ B, w v ≤ 2 * G.totalWeight w / 3 ∧
      ∑ᶠ v ∈ B \ A, w v ≤ 2 * G.totalWeight w / 3 := by
  have := hV.to_subtype
  obtain ⟨X, hXV, hcard, hX⟩ := exists_balanced_vertex_separator hV hG hw
  obtain ⟨A, B, hAB, rfl, h⟩ := (flapsWeighAtMost_iff_exists_separation hw hXV).mp
    (hX.mono (by linarith [totalWeight_nonneg hw]))
  exact ⟨A, B, hAB, hcard, h⟩

end Graph
