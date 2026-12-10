/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.Basic

import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Clique.Hom
import TauCeti.Combinatorics.SimpleGraph.Coloring.IndepNum
import TauCeti.Combinatorics.SimpleGraph.Maps
import TauCeti.Combinatorics.SimpleGraph.Perfect.Replicate

/-!
# The perfect graph theorem

Lovász's perfect graph theorem (`SimpleGraph.isPerfect_compl_iff`) says that the complement of a
graph `G` is perfect exactly when `G` is perfect.

For a map `f : W → V`, the graph `(Gᶜ.comap f)ᶜ` on `W` joins two distinct vertices `a` and `b`
when `f a = f b` or `f a` and `f b` are adjacent in `G`: it replaces each vertex `v` of `G` by a
clique on the fibre of `v`. Repeated use of the replication lemma shows that this graph is perfect
when `G` is (`SimpleGraph.IsPerfect.compl_comap_compl`).

The proof of the theorem follows Diestel. The subgraph of `Gᶜ` induced on a set `s` is the
complement of the subgraph of `G` induced on `s`, so it suffices to cover a finite perfect graph `G`
by `α(G)` cliques, where `α(G)` is the independence number. Take one copy of each independent set
of `G` with `α(G)` vertices, and replace each vertex `v` by the clique on its copies. The new
graph is perfect, and its colour classes have at most `α(G)` vertices; so it has a clique that
meets every copy, and the image of this clique in `G` is a clique that meets every independent
set of `G` with `α(G)` vertices (`SimpleGraph.IsPerfect.exists_isClique_not_disjoint`). Removing
this clique lowers the independence number, and induction gives the cover.

## Main statements

* `SimpleGraph.IsPerfect.compl_comap_compl`: replacing the vertices of a perfect graph by cliques
  gives a perfect graph.
* `SimpleGraph.IsPerfect.exists_isClique_not_disjoint`: a nonempty finite perfect graph has a clique
  that meets every independent set with as many vertices as the independence number.
* `SimpleGraph.IsPerfect.colorable_compl_indepNum`: the complement of a finite perfect graph can be
  coloured with as many colours as the independence number of the graph.
* `SimpleGraph.isPerfect_compl_iff`: the perfect graph theorem.

## References

* L. Lovász, *Normal hypergraphs and the perfect graph conjecture*, Discrete Math. **2** (1972),
  253–267.
* R. Diestel, *Graph Theory*, sixth edition, Graduate Texts in Mathematics 173, Springer, 2025,
  Section 5.5, Theorem 5.5.4, p. 142.
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V}

/-! ### Replacing the vertices of a graph by cliques -/

section ComplComapCompl

/-- If `f a = f b` for distinct `a` and `b`, then `(Gᶜ.comap f)ᶜ` is obtained by replicating the
vertex `a` of the same graph on the vertices other than `b`; the new vertex is `b`. -/
private def replicateIsoComplComapCompl [DecidableEq W] {f : W → V} {a b : W} (hab : a ≠ b)
    (hf : f a = f b) :
    (Gᶜ.comap (f ∘ Subtype.val : {w // w ≠ b} → V))ᶜ.replicate ⟨a, hab⟩ ≃g (Gᶜ.comap f)ᶜ where
  toEquiv := Equiv.optionSubtypeNe b
  map_rel_iff' {p q} := by
    cases p with
    | none => cases q with
      | none => simp
      | some v =>
        simp only [Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some, compl_comap_compl_adj,
          replicate_adj_none_some, Function.comp_apply, ← hf]
        by_cases h : v = ⟨a, hab⟩
        · subst h
          simp [hab.symm]
        · simp [h, Ne.symm h, v.property.symm]
    | some u => cases q with
      | none =>
        simp only [Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some, compl_comap_compl_adj,
          replicate_adj_some_none, Function.comp_apply, ← hf]
        by_cases h : u = ⟨a, hab⟩
        · subst h
          simp [hab]
        · simp [h, Ne.symm h, u.property, eq_comm, adj_comm]
      | some v =>
        simp only [Equiv.optionSubtypeNe_some, compl_comap_compl_adj, replicate_adj_some_some,
          Function.comp_apply, ne_eq, Subtype.ext_iff]

/-- Replacing the vertices of a perfect graph by cliques along a map from a finite type gives a
perfect graph. -/
private theorem IsPerfect.compl_comap_compl_of_finite [Finite W] (hG : G.IsPerfect) (f : W → V) :
    (Gᶜ.comap f)ᶜ.IsPerfect := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Nat.card W = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    by_cases hf : f.Injective
    · -- the graph is `G.comap f`, a copy of an induced subgraph of `G`
      rw [comap_compl _ hf, compl_compl]
      exact hG.of_isIndContained (Embedding.comap ⟨f, hf⟩ G).isIndContained
    -- two vertices `a ≠ b` with the same image: `b` is a replica of `a`
    obtain ⟨a, b, hfab, hab⟩ : ∃ a b, f a = f b ∧ a ≠ b := by
      simpa [Function.Injective] using hf
    have hcard : Nat.card {w // w ≠ b} < n := by
      have := Nat.card_congr (Equiv.optionSubtypeNe b)
      rw [Finite.card_option] at this
      omega
    exact (replicateIsoComplComapCompl hab hfab).isPerfect_iff.1
      ((ih _ hcard (f ∘ Subtype.val) rfl).replicate _)

/-- Replacing the vertices of a perfect graph by cliques gives a perfect graph: for every map
`f : W → V`, the graph `(Gᶜ.comap f)ᶜ` is perfect. -/
theorem IsPerfect.compl_comap_compl (hG : G.IsPerfect) (f : W → V) :
    (Gᶜ.comap f)ᶜ.IsPerfect := by
  refine isPerfect_def.2 fun s ↦ ?_
  -- the subgraph induced on `s` is the same construction along the restriction of `f`
  have h : (Gᶜ.comap f)ᶜ.induce (s : Set W) = (Gᶜ.comap (f ∘ Subtype.val))ᶜ := by
    ext u v
    simp only [induce_adj, compl_comap_compl_adj, ne_eq, Subtype.ext_iff, Function.comp_apply]
  rw [h]
  exact (hG.compl_comap_compl_of_finite _).chromaticNumber_eq_cliqueNum

end ComplComapCompl

/-! ### The perfect graph theorem -/

/-- A nonempty finite perfect graph has a clique that meets every independent set with as many
vertices as the independence number. -/
theorem IsPerfect.exists_isClique_not_disjoint [Finite V] [Nonempty V] (hG : G.IsPerfect) :
    ∃ K : Finset V, G.IsClique (K : Set V) ∧
      ∀ A : Finset V, G.IsNIndepSet G.indepNum A → ¬Disjoint A K := by
  classical
  have := Fintype.ofFinite V
  -- one copy of each maximum independent set, and the map to `V`
  let I := {A : Finset V // G.IsNIndepSet G.indepNum A}
  let f : (Σ A : I, A.val) → V := fun p ↦ p.2
  let B := (Gᶜ.comap f)ᶜ
  have hα := G.indepNum_pos
  -- the copies give `#I * α` vertices, and colour classes of `B` have at most `α` vertices
  have hI : Fintype.card I ≤ B.cliqueNum := by
    have hcard := (hG.compl_comap_compl f).colorable_cliqueNum.card_le_mul_indepNum
    have hcard' : Fintype.card (Σ A : I, A.val) = Fintype.card I * G.indepNum := by
      simp [Fintype.card_sigma, fun A : I ↦ A.property.card_eq]
    -- an independent set of `B` is a clique of `Gᶜ.comap f`, which maps to a clique of `Gᶜ`
    have hBα : B.indepNum ≤ G.indepNum := by
      rw [indepNum_compl]
      exact (Hom.comap f Gᶜ).cliqueNum_le.trans_eq cliqueNum_compl
    rw [hcard'] at hcard
    exact Nat.le_of_mul_le_mul_right (hcard.trans (Nat.mul_le_mul_left _ hBα)) hα
  obtain ⟨Q, hQ⟩ := B.exists_isNClique_cliqueNum
  -- each copy is independent in `B`, so `Q` meets it at most once, hence exactly once
  have hinj : ∀ p ∈ Q, ∀ q ∈ Q, p.1 = q.1 → p = q := by
    rintro ⟨A, x⟩ hp ⟨A', y⟩ hq (rfl : A = A')
    by_contra hxy
    obtain ⟨-, h | h⟩ := (compl_comap_compl_adj G).1 (hQ.isClique hp hq hxy)
    · obtain rfl : x = y := Subtype.ext h
      exact hxy rfl
    · exact A.property.isIndepSet x.property y.property h.ne h
  have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := Q) (t := Finset.univ)
    (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) (fun p q hp hq ↦ hinj p hp q hq)
    (by rw [Finset.card_univ, hQ.card_eq]; exact hI)
  refine ⟨Q.image f, ?_, fun A hA ↦ Finset.not_disjoint_iff.2 ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    exact ((compl_comap_compl_adj G).1
      (hQ.isClique hp hq (ne_of_apply_ne f hpq))).2.resolve_left hpq
  · obtain ⟨p, hp, hpA⟩ := hsurj ⟨A, hA⟩ (Finset.mem_univ _)
    obtain ⟨⟨A', hA'⟩, x⟩ := p
    obtain rfl : A = A' := Subtype.mk.inj hpA
    exact ⟨x, x.property, Finset.mem_image_of_mem f hp⟩

/-- A finite perfect graph with independence number at most `n` is covered by `n` cliques. -/
private theorem IsPerfect.colorable_compl_of_indepNum_le [Finite V] (hG : G.IsPerfect) {n : ℕ}
    (hn : G.indepNum ≤ n) : Gᶜ.Colorable n := by
  induction n generalizing V with
  | zero =>
    cases isEmpty_or_nonempty V
    · exact .of_isEmpty 0
    · exact absurd hn (Nat.not_le_of_gt G.indepNum_pos)
  | succ n ih =>
    cases isEmpty_or_nonempty V
    · exact .of_isEmpty _
    obtain ⟨K, hK, hKA⟩ := hG.exists_isClique_not_disjoint
    -- an independent set avoiding `K` has fewer than `α(G)` vertices
    have hα : (G.induce (K : Set V)ᶜ).indepNum ≤ n := by
      obtain ⟨A, hA⟩ := (G.induce (K : Set V)ᶜ).exists_isNIndepSet_indepNum
      rw [← isNClique_compl, ← induce_compl, isNClique_induce_iff, isNClique_compl] at hA
      have hdisj : Disjoint (A.map (.subtype _)) K := Finset.disjoint_left.2 fun x hx ↦ by
        obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
        exact y.property
      have hle := hA.isIndepSet.card_le_indepNum
      rw [hA.card_eq] at hle
      have hne : (G.induce (K : Set V)ᶜ).indepNum ≠ G.indepNum := fun h ↦
        hKA _ (by rwa [h] at hA) hdisj
      omega
    have h := ih (hG.induce _) hα
    rw [← induce_compl] at h
    exact ((isIndepSet_compl G).2 hK).colorable_add_one h

/-- The complement of a finite perfect graph can be coloured with as many colours as the
independence number of the graph: a finite perfect graph is covered by `α(G)` cliques. -/
theorem IsPerfect.colorable_compl_indepNum [Finite V] (hG : G.IsPerfect) :
    Gᶜ.Colorable G.indepNum :=
  hG.colorable_compl_of_indepNum_le le_rfl

/-- The complement of a perfect graph is perfect. -/
theorem IsPerfect.compl (hG : G.IsPerfect) : Gᶜ.IsPerfect := by
  refine isPerfect_iff_forall_colorable.2 fun s ↦ ?_
  rw [induce_compl, cliqueNum_compl]
  exact (hG.induce _).colorable_compl_indepNum

/-- *Lovász's perfect graph theorem*: the complement of a graph is perfect exactly when the graph
is perfect. -/
@[simp]
theorem isPerfect_compl_iff : Gᶜ.IsPerfect ↔ G.IsPerfect :=
  ⟨fun h ↦ by simpa using h.compl, IsPerfect.compl⟩

end SimpleGraph
