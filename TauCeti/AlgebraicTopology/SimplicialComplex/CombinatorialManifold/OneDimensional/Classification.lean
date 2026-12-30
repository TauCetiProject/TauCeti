/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.OneDimensional
public import TauCeti.AlgebraicTopology.SimplicialComplex.Graph
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.ReplaceByEdge

/-!
# Finite connected combinatorial one-manifolds

A finite connected combinatorial `1`-manifold is a cycle or a path. In the language of stellar
moves, it is a combinatorial `1`-sphere or a combinatorial `1`-ball. Connectedness is expressed by
the edge graph `PreAbstractSimplicialComplex.edgeGraph`: any two vertices of the complex are joined
by a walk along its edges.

The proof removes vertices one at a time. If a vertex `v` has two neighbours `a` and `b` that do not
span an edge, then the complex is the stellar subdivision, at the new edge `{a, b}`, of the complex
obtained by replacing the path from `a` through `v` to `b` by that edge
(`PreAbstractSimplicialComplex.stellarSubdivision_replaceByEdge`). When this is no longer possible,
the complex is the boundary of a triangle or a single edge.

## Main results

* `IsCombinatorialManifold.isCombinatorialSphere_or_isCombinatorialBall`, in the namespace
  `PreAbstractSimplicialComplex`: a nonvoid finite connected combinatorial `1`-manifold is a
  combinatorial `1`-sphere or a combinatorial `1`-ball.
-/

public section

open Finset

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {v a b : ι}

namespace IsCombinatorialManifold

/-- If the neighbours of a vertex `v` of a combinatorial `1`-manifold are `a` and `b`, then the
faces through `v` are `{v}`, `{v, a}` and `{v, b}`. -/
private theorem mem_iff_of_mem (hK : IsCombinatorialManifold K 1)
    (hN : ∀ w, w ≠ v ∧ ({v, w} : Finset ι) ∈ K ↔ w = a ∨ w = b) {σ : Finset ι} (hσ : v ∈ σ) :
    σ ∈ K ↔ σ = {v} ∨ σ = {v, a} ∨ σ = {v, b} := by
  have hva := ((hN a).mpr (.inl rfl)).2
  have hvb := ((hN b).mpr (.inr rfl)).2
  have hvK : ({v} : Finset ι) ∈ K := singleton_mem_of_mem hva (by simp)
  refine ⟨fun h => ?_, by rintro (rfl | rfl | rfl) <;> assumption⟩
  have : Nonempty ι := ⟨v⟩
  obtain ⟨w, hw⟩ := card_le_one_iff_subset_singleton.mp
    (show (σ.erase v).card ≤ 1 by rw [card_erase_of_mem hσ]; have := hK.isPure.card_le h; omega)
  rcases subset_singleton_iff.mp hw with hw | hw
  · exact .inl (by rw [← insert_erase hσ, hw, insert_empty_eq])
  · have hσw : σ = {v, w} := by rw [← insert_erase hσ, hw]
    rcases (hN w).mp ⟨ne_of_mem_erase (hw ▸ mem_singleton_self w), hσw ▸ h⟩ with rfl | rfl
    exacts [.inr (.inl hσw), .inr (.inr hσw)]

/-- A connected combinatorial `1`-manifold with a vertex `v` whose two neighbours `a` and `b` are
joined by an edge is the boundary of a triangle. -/
private theorem isCombinatorialSphere_of_pair_mem (hK : IsCombinatorialManifold K 1)
    (hconn : ∀ ⦃x y : ι⦄, ({x} : Finset ι) ∈ K → ({y} : Finset ι) ∈ K →
      K.edgeGraph.Reachable x y) (hab : a ≠ b)
    (hN : ∀ w, w ≠ v ∧ ({v, w} : Finset ι) ∈ K ↔ w = a ∨ w = b)
    (hKab : ({a, b} : Finset ι) ∈ K) : IsCombinatorialSphere K 1 := by
  obtain ⟨hav, hva⟩ := (hN a).mpr (.inl rfl)
  obtain ⟨hbv, hvb⟩ := (hN b).mpr (.inr rfl)
  -- Two known neighbours of a vertex are all its neighbours.
  have htwo : ∀ {x y z : ι}, y ≠ x → z ≠ x → y ≠ z → ({x, y} : Finset ι) ∈ K →
      ({x, z} : Finset ι) ∈ K → ∀ w, w ≠ x → ({x, w} : Finset ι) ∈ K → w = y ∨ w = z := by
    intro x y z hyx hzx hyz hxy hxz w hwx hxw
    have hx : ({x} : Finset ι) ∈ K := singleton_mem_of_mem hxy (by simp)
    have hval := (isCombinatorialManifold_one_iff.mp hK).2 hx
    have heq := Set.eq_of_subset_of_ncard_le (s := {y, z})
      (t := {w | w ≠ x ∧ ({x, w} : Finset ι) ∈ K})
      (Set.pair_subset ⟨hyx, hxy⟩ ⟨hzx, hxz⟩) (by rw [Set.ncard_pair hyz]; omega)
      (Set.finite_of_ncard_ne_zero (by omega))
    exact (Set.ext_iff.mp heq w).mpr ⟨hwx, hxw⟩
  -- So all neighbours of `v`, `a`, `b` are among these vertices.
  have hsub {σ : Finset ι} (hσ : σ ∈ K) : σ ⊆ {v, a, b} := by
    refine subset_of_forall_neighbor hconn (insert_nonempty _ _) ?_ ?_ hσ
    · simpa using ⟨singleton_mem_of_mem hva (by simp), singleton_mem_of_mem hva (by simp),
        singleton_mem_of_mem hvb (by simp)⟩
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    refine ⟨fun w hw hvw => .inr ((hN w).mp ⟨hw, hvw⟩), fun w hw haw => ?_, fun w hw hbw => ?_⟩
    · have := htwo hav.symm hab.symm hbv.symm (by rwa [pair_comm]) hKab w hw haw
      tauto
    · have := htwo hbv.symm hab hav.symm (by rwa [pair_comm]) (by rwa [pair_comm]) w hw hbw
      tauto
  have hc : ({v, a, b} : Finset ι).card = 3 := card_eq_three.mpr
    ⟨v, a, b, hav.symm, hbv.symm, hab, rfl⟩
  suffices hKeq : K = simplexBoundary {v, a, b} from hKeq ▸ isCombinatorialSphere_simplexBoundary hc
  refine SetLike.ext fun σ => mem_simplexBoundary.trans ?_ |>.symm
  refine ⟨fun ⟨hσne, hσ⟩ => ?_, fun hσ => ⟨(K.isRelLowerSet_faces hσ).1,
    (hsub hσ).ssubset_of_ne fun h => ?_⟩⟩
  · obtain ⟨x, hx, hxσ⟩ := exists_of_ssubset hσ
    have hsub' : σ ⊆ {a, b} ∨ σ ⊆ {v, b} ∨ σ ⊆ {v, a} := by
      have := hσ.subset
      grind
    rcases hsub' with h | h | h
    exacts [(K.isRelLowerSet_faces hKab).2 h hσne, (K.isRelLowerSet_faces hvb).2 h hσne,
      (K.isRelLowerSet_faces hva).2 h hσne]
  · have := hK.isPure.card_le hσ
    rw [h] at this
    omega

/-- A nonvoid connected combinatorial `1`-manifold in which every vertex has only one neighbour is a
single edge. -/
private theorem isCombinatorialBall_of_ncard_ne_two (hK : IsCombinatorialManifold K 1) (hne : K ≠ ⊥)
    (hconn : ∀ ⦃x y : ι⦄, ({x} : Finset ι) ∈ K → ({y} : Finset ι) ∈ K →
      K.edgeGraph.Reachable x y)
    (h2 : ∀ v, ({v} : Finset ι) ∈ K → {w | w ≠ v ∧ ({v, w} : Finset ι) ∈ K}.ncard ≠ 2) :
    IsCombinatorialBall K 1 := by
  have hone : ∀ {x : ι}, ({x} : Finset ι) ∈ K →
      ∃ y, ∀ w, w ≠ x ∧ ({x, w} : Finset ι) ∈ K ↔ w = y := fun {x} hx =>
    (Set.ncard_eq_one.mp (((isCombinatorialManifold_one_iff.mp hK).2 hx).resolve_right
      (h2 x hx))).imp fun _ h => Set.ext_iff.mp h
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∈ K := by
    by_contra! h
    exact hne (eq_bot_iff.mpr fun σ hσ => (h σ hσ).elim)
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
  have hvK := singleton_mem_of_mem hσ hv
  obtain ⟨a, ha⟩ := hone hvK
  obtain ⟨hav, hva⟩ := (ha a).mpr rfl
  have haK : ({a} : Finset ι) ∈ K := singleton_mem_of_mem hva (by simp)
  obtain ⟨b, hb⟩ := hone haK
  obtain rfl : v = b := (hb v).mp ⟨hav.symm, by rwa [pair_comm]⟩
  have hsub {σ : Finset ι} (hσ : σ ∈ K) : σ ⊆ {v, a} := by
    refine subset_of_forall_neighbor hconn (insert_nonempty _ _) (by simpa using ⟨hvK, haK⟩) ?_ hσ
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨fun w hw hvw => .inr ((ha w).mp ⟨hw, hvw⟩), fun w hw haw => .inl ((hb w).mp ⟨hw, haw⟩)⟩
  have hKeq : K = simplex {v, a} := SetLike.ext fun σ => mem_simplex.trans
    ⟨fun ⟨hσne, hσ⟩ => (K.isRelLowerSet_faces hva).2 hσ hσne,
      fun hσ => ⟨(K.isRelLowerSet_faces hσ).1, hsub hσ⟩⟩ |>.symm
  exact hKeq ▸ isCombinatorialBall_simplex (card_pair hav.symm)

/-- **Finite connected combinatorial one-manifolds.** A nonvoid finite combinatorial `1`-manifold,
any two vertices of which are joined by a walk along edges, is a combinatorial `1`-sphere, that is a
subdivided circle, or a combinatorial `1`-ball, that is a subdivided arc. -/
theorem isCombinatorialSphere_or_isCombinatorialBall
    (hK : IsCombinatorialManifold K 1) (hfin : K.faces.Finite) (hne : K ≠ ⊥)
    (hconn : ∀ ⦃x y : ι⦄, ({x} : Finset ι) ∈ K → ({y} : Finset ι) ∈ K →
      K.edgeGraph.Reachable x y) :
    IsCombinatorialSphere K 1 ∨ IsCombinatorialBall K 1 := by
  -- Induct on the number of vertices.
  induction hn : {x : ι | ({x} : Finset ι) ∈ K}.ncard using Nat.strong_induction_on
    generalizing K with
  | ind n ih =>
  by_cases h2 : ∀ v, ({v} : Finset ι) ∈ K → {w | w ≠ v ∧ ({v, w} : Finset ι) ∈ K}.ncard ≠ 2
  · exact .inr (hK.isCombinatorialBall_of_ncard_ne_two hne hconn h2)
  push Not at h2
  obtain ⟨v, hvK, h2⟩ := h2
  obtain ⟨a, b, hab, hN⟩ := Set.ncard_eq_two.mp h2
  replace hN : ∀ w, w ≠ v ∧ ({v, w} : Finset ι) ∈ K ↔ w = a ∨ w = b := Set.ext_iff.mp hN
  by_cases hKab : ({a, b} : Finset ι) ∈ K
  · exact .inl (hK.isCombinatorialSphere_of_pair_mem hconn hab hN hKab)
  -- Otherwise `K` subdivides the complex with `v` replaced by an edge.
  obtain ⟨hav, hva⟩ := (hN a).mpr (.inl rfl)
  obtain ⟨hbv, hvb⟩ := (hN b).mpr (.inr rfl)
  have hsub := stellarSubdivision_replaceByEdge (fun _ hσ => hK.mem_iff_of_mem hN hσ) hKab
  have hvL := singleton_notMem_replaceByEdge (K := K) hav hbv
  have habL : ({a, b} : Finset ι) ∈ replaceByEdge K v a b :=
    mem_replaceByEdge.mpr (.inr ⟨insert_nonempty a {b}, Subset.rfl⟩)
  have hLK : ∀ {x : ι}, ({x} : Finset ι) ∈ replaceByEdge K v a b →
      ({x} : Finset ι) ∈ K ∧ x ≠ v := by
    intro x hx
    refine ⟨?_, fun h => hvL (h ▸ hx)⟩
    rcases mem_replaceByEdge.mp hx with h | ⟨-, h⟩
    · exact h.1
    · rcases mem_insert.mp (singleton_subset_iff.mp h) with rfl | h
      exacts [singleton_mem_of_mem hva (by simp),
        mem_singleton.mp h ▸ singleton_mem_of_mem hvb (by simp)]
  have hlt : {x : ι | ({x} : Finset ι) ∈ replaceByEdge K v a b}.ncard < n :=
    hn ▸ Set.ncard_lt_ncard ⟨fun x hx => (hLK hx).1, fun h => hvL (h hvK)⟩
      (hfin.preimage singleton_injective.injOn)
  have hL := ih _ hlt ((isCombinatorialManifold_stellarSubdivision_iff
    (insert_nonempty a {b}) hvL).mp (hsub.symm ▸ hK)) (finite_faces_replaceByEdge hfin)
    (fun h => by simp [h] at habL)
    (fun x y hx hy => reachable_replaceByEdge
      (fun w hw => (hN w).mp (by simpa [edgeGraph_adj, ne_comm] using hw))
      (hLK hx).2 (hLK hy).2 (hconn (hLK hx).1 (hLK hy).1)) rfl
  rw [← hsub]
  exact hL.imp (·.stellarSubdivision habL hvL) (·.stellarSubdivision habL hvL)

end IsCombinatorialManifold

end PreAbstractSimplicialComplex
