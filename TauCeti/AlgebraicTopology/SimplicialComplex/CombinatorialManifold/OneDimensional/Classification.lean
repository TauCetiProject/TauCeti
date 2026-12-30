/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.OneDimensional
public import TauCeti.AlgebraicTopology.SimplicialComplex.Graph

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

## Main definitions

* `PreAbstractSimplicialComplex.replaceByEdge`: delete a vertex `v` and insert an edge `{a, b}`.

## Main results

* `IsCombinatorialManifold.isCombinatorialSphere_or_isCombinatorialBall`, in the namespace
  `PreAbstractSimplicialComplex`: a nonvoid finite connected combinatorial `1`-manifold is a
  combinatorial `1`-sphere or a combinatorial `1`-ball.
-/

public section

open Finset

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {v a b : ι}

/-! ### Replacing a vertex by an edge -/

/-- The complex obtained from `K` by deleting the vertex `v` and inserting the edge `{a, b}` with
its endpoints. -/
def replaceByEdge (K : PreAbstractSimplicialComplex ι) (v a b : ι) :
    PreAbstractSimplicialComplex ι :=
  deletion K {v} ⊔ simplex {a, b}

/-- The faces of `replaceByEdge K v a b` are the faces of `K` that avoid `v`, and the nonempty
subsets of `{a, b}`. -/
theorem mem_replaceByEdge {σ : Finset ι} :
    σ ∈ replaceByEdge K v a b ↔ σ ∈ K ∧ v ∉ σ ∨ σ.Nonempty ∧ σ ⊆ {a, b} := by
  have hsup : σ ∈ replaceByEdge K v a b ↔ σ ∈ deletion K {v} ∨ σ ∈ simplex {a, b} :=
    Set.mem_union ..
  rw [hsup, mem_deletion, singleton_subset_iff, mem_simplex]

/-- The replaced vertex does not belong to `replaceByEdge K v a b`. -/
theorem singleton_notMem_replaceByEdge (ha : a ≠ v) (hb : b ≠ v) :
    ({v} : Finset ι) ∉ replaceByEdge K v a b := by
  simp [mem_replaceByEdge, ha.symm, hb.symm]

/-- Replacing a vertex by an edge preserves finiteness. -/
theorem finite_faces_replaceByEdge (hK : K.faces.Finite) :
    (replaceByEdge K v a b).faces.Finite := by
  refine (hK.union (finite_faces_simplex {a, b})).subset fun σ hσ => ?_
  exact (mem_replaceByEdge.mp hσ).imp And.left mem_simplex.mpr

/-- **Undoing a subdivision of an edge.** If the only faces of `K` through `v` are `{v}`, `{v, a}`
and `{v, b}`, and `{a, b}` is not a face, then `K` is recovered from `replaceByEdge K v a b` by
starring the edge `{a, b}` at `v`. -/
theorem stellarSubdivision_replaceByEdge
    (hv : ∀ σ : Finset ι, v ∈ σ → (σ ∈ K ↔ σ = {v} ∨ σ = {v, a} ∨ σ = {v, b}))
    (hKab : ({a, b} : Finset ι) ∉ K) :
    stellarSubdivision (replaceByEdge K v a b) {a, b} v = K := by
  have haK : ({a} : Finset ι) ∈ K :=
    singleton_mem_of_mem ((hv {v, a} (by simp)).mpr (by simp)) (by simp)
  have hbK : ({b} : Finset ι) ∈ K :=
    singleton_mem_of_mem ((hv {v, b} (by simp)).mpr (by simp)) (by simp)
  -- The three vertices are different, because `{a, b}` is not a face.
  have hab : a ≠ b := by
    rintro rfl
    exact hKab (by simpa using haK)
  have hav : a ≠ v := by
    rintro rfl
    exact hKab ((hv _ (by simp)).mpr (by simp))
  have hbv : b ≠ v := by
    rintro rfl
    exact hKab ((hv _ (by simp)).mpr (by simp [pair_comm]))
  refine SetLike.ext fun σ => ?_
  by_cases hvσ : v ∈ σ
  · obtain ⟨ρ, hvρ, rfl⟩ : ∃ ρ, v ∉ ρ ∧ insert v ρ = σ :=
      ⟨σ.erase v, notMem_erase v σ, insert_erase hvσ⟩
    rw [insert_mem_stellarSubdivision_iff hvρ, hv _ hvσ, mem_replaceByEdge]
    have hins {τ : Finset ι} (hτ : v ∉ τ) : insert v ρ = insert v τ ↔ ρ = τ :=
      ⟨fun h => by rw [← erase_insert hvρ, h, erase_insert hτ], fun h => h ▸ rfl⟩
    rw [← insert_empty_eq v, hins (notMem_empty v), hins (by simpa using hav.symm),
      hins (by simpa using hbv.symm)]
    constructor
    · rintro ⟨hsub, ⟨hK, -⟩ | ⟨-, hρ⟩⟩
      · exact absurd ((K.isRelLowerSet_faces hK).2 subset_union_right (insert_nonempty a {b})) hKab
      · have := subset_union_left.trans hρ
        grind
    · rintro (rfl | rfl | rfl) <;> grind
  · rw [mem_stellarSubdivision_iff_of_notMem hvσ, mem_replaceByEdge]
    constructor
    · rintro ⟨⟨hσ, -⟩ | ⟨hne, hσ⟩, hsub⟩
      · exact hσ
      · have : σ = {a} ∨ σ = {b} := by
          obtain ⟨x, hx⟩ := hne
          grind
        rcases this with rfl | rfl <;> assumption
    · exact fun hσ => ⟨.inl ⟨hσ, hvσ⟩, fun hsub =>
        hKab ((K.isRelLowerSet_faces hσ).2 hsub (insert_nonempty a {b}))⟩

/-- If the only neighbours of `v` in `K` are `a` and `b`, then replacing `v` by the edge `{a, b}`
keeps vertices connected: move `v` to `a` in every walk. -/
private theorem reachable_replaceByEdge
    (hv : ∀ w, K.edgeGraph.Adj v w → w = a ∨ w = b) {x y : ι} (hx : x ≠ v) (hy : y ≠ v)
    (h : K.edgeGraph.Reachable x y) : (replaceByEdge K v a b).edgeGraph.Reachable x y := by
  have hE : (replaceByEdge K v a b).edgeGraph.Reachable a b := by
    rcases eq_or_ne a b with rfl | hab
    · exact .rfl
    exact SimpleGraph.Adj.reachable ((edgeGraph_adj _ a b).mpr
      ⟨hab, mem_replaceByEdge.mpr (.inr ⟨insert_nonempty a {b}, Subset.rfl⟩)⟩)
  have hstep : ∀ u w, K.edgeGraph.Adj u w → (replaceByEdge K v a b).edgeGraph.Reachable
      (if u = v then a else u) (if w = v then a else w) := by
    intro u w huw
    split_ifs with hu hw hw
    · exact .rfl
    · rcases hv w (hu ▸ huw) with rfl | rfl
      exacts [.rfl, hE]
    · rcases hv u (hw ▸ huw.symm) with rfl | rfl
      exacts [.rfl, hE.symm]
    · obtain ⟨hne, huw⟩ := (edgeGraph_adj K u w).mp huw
      exact SimpleGraph.Adj.reachable ((edgeGraph_adj _ u w).mpr
        ⟨hne, mem_replaceByEdge.mpr (.inl ⟨huw, by simp [Ne.symm hu, Ne.symm hw]⟩)⟩)
  obtain ⟨p⟩ := h
  have hp : ∀ {u w : ι}, K.edgeGraph.Walk u w → (replaceByEdge K v a b).edgeGraph.Reachable
      (if u = v then a else u) (if w = v then a else w) := by
    intro u w p
    induction p with
    | nil => exact .rfl
    | cons huw _ ih => exact (hstep _ _ huw).trans ih
  simpa [hx, hy] using hp p

/-! ### Classification -/

/-- In a complex with connected edge graph, a nonempty set of vertices that is closed under passing
to neighbours contains every face. -/
private theorem subset_of_forall_neighbor
    (hconn : ∀ ⦃x y : ι⦄, ({x} : Finset ι) ∈ K → ({y} : Finset ι) ∈ K →
      K.edgeGraph.Reachable x y) {s : Finset ι} (hne : s.Nonempty)
    (hsK : ∀ x ∈ s, ({x} : Finset ι) ∈ K)
    (hs : ∀ x ∈ s, ∀ w, w ≠ x → ({x, w} : Finset ι) ∈ K → w ∈ s) {σ : Finset ι} (hσ : σ ∈ K) :
    σ ⊆ s := by
  intro y hy
  obtain ⟨x, hx⟩ := hne
  obtain ⟨p⟩ := hconn (hsK x hx) (singleton_mem_of_mem hσ hy)
  by_contra hys
  obtain ⟨d, -, hd₁, hd₂⟩ := p.exists_boundary_dart (s : Set ι) hx hys
  obtain ⟨hne, hd⟩ := (edgeGraph_adj K _ _).mp d.adj
  exact hd₂ (hs _ hd₁ _ hne.symm hd)

namespace IsCombinatorialManifold

/-- A face of a combinatorial `1`-manifold has at most two vertices. -/
private theorem card_le_two (hK : IsCombinatorialManifold K 1) {σ : Finset ι} (hσ : σ ∈ K) :
    σ.card ≤ 2 := by
  have := (le_dimension hσ).trans (isCombinatorialManifold_one_iff.mp hK).1
  have : σ.card - 1 ≤ 1 := by exact_mod_cast this
  omega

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
    (show (σ.erase v).card ≤ 1 by rw [card_erase_of_mem hσ]; have := hK.card_le_two h; omega)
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
  · have := hK.card_le_two hσ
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
