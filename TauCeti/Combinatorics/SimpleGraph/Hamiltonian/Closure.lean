/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Closure
public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Basic
public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.DegreeSum

/-!
# The Bondy–Chvátal closure and the theorems of Ore and Dirac

A graph `H` on `n` vertices is *degree-closed* when any two distinct nonadjacent vertices of `H`
have degree sum less than `n`. The *Bondy–Chvátal closure* of a graph `G` is the least
degree-closed graph that contains `G`. It is the graph reached from `G` by joining, one pair at a
time, two distinct nonadjacent vertices whose degree sum in the current graph is at least `n`,
until no such pair is left; the result does not depend on the order of the additions. By the
Bondy–Chvátal lemma `SimpleGraph.isHamiltonian_sup_edge_iff`, no addition changes whether the
graph is Hamiltonian, so a graph is Hamiltonian if and only if its closure is. The theorems of Ore
and Dirac follow, because under their degree conditions the closure is the complete graph.
Adjoining a universal vertex then gives the Hamiltonian path version of Ore’s theorem.

## Main definitions

* `SimpleGraph.IsDegreeClosed`: any two distinct nonadjacent vertices have degree sum less than
  the number of vertices.
* `SimpleGraph.degreeClosure`: the Bondy–Chvátal closure, the closure operator
  (`ClosureOperator.ofCompletePred`) whose closed graphs are the degree-closed graphs. The closure
  of `G` is the infimum of the degree-closed graphs that contain `G`.

## Main results

* `SimpleGraph.isLeast_degreeClosure`: the closure is the least degree-closed graph that
  contains `G`; `SimpleGraph.degreeClosure_eq_sInf`: it is the infimum of these graphs.
* `SimpleGraph.eq_degreeClosure_iff_reflTransGen`: a graph is the closure of `G` if and only if
  it is degree-closed and is reached from `G` by a finite sequence of one-edge additions.
* `SimpleGraph.isHamiltonian_degreeClosure_iff`: a graph is Hamiltonian if and only if its
  closure is.
* `SimpleGraph.isHamiltonian_of_degreeClosure_eq_top`: a graph on at least three vertices whose
  closure is complete is Hamiltonian.
* `SimpleGraph.isHamiltonian_of_ore`: Ore's theorem.
* `SimpleGraph.exists_isHamiltonian_walk_of_ore`: Ore’s degree condition for a Hamiltonian path.
* `SimpleGraph.isHamiltonian_of_dirac`: Dirac's theorem.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, North-Holland, 1976,
  Section 4.2, Lemma 4.4.2, Theorem 4.4 and Corollary 4.4, pp. 56-57.
* J. A. Bondy and V. Chvátal, *A method in graph theory*, Discrete Math. 15 (1976).
* O. Ore, *Note on Hamilton circuits*, Amer. Math. Monthly 67 (1960).
* G. A. Dirac, *Some theorems on abstract graphs*, Proc. London Math. Soc. 2 (1952).
* R. Diestel, *Graph Theory*, Corollary 10.2.2.
-/

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V]

open Classical in
/-- A graph is *degree-closed* when any two distinct nonadjacent vertices have degree sum less
than the number of vertices. -/
def IsDegreeClosed (H : SimpleGraph V) : Prop :=
  ∀ u v, u ≠ v → ¬H.Adj u v → H.degree u + H.degree v < Fintype.card V

/-- `SimpleGraph.IsDegreeClosed` with the degrees computed from any decidability instance. -/
theorem isDegreeClosed_iff {H : SimpleGraph V} [DecidableRel H.Adj] :
    IsDegreeClosed H ↔
      ∀ u v, u ≠ v → ¬H.Adj u v → H.degree u + H.degree v < Fintype.card V := by
  -- Under every `Fintype` instance, the degree is the `ncard` of the neighbor set.
  have h (u : V) (i : Fintype (H.neighborSet u)) : @degree V H u i = (H.neighborSet u).ncard :=
    (@ncard_neighborSet V H u i).symm
  simp only [IsDegreeClosed, h]

/-- The complete graph is degree-closed: it has no two distinct nonadjacent vertices. -/
@[simp]
theorem isDegreeClosed_top : IsDegreeClosed (⊤ : SimpleGraph V) :=
  fun _ _ huv h ↦ (h huv).elim

/-- The infimum of a set of degree-closed graphs is degree-closed. -/
theorem isDegreeClosed_sInf {s : Set (SimpleGraph V)} (hs : ∀ H ∈ s, IsDegreeClosed H) :
    IsDegreeClosed (sInf s) := by
  classical
  intro u v huv hK
  -- Some `H ∈ s` does not join `u` and `v`; its degrees bound those of the infimum.
  obtain ⟨H, hHs, hHuv⟩ : ∃ H ∈ s, ¬H.Adj u v := by
    simpa [sInf_adj, huv] using hK
  have hu := degree_le_of_le (v := u) (sInf_le hHs)
  have hv := degree_le_of_le (v := v) (sInf_le hHs)
  have := hs H hHs u v huv hHuv
  omega

/-- The *Bondy–Chvátal closure*, the closure operator whose closed graphs are the degree-closed
graphs. The closure of `G` is the least degree-closed graph that contains `G`
(`SimpleGraph.isLeast_degreeClosure`), that is, the infimum of all of them
(`SimpleGraph.degreeClosure_eq_sInf`). -/
def degreeClosure : ClosureOperator (SimpleGraph V) :=
  .ofCompletePred IsDegreeClosed fun _ ↦ isDegreeClosed_sInf

/-- The graphs closed under `SimpleGraph.degreeClosure` are the degree-closed graphs. -/
@[simp]
theorem degreeClosure_isClosed {H : SimpleGraph V} :
    degreeClosure.IsClosed H ↔ IsDegreeClosed H := by
  rw [degreeClosure, ClosureOperator.ofCompletePred_isClosed]

/-- The closure contains the graph. -/
theorem le_degreeClosure (G : SimpleGraph V) : G ≤ degreeClosure G :=
  degreeClosure.le_closure G

/-- The closure is degree-closed. -/
@[simp]
theorem isDegreeClosed_degreeClosure (G : SimpleGraph V) : IsDegreeClosed (degreeClosure G) :=
  degreeClosure_isClosed.1 (degreeClosure.isClosed_closure G)

/-- The closure lies below every degree-closed graph that contains the graph. -/
theorem degreeClosure_le {G H : SimpleGraph V} (hGH : G ≤ H) (hH : IsDegreeClosed H) :
    degreeClosure G ≤ H :=
  degreeClosure.closure_min hGH (degreeClosure_isClosed.2 hH)

/-- The universal property of the closure: for a degree-closed `H`, the closure of `G` lies below
`H` if and only if `G` does. -/
theorem IsDegreeClosed.degreeClosure_le_iff {G H : SimpleGraph V} (hH : IsDegreeClosed H) :
    degreeClosure G ≤ H ↔ G ≤ H :=
  (degreeClosure_isClosed.2 hH).closure_le_iff

/-- The closure is monotone. -/
@[gcongr]
theorem degreeClosure_mono {G G' : SimpleGraph V} (h : G ≤ G') :
    degreeClosure G ≤ degreeClosure G' :=
  degreeClosure.monotone h

/-- A graph is its own closure if and only if it is degree-closed. -/
theorem degreeClosure_eq_self_iff {G : SimpleGraph V} : degreeClosure G = G ↔ IsDegreeClosed G :=
  degreeClosure.isClosed_iff.symm.trans degreeClosure_isClosed

/-- The closure is the least degree-closed graph that contains `G`. -/
theorem isLeast_degreeClosure (G : SimpleGraph V) :
    IsLeast {H | G ≤ H ∧ IsDegreeClosed H} (degreeClosure G) :=
  ⟨⟨le_degreeClosure G, isDegreeClosed_degreeClosure G⟩, fun _ hH ↦ degreeClosure_le hH.1 hH.2⟩

/-- The closure of `G` is the infimum of all degree-closed graphs that contain `G`. -/
theorem degreeClosure_eq_sInf (G : SimpleGraph V) :
    degreeClosure G = sInf {H | G ≤ H ∧ IsDegreeClosed H} :=
  (isLeast_degreeClosure G).isGLB.sInf_eq.symm

open Classical in
/-- A degree-closed graph reached from `G` by one-edge additions is the closure of `G`. -/
private theorem eq_degreeClosure_of_reflTransGen {G K : SimpleGraph V}
    (hK : Relation.ReflTransGen (fun K K' : SimpleGraph V ↦ ∃ u v, u ≠ v ∧ ¬K.Adj u v ∧
      Fintype.card V ≤ K.degree u + K.degree v ∧ K' = K ⊔ edge u v) G K)
    (hKc : IsDegreeClosed K) : K = degreeClosure G := by
  -- Each graph on the way contains `G` and lies below the closure.
  suffices h : G ≤ K ∧ K ≤ degreeClosure G from h.2.antisymm (degreeClosure_le h.1 hKc)
  clear hKc
  induction hK with
  | refl => exact ⟨le_rfl, le_degreeClosure G⟩
  | tail _ hstep ih =>
    obtain ⟨u, v, huv, -, hdeg, rfl⟩ := hstep
    refine ⟨ih.1.trans le_sup_left, sup_le ih.2 ((edge_le_iff _).2 (.inr ?_))⟩
    -- The added pair has degree sum at least `n` in the closure too, so the closure joins it.
    by_contra h
    have hu := degree_le_of_le (v := u) ih.2
    have hv := degree_le_of_le (v := v) ih.2
    have := isDegreeClosed_degreeClosure G u v huv h
    omega

open Classical in
/-- From each graph, one-edge additions reach a degree-closed graph. -/
private theorem exists_isDegreeClosed_reflTransGen (K : SimpleGraph V) :
    ∃ H, IsDegreeClosed H ∧ Relation.ReflTransGen (fun K K' : SimpleGraph V ↦ ∃ u v, u ≠ v ∧
      ¬K.Adj u v ∧ Fintype.card V ≤ K.degree u + K.degree v ∧ K' = K ⊔ edge u v) K H := by
  induction K using WellFoundedGT.induction with
  | _ K ih =>
    by_cases hK : IsDegreeClosed K
    · exact ⟨K, hK, .refl⟩
    · simp only [IsDegreeClosed, not_forall, not_lt] at hK
      obtain ⟨u, v, huv, hadj, hdeg⟩ := hK
      obtain ⟨H, hH, hc⟩ := ih _ (lt_sup_edge _ _ _ huv hadj)
      exact ⟨H, hH, .head ⟨u, v, huv, hadj, hdeg, rfl⟩ hc⟩

open Classical in
/-- The closure does not depend on the order of the additions. A graph `H` is the closure of `G`
if and only if it is degree-closed and is reached from `G` by adding edges one at a time, each
between two distinct nonadjacent vertices whose degrees in the graph reached before it sum to at
least the number of vertices. -/
theorem eq_degreeClosure_iff_reflTransGen (G H : SimpleGraph V) :
    H = degreeClosure G ↔ IsDegreeClosed H ∧ Relation.ReflTransGen
      (fun K K' : SimpleGraph V ↦ ∃ u v, u ≠ v ∧ ¬K.Adj u v ∧
        Fintype.card V ≤ K.degree u + K.degree v ∧ K' = K ⊔ edge u v) G H := by
  refine ⟨?_, fun h ↦ eq_degreeClosure_of_reflTransGen h.2 h.1⟩
  rintro rfl
  obtain ⟨H, hH, hc⟩ := exists_isDegreeClosed_reflTransGen G
  exact eq_degreeClosure_of_reflTransGen hc hH ▸ ⟨hH, hc⟩

section Hamiltonian

variable [DecidableEq V]

/-- A graph is Hamiltonian if and only if its Bondy–Chvátal closure is. -/
theorem isHamiltonian_degreeClosure_iff (G : SimpleGraph V) :
    (degreeClosure G).IsHamiltonian ↔ G.IsHamiltonian := by
  classical
  obtain ⟨-, hc⟩ := (eq_degreeClosure_iff_reflTransGen G _).1 rfl
  generalize degreeClosure G = K at hc ⊢
  induction hc with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨u, v, -, -, hdeg, rfl⟩ := hstep
    exact (isHamiltonian_sup_edge_iff hdeg).trans ih

/-- A graph on at least three vertices whose Bondy–Chvátal closure is the complete graph is
Hamiltonian. -/
theorem isHamiltonian_of_degreeClosure_eq_top {G : SimpleGraph V} (hn : 3 ≤ Fintype.card V)
    (h : degreeClosure G = ⊤) : G.IsHamiltonian :=
  (isHamiltonian_degreeClosure_iff G).1 (h ▸ isHamiltonian_top hn)

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Ore's theorem.** A graph on at least three vertices in which any two distinct nonadjacent
vertices have degree sum at least the number of vertices is Hamiltonian. -/
theorem isHamiltonian_of_ore (hn : 3 ≤ Fintype.card V)
    (h : ∀ u v, u ≠ v → ¬G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) :
    G.IsHamiltonian := by
  classical
  -- No two distinct vertices stay nonadjacent in the closure, so the closure is complete.
  refine isHamiltonian_of_degreeClosure_eq_top hn (eq_top_iff.2 fun u v huv ↦ ?_)
  by_contra hK
  have hu := degree_le_of_le (v := u) (le_degreeClosure G)
  have hv := degree_le_of_le (v := v) (le_degreeClosure G)
  have := h u v huv fun hG ↦ hK (le_degreeClosure G hG)
  have := isDegreeClosed_degreeClosure G u v huv hK
  omega

/-- **Dirac's theorem.** A graph on `n ≥ 3` vertices in which every vertex has degree at least
`n / 2` is Hamiltonian; the bound is written `n ≤ 2 * deg v`. -/
theorem isHamiltonian_of_dirac (hn : 3 ≤ Fintype.card V)
    (h : ∀ v, Fintype.card V ≤ 2 * G.degree v) : G.IsHamiltonian :=
  isHamiltonian_of_ore hn fun u v _ _ ↦ by have := h u; have := h v; omega

end Hamiltonian

/-- **Ore’s condition for a Hamiltonian path.** A nonempty graph on `n` vertices in which
every distinct nonadjacent pair has degree sum at least `n - 1` has a Hamiltonian path. -/
theorem exists_isHamiltonian_walk_of_ore {G : SimpleGraph V} [Nonempty V]
    [DecidableEq V] [DecidableRel G.Adj]
    (h : ∀ u v, u ≠ v → ¬G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v + 1) :
    ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian := by
  classical
  by_cases hn : Fintype.card V ≤ 1
  · obtain ⟨v⟩ := ‹Nonempty V›
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn
    exact ⟨v, v, .nil, Walk.IsHamiltonian.of_subsingleton⟩
  -- Adjoin a universal vertex as in Diestel, *Graph Theory*, Corollary 10.2.2.
  let H := G.map (Function.Embedding.inl : V ↪ V ⊕ Unit) ⊔ completeBipartiteGraph V Unit
  let : DecidableRel H.Adj := Classical.decRel _
  have hadj (u v : V) : H.Adj (.inl u) (.inl v) ↔ G.Adj u v := by
    simp [H, completeBipartiteGraph_adj]
  have hdeg (v : V) : H.degree (.inl v) = G.degree v + 1 := by
    have hneighbors : H.neighborFinset (.inl v) =
        insert (.inr ()) ((G.neighborFinset v).map Function.Embedding.inl) := by
      ext (w | ⟨⟩)
      · simp [hadj, Finset.mem_map]
      · simp [H, completeBipartiteGraph_adj]
    simp [← card_neighborFinset_eq_degree, hneighbors, Finset.mem_map]
  have hH : H.IsHamiltonian := by
    refine isHamiltonian_of_ore (by simp; omega) ?_
    rintro (u | ⟨⟩) (v | ⟨⟩) huv hna
    · have hsum : Fintype.card V ≤ G.degree u + G.degree v + 1 :=
        h u v (fun he ↦ huv (congrArg Sum.inl he)) (hna ∘ (hadj u v).2)
      simp only [Fintype.card_sum, Fintype.card_unit, hdeg]
      omega
    all_goals simp [H, completeBipartiteGraph_adj] at huv hna
  obtain ⟨p, hp⟩ := hH.exists_isHamiltonianCycle (Sum.inr ())
  obtain ⟨a, b, q, hq⟩ := hp.exists_isHamiltonian_walk_induce_ne
  have hrange (w : V ⊕ Unit) : w ∈ Set.range (Sum.inl : V → V ⊕ Unit) ↔ w ≠ .inr () := by
    rcases w with v | ⟨⟩ <;> simp
  let e : G ≃g H.induce {w | w ≠ .inr ()} :=
    ⟨(Equiv.ofInjective Sum.inl Sum.inl_injective).trans (Equiv.subtypeEquivRight hrange),
      fun {u v} ↦ by
        simpa only [induce_adj, Equiv.trans_apply, Equiv.subtypeEquivRight_apply,
          Equiv.ofInjective_apply] using hadj u v⟩
  exact ⟨e.symm a, e.symm b, q.map e.symm.toHom, hq.map e.symm.bijective⟩

end SimpleGraph
