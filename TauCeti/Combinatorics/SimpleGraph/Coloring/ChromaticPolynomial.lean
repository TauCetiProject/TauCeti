/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Lattice
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The chromatic polynomial

For a set `A` of edges, `SimpleGraph.numComponents A` is the number of connected components of
the graph on all of `V` with edge set `A`; isolated vertices count. The chromatic polynomial of a
graph `G` with finitely many edges is Whitney's expansion
`P_G(q) = ∑_{A ⊆ E(G)} (-1)^|A| q^c(A)` in `ℤ[X]`.

## Main definitions

* `SimpleGraph.numComponents`: the number `c(A)` of components of the graph with edge set `A`.
* `SimpleGraph.chromaticPolynomial`: the chromatic polynomial `P_G`.

## Main statements

* `SimpleGraph.eval_chromaticPolynomial`: on a finite vertex type, `P_G(k)` is the number of
  proper colourings `G.Coloring (Fin k)`.
* `SimpleGraph.eval_chromaticPolynomial_pos_iff`,
  `SimpleGraph.eval_chromaticPolynomial_eq_zero_iff`: `P_G(k)` is positive exactly when `G` is
  `k`-colourable, and zero otherwise.
* `SimpleGraph.eval_zero_chromaticPolynomial`: `P_G(0) = 0` for a graph with a vertex.
* `SimpleGraph.chromaticPolynomial_congr`: isomorphic graphs have the same chromatic polynomial.
* `SimpleGraph.chromaticPolynomial_bot`, `SimpleGraph.chromaticPolynomial_of_isEmpty`,
  `SimpleGraph.chromaticPolynomial_top`: the graph without edges has `P = q^n`, the graph on no
  vertex has `P = 1`, and the complete graph has `P = q (q - 1) ⋯ (q - n + 1)`.

The counting theorem is inclusion-exclusion over the edges whose ends receive the same colour:
the colourings that are constant on the components of `(V, A)` number `k^c(A)`.

## References

* Joanna A. Ellis-Monaghan and Criel Merino, *Graph polynomials and their applications I: the
  Tutte polynomial*, arXiv:0803.3079v2 (2008), Theorem 10.
* Richard P. Stanley, *An introduction to hyperplane arrangements*, lecture notes (2006),
  Definition 2.6, p. 24.
-/

public section

open Finset Polynomial

namespace SimpleGraph

variable {V W : Type*}

/-- The number of connected components of the graph on all of `V` with edge set `A`. Isolated
vertices count, so `numComponents ∅` is the number of vertices. -/
noncomputable def numComponents (A : Set (Sym2 V)) : ℕ :=
  Nat.card (fromEdgeSet A).ConnectedComponent

/-- With no edges, every vertex is its own component. -/
@[simp]
theorem numComponents_empty : numComponents (∅ : Set (Sym2 V)) = Nat.card V := by
  rw [numComponents, fromEdgeSet_empty]
  exact (Nat.card_congr (Equiv.ofBijective (⊥ : SimpleGraph V).connectedComponentMk
    ⟨fun _ _ h ↦ reachable_bot.mp (ConnectedComponent.exact h),
      fun c ↦ c.ind fun v ↦ ⟨v, rfl⟩⟩)).symm

/-- The number of components is invariant under a relabelling of the vertices. -/
theorem numComponents_image_map (e : V ≃ W) (A : Set (Sym2 V)) :
    numComponents (Sym2.map e '' A) = numComponents A := by
  have hinj : Function.Injective (Sym2.map e) := Sym2.map.injective e.injective
  let φ : fromEdgeSet A ≃g fromEdgeSet (Sym2.map e '' A) :=
    { toEquiv := e
      map_rel_iff' := by
        intro v w
        simp only [fromEdgeSet_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq,
          ← Sym2.map_mk, hinj.mem_set_image] }
  exact (Nat.card_congr φ.connectedComponentEquiv).symm

/-- The chromatic polynomial of `G` in Whitney's form,
`P_G(q) = ∑_{A ⊆ E(G)} (-1)^|A| q^c(A)`. -/
noncomputable def chromaticPolynomial (G : SimpleGraph V) [Fintype G.edgeSet] : ℤ[X] :=
  ∑ A ∈ G.edgeFinset.powerset, (-1) ^ #A * X ^ numComponents (A : Set (Sym2 V))

/-- The functions `V → Fin k` that are constant on every edge of `A` number `k ^ c(A)`. -/
private lemma card_inf_isDiag [Fintype V] [DecidableEq V] (k : ℕ) (A : Finset (Sym2 V)) :
    #(A.inf fun e ↦ univ.filter fun f : V → Fin k ↦ (e.map f).IsDiag) =
      k ^ numComponents (A : Set (Sym2 V)) := by
  have h := natCard_subtype_forall_adj_eq (fromEdgeSet (A : Set (Sym2 V))) (Fin k)
  rw [Nat.card_fin] at h
  rw [numComponents, ← h, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun f ↦ ?_)
  simp only [Finset.mem_inf, Finset.mem_filter, Finset.mem_univ, true_and, fromEdgeSet_adj,
    Finset.mem_coe]
  refine ⟨fun h v w hvw ↦ by simpa using h _ hvw.1, fun h e he ↦ ?_⟩
  induction e using Sym2.ind with
  | h v w =>
    by_cases hvw : v = w
    · simp [hvw]
    · simpa using h ⟨he, hvw⟩

/-- The proper colourings of `G` with `k` colours are the functions that are constant on no
edge of `G`. -/
private lemma natCard_coloring_eq_card_inf [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (k : ℕ) :
    Nat.card (G.Coloring (Fin k)) =
      #(G.edgeFinset.inf fun e ↦ (univ.filter fun f : V → Fin k ↦ (e.map f).IsDiag)ᶜ) := by
  have hmem (f : V → Fin k) :
      f ∈ G.edgeFinset.inf
          (fun e ↦ (univ.filter fun f : V → Fin k ↦ (e.map f).IsDiag)ᶜ) ↔
        ∀ ⦃v w : V⦄, G.Adj v w → f v ≠ f w := by
    simp only [Finset.mem_inf, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_edgeFinset]
    refine ⟨fun h v w hvw ↦ by simpa using h _ ((mem_edgeSet G).2 hvw), fun h e he ↦ ?_⟩
    induction e using Sym2.ind with
    | h v w => simpa using h ((mem_edgeSet G).1 he)
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun C := ⟨C, (hmem C).2 fun _ _ h ↦ C.valid h⟩
      invFun f := Coloring.mk f.val fun h ↦ (hmem f.val).1 f.property h
      left_inv _ := rfl
      right_inv _ := rfl }

/-- **Whitney's expansion counts colourings.** For every natural number `k`, `P_G(k)` is the
number of proper colourings of `G` with `k` colours. The vertex type must be finite: on an
infinite one `numComponents` takes the junk value `0`. -/
theorem eval_chromaticPolynomial [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet] (k : ℕ) :
    G.chromaticPolynomial.eval (k : ℤ) = Nat.card (G.Coloring (Fin k)) := by
  classical
  have := Fintype.ofFinite V
  rw [natCard_coloring_eq_card_inf, Finset.inclusion_exclusion_card_inf_compl, chromaticPolynomial,
    eval_finsetSum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [card_inf_isDiag]
  simp

/-- `P_G(k)` is positive exactly when `G` has a proper colouring with `k` colours. -/
theorem eval_chromaticPolynomial_pos_iff [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {k : ℕ} : 0 < G.chromaticPolynomial.eval (k : ℤ) ↔ G.Colorable k := by
  rw [eval_chromaticPolynomial, Nat.cast_pos, Nat.card_pos_iff, Colorable]
  exact and_iff_left inferInstance

/-- `P_G(k)` vanishes exactly when `G` has no proper colouring with `k` colours. -/
theorem eval_chromaticPolynomial_eq_zero_iff [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {k : ℕ} : G.chromaticPolynomial.eval (k : ℤ) = 0 ↔ ¬G.Colorable k := by
  rw [← eval_chromaticPolynomial_pos_iff, not_lt, eval_chromaticPolynomial]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (Nat.cast_nonneg _)⟩

/-- A graph with a vertex has no colouring with no colours: `P_G(0) = 0`. -/
theorem eval_zero_chromaticPolynomial [Finite V] [Nonempty V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : G.chromaticPolynomial.eval 0 = 0 := by
  simpa [colorable_zero_iff] using G.eval_chromaticPolynomial_eq_zero_iff (k := 0)

/-- Isomorphic graphs have the same chromatic polynomial. -/
theorem chromaticPolynomial_congr {G : SimpleGraph V} {H : SimpleGraph W} [Fintype G.edgeSet]
    [Fintype H.edgeSet] (e : G ≃g H) : G.chromaticPolynomial = H.chromaticPolynomial := by
  classical
  have hinj : Function.Injective (Sym2.map e) := Sym2.map.injective e.injective
  rw [chromaticPolynomial, chromaticPolynomial]
  refine Finset.sum_nbij' (fun A ↦ A.image (Sym2.map e)) (fun B ↦ B.image (Sym2.map e.symm))
    ?_ ?_ ?_ ?_ ?_
  · intro A hA
    simp only [Finset.mem_powerset] at hA ⊢
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have := hA hy
    induction y using Sym2.ind with
    | h v w => simpa [e.map_adj_iff] using this
  · intro B hB
    simp only [Finset.mem_powerset] at hB ⊢
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have := hB hy
    induction y using Sym2.ind with
    | h v w => simpa [e.symm.map_adj_iff] using this
  · intro A _
    simp [Finset.image_image, Sym2.map_map, Function.comp_def]
  · intro B _
    simp [Finset.image_image, Sym2.map_map, Function.comp_def]
  · intro A _
    rw [Finset.card_image_of_injective _ hinj, Finset.coe_image]
    exact congrArg ((-1) ^ #A * X ^ ·) (numComponents_image_map e.toEquiv _).symm

/-- The graph without edges has chromatic polynomial `X ^ Nat.card V`. -/
@[simp]
theorem chromaticPolynomial_bot [Fintype (⊥ : SimpleGraph V).edgeSet] :
    (⊥ : SimpleGraph V).chromaticPolynomial = X ^ Nat.card V := by
  rw [chromaticPolynomial, edgeFinset_eq_empty.2 rfl]
  simp

/-- On an empty vertex type the chromatic polynomial is `1`, the count of the empty colouring. -/
@[simp]
theorem chromaticPolynomial_of_isEmpty [IsEmpty V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.chromaticPolynomial = 1 := by
  obtain rfl : G = ⊥ := Subsingleton.elim _ _
  simp

/-- A vertex type on which the complete graph has finitely many edges is finite. -/
private lemma finite_of_finite_edgeSet_top [Finite (⊤ : SimpleGraph V).edgeSet] : Finite V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · infer_instance
  obtain ⟨v₀⟩ := hV
  classical
  refine Finite.of_injective (fun v ↦ if h : v = v₀ then none else
    some (⟨s(v₀, v), (mem_edgeSet _).2 ((top_adj _ _).2 (Ne.symm h))⟩ :
      (⊤ : SimpleGraph V).edgeSet)) fun v w hvw ↦ ?_
  by_cases hv : v = v₀ <;> by_cases hw : w = v₀ <;> simp_all

/-- The complete graph on `n` vertices has chromatic polynomial the falling factorial
`X (X - 1) ⋯ (X - n + 1)`. -/
theorem chromaticPolynomial_top [Fintype (⊤ : SimpleGraph V).edgeSet] :
    (⊤ : SimpleGraph V).chromaticPolynomial = descPochhammer ℤ (Nat.card V) := by
  classical
  have := finite_of_finite_edgeSet_top (V := V)
  have := Fintype.ofFinite V
  refine eq_of_infinite_eval_eq _ _ <| Set.infinite_of_injective_forall_mem Nat.cast_injective
    fun k ↦ ?_
  rw [Set.mem_ofPred_eq, eval_chromaticPolynomial]
  let φ : (⊤ : SimpleGraph V).Coloring (Fin k) ≃ (V ↪ Fin k) :=
    { toFun C := ⟨C, fun v w h ↦ by_contra fun hvw ↦ C.valid ((top_adj v w).2 hvw) h⟩
      invFun f := Coloring.mk f fun h ↦ f.injective.ne h.ne
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [descPochhammer_eval_eq_descFactorial, Nat.card_congr φ]
  simp only [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin]

end SimpleGraph
