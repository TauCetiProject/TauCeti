/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Finite.Sum
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Lattice

/-!
# The chromatic polynomial

For a set `A` of edges, `SimpleGraph.numComponents A` is the number `c(A)` of connected
components of the graph on all of `V` with edge set `A`; isolated vertices count. The chromatic
polynomial of a graph `G` with finitely many edges is Whitney's expansion
`P_G(q) = ∑_{A ⊆ E(G)} (-1)^|A| q^c(A)` in `ℤ[X]`.

## Main definitions

* `SimpleGraph.chromaticPolynomial`: the chromatic polynomial `P_G`.

## Main statements

* `SimpleGraph.eval_chromaticPolynomial`: on a finite vertex type, `P_G(k)` is the number of
  proper colourings `G.Coloring (Fin k)`.
* `SimpleGraph.eval_chromaticPolynomial_pos_iff`,
  `SimpleGraph.eval_chromaticPolynomial_eq_zero_iff`: on a finite vertex type, `P_G(k)` is positive
  exactly when `G` is `k`-colourable, and zero otherwise.
* `SimpleGraph.eval_zero_chromaticPolynomial`: `P_G(0) = 0` for a graph on a finite nonempty vertex
  type.
* `SimpleGraph.eval_one_chromaticPolynomial`: `P_G(1)` is `1` if `G` has no edges and `0` otherwise.
* `SimpleGraph.Iso.chromaticPolynomial_eq`: isomorphic graphs have the same chromatic polynomial.
* `SimpleGraph.chromaticPolynomial_bot`, `SimpleGraph.chromaticPolynomial_of_isEmpty`,
  `SimpleGraph.chromaticPolynomial_top`: the graph without edges on `n` vertices has `P = q^n`, the
  graph on no vertex has `P = 1`, and the complete graph on `n` vertices has
  `P = q (q - 1) ⋯ (q - n + 1)`.

* `SimpleGraph.chromaticPolynomial_sum`: the chromatic polynomial of a disjoint union of graphs on
  finite vertex types is the product of the chromatic polynomials.

The counting theorem is inclusion-exclusion over the edges whose ends receive the same colour:
the colourings that are constant on the components of `(V, A)` number `k^c(A)`.

## References

* Joanna A. Ellis-Monaghan and Criel Merino, *Graph polynomials and their applications I: the
  Tutte polynomial*, arXiv:0803.3079v2 (2008), Theorem 10.
* Richard P. Stanley, *An introduction to hyperplane arrangements*, lecture notes (2006),
  Definition 2.6, p. 24.

The product formula `chromaticPolynomial_sum` follows the corresponding result in B. Braams,
`lean-ASGT`, file `ASGT/GraphPolynomials/Chromatic.lean`
(<https://github.com/bjbraams/lean-ASGT>), and N. Biggs, *Algebraic Graph Theory*, 2nd ed.,
Cambridge University Press, 1993, Chapter 9, pp. 64–65.
-/

public section

open Finset Polynomial

namespace SimpleGraph

variable {V W : Type*}

/-- The chromatic polynomial of `G` in Whitney's form,
`P_G(q) = ∑_{A ⊆ E(G)} (-1)^|A| q^c(A)`. -/
noncomputable def chromaticPolynomial (G : SimpleGraph V) [Fintype G.edgeSet] : ℤ[X] :=
  ∑ A ∈ G.edgeFinset.powerset, (-1) ^ #A * X ^ numComponents (A : Set (Sym2 V))

/-- The chromatic polynomial is Whitney's sum over the sets of edges. -/
theorem chromaticPolynomial_def (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.chromaticPolynomial =
      ∑ A ∈ G.edgeFinset.powerset, (-1) ^ #A * X ^ numComponents (A : Set (Sym2 V)) := (rfl)

/-- The functions `V → Fin k` that are constant on every edge of `A` number `k ^ c(A)`. -/
private lemma card_inf_isDiag [Fintype V] [DecidableEq V] (k : ℕ) (A : Finset (Sym2 V)) :
    #(A.inf fun e ↦ univ.filter fun f : V → Fin k ↦ (e.map f).IsDiag) =
      k ^ numComponents (A : Set (Sym2 V)) := by
  have h := natCard_subtype_forall_adj_eq (fromEdgeSet (A : Set (Sym2 V))) (Fin k)
  rw [Nat.card_fin] at h
  rw [numComponents_def, ← h, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun f ↦ ?_)
  simp only [Finset.mem_inf, Finset.mem_filter, Finset.mem_univ, true_and, fromEdgeSet_adj,
    Finset.mem_coe]
  refine ⟨fun h v w hvw ↦ by simpa using h _ hvw.1, fun h e he ↦ ?_⟩
  induction e using Sym2.ind with
  | mk v w =>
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
    | mk v w => simpa using h ((mem_edgeSet G).1 he)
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

/-- On a finite vertex type, `P_G(k)` is positive exactly when `G` has a proper colouring with `k`
colours. -/
theorem eval_chromaticPolynomial_pos_iff [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {k : ℕ} : 0 < G.chromaticPolynomial.eval (k : ℤ) ↔ G.Colorable k := by
  rw [eval_chromaticPolynomial, Nat.cast_pos, Nat.card_pos_iff, Colorable]
  exact and_iff_left inferInstance

/-- On a finite vertex type, `P_G(k)` vanishes exactly when `G` has no proper colouring with `k`
colours. -/
theorem eval_chromaticPolynomial_eq_zero_iff [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {k : ℕ} : G.chromaticPolynomial.eval (k : ℤ) = 0 ↔ ¬G.Colorable k := by
  rw [← eval_chromaticPolynomial_pos_iff, not_lt, eval_chromaticPolynomial]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (Nat.cast_nonneg _)⟩

/-- A graph on a finite nonempty vertex type has no colouring with no colours: `P_G(0) = 0`. -/
theorem eval_zero_chromaticPolynomial [Finite V] [Nonempty V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : G.chromaticPolynomial.eval 0 = 0 := by
  simpa [colorable_zero_iff] using G.eval_chromaticPolynomial_eq_zero_iff (k := 0)

/-- Isomorphic graphs have the same chromatic polynomial. -/
theorem Iso.chromaticPolynomial_eq {G : SimpleGraph V} {H : SimpleGraph W} [Fintype G.edgeSet]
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
    exact mem_edgeFinset.2 (e.map_mem_edgeSet_iff.2 (mem_edgeFinset.1 (hA hy)))
  · intro B hB
    simp only [Finset.mem_powerset] at hB ⊢
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact mem_edgeFinset.2 (e.symm.map_mem_edgeSet_iff.2 (mem_edgeFinset.1 (hB hy)))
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

/-- The value of the chromatic polynomial at `1` is `1` if the graph has no edges and `0` otherwise.
On a finite vertex type this counts the colourings with a single colour; the vertex type may also
be infinite, as long as there are finitely many edges. -/
@[simp]
theorem eval_one_chromaticPolynomial (G : SimpleGraph V) [Fintype G.edgeSet]
    [Decidable (G = ⊥)] : G.chromaticPolynomial.eval 1 = if G = ⊥ then 1 else 0 := by
  classical
  simp [chromaticPolynomial, eval_finsetSum, Finset.sum_powerset_neg_one_pow_card]

/-- On an empty vertex type the chromatic polynomial is `1`, the count of the empty colouring. -/
@[simp]
theorem chromaticPolynomial_of_isEmpty [IsEmpty V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.chromaticPolynomial = 1 := by
  obtain rfl : G = ⊥ := Subsingleton.elim _ _
  simp

/-- The complete graph on `n` vertices has chromatic polynomial the falling factorial
`X (X - 1) ⋯ (X - n + 1)`. -/
@[simp]
theorem chromaticPolynomial_top [Fintype (⊤ : SimpleGraph V).edgeSet] :
    (⊤ : SimpleGraph V).chromaticPolynomial = descPochhammer ℤ (Nat.card V) := by
  classical
  have : Finite V := by
    by_contra hV
    have := not_finite_iff_infinite.1 hV
    exact infinite_edgeSet_iff_infinite_support.2 (support_top_of_nontrivial (V := V) ▸
      Set.infinite_univ) (Set.toFinite _)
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

/-- **Disjoint unions.** The chromatic polynomial of a disjoint union of two graphs on finite
vertex types is the product of their chromatic polynomials. -/
@[simp]
theorem chromaticPolynomial_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype G.edgeSet] [Fintype H.edgeSet] [Fintype (G ⊕g H).edgeSet] :
    (G ⊕g H).chromaticPolynomial = G.chromaticPolynomial * H.chromaticPolynomial := by
  refine eq_of_infinite_eval_eq _ _ <| Set.infinite_of_injective_forall_mem Nat.cast_injective
    fun k ↦ ?_
  simp [eval_chromaticPolynomial, Nat.card_congr Coloring.sumEquiv, Nat.card_prod]

end SimpleGraph
