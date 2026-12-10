/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Coloring.DeletionContraction
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-!
# Leading coefficients of the chromatic polynomial

The chromatic polynomial of a finite simple graph on `n` vertices is monic of degree `n`.
On a nonempty vertex type its coefficient at `X ^ (n - 1)` is minus the number of edges.
Thus the polynomial determines both the order and the size of the graph.

The nonempty hypothesis on the second coefficient is necessary: the empty graph on no
vertices has chromatic polynomial `1`, whose coefficient at the truncated index `0 - 1`
is `1`.

## References

* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press, 1993,
  p. 64 and Proposition 10.6, p. 76.
-/

public section

open Finset Polynomial

namespace SimpleGraph

variable {V : Type*} [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]

/-- The chromatic polynomial of a finite graph is monic of degree its number of vertices. -/
theorem isMonicOfDegree_chromaticPolynomial :
    G.chromaticPolynomial.IsMonicOfDegree (Nat.card V) := by
  classical
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    induction hm : #G.edgeFinset using Nat.strong_induction_on generalizing G with
    | _ m ihE =>
      by_cases hG : G = ⊥
      · subst G
        simpa [hn] using isMonicOfDegree_X_pow ℤ (Nat.card V)
      obtain ⟨u, v, huv⟩ := ne_bot_iff_exists_adj.1 hG
      let := Fintype.ofFinite V
      let := Fintype.ofFinite (G.deleteEdges {s(u, v)}).edgeSet
      let := Fintype.ofFinite (G.contract u v).edgeSet
      have hE : (G.deleteEdges {s(u, v)}).edgeFinset = G.edgeFinset.erase s(u, v) := by
        ext e
        simp [edgeSet_deleteEdges, and_comm]
      have hdel : #(G.deleteEdges {s(u, v)}).edgeFinset < m := by
        rw [hE, ← hm]
        exact card_erase_lt_of_mem (mem_edgeFinset.2 huv)
      have hcontract : Nat.card {x : V // x ≠ v} < n := by
        rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_lt (not_not.mpr rfl)
      have hD := ihE _ hdel (G.deleteEdges {s(u, v)}) rfl
      have hC := ih _ hcontract (G.contract u v) rfl
      rw [G.chromaticPolynomial_eq_sub huv]
      exact hD.sub (hC.natDegree_eq ▸ hcontract)

/-- The chromatic polynomial is monic, including for the graph on no vertices. -/
theorem monic_chromaticPolynomial : G.chromaticPolynomial.Monic :=
  G.isMonicOfDegree_chromaticPolynomial.monic

/-- The degree of the chromatic polynomial is the number of vertices. -/
@[simp] theorem degree_chromaticPolynomial :
    G.chromaticPolynomial.degree = (Nat.card V : WithBot ℕ) := by
  rw [degree_eq_natDegree G.monic_chromaticPolynomial.ne_zero,
    G.isMonicOfDegree_chromaticPolynomial.natDegree_eq]

/-- On a nonempty vertex type, the coefficient immediately below the leading term of the
chromatic polynomial is minus the number of edges. -/
theorem coeff_chromaticPolynomial_card_sub_one [Nonempty V] :
    G.chromaticPolynomial.coeff (Nat.card V - 1) = -(Nat.card G.edgeSet : ℤ) := by
  classical
  induction hm : #G.edgeFinset using Nat.strong_induction_on generalizing G with
  | _ m ih =>
    by_cases hG : G = ⊥
    · subst G
      have hn : Nat.card V - 1 ≠ Nat.card V := by have := Nat.card_pos (α := V); omega
      simp [coeff_X_pow, hn]
    obtain ⟨u, v, huv⟩ := ne_bot_iff_exists_adj.1 hG
    let := Fintype.ofFinite V
    let := Fintype.ofFinite (G.deleteEdges {s(u, v)}).edgeSet
    let := Fintype.ofFinite (G.contract u v).edgeSet
    have hE : (G.deleteEdges {s(u, v)}).edgeFinset = G.edgeFinset.erase s(u, v) := by
      ext e
      simp [edgeSet_deleteEdges, and_comm]
    have hsize : #(G.deleteEdges {s(u, v)}).edgeFinset + 1 = #G.edgeFinset := by
      rw [hE]
      exact card_erase_add_one (mem_edgeFinset.2 huv)
    have hdel : #(G.deleteEdges {s(u, v)}).edgeFinset < m := by omega
    have hcard : Nat.card {x : V // x ≠ v} = Nat.card V - 1 := by
      simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    have hC : (G.contract u v).chromaticPolynomial.coeff (Nat.card V - 1) = 1 := by
      rw [← hcard, ← (G.contract u v).isMonicOfDegree_chromaticPolynomial.natDegree_eq]
      exact (G.contract u v).monic_chromaticPolynomial.coeff_natDegree
    rw [G.chromaticPolynomial_eq_sub huv, coeff_sub, ih _ hdel _ rfl, hC]
    have hsize' : (Nat.card (G.deleteEdges {s(u, v)}).edgeSet : ℤ) + 1 =
        Nat.card G.edgeSet := by
      simp only [edgeFinset_card] at hsize
      simp only [Nat.card_eq_fintype_card]
      exact_mod_cast hsize
    linarith

end SimpleGraph
