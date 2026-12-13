/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Coloring.ChromaticPolynomial.Basic

import Mathlib.Algebra.Polynomial.Monic

/-!
# The leading term of the chromatic polynomial

On a finite vertex type, the chromatic polynomial `P_G` is monic of degree `Nat.card V`. In
Whitney's sum `P_G = ∑_{A ⊆ E(G)} (-1)^|A| X^c(A)`, the term of `A = ∅` is `X ^ Nat.card V`, and
every nonempty set `A` of edges gives fewer than `Nat.card V` components.

## Main statements

* `SimpleGraph.numComponents_lt_natCard`: a set of edges with a non-diagonal element gives
  fewer components than vertices.
* `SimpleGraph.chromaticPolynomial_monic`: the chromatic polynomial is monic.
* `SimpleGraph.natDegree_chromaticPolynomial`: the chromatic polynomial has degree
  `Nat.card V`.

## References

* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge Mathematical Library, Cambridge
  University Press, 1993: Chapters 9-10, pp. 63-78. The statement is on p. 64.
-/

public section

open Finset Polynomial

namespace SimpleGraph

variable {V : Type*}

/-- On a finite vertex type, a set of edges with a non-diagonal element has fewer components
than there are vertices. -/
theorem numComponents_lt_natCard [Finite V] {A : Set (Sym2 V)} {e : Sym2 V} (he : e ∈ A)
    (hd : ¬e.IsDiag) : numComponents A < Nat.card V := by
  induction e using Sym2.ind with
  | mk v w =>
    have hvw : v ≠ w := by simpa using hd
    have hadj : (fromEdgeSet A).Adj v w := (fromEdgeSet_adj A).2 ⟨he, hvw⟩
    cases nonempty_fintype V
    have := Fintype.ofFinite (fromEdgeSet A).ConnectedComponent
    rw [numComponents_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_surjective_not_injective _
      (fun c ↦ c.ind fun u ↦ ⟨u, rfl⟩)
      fun hinj ↦ hvw (hinj (ConnectedComponent.connectedComponentMk_eq_of_adj hadj))

/-- The chromatic polynomial is `X ^ Nat.card V` plus a polynomial of smaller degree. -/
private lemma exists_chromaticPolynomial_eq_X_pow_add [Finite V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    ∃ p : ℤ[X], p.degree < Nat.card V ∧ G.chromaticPolynomial = X ^ Nat.card V + p := by
  classical
  refine ⟨∑ A ∈ G.edgeFinset.powerset.erase ∅,
    (-1) ^ #A * X ^ numComponents (A : Set (Sym2 V)), ?_, ?_⟩
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 ?_)
    intro A hA
    obtain ⟨hne, hsub⟩ := Finset.mem_erase.1 hA
    obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.1 hne
    have hlt := numComponents_lt_natCard (Finset.mem_coe.2 he)
      (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.1 (Finset.mem_powerset.1 hsub he)))
    rw [degree_mul, degree_pow, degree_neg, degree_one, degree_X_pow, nsmul_zero, zero_add]
    exact_mod_cast hlt
  · rw [chromaticPolynomial_def, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _),
      Finset.coe_empty, numComponents_empty, Finset.card_empty, pow_zero, one_mul]

/-- On a finite vertex type, the chromatic polynomial is monic. -/
theorem chromaticPolynomial_monic [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.chromaticPolynomial.Monic := by
  obtain ⟨p, hp, h⟩ := G.exists_chromaticPolynomial_eq_X_pow_add
  exact h ▸ monic_X_pow_add hp

/-- On a finite vertex type, the chromatic polynomial has degree `Nat.card V`. -/
theorem natDegree_chromaticPolynomial [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.chromaticPolynomial.natDegree = Nat.card V := by
  obtain ⟨p, hp, h⟩ := G.exists_chromaticPolynomial_eq_X_pow_add
  rw [h, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

end SimpleGraph
