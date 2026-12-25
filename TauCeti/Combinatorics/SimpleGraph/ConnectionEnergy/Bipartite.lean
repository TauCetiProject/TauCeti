/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.SimpleGraph.ConnectionEnergy.Defect

/-!
# Exchange of the connection energies on a bipartite graph

Let `c` be a two-colouring of a simple graph `G`, and `A` a family of links on its edges. Negating a
field `D` of vertex matrices on one colour class changes the sign of exactly one end of every edge.
So it exchanges the difference `D i - A i j * D j * (A i j)ᴴ` with the sum
`D i + A i j * D j * (A i j)ᴴ`, up to a sign, and with them:

* the connection energy and the opposite energy of the field;
* the fields that are invariant under transport along the edges and those that are anti-invariant;
* for real or complex entries and Hermitian fields, normality of the connection matrix and
  Hermitianness of its square.

This is the analogue for matrix-valued fields of the fact that on a bipartite graph the Laplacian
and the signless Laplacian are conjugate by the signs of the colouring
(`SimpleGraph.signDiagonal_mul_lapMatrix_mul_signDiagonal`). The graph need not be connected.

## Main results

* `SimpleGraph.Coloring.connectionEnergy_ite_neg`, `SimpleGraph.Coloring.oppositeEnergy_ite_neg`:
  negation on one colour class exchanges the two energies.
* `SimpleGraph.Coloring.forall_adj_ite_neg_eq_conj_iff`,
  `SimpleGraph.Coloring.forall_adj_ite_neg_eq_neg_conj_iff`: it exchanges the invariant and the
  anti-invariant fields.
* `SimpleGraph.IsLinkFamily.isStarNormal_connectionMatrix_ite_neg_iff`,
  `SimpleGraph.IsLinkFamily.isHermitian_connectionMatrix_ite_neg_sq_iff`: it exchanges the fields
  whose connection matrix is normal and those for which its square is Hermitian.

## References

* J. Beasley, *Non-Normality Is Connection Energy*, v15, https://zenodo.org/records/23787997,
  and its Lean companion `dicipler-pixel/nonnormality-connection-energy-lean`, commit `b6d82acd`
  (`connectionEnergy_eq_oppositeEnergy_of_bipartite`).
-/

public section

open Matrix TauCeti
open scoped Matrix Matrix.Norms.Frobenius

namespace SimpleGraph

variable {V n : Type*} [Fintype n] {G : SimpleGraph V}

namespace Coloring

/-- Negating a function twice on the same colour class gives it back. -/
private theorem ite_neg_ite_neg {M : Type*} [InvolutiveNeg M] (c : G.Coloring Bool) (D : V → M) :
    (fun v ↦ if c v then -(if c v then -D v else D v) else if c v then -D v else D v) = D := by
  funext v
  split_ifs <;> simp

omit [Fintype n] in
/-- Negating a Hermitian field on one colour class gives a Hermitian field. -/
private theorem isHermitian_ite_neg {α : Type*} [AddGroup α] [StarAddMonoid α]
    (c : G.Coloring Bool) {D : V → Matrix n n α} (hD : ∀ i, (D i).IsHermitian) (v : V) :
    (if c v then -D v else D v).IsHermitian := by
  split_ifs
  exacts [(hD v).neg, hD v]

section Edge

variable {α : Type*} [NonUnitalRing α] [Star α]

/-- Negating a field on one colour class turns the transport difference along an edge into the
transport sum, up to a sign. -/
private theorem ite_neg_sub_conj (c : G.Coloring Bool) (A : Matrix V V (Matrix n n α))
    (D : V → Matrix n n α) {i j : V} (h : G.Adj i j) :
    (if c i then -D i else D i) - A i j * (if c j then -D j else D j) * (A i j)ᴴ =
      if c i then -(D i + A i j * D j * (A i j)ᴴ) else D i + A i j * D j * (A i j)ᴴ := by
  have hc := c.valid h
  cases hi : c i <;> cases hj : c j <;> simp_all [sub_eq_add_neg, add_comm]

/-- **Exchange of the edge equations.** Negation on one colour class of a bipartite graph turns the
fields that are anti-invariant under transport along the edges into the invariant ones. -/
theorem forall_adj_ite_neg_eq_conj_iff (c : G.Coloring Bool) {A : Matrix V V (Matrix n n α)}
    {D : V → Matrix n n α} :
    (∀ i j, G.Adj i j →
        (if c i then -D i else D i) = A i j * (if c j then -D j else D j) * (A i j)ᴴ) ↔
      ∀ i j, G.Adj i j → D i = -(A i j * D j * (A i j)ᴴ) := by
  refine forall₃_congr fun i j h ↦ ?_
  rw [← sub_eq_zero, c.ite_neg_sub_conj A D h, ← add_eq_zero_iff_eq_neg]
  split_ifs <;> simp only [neg_eq_zero]

/-- **Exchange of the edge equations.** Negation on one colour class of a bipartite graph turns the
fields that are invariant under transport along the edges into the anti-invariant ones. -/
theorem forall_adj_ite_neg_eq_neg_conj_iff (c : G.Coloring Bool) {A : Matrix V V (Matrix n n α)}
    {D : V → Matrix n n α} :
    (∀ i j, G.Adj i j →
        (if c i then -D i else D i) = -(A i j * (if c j then -D j else D j) * (A i j)ᴴ)) ↔
      ∀ i j, G.Adj i j → D i = A i j * D j * (A i j)ᴴ := by
  have h := c.forall_adj_ite_neg_eq_conj_iff (A := A) (D := fun v ↦ if c v then -D v else D v)
  have hD := congr_fun (c.ite_neg_ite_neg D)
  simp only [hD] at h
  exact h.symm

end Edge

section Energy

variable {𝕜 : Type*} [Fintype V] [NonUnitalSeminormedRing 𝕜] [Star 𝕜] [DecidableRel G.Adj]

/-- **Exchange of the energies on a bipartite graph.** The connection energy of a field negated on
one colour class is the opposite energy of the field. -/
theorem connectionEnergy_ite_neg (c : G.Coloring Bool) (A : Matrix V V (Matrix n n 𝕜))
    (D : V → Matrix n n 𝕜) :
    G.connectionEnergy A (fun v ↦ if c v then -D v else D v) = G.oppositeEnergy A D := by
  rw [connectionEnergy_def, oppositeEnergy_def]
  congr! 5 with i _ j _ h
  rw [c.ite_neg_sub_conj A D h]
  split_ifs
  · rw [norm_neg]
  · rfl

/-- **Exchange of the energies on a bipartite graph.** The opposite energy of a field negated on one
colour class is the connection energy of the field. -/
theorem oppositeEnergy_ite_neg (c : G.Coloring Bool) (A : Matrix V V (Matrix n n 𝕜))
    (D : V → Matrix n n 𝕜) :
    G.oppositeEnergy A (fun v ↦ if c v then -D v else D v) = G.connectionEnergy A D := by
  rw [← c.connectionEnergy_ite_neg, c.ite_neg_ite_neg]

end Energy

end Coloring

namespace IsLinkFamily

variable {𝕜 : Type*} [Fintype V] [DecidableEq V] [DecidableEq n] [RCLike 𝕜]
  {A : Matrix V V (Matrix n n 𝕜)} {D : V → Matrix n n 𝕜}

/-- **Normality and Hermitian squares on a bipartite graph.** For a Hermitian field `D`, the
connection matrix of the field negated on one colour class is normal if and only if the square of
the connection matrix of `D` is Hermitian. -/
theorem isStarNormal_connectionMatrix_ite_neg_iff (hA : G.IsLinkFamily A) (c : G.Coloring Bool)
    (hD : ∀ i, (D i).IsHermitian) :
    IsStarNormal (connectionMatrix (fun v ↦ if c v then -D v else D v) A) ↔
      (connectionMatrix D A ^ 2).IsHermitian := by
  classical
  have h := hA.frobenius_norm_sq_connectionMatrix_mul_conjTranspose_sub_conjTranspose_mul
    (c.isHermitian_ite_neg hD)
  rw [c.connectionEnergy_ite_neg,
    ← hA.frobenius_norm_sq_connectionMatrix_sq_sub_conjTranspose_sq hD,
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at h
  rw [isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose, eq_comm, ← sub_eq_zero,
    ← norm_eq_zero, h, norm_eq_zero, sub_eq_zero, IsHermitian, conjTranspose_pow, eq_comm]

/-- **Hermitian squares and normality on a bipartite graph.** For a Hermitian field `D`, the square
of the connection matrix of the field negated on one colour class is Hermitian if and only if the
connection matrix of `D` is normal. -/
theorem isHermitian_connectionMatrix_ite_neg_sq_iff (hA : G.IsLinkFamily A) (c : G.Coloring Bool)
    (hD : ∀ i, (D i).IsHermitian) :
    (connectionMatrix (fun v ↦ if c v then -D v else D v) A ^ 2).IsHermitian ↔
      IsStarNormal (connectionMatrix D A) := by
  rw [← hA.isStarNormal_connectionMatrix_ite_neg_iff c (c.isHermitian_ite_neg hD),
    c.ite_neg_ite_neg]

end IsLinkFamily

end SimpleGraph
