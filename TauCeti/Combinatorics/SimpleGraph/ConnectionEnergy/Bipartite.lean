/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.SimpleGraph.ConnectionEnergy.Vanishing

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

## Main definitions

* `SimpleGraph.Coloring.negOn c D`: the function `D` on the vertices, negated on one class of the
  two-colouring `c`. It is an involution (`SimpleGraph.Coloring.negOn_involutive`).
* `SimpleGraph.Coloring.negOnLinearEquiv R c`: the same map as an `R`-linear equivalence.

## Main results

* `SimpleGraph.Coloring.connectionEnergy_negOn`, `SimpleGraph.Coloring.oppositeEnergy_negOn`:
  negation on one colour class exchanges the two energies.
* `SimpleGraph.Coloring.forall_adj_negOn_eq_conj_iff`,
  `SimpleGraph.Coloring.forall_adj_negOn_eq_neg_conj_iff`: it exchanges the invariant and the
  anti-invariant fields.
* `SimpleGraph.IsLinkFamily.isStarNormal_connectionMatrix_negOn_iff`,
  `SimpleGraph.IsLinkFamily.isHermitian_connectionMatrix_negOn_sq_iff`: for a family of links `A`
  with real or complex entries and a Hermitian field `D`, it exchanges the fields whose connection
  matrix is normal and those for which its square is Hermitian.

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

section NegOn

variable {M : Type*}

/-- The function `D` negated on the colour class `true` of a two-colouring `c`, and unchanged on the
other class. -/
def negOn [Neg M] (c : G.Coloring Bool) (D : V → M) : V → M :=
  fun v ↦ if c v then -D v else D v

/-- The value at `v` of a function negated on one colour class. -/
theorem negOn_apply [Neg M] (c : G.Coloring Bool) (D : V → M) (v : V) :
    c.negOn D v = if c v then -D v else D v := (rfl)

/-- On the colour class `true`, the function `negOn` takes the negated value. -/
@[simp]
theorem negOn_apply_of_eq_true [Neg M] (c : G.Coloring Bool) (D : V → M) {v : V}
    (h : c v = true) : c.negOn D v = -D v := by
  simp [negOn_apply, h]

/-- On the colour class `false`, the function `negOn` takes the original value. -/
@[simp]
theorem negOn_apply_of_eq_false [Neg M] (c : G.Coloring Bool) (D : V → M) {v : V}
    (h : c v = false) : c.negOn D v = D v := by
  simp [negOn_apply, h]

/-- Negating a function twice on the same colour class gives it back. -/
@[simp]
theorem negOn_negOn [InvolutiveNeg M] (c : G.Coloring Bool) (D : V → M) :
    c.negOn (c.negOn D) = D := by
  funext v
  simp only [negOn_apply]
  split_ifs <;> simp

/-- Negation on one colour class is an involution. -/
theorem negOn_involutive [InvolutiveNeg M] (c : G.Coloring Bool) :
    Function.Involutive (c.negOn : (V → M) → V → M) :=
  c.negOn_negOn

/-- Negation on one colour class, as a linear equivalence of the functions on the vertices with
itself. It is its own inverse. -/
def negOnLinearEquiv (R : Type*) [Semiring R] [AddCommGroup M] [Module R M]
    (c : G.Coloring Bool) : (V → M) ≃ₗ[R] (V → M) :=
  .ofInvolutive
    { toFun := c.negOn
      map_add' := fun D E ↦ by
        funext v
        simp only [negOn_apply, Pi.add_apply]
        split_ifs <;> simp [add_comm]
      map_smul' := fun r D ↦ by
        funext v
        simp only [negOn_apply, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
    c.negOn_involutive

/-- The linear equivalence `negOnLinearEquiv` acts as `negOn`. -/
@[simp]
theorem negOnLinearEquiv_apply (R : Type*) [Semiring R] [AddCommGroup M] [Module R M]
    (c : G.Coloring Bool) (D : V → M) : c.negOnLinearEquiv R D = c.negOn D := by
  simp only [negOnLinearEquiv, LinearEquiv.coe_ofInvolutive, LinearMap.coe_mk, AddHom.coe_mk]

/-- The linear equivalence `negOnLinearEquiv` is its own inverse. -/
@[simp]
theorem negOnLinearEquiv_symm (R : Type*) [Semiring R] [AddCommGroup M] [Module R M]
    (c : G.Coloring Bool) :
    (c.negOnLinearEquiv R : (V → M) ≃ₗ[R] (V → M)).symm = c.negOnLinearEquiv R := by
  refine LinearEquiv.ext fun D ↦ ?_
  rw [LinearEquiv.symm_apply_eq]
  simp only [negOnLinearEquiv_apply, negOn_negOn]

omit [Fintype n] in
/-- Negating a field of matrices on one colour class does not change which of its values are
Hermitian. -/
@[simp]
theorem isHermitian_negOn_iff {α : Type*} [AddGroup α] [StarAddMonoid α] (c : G.Coloring Bool)
    {D : V → Matrix n n α} {v : V} : (c.negOn D v).IsHermitian ↔ (D v).IsHermitian := by
  rw [negOn_apply]
  split_ifs
  exacts [isHermitian_neg_iff, .rfl]

end NegOn

section Edge

variable {α : Type*} [NonUnitalRing α] [Star α]

/-- Negating a field on one colour class turns the transport difference along an edge into the
transport sum, up to a sign. -/
private theorem negOn_sub_conj (c : G.Coloring Bool) (A : Matrix V V (Matrix n n α))
    (D : V → Matrix n n α) {i j : V} (h : G.Adj i j) :
    c.negOn D i - A i j * c.negOn D j * (A i j)ᴴ =
      if c i then -(D i + A i j * D j * (A i j)ᴴ) else D i + A i j * D j * (A i j)ᴴ := by
  have hc := c.valid h
  simp only [negOn_apply]
  cases hi : c i <;> cases hj : c j <;> simp_all [sub_eq_add_neg, add_comm]

/-- **Exchange of the edge equations.** Negation on one colour class of a bipartite graph turns the
fields that are anti-invariant under transport along the edges into the invariant ones. -/
theorem forall_adj_negOn_eq_conj_iff (c : G.Coloring Bool) {A : Matrix V V (Matrix n n α)}
    {D : V → Matrix n n α} :
    (∀ i j, G.Adj i j → c.negOn D i = A i j * c.negOn D j * (A i j)ᴴ) ↔
      ∀ i j, G.Adj i j → D i = -(A i j * D j * (A i j)ᴴ) := by
  refine forall₃_congr fun i j h ↦ ?_
  rw [← sub_eq_zero, c.negOn_sub_conj A D h, ← add_eq_zero_iff_eq_neg]
  split_ifs <;> simp only [neg_eq_zero]

/-- **Exchange of the edge equations.** Negation on one colour class of a bipartite graph turns the
fields that are invariant under transport along the edges into the anti-invariant ones. -/
theorem forall_adj_negOn_eq_neg_conj_iff (c : G.Coloring Bool) {A : Matrix V V (Matrix n n α)}
    {D : V → Matrix n n α} :
    (∀ i j, G.Adj i j → c.negOn D i = -(A i j * c.negOn D j * (A i j)ᴴ)) ↔
      ∀ i j, G.Adj i j → D i = A i j * D j * (A i j)ᴴ := by
  simpa only [negOn_negOn] using (c.forall_adj_negOn_eq_conj_iff (A := A) (D := c.negOn D)).symm

end Edge

section Energy

variable {𝕜 : Type*} [Fintype V] [NonUnitalSeminormedRing 𝕜] [Star 𝕜] [DecidableRel G.Adj]

/-- **Exchange of the energies on a bipartite graph.** The connection energy of a field negated on
one colour class is the opposite energy of the field. -/
@[simp]
theorem connectionEnergy_negOn (c : G.Coloring Bool) (A : Matrix V V (Matrix n n 𝕜))
    (D : V → Matrix n n 𝕜) :
    G.connectionEnergy A (c.negOn D) = G.oppositeEnergy A D := by
  rw [connectionEnergy_def, oppositeEnergy_def]
  congr! 5 with i _ j _ h
  rw [c.negOn_sub_conj A D h]
  split_ifs
  · rw [norm_neg]
  · rfl

/-- **Exchange of the energies on a bipartite graph.** The opposite energy of a field negated on one
colour class is the connection energy of the field. -/
@[simp]
theorem oppositeEnergy_negOn (c : G.Coloring Bool) (A : Matrix V V (Matrix n n 𝕜))
    (D : V → Matrix n n 𝕜) :
    G.oppositeEnergy A (c.negOn D) = G.connectionEnergy A D := by
  rw [← c.connectionEnergy_negOn, c.negOn_negOn]

end Energy

end Coloring

namespace IsLinkFamily

variable {𝕜 : Type*} [Fintype V] [DecidableEq V] [DecidableEq n] [RCLike 𝕜]
  {A : Matrix V V (Matrix n n 𝕜)} {D : V → Matrix n n 𝕜}

/-- **Normality and Hermitian squares on a bipartite graph.** For a Hermitian field `D`, the
connection matrix of the field negated on one colour class is normal if and only if the square of
the connection matrix of `D` is Hermitian. -/
theorem isStarNormal_connectionMatrix_negOn_iff (hA : G.IsLinkFamily A) (c : G.Coloring Bool)
    (hD : ∀ i, (D i).IsHermitian) :
    IsStarNormal (connectionMatrix (c.negOn D) A) ↔
      (connectionMatrix D A ^ 2).IsHermitian := by
  classical
  rw [hA.isStarNormal_connectionMatrix_iff_connectionEnergy_eq_zero
      fun i ↦ c.isHermitian_negOn_iff.2 (hD i),
    c.connectionEnergy_negOn, hA.isHermitian_connectionMatrix_sq_iff_oppositeEnergy_eq_zero hD]

/-- **Hermitian squares and normality on a bipartite graph.** For a Hermitian field `D`, the square
of the connection matrix of the field negated on one colour class is Hermitian if and only if the
connection matrix of `D` is normal. -/
theorem isHermitian_connectionMatrix_negOn_sq_iff (hA : G.IsLinkFamily A) (c : G.Coloring Bool)
    (hD : ∀ i, (D i).IsHermitian) :
    (connectionMatrix (c.negOn D) A ^ 2).IsHermitian ↔
      IsStarNormal (connectionMatrix D A) := by
  rw [← hA.isStarNormal_connectionMatrix_negOn_iff c fun i ↦ c.isHermitian_negOn_iff.2 (hD i),
    c.negOn_negOn]

end IsLinkFamily

end SimpleGraph
