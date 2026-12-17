/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.DotProduct
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic

/-!
# Diagonal sign matrix of a proper two-colouring

On a finite simple graph `G` with a proper two-colouring `c : G.Coloring Bool`, the diagonal sign
matrix `SimpleGraph.coloringSign R c` (`-1` on `true`, `1` on `false`) is symmetric, squares to
`1`, and anticommutes with `G.adjMatrix R` over any `NonAssocRing R`. Over any commutative ring it
is an isometry for the dot product and `S v` is orthogonal to `G.adjMatrix R *ᵥ v`.
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- The diagonal `±1` sign matrix associated to a proper two-colouring `c : G.Coloring Bool`. -/
def coloringSign (R : Type*) [Zero R] [One R] [Neg R] {G : SimpleGraph V} (c : G.Coloring Bool) :
    Matrix V V R :=
  diagonal fun x => if c x then -1 else 1

theorem coloringSign_def (R : Type*) [Zero R] [One R] [Neg R] {G : SimpleGraph V}
    (c : G.Coloring Bool) :
    coloringSign R c = diagonal fun x => if c x then -1 else 1 := by
  rw [coloringSign]

@[simp]
theorem coloringSign_apply (R : Type*) [Zero R] [One R] [Neg R] {G : SimpleGraph V}
    (c : G.Coloring Bool) (i j : V) :
    coloringSign R c i j = if i = j then (if c i then -1 else 1) else 0 := by
  simp [coloringSign, diagonal_apply]

/-- The colouring sign matrix is symmetric. -/
theorem isSymm_coloringSign (R : Type*) [Zero R] [One R] [Neg R] {G : SimpleGraph V}
    (c : G.Coloring Bool) :
    (coloringSign R c).IsSymm :=
  isSymm_diagonal _

variable [Fintype V]

/-- Action of `coloringSign R c` on a vector `v : V → R`. -/
@[simp]
theorem coloringSign_mulVec (R : Type*) [NonAssocRing R] {G : SimpleGraph V}
    (c : G.Coloring Bool) (v : V → R) (x : V) :
    (coloringSign R c *ᵥ v) x = (if c x then -1 else 1) * v x := by
  simp [coloringSign, mulVec_diagonal]

/-- The colouring sign matrix squares to the identity. -/
@[simp]
theorem coloringSign_mul_self (R : Type*) [NonAssocRing R] {G : SimpleGraph V}
    (c : G.Coloring Bool) :
    coloringSign R c * coloringSign R c = 1 := by
  rw [coloringSign, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  cases c x <;> simp

/-- For a proper two-colouring, `coloringSign R c` anticommutes with `G.adjMatrix R`. -/
theorem coloringSign_mul_adjMatrix (R : Type*) [NonAssocRing R] {G : SimpleGraph V}
    [DecidableRel G.Adj] (c : G.Coloring Bool) :
    coloringSign R c * G.adjMatrix R = -(G.adjMatrix R * coloringSign R c) :=
  G.diagonal_mul_adjMatrix_eq_neg_adjMatrix_mul_diagonal fun _ _ h => by
    have hc := c.valid h
    cases hu : c _ <;> cases hv : c _ <;> simp_all

/-- The colouring sign matrix is an isometry for the dot product: `‖S v‖² = ‖v‖²`. -/
theorem coloringSign_mulVec_dotProduct_self (R : Type*) [CommRing R] {G : SimpleGraph V}
    (c : G.Coloring Bool) (v : V → R) :
    (coloringSign R c *ᵥ v) ⬝ᵥ (coloringSign R c *ᵥ v) = v ⬝ᵥ v := by
  have hS := isSymm_coloringSign R c
  rw [hS.dotProduct_mulVec_comm, mulVec_mulVec, coloringSign_mul_self, one_mulVec]

/-- For a proper two-colouring, `S v` is orthogonal to `A v`: `⟨S v, A v⟩ = 0`, over any
commutative ring. The terms for `(i, j)` and `(j, i)` cancel, since adjacent vertices have
opposite signs. -/
theorem coloringSign_mulVec_dotProduct_adjMatrix_mulVec (R : Type*) [CommRing R]
    {G : SimpleGraph V} [DecidableRel G.Adj] (c : G.Coloring Bool) (v : V → R) :
    (coloringSign R c *ᵥ v) ⬝ᵥ (G.adjMatrix R *ᵥ v) = 0 := by
  have hsum : (coloringSign R c *ᵥ v) ⬝ᵥ (G.adjMatrix R *ᵥ v) =
      ∑ p : V × V, (if c p.1 then (-1 : R) else 1) * v p.1 * (G.adjMatrix R p.1 p.2 * v p.2) := by
    simp only [dotProduct, coloringSign_mulVec]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Fintype.sum_prod_type]
  rw [hsum]
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ -
    by_cases h : G.Adj i j
    · have hc := c.valid h
      have h' : G.Adj j i := h.symm
      cases hi : c i <;> cases hj : c j <;> simp_all [adjMatrix_apply] <;> ring
    · have h' : ¬ G.Adj j i := fun h' => h h'.symm
      simp [adjMatrix_apply, h, h']
  · rintro ⟨i, j⟩ - hne heq
    have hij : i = j := (congrArg Prod.fst heq).symm
    subst hij
    simp [adjMatrix_apply] at hne
  · simp
  · simp

end SimpleGraph
