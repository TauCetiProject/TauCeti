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
`1`, and anticommutes with `G.adjMatrix R` over any `NonAssocRing R`.
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- The diagonal `±1` sign matrix associated to a proper two-colouring `c : G.Coloring Bool`. -/
def coloringSign (R : Type*) [Zero R] [One R] [Neg R] {G : SimpleGraph V} (c : G.Coloring Bool) :
    Matrix V V R :=
  diagonal fun x => if c x then -1 else 1

@[simp]
theorem coloringSign_apply (R : Type*) [Zero R] [One R] [Neg R] {G : SimpleGraph V}
    (c : G.Coloring Bool) (i j : V) :
    coloringSign R c i j = if i = j then (if c i then -1 else 1) else 0 := by
  simp [coloringSign, diagonal_apply]

/-- The colouring sign matrix is symmetric. -/
theorem coloringSign_isSymm (R : Type*) [Zero R] [One R] [Neg R] {G : SimpleGraph V}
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
  have hS := coloringSign_isSymm R c
  rw [hS.dotProduct_mulVec_comm, mulVec_mulVec, coloringSign_mul_self, one_mulVec]

/-- For a proper two-colouring, `S v` is orthogonal to `A v`: `⟨S v, A v⟩ = 0`. -/
theorem coloringSign_mulVec_dotProduct_adjMatrix_mulVec (R : Type*) [CommRing R]
    [NoZeroDivisors R] [CharZero R] {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.Coloring Bool) (v : V → R) :
    (coloringSign R c *ᵥ v) ⬝ᵥ (G.adjMatrix R *ᵥ v) = 0 := by
  have hS := coloringSign_isSymm R c
  have hA : (G.adjMatrix R).IsSymm := transpose_adjMatrix _
  have h : (coloringSign R c *ᵥ v) ⬝ᵥ (G.adjMatrix R *ᵥ v) =
      -((coloringSign R c *ᵥ v) ⬝ᵥ (G.adjMatrix R *ᵥ v)) := by
    calc (coloringSign R c *ᵥ v) ⬝ᵥ (G.adjMatrix R *ᵥ v)
        = v ⬝ᵥ ((coloringSign R c * G.adjMatrix R) *ᵥ v) := by
          rw [← mulVec_mulVec, hS.dotProduct_mulVec_comm, dotProduct_comm]
      _ = -(v ⬝ᵥ (G.adjMatrix R *ᵥ (coloringSign R c *ᵥ v))) := by
          rw [coloringSign_mul_adjMatrix, neg_mulVec, mulVec_mulVec, dotProduct_neg]
      _ = -((coloringSign R c *ᵥ v) ⬝ᵥ (G.adjMatrix R *ᵥ v)) := by
          rw [hA.dotProduct_mulVec_comm]
  exact self_eq_neg.mp h

end SimpleGraph
