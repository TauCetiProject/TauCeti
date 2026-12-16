/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Basic.Real.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Data.Matrix.DotProduct

/-!
# The staggered mass on a properly two-coloured finite graph

On a finite simple graph `G` with a proper two-colouring `c : G.Coloring Bool`, the diagonal sign
matrix `S = coloringSign R c` (`-1` on `true`, `1` on `false`) satisfies `S * S = 1` and
anticommutes with the adjacency matrix `A = G.adjMatrix R`: `S * A = -(A * S)` over any
`NonAssocRing R`.

Over `ℝ`, this gives `‖(m S - t A) v‖² = m² ‖v‖² + t² ‖A v‖²`, so every eigenvalue `E` of the
staggered (Kogut–Susskind) Hamiltonian `m • coloringSign ℝ c - t • G.adjMatrix ℝ` satisfies
`|m| ≤ |E|`.

## Main results

- `SimpleGraph.coloringSign` : the `±1` diagonal sign matrix of a `Bool`-colouring.
- `SimpleGraph.coloringSign_mul_self` : `S * S = 1`.
- `SimpleGraph.coloringSign_mul_adjMatrix` : `S * G.adjMatrix R = -(G.adjMatrix R * S)`.
- `SimpleGraph.coloringSign_sub_adjMatrix_mulVec_dotProduct_self` :
  `‖(m S - t A) v‖² = m² ‖v‖² + t² ‖A v‖²`.
- `SimpleGraph.abs_le_abs_of_coloringSign_sub_adjMatrix_mulVec` : `|m| ≤ |E|` for every
  eigenvalue `E` of `m S - t A`.

## References

* J. Kogut and L. Susskind, *Hamiltonian formulation of Wilson's lattice gauge theories*,
  Phys. Rev. D 11 (1975), 395–408, §II, eq. (2.3b).
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.3.6.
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

variable [Fintype V]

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

private theorem coloringSign_mulVec_dotProduct_self {G : SimpleGraph V}
    (c : G.Coloring Bool) (v : V → ℝ) :
    (coloringSign ℝ c *ᵥ v) ⬝ᵥ (coloringSign ℝ c *ᵥ v) = v ⬝ᵥ v := by
  have hS : (coloringSign ℝ c).IsSymm := by
    rw [coloringSign]
    exact isSymm_diagonal _
  rw [hS.dotProduct_mulVec_comm, mulVec_mulVec, coloringSign_mul_self, one_mulVec]

private theorem coloringSign_mulVec_dotProduct_adjMatrix_mulVec {G : SimpleGraph V}
    [DecidableRel G.Adj] (c : G.Coloring Bool) (v : V → ℝ) :
    (coloringSign ℝ c *ᵥ v) ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = 0 := by
  have hS : (coloringSign ℝ c).IsSymm := by
    rw [coloringSign]
    exact isSymm_diagonal _
  have hA : (G.adjMatrix ℝ).IsSymm := transpose_adjMatrix _
  have h : (coloringSign ℝ c *ᵥ v) ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) =
      -((coloringSign ℝ c *ᵥ v) ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)) := by
    calc (coloringSign ℝ c *ᵥ v) ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)
        = v ⬝ᵥ ((coloringSign ℝ c * G.adjMatrix ℝ) *ᵥ v) := by
          rw [← mulVec_mulVec, hS.dotProduct_mulVec_comm, dotProduct_comm]
      _ = -(v ⬝ᵥ (G.adjMatrix ℝ *ᵥ (coloringSign ℝ c *ᵥ v))) := by
          rw [coloringSign_mul_adjMatrix, neg_mulVec, mulVec_mulVec, dotProduct_neg]
      _ = -((coloringSign ℝ c *ᵥ v) ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)) := by
          rw [hA.dotProduct_mulVec_comm]
  linarith

/-- Norm-squared identity `‖(m S - t A) v‖² = m² ‖v‖² + t² ‖A v‖²`. -/
theorem coloringSign_sub_adjMatrix_mulVec_dotProduct_self {G : SimpleGraph V}
    [DecidableRel G.Adj] (c : G.Coloring Bool) (t m : ℝ) (v : V → ℝ) :
    ((m • coloringSign ℝ c - t • G.adjMatrix ℝ) *ᵥ v) ⬝ᵥ
        ((m • coloringSign ℝ c - t • G.adjMatrix ℝ) *ᵥ v) =
      m ^ 2 * (v ⬝ᵥ v) + t ^ 2 * ((G.adjMatrix ℝ *ᵥ v) ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)) := by
  have h0 := coloringSign_mulVec_dotProduct_adjMatrix_mulVec c v
  have h1 := coloringSign_mulVec_dotProduct_self c v
  rw [dotProduct_comm] at h0
  simp only [sub_mulVec, smul_mulVec, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (coloringSign ℝ c *ᵥ v), h0, h1,
    coloringSign_mulVec_dotProduct_adjMatrix_mulVec]
  ring

/-- **Spectral gap.** Every eigenvalue `E` of `m • coloringSign ℝ c - t • G.adjMatrix ℝ` satisfies
`|m| ≤ |E|`. -/
theorem abs_le_abs_of_coloringSign_sub_adjMatrix_mulVec {G : SimpleGraph V}
    [DecidableRel G.Adj] (c : G.Coloring Bool) {t m E : ℝ} {v : V → ℝ}
    (hv : v ≠ 0) (hE : (m • coloringSign ℝ c - t • G.adjMatrix ℝ) *ᵥ v = E • v) :
    |m| ≤ |E| := by
  have h := coloringSign_sub_adjMatrix_mulVec_dotProduct_self c t m v
  rw [hE, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  have hvv : 0 < v ⬝ᵥ v := (dotProduct_self_nonneg v).lt_of_ne' (dotProduct_self_eq_zero.not.mpr hv)
  have hAA := dotProduct_self_nonneg (G.adjMatrix ℝ *ᵥ v)
  rw [← sq_le_sq]
  nlinarith [sq_nonneg t]

end SimpleGraph
