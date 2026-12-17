/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.ColoringSign
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Matrix.DotProduct

/-!
# The staggered mass on a properly two-coloured finite graph

The anticommutation `S * A = -(A * S)` (`SimpleGraph.coloringSign_mul_adjMatrix`) gives, over any
commutative ring, `‖(m S - t A) v‖² = m² ‖v‖² + t² ‖A v‖²`; over `ℝ` every eigenvalue `E` of the
staggered (Kogut–Susskind) Hamiltonian `m • coloringSign ℝ c - t • G.adjMatrix ℝ` satisfies
`|m| ≤ |E|`.

## Main results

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

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Norm-squared identity `‖(m S - t A) v‖² = m² ‖v‖² + t² ‖A v‖²`, over any commutative ring. -/
theorem coloringSign_sub_adjMatrix_mulVec_dotProduct_self {R : Type*} [CommRing R]
    {G : SimpleGraph V} [DecidableRel G.Adj] (c : G.Coloring Bool) (t m : R) (v : V → R) :
    ((m • coloringSign R c - t • G.adjMatrix R) *ᵥ v) ⬝ᵥ
        ((m • coloringSign R c - t • G.adjMatrix R) *ᵥ v) =
      m ^ 2 * (v ⬝ᵥ v) + t ^ 2 * ((G.adjMatrix R *ᵥ v) ⬝ᵥ (G.adjMatrix R *ᵥ v)) := by
  have h0 := coloringSign_mulVec_dotProduct_adjMatrix_mulVec R c v
  have h1 := coloringSign_mulVec_dotProduct_self R c v
  simp only [sub_mulVec, smul_mulVec, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (G.adjMatrix R *ᵥ v) (coloringSign R c *ᵥ v)]
  linear_combination (-2 * m * t) * h0 + m ^ 2 * h1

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
