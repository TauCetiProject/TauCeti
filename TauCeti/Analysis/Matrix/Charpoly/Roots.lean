/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Norms of characteristic roots

Over a normed field, the norm of the determinant of a square matrix is the product of the norms of
its characteristic roots in any algebraically closed normed extension, counted with algebraic
multiplicity. For a real matrix, `|det A|` is the product of the moduli of its complex
characteristic roots.

## Main declarations

* `Matrix.norm_det_eq_prod_map_norm_aroots_charpoly`: `‖det A‖ = ∏ ‖λ‖` over the characteristic
  roots `λ` of `A` in an algebraically closed normed extension.
-/

public section

open Polynomial

namespace Matrix

/-- The norm of the determinant of a square matrix over a normed field `K` is the product of the
norms of its characteristic roots in an algebraically closed normed `K`-algebra `Ω`, counted with
algebraic multiplicity. For a real matrix and `Ω = ℂ`, `|det A|` is the product of the moduli of
its complex characteristic roots. -/
theorem norm_det_eq_prod_map_norm_aroots_charpoly {n K Ω : Type*} [Fintype n] [DecidableEq n]
    [NormedField K] [NormedField Ω] [NormedAlgebra K Ω] [IsAlgClosed Ω] (A : Matrix n n K) :
    ‖A.det‖ = ((A.charpoly.aroots Ω).map (‖·‖)).prod := by
  rw [← norm_algebraMap' Ω, RingHom.map_det, RingHom.mapMatrix_apply,
    det_eq_prod_roots_charpoly, roots_charpoly_map_eq_aroots, Multiset.norm_prod]

end Matrix
