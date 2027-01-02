/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Succ
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Basic

/-!
# The entries of the block inclusion are polynomial functions

The block inclusion `TauCeti.glBlockSucc : GL (Fin n) k →* GL (Fin (n + 1)) k` replaces a
matrix `g` by `diag(g, 1)`.  Each entry of `diag(g, 1)` is an entry of `g`, `0` or `1`, hence a
polynomial function of `g`.  This is the hypothesis under which
`TauCeti.Matrix.GeneralLinearGroup.comp_mem_of_mem_polynomialFunctions` and
`TauCeti.Matrix.GeneralLinearGroup.comp_mem_rationalFunctions` pull polynomial and rational
functions back along the inclusion.

## Main results

* `TauCeti.Matrix.GeneralLinearGroup.entry_glBlockSucc_mem_polynomialFunctions`: the matrix entries
  of the block inclusion are polynomial functions.
-/

public section

open Matrix

universe u

namespace TauCeti

namespace Matrix.GeneralLinearGroup

variable {k : Type u} [CommSemiring k] {n : ℕ}

/-- **Every matrix entry of the block inclusion `g ↦ diag(g, 1)` is a polynomial function of `g`**:
it is an entry of `g`, zero or one. -/
theorem entry_glBlockSucc_mem_polynomialFunctions (i j : Fin (n + 1)) :
    (fun g : GL (Fin n) k ↦ (glBlockSucc k n g : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) k) i j) ∈
      polynomialFunctions k n := by
  simp only [coe_glBlockSucc]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp only [blockSucc_last_last]; exact one_mem _
    | cast j => simp only [blockSucc_last_castSucc]; exact zero_mem _
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp only [blockSucc_castSucc_last]; exact zero_mem _
    | cast j => simpa only [blockSucc_castSucc_castSucc] using entry_mem_polynomialFunctions i j

end Matrix.GeneralLinearGroup

end TauCeti
