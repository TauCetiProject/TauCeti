/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Succ
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Comp

/-!
# Polynomial and rational functions under the block inclusion

The block inclusion `TauCeti.glBlockSucc : GL (Fin n) k →* GL (Fin (n + 1)) k` replaces a
matrix `g` by `diag(g, 1)`.  Each entry of `diag(g, 1)` is an entry of `g`, `0` or `1`, hence a
polynomial function of `g`.  Consequently polynomial and rational functions pull back along the
inclusion, by the general results on maps with polynomial or rational entries.

## Main results

* `TauCeti.Matrix.GeneralLinearGroup.entry_glBlockSucc_mem_polynomialFunctions`: the matrix entries
  of the block inclusion are polynomial functions.
* `TauCeti.Matrix.GeneralLinearGroup.comp_glBlockSucc_mem_polynomialFunctions` and
  `TauCeti.Matrix.GeneralLinearGroup.comp_glBlockSucc_mem_rationalFunctions`: polynomial and
  rational functions pull back along the block inclusion.
-/

public section

open Matrix

universe u

namespace TauCeti

namespace Matrix.GeneralLinearGroup

section CommSemiring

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

/-- **A polynomial function pulls back to a polynomial function along the block inclusion.** -/
theorem comp_glBlockSucc_mem_polynomialFunctions
    {f : GL (Fin (n + 1)) k → k} (hf : f ∈ polynomialFunctions k (n + 1)) :
    (fun g => f (glBlockSucc k n g)) ∈ polynomialFunctions k n :=
  comp_mem_polynomialFunctions hf entry_glBlockSucc_mem_polynomialFunctions

end CommSemiring

section CommRing

variable {k : Type u} [CommRing k] {n : ℕ}

/-- **A rational function pulls back to a rational function along the block inclusion.** -/
theorem comp_glBlockSucc_mem_rationalFunctions
    {f : GL (Fin (n + 1)) k → k} (hf : f ∈ rationalFunctions k (n + 1)) :
    (fun g => f (glBlockSucc k n g)) ∈ rationalFunctions k n :=
  comp_mem_rationalFunctions hf fun i j ↦
    polynomialFunctions_le_rationalFunctions (entry_glBlockSucc_mem_polynomialFunctions i j)

end CommRing

end Matrix.GeneralLinearGroup

end TauCeti
