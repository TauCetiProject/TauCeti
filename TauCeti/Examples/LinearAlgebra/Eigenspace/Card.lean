/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.LinearAlgebra.Eigenspace.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Diagonalizable `2 × 2` matrices over `𝔽₂`

Of the `16` matrices of size `2` over `𝔽₂`, exactly `8` are diagonalizable: `0`, `1` and the `6`
conjugates of `diag(0, 1)`. The generating function gives this number as
`|GL₂(𝔽₂)| · [X²] (1 + X + X² / 6)² = 6 · (1 / 6 + 1 + 1 / 6)`.
-/

public section

open Matrix Module.End PowerSeries

namespace TauCeti.DiagonalizableCountExamples

/-- Exactly `8` of the `2 × 2` matrices over `𝔽₂` are diagonalizable. -/
theorem natCard_diagonalizable_zmod_two_fin_two :
    Nat.card {M : Matrix (Fin 2) (Fin 2) (ZMod 2) //
      ⨆ μ : ZMod 2, eigenspace (toLin' M) μ = ⊤} = 8 := by
  have h := congrArg (coeff 2) (diagonalizable_genFun (ZMod 2))
  have h0 : Nat.card (GL (Fin 0) (ZMod 2)) = 1 := by rw [natCard_GL, Nat.card_zmod]; simp
  have h1 : Nat.card (GL (Fin 1) (ZMod 2)) = 1 := by rw [natCard_GL, Nat.card_zmod]; simp
  have h2 : Nat.card (GL (Fin 2) (ZMod 2)) = 6 :=
    natCard_GL_fin_two_of_card_eq_two (Nat.card_zmod 2)
  rw [Nat.card_zmod, sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_mk, Nat.sub_zero,
    Nat.reduceSub, h0, h1, h2, Nat.cast_ofNat, Nat.cast_one] at h
  rw [div_eq_iff (by norm_num)] at h
  norm_num only at h
  exact_mod_cast h

end TauCeti.DiagonalizableCountExamples
