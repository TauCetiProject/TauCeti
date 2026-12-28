/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.Submodule.Flag.Card
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Examples of flag counts over the field with two elements

In `𝔽₂³` there are `[3]_2! = 21 = 7 * 3` complete flags: `7` lines, each in `3` planes. Each of them
is the flag of `2 ^ 3 = 8` ordered bases, and `8 * 21 = 168` is the order of `GL₃(𝔽₂)`. The chains
`W₀ ≤ W₁` of type `(1, 0, 2)`, in which `W₀ = W₁` is a line, number `[3 1]_2 = 7`. The zero space
has exactly one complete flag.
-/

public section

open Finset Module TauCeti

/-- A complete flag of `𝔽₂³` is one of `7 * 3 = 21`. -/
example : Nat.card (Flag (Submodule (ZMod 2) (Fin 3 → ZMod 2))) = 21 := by
  rw [card_flag_submodule, finrank_fin_fun, Nat.card_zmod, qFactorial_def]
  decide

/-- A complete flag of `𝔽₂³` has `8` adapted bases. -/
example (Φ : Flag (Submodule (ZMod 2) (Fin 3 → ZMod 2))) :
    Nat.card {b : Basis (Fin 3) (ZMod 2) (Fin 3 → ZMod 2) // b.toFlag = Φ} = 8 := by
  rw [card_basis_toFlag_eq (finrank_fin_fun _), Nat.card_zmod]
  decide

/-- A part equal to `0` repeats a subspace: the chains of type `(1, 0, 2)` in `𝔽₂³` are the
`7` lines. -/
example : Nat.card {W : Fin 2 → Submodule (ZMod 2) (Fin 3 → ZMod 2) // Monotone W ∧
    ∀ i, finrank (ZMod 2) (W i) = ∑ j ∈ Iic i.castSucc, ![1, 0, 2] j} = 7 := by
  have h (i : Fin 3) : ∑ j ∈ Iic i, ![1, 0, 2] j = ![1, 1, 3] i := by decide +revert
  simp only [h]
  rw [card_partialFlag_eq_prod_gaussianBinomial ![1, 1, 3] (by simp)]
  simp [Fin.prod_univ_two, gaussianBinomial_succ_succ]

/-- The zero space has exactly one complete flag, over any finite field. -/
example (K : Type*) [Field K] [Finite K] :
    Nat.card (Flag (Submodule K (Fin 0 → K))) = 1 := by
  simp [card_flag_submodule]
