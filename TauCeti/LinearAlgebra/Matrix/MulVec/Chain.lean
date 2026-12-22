/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.LinearMap.Comp

/-!
# Mapping a chain of matrix–vector products

Using `Matrix.mulVecBilin ℕ ℕ` for the step maps in `LinearMap.compUpTo` gives a chain of
rectangular matrix–vector products even over non-unital coefficients. Applying a coefficient
homomorphism commutes with the chain; in particular this lets bounds be proved over the target
ring when the source has no norm.
-/

public section

open scoped Matrix

/-- Applying a non-unital ring homomorphism entrywise commutes with a chain of matrix–vector
products. -/
theorem NonUnitalRingHom.map_compUpTo_mulVecBilin {R S : Type*} [NonUnitalNonAssocSemiring R]
    [NonUnitalNonAssocSemiring S] {I : ℕ → Type*} [∀ j, Fintype (I j)]
    (f : R →ₙ+* S) (A : ∀ j, Matrix (I (j + 1)) (I j) R) (n : ℕ) (v : I 0 → R) :
    f ∘ LinearMap.compUpTo (fun j ↦ (A j).mulVecBilin ℕ ℕ) n v =
      LinearMap.compUpTo (fun j ↦ ((A j).map f).mulVecBilin ℕ ℕ) n (f ∘ v) := by
  induction n with
  | zero => simp only [LinearMap.compUpTo_zero_apply]
  | succ n ih =>
    simp only [LinearMap.compUpTo_succ_apply, Matrix.mulVecBilin_apply, ← ih]
    funext i
    simp only [Function.comp_apply, Matrix.mulVec_apply_eq_sum, Matrix.map_apply, map_sum, map_mul]
