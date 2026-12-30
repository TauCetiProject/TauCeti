/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Int.Cast.Lemmas

/-!
# Entrywise maps and extensionality of matrices

This file complements `Matrix.map_injective` from Mathlib with its surjective counterpart, adds
composition and linearity lemmas for `Matrix.map` (`Matrix.map_map_intCastRingHom` and
`Matrix.map_sum_smul`), and provides an extensionality lemma for matrices indexed by `Fin (m + 1)`
and `Fin (n + 1)`.

## Main results

* `Matrix.map_map_surjInv`, `Matrix.map_surjective`: applying a surjective function entrywise is
  surjective on matrices. The lift by the chosen section `Function.surjInv` commutes with
  transposition, so it lifts symmetric matrices to symmetric matrices.
* `Matrix.map_map_intCastRingHom`: composing an entrywise integer cast with any additive unital map
  yields the integer cast into the target ring.
* `Matrix.map_sum_smul`: applying an additive and multiplicative map entrywise to a linear
  combination of matrices applies it to the coefficients and to the matrices.
* `Matrix.ext_fin_succ`: matrices indexed by `Fin (m + 1)` and `Fin (n + 1)` are equal when their
  four blocks agree.
-/

public section

namespace Matrix

section Map

variable {m n : Type*}

/-- Lifting a matrix entrywise along the section `Function.surjInv hf` of a surjective `f` and
applying `f` again gives back the matrix. -/
theorem map_map_surjInv {α β : Type*} {f : α → β} (hf : Function.Surjective f) (M : Matrix m n β) :
    (M.map (Function.surjInv hf)).map f = M :=
  ext fun i j => Function.surjInv_eq hf (M i j)

/-- Applying a surjective function entrywise is surjective on matrices. -/
theorem map_surjective {α β : Type*} {f : α → β} (hf : Function.Surjective f) :
    Function.Surjective fun M : Matrix m n α => M.map f := fun M =>
  ⟨_, map_map_surjInv hf M⟩

/-- Composing an entrywise integer cast with any additive unital map yields the integer cast into
the target ring. -/
theorem map_map_intCastRingHom {R S F : Type*} [NonAssocRing R] [NonAssocRing S]
    [FunLike F R S] [AddHomClass F R S] [OneHomClass F R S] (φ : F) (B : Matrix m n ℤ) :
    (B.map (Int.castRingHom R)).map φ = B.map (Int.castRingHom S) := by
  ext i j
  simpa using map_intCast' (AddMonoidHom.mk' φ (map_add φ)) (map_one φ) (B i j)

/-- Applying an additive and multiplicative map `f` entrywise to a linear combination of matrices
applies `f` to the coefficients and to the matrices. -/
@[simp]
theorem map_sum_smul {α β F κ : Type*} [AddCommMonoid α] [AddCommMonoid β] [Mul α] [Mul β]
    [FunLike F α β] [AddMonoidHomClass F α β] [MulHomClass F α β] (f : F) (s : Finset κ)
    (c : κ → α) (M : κ → Matrix m n α) :
    (∑ k ∈ s, c k • M k).map f = ∑ k ∈ s, f (c k) • (M k).map f := by
  ext i j
  simp [Matrix.sum_apply]

end Map

/-- Two matrices indexed by `Fin (m + 1)` and `Fin (n + 1)` are equal when their four blocks
agree: the corner `(0, 0)`, the rest of row `0`, the rest of column `0`, and the indices
`(Fin.succ, Fin.succ)`. -/
theorem ext_fin_succ {m n : ℕ} {α : Type*} {M N : Matrix (Fin (m + 1)) (Fin (n + 1)) α}
    (h₀₀ : M 0 0 = N 0 0) (h₀ₛ : ∀ j : Fin n, M 0 j.succ = N 0 j.succ)
    (hₛ₀ : ∀ i : Fin m, M i.succ 0 = N i.succ 0)
    (hₛₛ : ∀ (i : Fin m) (j : Fin n), M i.succ j.succ = N i.succ j.succ) :
    M = N := by
  ext p q
  induction p using Fin.cases <;> induction q using Fin.cases
  exacts [h₀₀, h₀ₛ _, hₛ₀ _, hₛₛ _ _]

end Matrix
