/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.HookLength.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# The two Macdonald hook products

The product shifting the leg by one normalizes the monic Macdonald function to its
integral form. The product shifting the arm by one occurs in the dual normalization.
Transposition exchanges them when the parameters are swapped. Both are polynomial in
the parameters, and both are nonzero at algebraically independent parameters.

See I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, second edition,
Chapter VI, §8, for the factors of the integral form.
-/

public section

open Finset MvPolynomial
open scoped Matrix

namespace YoungDiagram

variable {R : Type*} [CommRing R] (μ : YoungDiagram) (q t : R)

/-- The leg-shifted hook product multiplying the monic Macdonald function. -/
def macdonaldHook : R :=
  ∏ x ∈ μ.cells, (1 - q ^ μ.armLength x * t ^ (μ.legLength x + 1))

/-- The arm-shifted hook product multiplying the dual Macdonald function. -/
def macdonaldDualHook : R :=
  ∏ x ∈ μ.cells, (1 - q ^ (μ.armLength x + 1) * t ^ μ.legLength x)

theorem macdonaldHook_def :
    μ.macdonaldHook q t = ∏ x ∈ μ.cells, (1 - q ^ μ.armLength x * t ^ (μ.legLength x + 1)) :=
  (rfl)

theorem macdonaldDualHook_def :
    μ.macdonaldDualHook q t = ∏ x ∈ μ.cells, (1 - q ^ (μ.armLength x + 1) * t ^ μ.legLength x) :=
  (rfl)

@[simp]
theorem macdonaldHook_transpose : μ.transpose.macdonaldHook q t = μ.macdonaldDualHook t q := by
  simp [macdonaldHook_def, macdonaldDualHook_def, prod_cells_transpose, mul_comm]

@[simp]
theorem macdonaldDualHook_transpose : μ.transpose.macdonaldDualHook q t = μ.macdonaldHook t q := by
  rw [← macdonaldHook_transpose, transpose_transpose]

@[simp]
theorem macdonaldHook_zero_right : μ.macdonaldHook q 0 = 1 := by
  simp [macdonaldHook_def]

@[simp]
theorem macdonaldDualHook_zero_left : μ.macdonaldDualHook 0 t = 1 := by
  rw [← macdonaldHook_transpose, macdonaldHook_zero_right]

variable {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S]

@[simp]
theorem map_macdonaldHook (φ : F) :
    φ (μ.macdonaldHook q t) = μ.macdonaldHook (φ q) (φ t) := by
  simp [macdonaldHook_def]

@[simp]
theorem map_macdonaldDualHook (φ : F) :
    φ (μ.macdonaldDualHook q t) = μ.macdonaldDualHook (φ q) (φ t) := by
  rw [← macdonaldHook_transpose, map_macdonaldHook, macdonaldHook_transpose]

/-- At equal parameters the leg shift gives the ordinary hook exponents. -/
theorem macdonaldHook_self :
    μ.macdonaldHook q q = ∏ x ∈ μ.cells, (1 - q ^ μ.hookLength x) := by
  simp [macdonaldHook_def, hookLength_def, pow_add, mul_assoc]

/-- At equal parameters the arm shift gives the same ordinary hook exponents. -/
theorem macdonaldDualHook_self :
    μ.macdonaldDualHook q q = ∏ x ∈ μ.cells, (1 - q ^ μ.hookLength x) := by
  rw [← macdonaldHook_transpose, macdonaldHook_self, prod_cells_transpose]
  simp

/-- On a column the normalization is the product of 1 − tⁱ for i from one to the length. -/
theorem macdonaldHook_of_rowLen_le_one {μ : YoungDiagram} (h : μ.rowLen 0 ≤ 1) :
    μ.macdonaldHook q t = ∏ i ∈ range μ.card, (1 - t ^ (i + 1)) := by
  rw [macdonaldHook_def, cells_eq_of_rowLen_le_one h, prod_product,
    card_eq_colLen_of_rowLen_le_one h, ← prod_range_reflect]
  refine prod_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  have hr := (μ.rowLen_anti 0 (μ.colLen 0 - 1 - i) (Nat.zero_le _)).trans h
  simp only [prod_singleton, armLength_def, legLength_def, Nat.sub_zero,
    Nat.sub_eq_zero_of_le hr, pow_zero, one_mul]
  congr 2
  omega

variable {A : Type*} [CommRing A] [Nontrivial A] [Algebra A R] {q t : R}

/-- The leg-shifted product is nonzero at independent parameters. Its universal
polynomial has constant term one, so this needs no domain assumption on the target. -/
theorem macdonaldHook_ne_zero (hqt : AlgebraicIndependent A ![q, t]) :
    μ.macdonaldHook q t ≠ 0 := by
  intro h
  have hp : μ.macdonaldHook (X 0 : MvPolynomial (Fin 2) A) (X 1) = 0 := by
    apply hqt
    simpa using h
  simpa using congrArg (constantCoeff (σ := Fin 2) (R := A)) hp

/-- The arm-shifted product is nonzero at independent parameters. -/
theorem macdonaldDualHook_ne_zero (hqt : AlgebraicIndependent A ![q, t]) :
    μ.macdonaldDualHook q t ≠ 0 := by
  rw [← macdonaldHook_transpose]
  have hswap : ![q, t] ∘ Equiv.swap (0 : Fin 2) 1 = ![t, q] := by
    simp only [Matrix.cons_cons_comp_swap_zero_one]
  exact μ.transpose.macdonaldHook_ne_zero (hswap ▸ hqt.comp _ (Equiv.swap 0 1).injective)

end YoungDiagram
