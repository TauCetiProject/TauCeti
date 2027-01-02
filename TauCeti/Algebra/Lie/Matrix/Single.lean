/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Matrix.Basis

import Mathlib.Tactic.NoncommRing

/-!
# Commutators of matrix units

This file computes brackets of single-entry matrices over an arbitrary ring. The basic
`Matrix.lie_single_single` formula gives the two possible compositions of matrix units. Its
specializations express off-diagonal units and diagonal differences as commutators, and compute
their brackets used in standard `sl₂` triples. The double-bracket identity
`Matrix.lie_single_lie_single_of_ne` extracts one matrix entry, which is useful for studying
ideals of matrix Lie algebras.

These identities concern the underlying Lie ring, so they do not require commutative coefficients
or a choice of scalar ring for a Lie algebra. Under any Lie homomorphism
`f : Matrix n n K →ₗ⁅K⁆ A` into an associative `K`-algebra, `LieHom.map_single_mul_sub_mul`
specializes `Matrix.lie_single_single` to the commutator `f Eₐb * f E_cd - f E_cd * f Eₐb`, and
`LieHom.commute_map_single_sum_mul_single` shows that `f (Eᵢⱼ)` with `i, j ∈ S` commutes with the
block Casimir sum `∑ a ∈ S, ∑ b ∈ S, f (Eₐb) * f (E_ba)`.

For a representation `ρ` of `Matrix n n R`, a word of index pairs acts by the ordered product of the
corresponding matrix units (`TauCeti.matrixWordAction`).
-/

public section

namespace Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [Ring R] {n : Type*} [DecidableEq n] [Fintype n]

/-- The commutator of two single-entry matrices is the difference of the two possible
composites. -/
@[simp]
theorem lie_single_single (a b i j : n) (c d : R) :
    ⁅single a b c, single i j d⁆ =
      (if b = i then single a j (c * d) else 0) -
        if j = a then single i b (d * c) else 0 := by
  rw [LieRing.of_associative_ring_bracket]
  by_cases hbi : b = i
  · subst i
    by_cases hja : j = a
    · subst j
      rw [single_mul_single_same, single_mul_single_same]
      simp
    · rw [single_mul_single_same, single_mul_single_of_ne (h := hja)]
      simp [hja]
  · by_cases hja : j = a
    · subst j
      rw [single_mul_single_of_ne (h := hbi), single_mul_single_same]
      simp [hbi]
    · rw [single_mul_single_of_ne (h := hbi), single_mul_single_of_ne (h := hja)]
      simp [hbi, hja]

/-- An off-diagonal matrix unit is a commutator: `Eᵢⱼ = ⁅Eᵢᵢ, Eᵢⱼ⁆` when `i ≠ j`. -/
theorem lie_single_self_single_of_ne {i j : n} (hij : i ≠ j) (c : R) :
    ⁅single i i (1 : R), single i j c⁆ = single i j c := by
  rw [LieRing.of_associative_ring_bracket, single_mul_single_same,
    single_mul_single_of_ne (h := Ne.symm hij), one_mul, sub_zero]

/-- A difference of diagonal matrix units is a commutator: `Eᵢᵢ - Eⱼⱼ = ⁅Eᵢⱼ, Eⱼᵢ⁆`. -/
theorem lie_single_single_eq_sub (i j : n) (c : R) :
    ⁅single i j c, single j i (1 : R)⁆ = single i i c - single j j c := by
  rw [LieRing.of_associative_ring_bracket, single_mul_single_same, single_mul_single_same, mul_one,
    one_mul]

/-- A difference of diagonal matrix units doubles the matrix unit between them. -/
theorem lie_single_self_sub_single_self_single {p q : n} (hpq : p ≠ q) (c : R) :
    ⁅single p p (1 : R) - single q q (1 : R), single p q c⁆ = single p q (2 * c) := by
  simp [sub_lie, lie_single_single, hpq.symm, two_mul, single_add]

/-- Bracketing twice against an off-diagonal matrix unit isolates the transposed entry. -/
theorem lie_single_lie_single_of_ne {i j : n} (hij : i ≠ j) (x : Matrix n n R) :
    ⁅single j i (1 : R), ⁅single j i (1 : R), x⁆⁆ = single j i (-(2 * x i j)) := by
  have hsq : single j i (1 : R) * single j i (1 : R) = 0 := by
    rw [single_mul_single_of_ne (h := hij)]
  have hmid : single j i (1 : R) * x * single j i (1 : R) = single j i (x i j) := by
    simp [single_mul_mul_single]
  simp only [LieRing.of_associative_ring_bracket, mul_sub, sub_mul, ← mul_assoc,
    hsq, zero_mul, hmid, zero_sub]
  rw [mul_assoc x, hsq]
  simp [two_mul, single_add, single_neg, sub_eq_add_neg]

/-- In any associative `K`-algebra `A`, the commutator of the images of two matrix units under a
Lie homomorphism `Matrix n n K →ₗ⁅K⁆ A` is `(if b = c then f (E a d) else 0) -
(if d = a then f (E c b) else 0)`. -/
theorem _root_.LieHom.map_single_mul_sub_mul {K : Type*} [CommRing K] {n : Type*}
    [Fintype n] [DecidableEq n] {A : Type*} [Ring A] [Algebra K A] (f : Matrix n n K →ₗ⁅K⁆ A)
    (a b c d : n) :
    f (Matrix.single a b 1) * f (Matrix.single c d 1) -
        f (Matrix.single c d 1) * f (Matrix.single a b 1) =
      (if b = c then f (Matrix.single a d 1) else 0) -
        (if d = a then f (Matrix.single c b 1) else 0) := by
  rw [← LieRing.of_associative_ring_bracket, ← f.map_lie, Matrix.lie_single_single, map_sub]
  simp only [apply_ite f, map_zero, mul_one]

/-- The matrix-unit commutator evaluated on a vector. -/
theorem _root_.LieHom.map_single_mul_sub_mul_apply {R n M : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] [AddCommGroup M] [Module R M] (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M)
    (a b c d : n) (v : M) :
    ρ (single a b 1) (ρ (single c d 1) v) - ρ (single c d 1) (ρ (single a b 1) v) =
      (if b = c then ρ (single a d 1) v else 0) - (if d = a then ρ (single c b 1) v else 0) := by
  simpa only [LinearMap.sub_apply, mul_apply_eq_comp, apply_ite (fun T : Module.End R M ↦ T v),
    LinearMap.zero_apply] using LinearMap.congr_fun (ρ.map_single_mul_sub_mul a b c d) v

/-- In any associative `K`-algebra `A`, the image `f (Eᵢⱼ)` of a matrix unit with `i, j ∈ S`
commutes with the block Casimir sum `∑ a ∈ S, ∑ b ∈ S, f (Eₐb) * f (E_ba)`. -/
theorem _root_.LieHom.commute_map_single_sum_mul_single {K : Type*} [CommRing K] {n : Type*}
    [Fintype n] [DecidableEq n] {A : Type*} [Ring A] [Algebra K A] (f : Matrix n n K →ₗ⁅K⁆ A)
    (S : Finset n) {i j : n} (hi : i ∈ S) (hj : j ∈ S) :
    Commute (f (Matrix.single i j 1))
      (∑ a ∈ S, ∑ b ∈ S, f (Matrix.single a b 1) * f (Matrix.single b a 1)) := by
  rw [Commute, SemiconjBy, ← sub_eq_zero, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hleibniz (a b : n) :
      f (Matrix.single i j 1) * (f (Matrix.single a b 1) * f (Matrix.single b a 1)) -
        f (Matrix.single a b 1) * f (Matrix.single b a 1) * f (Matrix.single i j 1) =
      (f (Matrix.single i j 1) * f (Matrix.single a b 1) -
          f (Matrix.single a b 1) * f (Matrix.single i j 1)) * f (Matrix.single b a 1) +
        f (Matrix.single a b 1) * (f (Matrix.single i j 1) * f (Matrix.single b a 1) -
          f (Matrix.single b a 1) * f (Matrix.single i j 1)) := by
    noncomm_ring
  simp_rw [hleibniz, f.map_single_mul_sub_mul]
  simp only [sub_mul, mul_sub, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [hi, hj, eq_comm]

end Matrix

namespace TauCeti

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R n M : Type*} [CommRing R] [Fintype n] [DecidableEq n] [AddCommGroup M] [Module R M]

/-- The ordered product of matrix-unit actions in a word. -/
def matrixWordAction (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M) (w : List (n × n)) : Module.End R M :=
  (w.map fun p ↦ ρ (single p.1 p.2 1)).prod

variable (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M)

/-- The empty word acts as the identity. -/
@[simp]
theorem matrixWordAction_nil_apply (y : M) : matrixWordAction ρ [] y = y := by
  simp [matrixWordAction]

/-- Prepending a letter composes its action on the left. -/
@[simp]
theorem matrixWordAction_cons_apply (a : n × n) (w : List (n × n)) (y : M) :
    matrixWordAction ρ (a :: w) y = ρ (single a.1 a.2 1) (matrixWordAction ρ w y) := by
  simp [matrixWordAction]

/-- Concatenation composes the actions in word order. -/
@[simp]
theorem matrixWordAction_append_apply (w u : List (n × n)) (y : M) :
    matrixWordAction ρ (w ++ u) y = matrixWordAction ρ w (matrixWordAction ρ u y) := by
  simp [matrixWordAction]

end TauCeti
