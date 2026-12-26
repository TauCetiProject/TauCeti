/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.QuantumMinor.MatrixUnitLieHom

import Mathlib.Tactic.Module
import TauCeti.Algebra.Ring.Units

/-!
# The `gl 2`-action of an Euler operator

A Lie algebra homomorphism from `gl 2 = Matrix (Fin 2) (Fin 2) R` to an associative `R`-algebra
`A` is given by a family `!![a, u; w, d]` satisfying the matrix-unit relations
(`Matrix.HasMatrixUnitLieRelations.toLieHom`). For `2 × 2` families these are the six
commutation relations of the matrix units `E₀₀, E₁₁, E₀₁, E₁₀`
(`Matrix.hasMatrixUnitLieRelations_fin_two_iff`).

The main example is the infinitesimal action of `gl 2` on the `(φ, Γ)`-module `D_rig(V)` of a
two-dimensional `p`-adic Galois representation `V`, in the `P`-finite Kirillov model of the
`p`-adic local Langlands correspondence. There `∇` is the operator of the Lie algebra of `Γ` and
`t` is Fontaine's `2πi`, so that `∇ t = t (∇ + 1)`. Writing `a⁺, a⁻, u⁺, u⁻` for the images of
`E₀₀, E₁₁, E₀₁, E₁₀`, the action is

`a⁺ = ∇`, `a⁻ = k - 1 - ∇`, `u⁺ = t`, `u⁻ = -t⁻¹ (∇ - a)(∇ - b)`,

where `a` and `b` are the generalized Hodge–Tate weights of `V` and `k = a + b`. Here this is done
abstractly, for elements `N` and `t` of an associative algebra with `t` invertible and
`N t = t (N + 1)` (`TauCeti.glTwoLieHomOfEuler`); for `D_rig(V)` one takes `A` to be the
endomorphisms of `D_rig(V)[1/t]`. The operators involve only the trace `k = a + b` and the
determinant `e = a b` of the Sen operator, so they are defined over the coefficients of `V` even
when `a` and `b` are not.

The identity matrix acts by `k - 1`, the trace-form Casimir element by `k² - k - 2e`, and the
Casimir `u⁺u⁻ + u⁻u⁺ + h²/2` of Dospinescu and Le Bras, with `h = a⁺ - a⁻`, by
`(k² - 4e - 1) / 2 = ((a - b)² - 1) / 2`. For weights `{0, 1}`, the case of the de Rham
representations with Hodge–Tate weights `0` and `1`, the lowering operator is `u⁻ = -t ∂²` with
`∂ = t⁻¹ ∇`, and both Casimirs vanish.

## Main definitions

* `TauCeti.glTwoLieHomOfEuler`: the representation of `gl 2` attached to an Euler operator `N`,
  an invertible `t` with `N t = t (N + 1)`, and the trace and determinant `k` and `e`.

## Main results

* `Matrix.hasMatrixUnitLieRelations_fin_two_iff`: the matrix-unit relations of a `2 × 2` family
  are six commutation relations.
* `TauCeti.glTwoLieHomOfEuler_one`: the identity matrix acts on the Euler representation by
  `k - 1`.
* `TauCeti.lift_glCasimir_glTwoLieHomOfEuler` and `TauCeti.glTwoLieHomOfEuler_casimir`: the two
  Casimir operators of the Euler representation are scalars.
* `TauCeti.glTwoLieHomOfEuler_one_zero_single_one_zero`: for weights `{0, 1}`, `u⁻ = -t ∂²`.

## References

* G. Dospinescu, A.-C. Le Bras, *Revêtements du demi-plan de Drinfeld et correspondance de
  Langlands p-adique*, Ann. of Math. 186 (2017), Théorème 7.3.
-/

public section

namespace Matrix

/-- The matrix-unit relations for a `2 × 2` family `!![a, u; w, d]` are the six commutation
relations `[a, d] = 0`, `[a, u] = u`, `[d, u] = -u`, `[a, w] = -w`, `[d, w] = w` and
`[u, w] = a - d` of the matrix units `E₀₀, E₁₁, E₀₁, E₁₀`. -/
theorem hasMatrixUnitLieRelations_fin_two_iff {A : Type*} [Ring A] {a d u w : A} :
    HasMatrixUnitLieRelations !![a, u; w, d] ↔
      a * d = d * a ∧ a * u - u * a = u ∧ d * u - u * d = -u ∧ a * w - w * a = -w ∧
        d * w - w * d = w ∧ u * w - w * u = a - d := by
  simp only [hasMatrixUnitLieRelations_iff, Fin.forall_fin_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, empty_val', cons_val_fin_one, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
    sub_self, sub_zero, zero_sub, neg_zero, true_and, and_true]
  grind

end Matrix

namespace TauCeti

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

section Euler

variable {N : A} {t : Aˣ}

/-! ### Commuting `t` and `t⁻¹` past an Euler operator -/

private theorem mul_units_eq (hN : N * t = t * (N + 1)) : N * t = t * N + t := by
  rw [hN, mul_add, mul_one]

private theorem mul_units_mul_eq (hN : N * t = t * (N + 1)) (y : A) :
    N * (t * y) = t * (N * y) + t * y := by
  rw [← mul_assoc, mul_units_eq hN, add_mul, mul_assoc]

private theorem mul_units_inv_mul_eq (hN : N * t = t * (N + 1)) (y : A) :
    N * (↑t⁻¹ * y) = ↑t⁻¹ * (N * y) - ↑t⁻¹ * y := by
  rw [← mul_assoc, Units.mul_inv_eq_inv_mul_sub_inv (mul_units_eq hN), sub_mul, mul_assoc]

private theorem glTwoLieHomOfEuler_hasMatrixUnitLieRelations (k e : R)
    (hN : N * t = t * (N + 1)) :
    HasMatrixUnitLieRelations
      !![N, (t : A); -(↑t⁻¹ * (N * N - k • N + e • 1)), (k - 1) • (1 : A) - N] := by
  rw [hasMatrixUnitLieRelations_fin_two_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_neg, neg_mul,
    mul_smul_comm, smul_mul_assoc, mul_one, one_mul, mul_units_eq hN, mul_units_mul_eq hN,
    Units.mul_inv_eq_inv_mul_sub_inv (mul_units_eq hN), mul_units_inv_mul_eq hN,
    Units.inv_mul_cancel_left, Units.mul_inv_cancel_left, Units.inv_mul, Units.mul_inv] <;>
  module

/-- **The `gl 2`-action of an Euler operator.** Let `N` and `t` be elements of an associative
`R`-algebra, with `t` invertible and `N t = t (N + 1)`, as for the operators `∇` and `t` on
`D_rig(V)[1/t]`. For scalars `k` and `e`, the operators

`a⁺ = N`, `a⁻ = k - 1 - N`, `u⁺ = t`, `u⁻ = -t⁻¹ (N² - k N + e)`

define a representation of `gl 2`, with `a⁺, a⁻, u⁺, u⁻` the images of `E₀₀, E₁₁, E₀₁, E₁₀`. When
`N² - k N + e = (N - a)(N - b)`, so that `k = a + b` and `e = a b`, this is the action of
Dospinescu and Le Bras with `u⁻ = -t⁻¹ (∇ - a)(∇ - b)`; it depends only on `k` and `e`, so it is
defined over `R` even when the roots `a` and `b` are not. It is
`Matrix.HasMatrixUnitLieRelations.toLieHom` of the family `!![a⁺, u⁺; u⁻, a⁻]`. -/
noncomputable def glTwoLieHomOfEuler (k e : R) (N : A) (t : Aˣ) (hN : N * t = t * (N + 1)) :
    Matrix (Fin 2) (Fin 2) R →ₗ⁅R⁆ A :=
  (glTwoLieHomOfEuler_hasMatrixUnitLieRelations k e hN).toLieHom

variable (k e : R) (hN : N * t = t * (N + 1))

theorem glTwoLieHomOfEuler_apply (X : Matrix (Fin 2) (Fin 2) R) :
    glTwoLieHomOfEuler k e N t hN X = X 0 0 • N + X 1 1 • ((k - 1) • (1 : A) - N) +
      X 0 1 • (t : A) + X 1 0 • -(↑t⁻¹ * (N * N - k • N + e • 1)) := by
  rw [glTwoLieHomOfEuler, HasMatrixUnitLieRelations.toLieHom_apply]
  simp only [Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  abel

@[simp]
theorem glTwoLieHomOfEuler_single_zero_zero :
    glTwoLieHomOfEuler k e N t hN (single 0 0 1) = N := by
  simp [glTwoLieHomOfEuler]

@[simp]
theorem glTwoLieHomOfEuler_single_one_one :
    glTwoLieHomOfEuler k e N t hN (single 1 1 1) = (k - 1) • (1 : A) - N := by
  simp [glTwoLieHomOfEuler]

@[simp]
theorem glTwoLieHomOfEuler_single_zero_one :
    glTwoLieHomOfEuler k e N t hN (single 0 1 1) = t := by
  simp [glTwoLieHomOfEuler]

@[simp]
theorem glTwoLieHomOfEuler_single_one_zero :
    glTwoLieHomOfEuler k e N t hN (single 1 0 1) = -(↑t⁻¹ * (N * N - k • N + e • 1)) := by
  simp [glTwoLieHomOfEuler]

/-- The identity matrix, which spans the centre of `gl 2`, acts by the scalar `k - 1`. -/
@[simp]
theorem glTwoLieHomOfEuler_one :
    glTwoLieHomOfEuler k e N t hN (1 : Matrix (Fin 2) (Fin 2) R) = (k - 1) • 1 := by
  simp [glTwoLieHomOfEuler_apply]

/-- The trace-form Casimir element `∑ᵢⱼ EᵢⱼEⱼᵢ` of `gl 2` acts by the scalar `k² - k - 2e`. -/
theorem lift_glCasimir_glTwoLieHomOfEuler :
    UniversalEnvelopingAlgebra.lift R (glTwoLieHomOfEuler k e N t hN) (glCasimir R (Fin 2)) =
      (k ^ 2 - k - 2 * e) • 1 := by
  simp only [lift_glCasimir, Fin.sum_univ_two, glTwoLieHomOfEuler_single_zero_zero,
    glTwoLieHomOfEuler_single_one_one, glTwoLieHomOfEuler_single_zero_one,
    glTwoLieHomOfEuler_single_one_zero, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_neg,
    neg_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, mul_units_eq hN, mul_units_mul_eq hN,
    Units.inv_mul_cancel_left, Units.mul_inv_cancel_left, Units.inv_mul, Units.mul_inv]
  module

/-- **The Casimir operator of Dospinescu and Le Bras.** With `h = a⁺ - a⁻ = 2N - (k - 1)`, the
operator `2 (u⁺u⁻ + u⁻u⁺) + h²` is the scalar `k² - 4e - 1`. When `k = a + b` and `e = a b` this is
`(a - b)² - 1`, so the Casimir `u⁺u⁻ + u⁻u⁺ + h²/2` acts by `((a - b)² - 1) / 2`. -/
theorem glTwoLieHomOfEuler_casimir :
    2 • (glTwoLieHomOfEuler k e N t hN (single 0 1 1) *
          glTwoLieHomOfEuler k e N t hN (single 1 0 1) +
        glTwoLieHomOfEuler k e N t hN (single 1 0 1) *
          glTwoLieHomOfEuler k e N t hN (single 0 1 1)) +
      glTwoLieHomOfEuler k e N t hN (single 0 0 1 - single 1 1 1) ^ 2 =
      (k ^ 2 - 4 * e - 1) • 1 := by
  -- `2 (u⁺u⁻ + u⁻u⁺) + (a⁺ - a⁻)²` is twice the trace-form Casimir minus `(a⁺ + a⁻)²`.
  have hΩ : (t : A) * -(↑t⁻¹ * (N * N - k • N + e • 1)) +
        -(↑t⁻¹ * (N * N - k • N + e • 1)) * t =
      (k ^ 2 - k - 2 * e) • 1 - (N * N + ((k - 1) • 1 - N) * ((k - 1) • 1 - N)) := by
    rw [← lift_glCasimir_glTwoLieHomOfEuler k e hN, lift_glCasimir]
    simp only [Fin.sum_univ_two, glTwoLieHomOfEuler_single_zero_zero,
      glTwoLieHomOfEuler_single_one_one, glTwoLieHomOfEuler_single_zero_one,
      glTwoLieHomOfEuler_single_one_zero]
    abel
  rw [map_sub, glTwoLieHomOfEuler_single_zero_zero, glTwoLieHomOfEuler_single_one_one,
    glTwoLieHomOfEuler_single_zero_one, glTwoLieHomOfEuler_single_one_zero, hΩ]
  simp only [sq, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
  module

/-- **Weights `{0, 1}`.** For `k = 1` and `e = 0`, the roots of `X² - kX + e` being `0` and `1`,
the lowering operator is `u⁻ = -t ∂²`, where `∂ = t⁻¹ N`. The other operators are then
`a⁺ = N` and `a⁻ = -N`, and both Casimir operators vanish. -/
theorem glTwoLieHomOfEuler_one_zero_single_one_zero :
    glTwoLieHomOfEuler (1 : R) 0 N t hN (single 1 0 1) = -(t * (↑t⁻¹ * N) ^ 2) := by
  rw [glTwoLieHomOfEuler_single_one_zero, sq, mul_assoc, Units.mul_inv_cancel_left,
    mul_units_inv_mul_eq hN, one_smul, zero_smul, add_zero, mul_sub]

end Euler

end TauCeti
