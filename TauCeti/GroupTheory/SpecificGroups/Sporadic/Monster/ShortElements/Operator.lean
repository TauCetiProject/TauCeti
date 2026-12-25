/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Monster.ShortElements.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.AntipodalPairs.Operator

/-!
# The operators `λ_r ⊗ λ_r` of the short elements of Conway's group `Q_x`

A short element `r` of Conway's group `Q_x` lies above the class modulo `2Λ` of a minimal vector
`λ_r` of the Leech lattice `Λ`. The vector `λ_r` is determined up to sign, so the endomorphism
`λ_r ⊗ λ_r : x ↦ B(λ_r, x) λ_r` of the rational space of the Leech lattice, for the form `B` of
the lattice, is determined by `r`. It is self-adjoint for `B`, so it is a vector of the summand
`300_x` of the Griess algebra, the symmetric square of the rational space of the Leech lattice
realized as the space of the self-adjoint endomorphisms. Conway's formulas for the Griess algebra
are written with these operators.

This file defines the operator `TauCeti.BinaryGolay.shortOperator` of an element of `Q_x`, which
is zero when the element is not short, and computes its square and the traces of its products.

## Main definitions

* `TauCeti.BinaryGolay.shortOperator`: the operator `λ_r ⊗ λ_r` of an element `r` of `Q_x`.

## Main results

* `TauCeti.BinaryGolay.shortOperator_eq_zero_iff`: the operator of `r` is zero exactly when `r`
  is not short.
* `TauCeti.BinaryGolay.shortOperator_ofLoop_neg_one_mul`: the elements `r` and `x_{-1} r` have the
  same operator.
* `TauCeti.BinaryGolay.shortOperator_mul_mul_inv`: conjugate elements have the same operator.
* `TauCeti.BinaryGolay.shortOperator_mul_self`, `TauCeti.BinaryGolay.trace_shortOperator`: the
  square of the operator is four times the operator, and the operator of a short element has
  trace `4`.
* `TauCeti.BinaryGolay.trace_mul_shortOperator`: the trace of the product of an endomorphism `A`
  with the operator `λ_r ⊗ λ_r` is `B(λ_r, A λ_r)`.

## References

* J. H. Conway, *A simple construction for the Fischer–Griess monster group*, Invent. Math.
  **79** (1985), 513–540, §12.
* G. Höhn and M. Seysen, *The order of the Monster finite simple group*, arXiv:2508.01037,
  §2.1.
-/

public section

noncomputable section

namespace TauCeti.BinaryGolay

open BinaryCode CodeLoop Sporadic

variable {θ : LoopFactorSet code}

variable (θ) in
/-- **The operator `λ_r ⊗ λ_r` of an element `r` of Conway's group `Q_x`**, a vector of the
summand `300_x` of the Griess algebra: for a short element `r` it is the self-adjoint
endomorphism `x ↦ B(v, x) v` of the rational space of the Leech lattice, for `B` the form of the
lattice and `v` a minimal vector whose class modulo `2Λ` is the image of `r`. The two such
vectors `v` and `-v` give the same operator. The operator of an element that is not short is
zero. -/
def shortOperator (x : DiagonalExtension θ) : leechLattice.form.selfAdjointSubmodule :=
  ⟨leechLattice.normClassOperator 4 (leechModTwoHom θ x).toAdd,
    leechLattice.isSelfAdjoint_normClassOperator 4 _⟩

/-- The operator of an element of `Q_x` is the operator of its class in the Leech lattice
modulo two. -/
theorem coe_shortOperator (x : DiagonalExtension θ) :
    (shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) =
      leechLattice.normClassOperator 4 (leechModTwoHom θ x).toAdd :=
  (rfl)

/-- The operator of an element of `Q_x` that is not short is zero. -/
theorem shortOperator_of_notMem {x : DiagonalExtension θ} (hx : x ∉ shortElements θ) :
    shortOperator θ x = 0 :=
  Subtype.ext (IntegralLattice.normClassOperator_of_notMem (mem_shortElements_iff.not.mp hx))

/-- The operator of an element of `Q_x` is zero exactly when the element is not short. -/
@[simp]
theorem shortOperator_eq_zero_iff {x : DiagonalExtension θ} :
    shortOperator θ x = 0 ↔ x ∉ shortElements θ := by
  rw [← Submodule.coe_eq_zero, coe_shortOperator,
    IntegralLattice.normClassOperator_eq_zero_iff (by norm_num), mem_shortElements_iff]

/-- The operators of `r` and of `x_{-1} * r` are equal: the two elements have the same image in
the Leech lattice modulo two. -/
@[simp]
theorem shortOperator_ofLoop_neg_one_mul (x : DiagonalExtension θ) :
    shortOperator θ (DiagonalExtension.ofLoop (-1) * x) = shortOperator θ x :=
  Subtype.ext <| by
    rw [coe_shortOperator, coe_shortOperator, (leechModTwoHom_eq_iff θ).mpr (Or.inr rfl)]

/-- Conjugate elements of `Q_x` have the same operator. -/
@[simp]
theorem shortOperator_mul_mul_inv (y x : DiagonalExtension θ) :
    shortOperator θ (y * x * y⁻¹) = shortOperator θ x :=
  Subtype.ext <| by
    simp only [coe_shortOperator, map_mul, map_inv, mul_inv_cancel_comm]

/-- The elements `y⁻¹ * x * y` and `x` of `Q_x` have the same operator. -/
@[simp]
theorem shortOperator_inv_mul_mul (y x : DiagonalExtension θ) :
    shortOperator θ (y⁻¹ * x * y) = shortOperator θ x := by
  simpa using shortOperator_mul_mul_inv y⁻¹ x

/-- The square of the operator `λ_r ⊗ λ_r` is four times the operator: a minimal vector of the
Leech lattice has norm `4`. -/
theorem shortOperator_mul_self (x : DiagonalExtension θ) :
    (shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) * shortOperator θ x =
      (4 : ℚ) • (shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) :=
  leechLattice.normClassOperator_mul_self 4 _

/-- The operator `λ_r ⊗ λ_r` of a short element has trace `4`. -/
theorem trace_shortOperator {x : DiagonalExtension θ} (hx : x ∈ shortElements θ) :
    LinearMap.trace ℚ (Fin 24 → ℚ) (shortOperator θ x) = 4 :=
  IntegralLattice.trace_normClassOperator (mem_shortElements_iff.mp hx)

/-- The trace of the square of the operator `λ_r ⊗ λ_r` of a short element is `16`. -/
theorem trace_shortOperator_mul_self {x : DiagonalExtension θ} (hx : x ∈ shortElements θ) :
    LinearMap.trace ℚ (Fin 24 → ℚ)
      ((shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) * shortOperator θ x) = 16 := by
  rw [shortOperator_mul_self, map_smul, trace_shortOperator hx]
  norm_num

/-- The operator of an element `r` of `Q_x` is `x ↦ B(v, x) v` for every minimal vector `v` of
the Leech lattice whose class modulo `2Λ` is the image of `r`. -/
theorem coe_shortOperator_eq_smulRight {x : DiagonalExtension θ} {v : leechLattice}
    (hv : v ∈ leechLattice.vectorsOfNorm 4)
    (h : (leechModTwoHom θ x).toAdd = Submodule.Quotient.mk v) :
    (shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) =
      (leechLattice.form (v : Fin 24 → ℚ)).smulRight (v : Fin 24 → ℚ) := by
  rw [coe_shortOperator, h,
    IntegralLattice.normClassOperator_mk four_lt_two_mul_norm_leechLattice hv]

/-- The trace of the product of an endomorphism `A` with the operator `λ_r ⊗ λ_r` is
`B(v, A v)`, for a minimal vector `v` of the Leech lattice whose class modulo `2Λ` is the image
of `r`. -/
theorem trace_mul_shortOperator {x : DiagonalExtension θ} {v : leechLattice}
    (hv : v ∈ leechLattice.vectorsOfNorm 4)
    (h : (leechModTwoHom θ x).toAdd = Submodule.Quotient.mk v)
    (A : Module.End ℚ (Fin 24 → ℚ)) :
    LinearMap.trace ℚ (Fin 24 → ℚ) (A * shortOperator θ x) =
      leechLattice.form (v : Fin 24 → ℚ) (A v) := by
  rw [coe_shortOperator, h,
    IntegralLattice.trace_mul_normClassOperator_mk four_lt_two_mul_norm_leechLattice hv]

end TauCeti.BinaryGolay
