/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Exponents
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Integral changes of frame from perturbations

An error of order strictly higher than every Cartan exponent is absorbed
by a change of integral frame on the right. This allows poles in both the
matrix and its inverse. Applied after weak approximation, the result gives
one rational frame for several prescribed completed lattices.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {n : ℕ} {ϖ : R} {π : Kˣ}
  (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (g : GL (Fin n) K) {m : ℤ}

include hϖ hπ

/-- An upper bound for the Cartan exponents is a denominator bound for the inverse. -/
theorem forall_cartanExponents_le_iff :
    (∀ i, g.cartanExponents R i ≤ m) ↔
      ∀ i j, (π : K) ^ m * (g⁻¹).val i j ∈ Set.range (algebraMap R K) := by
  have he := cartanExponents_nonneg_iff (R := R) (scalar (Fin n) (π ^ m) * g⁻¹)
  simp only [cartanExponents_scalar_zpow_mul hϖ hπ, cartanExponents_inv, Units.val_mul,
    coe_scalar, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, Matrix.smul_apply,
    smul_eq_mul, Units.val_zpow_eq_zpow_val] at he
  rw [← he]
  simp only [neg_add_eq_sub, sub_nonneg]
  exact Fin.rev_surjective.forall

/-- A perturbation above all Cartan exponents is a regular change of frame on the right. -/
theorem exists_add_zpow_smul_eq_mul_map (hm : ∀ i, g.cartanExponents R i < m)
    (C : Matrix (Fin n) (Fin n) R) :
    ∃ u : GL (Fin n) R, g.val + (π : K) ^ m • C.map (algebraMap R K) =
      (g * map (algebraMap R K) u).val := by
  have he := (forall_cartanExponents_le_iff hϖ hπ g (m := m - 1)).mp
    (fun i ↦ Int.le_sub_one_of_lt (hm i))
  choose d hd using he
  let D := Matrix.of d
  have hD : D.map (algebraMap R K) = (π : K) ^ (m - 1) • (g⁻¹).val := by
    ext i j
    exact hd i j
  have hJ : ϖ ∈ Ring.jacobson R := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal]
    exact hϖ.not_isUnit
  refine ⟨mk'' _ (isUnit_det_one_add_smul hJ (D * C)), ?_⟩
  rw [Units.val_mul, val_map_apply, val_mk'', Matrix.map_add _ (map_add _),
    Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_smulₛₗ _ (algebraMap R K) ϖ (fun a ↦ map_mul _ _ a),
    Matrix.map_mul, hD, hπ, mul_add, mul_one, mul_smul_comm, ← Matrix.mul_assoc,
    mul_smul_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, smul_mul_assoc, one_mul,
    smul_smul, mul_comm (π : K), ← zpow_add_one₀ π.ne_zero, sub_add_cancel]

end Matrix.GeneralLinearGroup
