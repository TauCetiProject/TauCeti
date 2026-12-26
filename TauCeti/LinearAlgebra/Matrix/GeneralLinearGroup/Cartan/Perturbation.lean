/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Exponents
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Perturbation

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

/-- A perturbation above all Cartan exponents is a regular change of frame on the right. -/
theorem exists_add_zpow_smul_eq_mul_map (hm : ∀ i, g.cartanExponents R i < m)
    (C : Matrix (Fin n) (Fin n) R) :
    ∃ u : GL (Fin n) R, g.val + (π : K) ^ m • C.map (algebraMap R K) =
      (g * map (algebraMap R K) u).val := by
  have he := (forall_cartanExponents_le_iff hϖ hπ g (m := m - 1)).mp
    (fun i ↦ Int.le_sub_one_of_lt (hm i))
  have hJ : ϖ ∈ Ring.jacobson R := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal]
    exact hϖ.not_isUnit
  simpa only [Units.val_zpow_eq_zpow_val] using
    exists_add_zpow_smul_eq_mul_map_of_inv_mem_range hJ hπ g (m := m)
      (by simpa only [Units.val_zpow_eq_zpow_val] using he) C

end Matrix.GeneralLinearGroup
