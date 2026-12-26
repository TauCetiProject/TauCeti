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

/-- If the inverse frame has denominator dividing `π ^ (m - 1)`, an error divisible by
`π ^ m` can be absorbed by an invertible change of frame over the coefficient ring. -/
theorem exists_add_zpow_smul_eq_mul_map_of_inv_mem_range {ι R K : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R] [Field K] [Algebra R K] {ϖ : R} {π : Kˣ}
    (hϖ : ϖ ∈ Ring.jacobson R) (hπ : algebraMap R K ϖ = π) (g : GL ι K) {m : ℤ}
    (he : ∀ i j, (π : K) ^ (m - 1) * (g⁻¹).val i j ∈ Set.range (algebraMap R K))
    (C : Matrix ι ι R) :
    ∃ u : GL ι R, g.val + (π : K) ^ m • C.map (algebraMap R K) =
      (g * map (algebraMap R K) u).val := by
  choose d hd using he
  let D := Matrix.of d
  have hD : D.map (algebraMap R K) = (π : K) ^ (m - 1) • (g⁻¹).val := by
    ext i j
    exact hd i j
  have himage : (1 + ϖ • (D * C)).map (algebraMap R K) =
      1 + (π : K) • (((π : K) ^ (m - 1) • (g⁻¹).val) * C.map (algebraMap R K)) := by
    simp only [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_smulₛₗ (algebraMap R K) (algebraMap R K) ϖ (map_mul _ ϖ),
      Matrix.map_mul, hD, hπ]
  have hpow : (π : K) * (π : K) ^ (m - 1) = (π : K) ^ m := by
    rw [mul_comm, ← zpow_add_one₀ π.ne_zero, sub_add_cancel]
  have hcancel : g.val * (g⁻¹).val = 1 := g.mul_inv
  refine ⟨mk'' _ (isUnit_det_one_add_smul hϖ (D * C)), ?_⟩
  rw [Units.val_mul, val_map_apply, val_mk'', himage]
  simp only [mul_add, mul_one, smul_mul_assoc, smul_smul, hpow, mul_smul_comm,
    ← Matrix.mul_assoc, hcancel, one_mul]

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
  exact exists_add_zpow_smul_eq_mul_map_of_inv_mem_range hJ hπ g he C

end Matrix.GeneralLinearGroup
