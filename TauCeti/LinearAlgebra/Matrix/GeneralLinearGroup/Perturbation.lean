/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Perturbations of invertible matrices

A bound on the denominators of an inverse matrix makes sufficiently small additive
errors into changes of frame over the coefficient ring. Smallness is measured by
powers of a single element of the Jacobson radical that becomes a unit.
-/

public section

namespace Matrix.GeneralLinearGroup

/-- If the inverse frame has denominator dividing `π ^ (m - 1)`, an error divisible by
`π ^ m` can be absorbed by an invertible change of frame over the coefficient ring. -/
theorem exists_add_zpow_smul_eq_mul_map_of_inv_mem_range {ι R K : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing K] [Algebra R K] {ϖ : R} {π : Kˣ}
    (hϖ : ϖ ∈ Ring.jacobson R) (hπ : algebraMap R K ϖ = π) (g : GL ι K) {m : ℤ}
    (he : ∀ i j, ((π ^ (m - 1) : Kˣ) : K) * (g⁻¹).val i j ∈ Set.range (algebraMap R K))
    (C : Matrix ι ι R) :
    ∃ u : GL ι R, g.val + ((π ^ m : Kˣ) : K) • C.map (algebraMap R K) =
      (g * map (algebraMap R K) u).val := by
  choose d hd using he
  let D := Matrix.of d
  have hD : D.map (algebraMap R K) = ((π ^ (m - 1) : Kˣ) : K) • (g⁻¹).val := by
    ext i j
    simpa only [D, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] using hd i j
  have himage : (1 + ϖ • (D * C)).map (algebraMap R K) =
      1 + (π : K) • ((((π ^ (m - 1) : Kˣ) : K) • (g⁻¹).val) * C.map (algebraMap R K)) := by
    simp only [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_smulₛₗ (algebraMap R K) (algebraMap R K) ϖ (map_mul _ ϖ),
      Matrix.map_mul, hD, hπ]
  have hpow : (π : K) * ((π ^ (m - 1) : Kˣ) : K) = ((π ^ m : Kˣ) : K) := by
    rw [← Units.val_mul, mul_comm, ← zpow_add_one, sub_add_cancel]
  have hcancel : g.val * (g⁻¹).val = 1 := g.mul_inv
  refine ⟨mk'' _ (isUnit_det_one_add_smul hϖ (D * C)), ?_⟩
  rw [Units.val_mul, val_map_apply, val_mk'', himage]
  simp only [mul_add, mul_one, smul_mul_assoc, smul_smul, hpow, mul_smul_comm,
    ← Matrix.mul_assoc, hcancel, one_mul]

end Matrix.GeneralLinearGroup
