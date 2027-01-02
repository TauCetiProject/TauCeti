/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.LinearAlgebra.Matrix.Pauli
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# The Pauli operators on `ℂ²`

For `y ∈ ℝ³`, the Pauli matrix `y ⬝ σ` (`TauCeti.pauli`) acts on the Hermitian plane `ℂ²`. The
operators are self-adjoint and satisfy `(y ⬝ σ)(z ⬝ σ) = y ⬝ z + i (y × z) ⬝ σ`.

## Main definitions

* `TauCeti.pauliCLM`: the operator `y ⬝ σ`, linear in `y`.
-/

public section

noncomputable section

open Complex Matrix WithLp
open scoped InnerProductSpace

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace TauCeti

/-- The operator `y ⬝ σ` on `ℂ²`, real linear in `y ∈ ℝ³` and complex linear on `ℂ²`. -/
def pauliCLM : ℝ³ →L[ℝ] ℂ² →L[ℂ] ℂ² :=
  let L := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toLinearMap
  LinearMap.toContinuousLinearMap
    ((L.restrictScalars ℝ).comp (pauli.comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap))

/-- The operator `y ⬝ σ` acts by the Pauli matrix of `y`. -/
theorem pauliCLM_apply (y : ℝ³) (w : ℂ²) :
    pauliCLM y w = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (pauli (ofLp y)) w :=
  (rfl)

/-- The entries of `(y ⬝ σ) e_k` are the `k`th column of the Pauli matrix of `y`. -/
theorem pauliCLM_single_apply (y : ℝ³) (k i : Fin 2) :
    pauliCLM y (EuclideanSpace.single k 1) i = pauli (ofLp y) i k := by
  rw [pauliCLM_apply, Matrix.toEuclideanCLM_apply_single]

/-- The product formula `(y ⬝ σ)(z ⬝ σ) = y ⬝ z + i (y × z) ⬝ σ`. -/
theorem pauliCLM_apply_apply (y z : ℝ³) (w : ℂ²) :
    pauliCLM y (pauliCLM z w) =
      (ofLp y ⬝ᵥ ofLp z) • w + I • pauliCLM (toLp 2 (ofLp y ⨯₃ ofLp z)) w := by
  have h : pauliCLM y (pauliCLM z w) = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (pauli (ofLp y) * pauli (ofLp z)) w := by
    rw [map_mul, mul_apply_eq_comp, pauliCLM_apply, pauliCLM_apply]
  have h₁ (r : ℝ) : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) ((r : ℂ) • 1) w = r • w := by
    rw [map_smul, map_one]
    exact Complex.coe_smul r w
  rw [h, pauli_mul_pauli, pauliCLM_apply, map_add, _root_.add_apply, h₁, map_smul,
    _root_.smul_apply]

/-- The square of the operator `y ⬝ σ` is the scalar `y ⬝ y`. -/
theorem pauliCLM_self_apply (y : ℝ³) (w : ℂ²) :
    pauliCLM y (pauliCLM y w) = (ofLp y ⬝ᵥ ofLp y) • w := by
  rw [pauliCLM_apply_apply, cross_self]
  simp

/-- The commutator of two Pauli operators is the operator of their cross product scaled by
`2i`. -/
theorem pauliCLM_commutator_apply (y z : ℝ³) (w : ℂ²) :
    pauliCLM y (pauliCLM z w) - pauliCLM z (pauliCLM y w) =
      (2 * I) • pauliCLM (toLp 2 (ofLp y ⨯₃ ofLp z)) w := by
  simp only [pauliCLM_apply]
  simpa only [map_sub, map_mul, map_smul, _root_.sub_apply, mul_apply_eq_comp,
    _root_.smul_apply] using
      congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ ↦
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) m w)
        (pauli_mul_sub_mul_pauli (ofLp y) (ofLp z))

/-- The operators `y ⬝ σ` are self-adjoint. -/
theorem inner_pauliCLM (y : ℝ³) (v w : ℂ²) : ⟪pauliCLM y v, w⟫_ℂ = ⟪v, pauliCLM y w⟫_ℂ := by
  rw [pauliCLM_apply, pauliCLM_apply, ← ContinuousLinearMap.adjoint_inner_left,
    Matrix.adjoint_toEuclideanCLM, (isHermitian_pauli _).eq]

end TauCeti
