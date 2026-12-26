/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.LinearAlgebra.Matrix.Pauli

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
  LinearMap.toContinuousLinearMap
    { toFun y := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (pauli (ofLp y))
      map_add' y z := by
        ext w : 1
        simp
      map_smul' c y := by
        ext w : 1
        simp [← Complex.coe_smul] }

/-- The operator `y ⬝ σ` acts by the Pauli matrix of `y`. -/
theorem pauliCLM_apply (y : ℝ³) (w : ℂ²) :
    pauliCLM y w = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (pauli (ofLp y)) w :=
  (rfl)

/-- The entries of `(y ⬝ σ) e_k` are the `k`th column of the Pauli matrix of `y`. -/
theorem pauliCLM_single_apply (y : ℝ³) (k i : Fin 2) :
    pauliCLM y (EuclideanSpace.single k 1) i = pauli (ofLp y) i k := by
  rw [pauliCLM_apply]
  fin_cases k <;> fin_cases i <;>
    simp [pauli_apply]

/-- The product formula `(y ⬝ σ)(z ⬝ σ) = y ⬝ z + i (y × z) ⬝ σ`. -/
theorem pauliCLM_apply_apply (y z : ℝ³) (w : ℂ²) :
    pauliCLM y (pauliCLM z w) =
      (ofLp y ⬝ᵥ ofLp z) • w + I • pauliCLM (toLp 2 (ofLp y ⨯₃ ofLp z)) w := by
  have h : pauliCLM y (pauliCLM z w) = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (pauli (ofLp y) * pauli (ofLp z)) w := by
    rw [map_mul]
    -- Multiplication of endomorphisms acts by composition on the vector.
    rfl
  have h₁ (r : ℝ) : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) ((r : ℂ) • 1) w = r • w := by
    rw [map_smul, map_one]
    exact Complex.coe_smul r w
  rw [h, pauli_mul_pauli, pauliCLM_apply, map_add, _root_.add_apply, h₁, map_smul,
    _root_.smul_apply]

/-- The operators `y ⬝ σ` are self-adjoint. -/
theorem inner_pauliCLM (y : ℝ³) (v w : ℂ²) : ⟪pauliCLM y v, w⟫_ℂ = ⟪v, pauliCLM y w⟫_ℂ := by
  have h : star (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (pauli (ofLp y))) =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (pauli (ofLp y)) := by
    rw [← map_star, Matrix.star_eq_conjTranspose, (isHermitian_pauli _).eq]
  rw [pauliCLM_apply, pauliCLM_apply]
  conv_lhs => rw [← h, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

end TauCeti
