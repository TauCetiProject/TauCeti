/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Diagonal forms on `𝕜²`

The diagonal sesquilinear form `a(u, v) = ⟪u, diag(d₁, d₂) v⟫ = d₁ conj(u₁) v₁ + d₂ conj(u₂) v₂`
on `𝕜²`, for real `d₁, d₂`, shared by the examples of the variational layer
(`TauCeti.Examples.Analysis.InnerProductSpace.Variational.Shift`, `.Forcing`, `.Form.Kernel` and
`.CompactFormPair.Basic`).
-/

public section

noncomputable section

open RCLike ComplexConjugate

namespace TauCeti.VariationalExamples

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The diagonal form `a(u, v) = ⟪u, diag(d₁, d₂) v⟫ = d₁ conj(u₁) v₁ + d₂ conj(u₂) v₂` on `𝕜²`,
for real `d₁, d₂`. -/
def diagForm (d : Fin 2 → ℝ) :
    EuclideanSpace 𝕜 (Fin 2) →L⋆[𝕜] EuclideanSpace 𝕜 (Fin 2) →L[𝕜] 𝕜 :=
  ContinuousLinearMap.toSesqForm
    (Matrix.toEuclideanCLM (𝕜 := 𝕜) (Matrix.diagonal fun i ↦ (d i : 𝕜)))

/-- The values of the diagonal form `diag(d₁, d₂)`. -/
@[simp]
theorem diagForm_apply (d : Fin 2 → ℝ) (u v : EuclideanSpace 𝕜 (Fin 2)) :
    diagForm d u v = d 0 * (conj (u 0) * v 0) + d 1 * (conj (u 1) * v 1) := by
  simp [diagForm, PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec_diagonal, mul_comm]
  ring

/-- The diagonal form `diag(d₁, d₂)` with real entries is Hermitian. -/
theorem diagForm_hermitian (d : Fin 2 → ℝ) (u v : EuclideanSpace 𝕜 (Fin 2)) :
    diagForm d u v = star (diagForm d v u) := by
  simp only [diagForm_apply]
  simp [mul_comm]

/-- The quadratic form of `diag(d₁, d₂)` is `d₁ |u₁|² + d₂ |u₂|²`. -/
theorem re_diagForm_self (d : Fin 2 → ℝ) (u : EuclideanSpace 𝕜 (Fin 2)) :
    re (diagForm d u u) = d 0 * ‖u 0‖ ^ 2 + d 1 * ‖u 1‖ ^ 2 := by
  simp only [diagForm_apply, RCLike.conj_mul]
  norm_cast

end TauCeti.VariationalExamples
