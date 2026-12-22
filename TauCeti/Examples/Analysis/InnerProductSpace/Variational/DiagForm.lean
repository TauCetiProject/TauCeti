/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Diagonal forms on `𝕜ⁿ`

The diagonal sesquilinear form `a(u, v) = ⟪u, diag(d₀, …, d_{n-1}) v⟫ = ∑ dᵢ conj(uᵢ) vᵢ` on `𝕜ⁿ`,
for real `dᵢ`, shared by the examples of the variational layer
(`TauCeti.Examples.Analysis.InnerProductSpace.Variational.Shift`, `.Forcing`, `.Form.Kernel`,
`.CompactFormPair.Basic`, `.CompactFormPair.SuccessiveMinima` and `.CompactFormPair.Multiplicity`).
Those on `𝕜²` use the expanded formulas `TauCeti.VariationalExamples.diagForm_apply` and
`TauCeti.VariationalExamples.re_diagForm_self`.
-/

public section

noncomputable section

open RCLike ComplexConjugate

namespace TauCeti.VariationalExamples

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The diagonal form `a(u, v) = ⟪u, diag(d₀, …, d_{n-1}) v⟫ = ∑ dᵢ conj(uᵢ) vᵢ` on `𝕜ⁿ`, for real
`dᵢ`. -/
def diagForm (d : Fin n → ℝ) :
    EuclideanSpace 𝕜 (Fin n) →L⋆[𝕜] EuclideanSpace 𝕜 (Fin n) →L[𝕜] 𝕜 :=
  ContinuousLinearMap.toSesqForm
    (Matrix.toEuclideanCLM (𝕜 := 𝕜) (Matrix.diagonal fun i ↦ (d i : 𝕜)))

/-- The values of the diagonal form `diag(d₀, …, d_{n-1})`. -/
theorem diagForm_apply_eq_sum (d : Fin n → ℝ) (u v : EuclideanSpace 𝕜 (Fin n)) :
    diagForm d u v = ∑ i, d i * (conj (u i) * v i) := by
  simp only [diagForm, ContinuousLinearMap.toSesqForm_apply_coe, ContinuousLinearMap.comp_apply,
    coe_innerSL_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [Matrix.mulVec_diagonal, mul_comm, mul_left_comm, mul_assoc]

/-- The values of the diagonal form `diag(d₁, d₂)` on `𝕜²`. -/
@[simp]
theorem diagForm_apply (d : Fin 2 → ℝ) (u v : EuclideanSpace 𝕜 (Fin 2)) :
    diagForm d u v = d 0 * (conj (u 0) * v 0) + d 1 * (conj (u 1) * v 1) := by
  rw [diagForm_apply_eq_sum, Fin.sum_univ_two]

/-- The diagonal form `diag(d₀, …, d_{n-1})` with real entries is Hermitian. -/
theorem diagForm_hermitian (d : Fin n → ℝ) (u v : EuclideanSpace 𝕜 (Fin n)) :
    diagForm d u v = star (diagForm d v u) := by
  simp only [diagForm_apply_eq_sum, star_sum]
  simp [mul_comm]

/-- The quadratic form of `diag(d₀, …, d_{n-1})` is `∑ dᵢ |uᵢ|²`. -/
theorem re_diagForm_self_eq_sum (d : Fin n → ℝ) (u : EuclideanSpace 𝕜 (Fin n)) :
    re (diagForm d u u) = ∑ i, d i * ‖u i‖ ^ 2 := by
  rw [diagForm_apply_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.conj_mul]
  norm_cast

/-- The quadratic form of `diag(d₁, d₂)` on `𝕜²` is `d₁ |u₁|² + d₂ |u₂|²`. -/
theorem re_diagForm_self (d : Fin 2 → ℝ) (u : EuclideanSpace 𝕜 (Fin 2)) :
    re (diagForm d u u) = d 0 * ‖u 0‖ ^ 2 + d 1 * ‖u 1‖ ^ 2 := by
  rw [re_diagForm_self_eq_sum, Fin.sum_univ_two]

end TauCeti.VariationalExamples
