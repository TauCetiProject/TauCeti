/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Polar.NewtonSchulz

/-!
# Checks: odd polynomial steps of Newton–Schulz type on linear maps

These checks pin down the conventions of `TauCeti.oddStep`.

* On `ℝ`, the cubic Newton–Schulz step sends `X = 2` to `-1 = g(2)`, and a second step stays at
  `-1 = g(-1)`: the scalar values may become negative.
* That first step changes the polar factor from `1` to `-1`, since `g(2) < 0`; the positivity
  hypothesis of `TauCeti.polarFactor_oddStep_iterate` cannot be dropped.
* The coefficient tuple `(1)` gives the identity step.
* A step with three coefficients is `a X + b (X X†) X + c (X X†)² X`, the form in which the Muon
  step is usually written.
* The iterates of the zero map are zero, as is the spectral form `U p^[k](|X|)` at `X = 0`.
-/

public section

open LinearMap Module.End TauCeti

namespace TauCeti.Examples.NewtonSchulzStep

/-- On `ℝ`, the cubic step sends `X = 2` to `g(2) = (3 · 2 - 2³)/2 = -1`. -/
theorem oddStep_cubicCoeffs_two :
    oddStep cubicCoeffs ((2 : ℝ) • (1 : ℝ →ₗ[ℝ] ℝ)) = -1 := by
  ext
  simp [oddStep_def, Fin.sum_univ_two, cubicCoeffs_def]
  norm_num

/-- A second cubic step stays at `g(-1) = -1`. -/
example : (oddStep cubicCoeffs)^[2] ((2 : ℝ) • (1 : ℝ →ₗ[ℝ] ℝ)) = -1 := by
  rw [Function.iterate_succ_apply', Function.iterate_one, oddStep_cubicCoeffs_two, oddStep_neg,
    neg_inj]
  ext
  simp [oddStep_def, Fin.sum_univ_two, cubicCoeffs_def]
  norm_num

/-- The polar factor of `X = 2` is `1`, while that of the cubic step `-1` is `-1`: a step whose
scalar map is negative at a singular value changes the polar factor. -/
example : (oddStep cubicCoeffs ((2 : ℝ) • (1 : ℝ →ₗ[ℝ] ℝ))).polarFactor = -1 ∧
    ((2 : ℝ) • (1 : ℝ →ₗ[ℝ] ℝ)).polarFactor = 1 := by
  have habs : (1 : ℝ →ₗ[ℝ] ℝ).operatorAbs = 1 :=
    (isPositive_one.eq_operatorAbs (by simp [one_eq_id])).symm
  have hU : (1 : ℝ →ₗ[ℝ] ℝ).polarFactor = 1 :=
    ((1 : ℝ →ₗ[ℝ] ℝ).eq_polarFactor (by rw [habs, one_eq_id, id_comp])
      (by simp [one_eq_id])).symm
  rw [oddStep_cubicCoeffs_two]
  simp [hU]

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The coefficient tuple `(1)` gives the identity step. -/
example (X : E →ₗ[𝕜] F) : oddStep ![1] X = X := by
  simp [oddStep_def, one_eq_id]

/-- A step with three coefficients `(a, b, c)` is `a X + b (X X†) X + c (X X†)² X`. -/
example (c : Fin 3 → ℝ) (X : E →ₗ[𝕜] F) :
    oddStep c X = (c 0 : 𝕜) • X + (c 1 : 𝕜) • ((X ∘ₗ X.adjoint) ∘ₗ X) +
      (c 2 : 𝕜) • (((X ∘ₗ X.adjoint) ^ 2) ∘ₗ X) := by
  simp [oddStep_eq_sum_pow_comp, Fin.sum_univ_three, one_eq_id, add_assoc]

/-- The iterates of the zero map vanish, and so does the spectral form `U p^[k](|X|)` at
`X = 0`. -/
example {n : ℕ} (c : Fin n → ℝ) (k : ℕ) :
    (oddStep c)^[k] (0 : E →ₗ[𝕜] F) = 0 ∧
      (0 : E →ₗ[𝕜] F).polarFactor ∘ₗ
        (0 : E →ₗ[𝕜] F).isSymmetric_operatorAbs.cfc (oddScalar c)^[k] = 0 := by
  rw [← oddStep_iterate_eq_polarFactor_comp_cfc, and_self]
  exact Function.iterate_fixed (oddStep_zero c) k

end TauCeti.Examples.NewtonSchulzStep
