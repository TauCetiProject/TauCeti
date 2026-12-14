/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.MixedPower

/-!
# The top power and relative spectrum of a real (1,1)-form

At a point of a Hermitian manifold, the top power of a (1,1)-form is the product of its
relative eigenvalues times the metric's top power. This is the case `k = n`, `l = 0`
of the mixed-power identity in
`TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.MixedPower`.
In particular, for a `C²` function `φ`, the top power of `χ + i ∂∂bar φ` is the product of the
relative eigenvalues `λ_κ[χ + i ∂∂bar φ]` times the metric's top power.
-/

public section

open Complex Module ContinuousAlternatingMap
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {κ : SmoothTwoForm 𝓘(ℝ, E) X} {α : RoughForm 𝓘(ℝ, E) X ℝ 2} {x : X}

/-- The top wedge power of a (1,1)-form is its relative eigenvalue product times the corresponding
power of the Hermitian reference form. -/
theorem Compatible.wedgePow_eq_prod_relEigenvalueFunction_smul
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v]) :
    (α x).wedgePow (finrank ℂ E) =
      (∏ i, relEigenvalueFunction E κ α 0 x i) •
        (κ.val x).wedgePow (finrank ℂ E) := by
  ext v
  have h := hκ.pairedWedge_wedgePow_wedgePow_eq_esymm_relEigenvalueFunction_mul hα
    (k := finrank ℂ E) (l := 0) (by omega) v
  have he := TauCeti.eval_esymm_card (relEigenvalueFunction E κ α 0 x)
  simp only [Fintype.card_fin] at he
  simpa only [pairedWedge_apply_zero_right, wedgePow_zero_apply, ContinuousLinearMap.mul_apply',
    mul_one, Nat.factorial_zero, Nat.cast_one, div_self (by positivity :
      ((finrank ℂ E).factorial : ℝ) ≠ 0), one_mul, Fin.cast_refl, Function.comp_id,
    he, _root_.smul_apply, smul_eq_mul]
    using h

variable {χ : RoughForm 𝓘(ℝ, E) X ℝ 2} {φ : X → ℝ}

/-- **The top power of `χ + i ∂∂bar φ`.** On a Hermitian manifold, where `χ` has type (1,1) and
`φ` is `C²`, the top power of `χ_φ = χ + i ∂∂bar φ` is `(∏ᵢ λᵢ[χ_φ])·κ^n`, for the eigenvalues
`λ[χ_φ] = λ_κ[χ + i ∂∂bar φ](x)`. -/
theorem Compatible.wedgePow_add_ddbarForm_eq_prod_smul
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ u v : E, χ x ![I • u, I • v] = χ x ![u, v])
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) :
    ((χ + ddbarForm E φ) x).wedgePow (finrank ℂ E) =
      (∏ i, relEigenvalueFunction E κ χ φ x i) • (κ.val x).wedgePow (finrank ℂ E) := by
  rw [← relEigenvalueFunction_add_ddbarForm κ χ hφ]
  exact hκ.wedgePow_eq_prod_relEigenvalueFunction_smul fun u v ↦ by simp [hχ]

end TauCeti.SmoothTwoForm
