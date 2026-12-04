/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold

/-!
# The Floer equation with zero perturbation, for a manifold target

With zero perturbation `K = 0` the Hamiltonian vector fields vanish, so the Floer equation
`(du - X_K)^{0,1} = 0` for a map `u : ℝ × ℝ → M` into a manifold with a two-form is the
Cauchy–Riemann equation `∂ₜu = J ∂ₛu`.

## Main results

* `TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_iff`: with zero perturbation,
  the perturbed derivative is complex linear exactly when `u` solves the Cauchy–Riemann equation.
-/

public section

open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]

/-- With zero perturbation, the perturbed derivative is complex linear exactly when `u` solves the
Cauchy–Riemann equation `∂ₜu = J ∂ₛu` at `z`. -/
theorem isComplexLinearMap_perturbedMFDeriv_zero_iff (ω : SmoothTwoForm I M) (u : ℝ × ℝ → M)
    (z : ℝ × ℝ) (J : AlmostComplexStructure (TangentSpace I (u z))) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap ↔
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag =
        J (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal) := by
  rw [isComplexLinearMap_stdComplexLine_iff]
  simp [hamiltonianVectorField_const]

end TauCeti.SmoothTwoForm
