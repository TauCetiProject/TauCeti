/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

/-!
# The chain rule for Hamiltonian vector fields of functions pulled back from a vector space

Let `e : M → V` be a map from a manifold with a smooth two-form to a finite-dimensional vector
space. The Hamiltonian vector field of `g ∘ e` at a point is a combination of the Hamiltonian vector
fields of the coordinates of `e`, with coefficients the partial derivatives of `g`
(`TauCeti.SmoothTwoForm.hamiltonianVectorField_comp_eq_sum`). For `V = ℝ` this is
`TauCeti.SmoothTwoForm.hamiltonianVectorField_comp`.
-/

public section

open scoped ContDiff Manifold Matrix

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The Hamiltonian vector field of a function pulled back from a vector space.** If `e : M → V`
is differentiable at `x`, `g : V → ℝ` is differentiable at `e x` and `b` is a basis of `V`, then
`X_{g ∘ e}(x) = ∑ i, ∂ᵢ g(e x) X_{eᵢ}(x)`, where `eᵢ` are the coordinates of `e` in the basis. -/
theorem hamiltonianVectorField_comp_eq_sum (σ : SmoothTwoForm I M) {V ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] (b : Module.Basis ι ℝ V) {e : M → V}
    {g : V → ℝ} {x : M} (hg : DifferentiableAt ℝ g (e x)) (he : MDifferentiableAt I 𝓘(ℝ, V) e x) :
    σ.hamiltonianVectorField (fun y ↦ g (e y)) x =
      ∑ i, fderiv ℝ g (e x) (b i) • σ.hamiltonianVectorField (fun y ↦ b.repr (e y) i) x := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis b
  -- Only the derivative of `g` at `e x` matters, and that is a linear function of the coordinates.
  have h₁ : σ.hamiltonianVectorField (g ∘ e) x =
      σ.hamiltonianVectorField (fderiv ℝ g (e x) ∘ e) x :=
    σ.hamiltonianVectorField_comp_eq_of_mvfderiv_eq he hg.mdifferentiableAt
      (fderiv ℝ g (e x)).mdifferentiableAt
      (by rw [mvfderiv_eq_fderiv, mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv])
  have h₂ : fderiv ℝ g (e x) ∘ e =
      fun y ↦ (fun i ↦ fderiv ℝ g (e x) (b i)) ⬝ᵥ fun i ↦ b.repr (e y) i := by
    funext y
    conv_lhs => rw [Function.comp_apply, ← b.sum_repr (e y), map_sum]
    simp [dotProduct, mul_comm]
  refine h₁.trans (h₂ ▸ σ.hamiltonianVectorField_dotProduct (fun i ↦ ?_) _)
  exact ((LinearMap.toContinuousLinearMap (b.coord i)).mdifferentiableAt).comp x he

end TauCeti.SmoothTwoForm
