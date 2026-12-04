/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Quadratic

/-!
# Quadratic Hamiltonians under linear symplectomorphisms

Let `e : V ≃ W` be a linear symplectomorphism from `(V, ω)` to `(W, ω')`. Pulling a quadratic
form `Q` on `W` back along `e` conjugates its Hamiltonian endomorphism:

`A_{Q ∘ e} = e⁻¹ ∘ A_Q ∘ e`

(`TauCeti.SymplecticForm.IsSymplectomorphism.hamiltonianEnd_comp`), since
`ω (e⁻¹ A_Q e v) w = ω' (A_Q e v) (e w) = polar Q (e v) (e w)`. Consequently the Poisson bracket
of quadratic Hamiltonians is natural: `{Q ∘ e, R ∘ e} = {Q, R} ∘ e`
(`TauCeti.SymplecticForm.IsSymplectomorphism.quadraticPoissonBracket_comp`). This is how Hessians
computed in symplectic coordinates, such as a Darboux chart, are compared with Hessians on a
tangent space.
-/

public section

noncomputable section

namespace TauCeti.SymplecticForm

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {ω : SymplecticForm V}
  {ω' : SymplecticForm W} {e : V ≃ₗ[ℝ] W}

/-- **Pullback along a linear symplectomorphism conjugates Hamiltonian endomorphisms**:
`A_{Q ∘ e} = e⁻¹ ∘ A_Q ∘ e`. -/
theorem IsSymplectomorphism.hamiltonianEnd_comp (he : IsSymplectomorphism ω ω' e)
    (Q : QuadraticForm ℝ W) :
    ω.hamiltonianEnd (Q.comp (e : V →ₗ[ℝ] W)) =
      (e.symm : W →ₗ[ℝ] V) ∘ₗ ω'.hamiltonianEnd Q ∘ₗ (e : V →ₗ[ℝ] W) := by
  refine (ω.eq_hamiltonianEnd_iff.2 fun v w ↦ ?_).symm
  rw [← he.apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, apply_hamiltonianEnd]
  simp [QuadraticMap.polar]

/-- **The Poisson bracket of quadratic Hamiltonians is natural** under linear symplectomorphisms:
`{Q ∘ e, R ∘ e} = {Q, R} ∘ e`. -/
theorem IsSymplectomorphism.quadraticPoissonBracket_comp (he : IsSymplectomorphism ω ω' e)
    (Q R : QuadraticForm ℝ W) :
    ω.quadraticPoissonBracket (Q.comp (e : V →ₗ[ℝ] W)) (R.comp (e : V →ₗ[ℝ] W)) =
      (ω'.quadraticPoissonBracket Q R).comp (e : V →ₗ[ℝ] W) := by
  ext v
  rw [quadraticPoissonBracket_apply, he.hamiltonianEnd_comp, he.hamiltonianEnd_comp,
    QuadraticMap.comp_apply, quadraticPoissonBracket_apply, ← he.apply]
  simp

end TauCeti.SymplecticForm
