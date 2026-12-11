/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Order.LocalExtr

/-!
# Viscosity solutions of the Hamilton–Jacobi equation `-∂ₜu + H(x, Dₓu) = 0`

For a function `φ` on `ℝ × E`, `TauCeti.timeDeriv φ z = Dφ(z)(1, 0)` is its time derivative and
`TauCeti.spaceDeriv φ z = Dφ(z) ∘ (v ↦ (0, v))` its spatial derivative, a continuous linear map on
`E`. For a Hamiltonian `H : E → (E →L[ℝ] ℝ) → ℝ`, a set `Ω ⊆ ℝ × E` and `u : ℝ × E → ℝ`, the
function `u` is a viscosity subsolution of `-∂ₜu + H(x, Dₓu) = 0` on `Ω` when
`-∂ₜφ(z) + H(x, Dₓφ(z)) ≤ 0` for every `C¹` function `φ` and every `z = (t, x) ∈ Ω` at which
`u - φ` has a local maximum relative to `Ω`. It is a viscosity supersolution when
`0 ≤ -∂ₜφ(z) + H(x, Dₓφ(z))` at local minima, and a viscosity solution when it is both. This is the
equation solved by the value function of a finite-horizon optimal control problem, which is given
at the final time.

## Main definitions

* `TauCeti.timeDeriv` and `TauCeti.spaceDeriv`: the partial derivatives of a function on `ℝ × E`.
* `TauCeti.IsHamiltonJacobiViscositySubsolution`,
  `TauCeti.IsHamiltonJacobiViscositySupersolution` and
  `TauCeti.IsHamiltonJacobiViscositySolution`: viscosity sub-, super- and solutions of
  `-∂ₜu + H(x, Dₓu) = 0` on `Ω`.

## Main results

* `TauCeti.fderiv_apply_eq_smul_timeDeriv_add_spaceDeriv`: `Dφ(z)(h, v) = h ∂ₜφ(z) + Dₓφ(z) v`.

## References

* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §5.3.2, p. 140, and §5.3.3, p. 141.
-/

@[expose] public section

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The time derivative `∂ₜφ(z) = Dφ(z)(1, 0)` of a function on `ℝ × E`. -/
noncomputable def timeDeriv (φ : ℝ × E → F) (z : ℝ × E) : F :=
  fderiv ℝ φ z (1, 0)

/-- The spatial derivative `Dₓφ(z) = Dφ(z) ∘ (v ↦ (0, v))` of a function on `ℝ × E`, a continuous
linear map on `E`. -/
noncomputable def spaceDeriv (φ : ℝ × E → F) (z : ℝ × E) : E →L[ℝ] F :=
  (fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ ℝ E)

/-- The derivative of a function on `ℝ × E` in the direction `(h, v)` is
`h ∂ₜφ(z) + Dₓφ(z) v`. -/
theorem fderiv_apply_eq_smul_timeDeriv_add_spaceDeriv (φ : ℝ × E → F) (z : ℝ × E) (h : ℝ)
    (v : E) : fderiv ℝ φ z (h, v) = h • timeDeriv φ z + spaceDeriv φ z v := by
  have : ((h, v) : ℝ × E) = h • ((1 : ℝ), (0 : E)) + ContinuousLinearMap.inr ℝ ℝ E v := by simp
  rw [this, map_add, map_smul]
  rfl

/-- `u` is a viscosity subsolution of `-∂ₜu + H(x, Dₓu) = 0` on `Ω`: whenever `φ` is `C¹` and
`u - φ` has a local maximum relative to `Ω` at `z ∈ Ω`, `-∂ₜφ(z) + H(x, Dₓφ(z)) ≤ 0`, where `x` is
the state coordinate of `z`. -/
structure IsHamiltonJacobiViscositySubsolution (H : E → (E →L[ℝ] ℝ) → ℝ) (Ω : Set (ℝ × E))
    (u : ℝ × E → ℝ) : Prop where
  /-- The viscosity inequality at a local maximum of `u - φ` relative to `Ω`. -/
  le_zero ⦃φ : ℝ × E → ℝ⦄ (hφ : ContDiff ℝ 1 φ) ⦃z : ℝ × E⦄ (hz : z ∈ Ω)
    (hmax : IsLocalMaxOn (fun w ↦ u w - φ w) Ω z) : -timeDeriv φ z + H z.2 (spaceDeriv φ z) ≤ 0

/-- `u` is a viscosity supersolution of `-∂ₜu + H(x, Dₓu) = 0` on `Ω`: whenever `φ` is `C¹` and
`u - φ` has a local minimum relative to `Ω` at `z ∈ Ω`, `0 ≤ -∂ₜφ(z) + H(x, Dₓφ(z))`, where `x` is
the state coordinate of `z`. -/
structure IsHamiltonJacobiViscositySupersolution (H : E → (E →L[ℝ] ℝ) → ℝ) (Ω : Set (ℝ × E))
    (u : ℝ × E → ℝ) : Prop where
  /-- The viscosity inequality at a local minimum of `u - φ` relative to `Ω`. -/
  zero_le ⦃φ : ℝ × E → ℝ⦄ (hφ : ContDiff ℝ 1 φ) ⦃z : ℝ × E⦄ (hz : z ∈ Ω)
    (hmin : IsLocalMinOn (fun w ↦ u w - φ w) Ω z) : 0 ≤ -timeDeriv φ z + H z.2 (spaceDeriv φ z)

/-- A viscosity solution of `-∂ₜu + H(x, Dₓu) = 0` on `Ω` is both a viscosity subsolution and a
viscosity supersolution. -/
structure IsHamiltonJacobiViscositySolution (H : E → (E →L[ℝ] ℝ) → ℝ) (Ω : Set (ℝ × E))
    (u : ℝ × E → ℝ) : Prop
    extends IsHamiltonJacobiViscositySubsolution H Ω u,
      IsHamiltonJacobiViscositySupersolution H Ω u

end TauCeti
