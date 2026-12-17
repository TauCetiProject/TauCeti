/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Order.LocalExtr
public import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Viscosity solutions of the Hamilton–Jacobi equation `-∂ₜu + H(x, Dₓu) = 0`

For `φ` on `ℝ × E`, we use `timeFDeriv φ t x = Dφ(t, x)(1, 0)` and
`spatialFDeriv φ x t = Dφ(t, x) ∘ (v ↦ (0, v))` from `TauCeti.Analysis.Calculus.ParametricFDeriv`.
For a Hamiltonian `H : E → (E →L[ℝ] ℝ) → ℝ`, a set `Ω ⊆ ℝ × E` and `u : ℝ × E → ℝ`, the
function `u` is a viscosity subsolution of `-∂ₜu + H(x, Dₓu) = 0` on `Ω` when
`-∂ₜφ(z) + H(x, Dₓφ(z)) ≤ 0` for every `C¹` function `φ` and every `z = (t, x) ∈ Ω` at which
`u - φ` has a local maximum relative to `Ω`. It is a viscosity supersolution when
`0 ≤ -∂ₜφ(z) + H(x, Dₓφ(z))` at local minima, and a viscosity solution when it is both. This is the
equation solved by the value function of a finite-horizon optimal control problem, which is given
at the final time.

## Main definitions

* `TauCeti.IsHamiltonJacobiViscositySubsolution`,
  `TauCeti.IsHamiltonJacobiViscositySupersolution` and
  `TauCeti.IsHamiltonJacobiViscositySolution`: viscosity sub-, super- and solutions of
  `-∂ₜu + H(x, Dₓu) = 0` on `Ω`.

## Provenance

Adapted to the terminal-value convention from PDEAtlas (https://github.com/lean-dojo/PDEAtlas),
commit `69b65dd`, `PDE/Hyperbolic/HamiltonJacobi/Control/Viscosity.lean`,
Apache-2.0.

## References

* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §5.3.2, p. 140, and §5.3.3, p. 141.
-/

public section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `u` is a viscosity subsolution of `-∂ₜu + H(x, Dₓu) = 0` on `Ω`: whenever `φ` is `C¹` and
`u - φ` has a local maximum relative to `Ω` at `z ∈ Ω`, `-∂ₜφ(z) + H(x, Dₓφ(z)) ≤ 0`, where `x` is
the state coordinate of `z`. -/
structure IsHamiltonJacobiViscositySubsolution (H : E → (E →L[ℝ] ℝ) → ℝ) (Ω : Set (ℝ × E))
    (u : ℝ × E → ℝ) : Prop where
  /-- The viscosity inequality at a local maximum of `u - φ` relative to `Ω`. -/
  le_zero ⦃φ : ℝ × E → ℝ⦄ (hφ : ContDiff ℝ 1 φ) ⦃z : ℝ × E⦄ (hz : z ∈ Ω)
    (hmax : IsLocalMaxOn (fun w ↦ u w - φ w) Ω z) :
    -timeFDeriv φ z.1 z.2 + H z.2 (spatialFDeriv φ z.2 z.1) ≤ 0

/-- `u` is a viscosity supersolution of `-∂ₜu + H(x, Dₓu) = 0` on `Ω`: whenever `φ` is `C¹` and
`u - φ` has a local minimum relative to `Ω` at `z ∈ Ω`, `0 ≤ -∂ₜφ(z) + H(x, Dₓφ(z))`, where `x` is
the state coordinate of `z`. -/
structure IsHamiltonJacobiViscositySupersolution (H : E → (E →L[ℝ] ℝ) → ℝ) (Ω : Set (ℝ × E))
    (u : ℝ × E → ℝ) : Prop where
  /-- The viscosity inequality at a local minimum of `u - φ` relative to `Ω`. -/
  zero_le ⦃φ : ℝ × E → ℝ⦄ (hφ : ContDiff ℝ 1 φ) ⦃z : ℝ × E⦄ (hz : z ∈ Ω)
    (hmin : IsLocalMinOn (fun w ↦ u w - φ w) Ω z) :
    0 ≤ -timeFDeriv φ z.1 z.2 + H z.2 (spatialFDeriv φ z.2 z.1)

/-- A viscosity solution of `-∂ₜu + H(x, Dₓu) = 0` on `Ω` is both a viscosity subsolution and a
viscosity supersolution. -/
structure IsHamiltonJacobiViscositySolution (H : E → (E →L[ℝ] ℝ) → ℝ) (Ω : Set (ℝ × E))
    (u : ℝ × E → ℝ) : Prop
    extends IsHamiltonJacobiViscositySubsolution H Ω u,
      IsHamiltonJacobiViscositySupersolution H Ω u

end TauCeti
