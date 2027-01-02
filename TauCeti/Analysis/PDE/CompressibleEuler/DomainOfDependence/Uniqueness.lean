/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.CausalPast
public import TauCeti.Analysis.PDE.HalfSpaceDomain
import TauCeti.Analysis.PDE.CompressibleEuler.SymbolCone
import TauCeti.Analysis.PDE.SymmetricHyperbolic.DomainOfDependence

/-!
# Uniqueness on causal pasts for the compressible Euler equations

Two classical solutions of the compressible Euler equations with the same data on an open set agree
on the causal past of each point which depends on these data for the sound cones of the first
solution, if the second solution is defined there. Only the cones of the first solution enter.

## Main results

* `TauCeti.CompressibleEuler.EquationOfState.IsSolution.eqOn_causalPast`: uniqueness on causal
  pasts, from the theorem `TauCeti.QuasilinearSystem.eqOn_causalPast` for quasilinear symmetric
  hyperbolic systems.

## References

* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space
  Variables*, Springer (1984), Chapter 2, §2.1: the energy method behind the uniqueness theorem for
  symmetric hyperbolic systems.
-/

public section

open Set

namespace TauCeti.CompressibleEuler.EquationOfState

variable {n : ℕ} {e : EquationOfState} {t₀ : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
  {D O : Set (ℝ × EuclideanSpace ℝ (Fin n))}
  {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
  {p : ℝ × EuclideanSpace ℝ (Fin n)}

/-- **Uniqueness on causal pasts for the compressible Euler equations.** Let `U₁` be a classical
solution on a half-space domain `D`, and let `p` lie in the domain of dependence in `D` of
`{t₀} × S`, with `S` open, for the sound cones of `U₁`. Let `U₂` be a classical solution on a
half-space domain `O` containing the causal past of `p` in `D`. If `U₁ = U₂` at the points of
`{t₀} × S` in `O`, then `U₁ = U₂` on the causal past of `p`. -/
theorem IsSolution.eqOn_causalPast (h₁ : e.IsSolution D U₁) (h₂ : e.IsSolution O U₂)
    (hD : IsHalfSpaceDomain t₀ D) (hO : IsHalfSpaceDomain t₀ O) (hS : IsOpen S)
    (hdata : ∀ x ∈ S, (t₀, x) ∈ O → U₁ (t₀, x) = U₂ (t₀, x))
    (hp : p ∈ futureDomainOfDependence (e.acousticalCone U₁) D ({t₀} ×ˢ S))
    (hpO : causalPast (e.acousticalCone U₁) D p ⊆ O) :
    EqOn U₁ U₂ (causalPast (e.acousticalCone U₁) D p) := by
  have hκ : e.acousticalConeMap n ∘ (fun q ↦ stateEquiv n (U₁ q)) = e.acousticalCone U₁ :=
    funext fun q ↦ by simp
  rw [← hκ] at hp hpO ⊢
  have h := QuasilinearSystem.eqOn_causalPast (Q := e.quasilinearSystem n)
    (U₂ := fun q ↦ stateEquiv n (U₂ q))
    (by simpa only [quasilinearSystem_domain] using continuousOn_acousticalConeMap)
    (fun U hU ↦ dominates_acousticalConeMap (by simpa only [quasilinearSystem_domain] using hU))
    hD hO (isClassicalSolution_quasilinearSystem_iff.2 h₁)
    (isClassicalSolution_quasilinearSystem_iff.2 h₂) hS
    (fun x hx hxO ↦ congrArg _ (hdata x hx hxO)) hp hpO
  exact fun q hq ↦ (stateEquiv n).injective (h hq)

end TauCeti.CompressibleEuler.EquationOfState
