/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent

/-!
# The actions of the one-periodic orbits of `H + c(t)`

A Hamiltonian `H` and its sum with a function `c` of time have the same one-periodic orbits
(`TauCeti.SymplecticForm.periodicOrbitsIn.addConst`). The action functional `𝒜_H = -A`, for `A` the
action `TauCeti.SymplecticForm.hamiltonianAction`, of every orbit falls by exactly `∫₀¹ c`
(`TauCeti.SymplecticForm.hamiltonianAction_addConst`, and
`TauCeti.SymplecticForm.hamiltonianAction_addConst_of_continuous` when `H` and `H + c(t)` are
continuous).

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 3, on the action filtration.
-/

public section

open Function MeasureTheory

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {K : Set V} {c : ℝ → ℝ}

/-- **Adding `c(t)` to the Hamiltonian lowers the action `𝒜_H = -A` of every orbit by exactly
`∫₀¹ c`.** -/
theorem hamiltonianAction_addConst (hH : Continuous (uncurry H))
    (hc : IntervalIntegrable c volume 0 1) (x : ω.periodicOrbitsIn H K) :
    ω.hamiltonianAction (fun t x ↦ H t x + c t) (periodicOrbitsIn.addConst c x) =
      ω.hamiltonianAction H x + ∫ t in (0 : ℝ)..1, c t := by
  rw [periodicOrbitsIn.coe_addConst]
  exact ω.hamiltonianAction_add_const (Continuous.intervalIntegrable
    (hH.comp (continuous_id.prodMk (periodicOrbitsIn.continuous x)) :
      Continuous fun t ↦ H t (x.val t)) 0 1) hc

/-- **The action shift for continuous Hamiltonians.** If `H` and `H + c(t)` are continuous, so is
their difference `c`, and the integrability assumption of
`TauCeti.SymplecticForm.hamiltonianAction_addConst` holds. -/
theorem hamiltonianAction_addConst_of_continuous (hH : Continuous (uncurry H))
    (hHc : Continuous (uncurry fun t x ↦ H t x + c t)) (x : ω.periodicOrbitsIn H K) :
    ω.hamiltonianAction (fun t x ↦ H t x + c t) (periodicOrbitsIn.addConst c x) =
      ω.hamiltonianAction H x + ∫ t in (0 : ℝ)..1, c t := by
  have hc : Continuous c := ((hHc.uncurry_right 0).sub (hH.uncurry_right 0)).congr
    fun t ↦ add_sub_cancel_left (H t 0) (c t)
  exact hamiltonianAction_addConst hH (hc.intervalIntegrable 0 1) x

end TauCeti.SymplecticForm
