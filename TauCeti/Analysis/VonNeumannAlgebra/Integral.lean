/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Guu
-/
module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import TauCeti.MeasureTheory.Integral.Bochner.Orbit

/-!
# Orbitwise integrals in a concrete von Neumann algebra

An operator family whose vector orbits are integrable has its orbitwise integral
in any concrete von Neumann algebra containing the family almost everywhere.
The proof commutes each fixed operator in the commutant through the vector integral
and uses the native double-commutant identity. It requires no operator-norm
measurability or integrability of the family.

The integral is the bounded operator `TauCeti.orbitIntegralCLM` defined by its
vector integrals on an arbitrary measure space.
-/

public section

namespace VonNeumannAlgebra

open MeasureTheory

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The orbitwise integral belongs to a concrete von Neumann algebra containing
the operator family almost everywhere, provided every vector orbit is integrable. -/
theorem orbitIntegralCLM_mem (M : VonNeumannAlgebra H) (Q : X → H →L[ℂ] H)
    {μ : Measure X} (hQ : ∀ v, Integrable (fun x ↦ Q x v) μ)
    (hmem : ∀ᵐ x ∂μ, Q x ∈ M) : TauCeti.orbitIntegralCLM Q hQ ∈ M := by
  rw [← M.commutant_commutant]
  apply mem_commutant_iff.mpr
  intro C hC
  ext v
  rw [mul_apply_eq_comp, mul_apply_eq_comp,
    TauCeti.orbitIntegralCLM_apply, TauCeti.orbitIntegralCLM_apply,
    ← C.integral_comp_comm (hQ v)]
  apply integral_congr_ae
  filter_upwards [hmem] with x hx
  simpa only [mul_apply_eq_comp] using
    congrArg (fun T : H →L[ℂ] H ↦ T v) ((mem_commutant_iff.mp hC) (Q x) hx).symm

end VonNeumannAlgebra
