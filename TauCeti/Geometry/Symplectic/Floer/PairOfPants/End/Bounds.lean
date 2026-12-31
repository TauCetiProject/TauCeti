/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Linearization.Bounds

/-!
# Bounded derivatives on an end of the pair of pants converging to an orbit

Let `u` be a map on the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, with
values in a symplectic vector space, and let `φ'_r` be the positive end chart of an end `r`
(`TauCeti.Floer.positiveEndChart`). If the derivative of `u ∘ φ'_r` converges to that of an orbit
of a Hamiltonian far out on the end, then it is bounded there. When this holds at every end, `u` has
bounded derivative in the cylindrical metric
(`TauCeti.Floer.exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le`), as the gluing
theorems assume.

## Main results

* `TauCeti.SymplecticForm.exists_forall_norm_fderiv_comp_positiveEndChart_le_of_orbit`: the
  derivative read in the positive end chart is bounded far out on an end converging to an orbit.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of pairs of pants along a common orbit.
-/

public section

open Filter Set Function ContinuousLinearMap Topology TauCeti.ThricePuncturedSphere

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : ℝ → V → ℝ}

/-- **Bounded derivatives on an end converging to an orbit.** Let `x` be an orbit of `X_{H_t}` for a
`C¹` Hamiltonian `H`. If the derivative of a map `u`, read in the positive end chart of the end `r`,
converges to that of the map `(s, t) ↦ x(t)` as `s → ∞`, uniformly on one period, then it is bounded
beyond some height. The orbit is not assumed periodic, and `u` itself need not converge to it. -/
theorem exists_forall_norm_fderiv_comp_positiveEndChart_le_of_orbit (ω : SymplecticForm V)
    (hH : ContDiff ℝ 1 (uncurry H)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) {r : Puncture}
    {u : ℝ × ℝ → V} {c : ℝ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (h : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) -
      (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤ c s) :
    ∃ b C, ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → ‖fderiv ℝ (u ∘ positiveEndChart r) ζ‖ ≤ C := by
  obtain ⟨C, hC⟩ := ω.exists_eventually_forall_norm_fderiv_le_of_orbit hH hx
    (fun s t ↦ by simp only [comp_apply, positiveEndChart_add_one]) hc h
  obtain ⟨b, hb⟩ := eventually_atTop.1 hC
  exact ⟨b, C, fun ζ hζ ↦ hb ζ.1 hζ ζ.2⟩

end TauCeti.SymplecticForm
