/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
import TauCeti.Geometry.Symplectic.Floer.Linearization.Truncation

/-!
# Connecting trajectories only see the data near their target set

A connecting trajectory of `(H_t, J_t)` with values in a set `K` solves an equation which at
`(s, t)` only involves `J_t` and the derivative of `H_t` at a point of `K`. So Floer data that
agree near `K` have the same connecting trajectories in `K`
(`TauCeti.SymplecticForm.isConnectingTrajectory_congr_of_eventually_nhdsSet`). With this, data on a
symplectic vector space can be changed away from a compact set, for instance to make them bounded,
without changing the trajectories in that set.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on connecting orbits.
-/

public section

open Filter Set Topology

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H H' : ℝ → V → ℝ} {J J' : ℝ → V → AlmostComplexStructure V} {K : Set V}
  {x₀ x₁ : ℝ → V} {u : ℝ × ℝ → V}

/-- **Data that agree near `K` have the same connecting trajectories in `K`.** -/
theorem isConnectingTrajectory_congr_of_eventually_nhdsSet
    (h : ∀ᶠ y in 𝓝ˢ K, ∀ t, J' t y = J t y ∧ H' t y = H t y) :
    ω.IsConnectingTrajectory H' J' K x₀ x₁ u ↔ ω.IsConnectingTrajectory H J K x₀ x₁ u := by
  have aux {G G' : ℝ → V → ℝ} {I I' : ℝ → V → AlmostComplexStructure V}
      (h : ∀ᶠ y in 𝓝ˢ K, ∀ t, I' t y = I t y ∧ G' t y = G t y)
      (hu : ω.IsConnectingTrajectory G I K x₀ x₁ u) : ω.IsConnectingTrajectory G' I' K x₀ x₁ u := by
    have hz (z : ℝ × ℝ) := eventually_nhdsSet_iff_forall.1 h (u z) (hu.mem z)
    have hd (z : ℝ × ℝ) : ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ G' w.2) u z =
        ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ G w.2) u z :=
      ω.perturbedFDeriv_congr_data_of_eventuallyEq u .rfl ((hz z).mono fun _ hy ↦ (hy z.2).2)
    refine { hu with isComplexLinearMap := fun z ↦ ?_, lintegral_floerEnergyDensity_ne_top := ?_ }
    · rw [hd, ((hz z).self_of_nhds z.2).1]
      exact hu.isComplexLinearMap z
    · simpa only [floerEnergyDensity_def, hd] using hu.lintegral_floerEnergyDensity_ne_top
  exact ⟨aux (h.mono fun y hy t ↦ ⟨(hy t).1.symm, (hy t).2.symm⟩), aux h⟩

end TauCeti.SymplecticForm
