/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Algebra.Order.Field.Pi
import TauCeti.MeasureTheory.Integral.EnergyConcentration

/-!
# Energy concentration confined to a set

Energy of a sequence of densities `f n` concentrates at a point `z` when for some `δ > 0` every ball
about `z` eventually carries energy at least `δ`. The amount `δ` may depend on the point, and then a
set of such points need not be finite even if the total energies are bounded, for instance on a
domain which is not relatively compact.

If the densities are eventually bounded above near every point off a set `D`, then all concentration
points lie in `D`. So if only finitely many of them lie in `D`, there are finitely many in all, and
one amount `δ > 0` concentrates at each of them
(`TauCeti.exists_finset_coe_eq_and_exists_pos_of_concentration`). This brings them into the form in
which `TauCeti.MeasureTheory.Integral.EnergyConcentration` finds their masses.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6, on the finitely many points at which the
  energy of a sequence of curves concentrates.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace TauCeti

/-- **Concentration points off which the densities are bounded are finitely many.** Let energy of
the functions `f n` over `Ω` concentrate at every point of `Z ⊆ Ω`, where the points of `Z` have
measure zero and balls of finite measure, and let the `f n` be eventually bounded above near every
point of `Ω` off `D`. If `Z` has finitely many points in `D`, then it is a finite subset of `D`, and
at least one amount `δ > 0` concentrates at each of its points. -/
theorem exists_finset_coe_eq_and_exists_pos_of_concentration {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ} {Ω D Z : Set X}
    (hZΩ : Z ⊆ Ω) (hZD : (Z ∩ D).Finite) (hz : ∀ z ∈ Z, μ {z} = 0)
    (hfin : ∀ z ∈ Z, ∃ R > 0, μ (ball z R) ≠ ⊤)
    (hconc : ∀ z ∈ Z, ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, f n y ∂μ)
    (hbd : ∀ z ∈ Ω \ D, ∃ N ∈ 𝓝 z, ∃ A, ∀ᶠ n in atTop, ∀ y ∈ N, f n y ≤ A) :
    ∃ Z' : Finset X, ↑Z' = Z ∧ Z ⊆ D ∧
      ∃ δ > 0, ∀ z ∈ Z', ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, f n y ∂μ := by
  have hsub : Z ⊆ D := fun z hzZ ↦ by_contra fun hzD ↦
    have ⟨δ, hδ, h⟩ := hconc z hzZ
    have ⟨N, hN, A, hA⟩ := hbd z ⟨hZΩ hzZ, hzD⟩
    not_forall_eventually_le_setIntegral_ball_of_eventually_eqOn hδ (hz z hzZ) (hfin z hzZ) hN
      (.of_forall fun _ ↦ eqOn_refl _ _) hA h
  obtain ⟨Z, rfl⟩ := (inter_eq_left.2 hsub ▸ hZD).exists_finset_coe
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_of_forall_exists_pos fun z : Z ↦
    have ⟨δ, hδ, h⟩ := hconc z z.property
    ⟨δ, hδ, fun η _ hη ε hε ↦ (h ε hε).mono fun _ ↦ hη.le.trans⟩
  exact ⟨Z, rfl, hsub, δ / 2, half_pos hδ, fun z hz ↦ h _ (half_pos hδ) (half_lt_self hδ) ⟨z, hz⟩⟩

end TauCeti
