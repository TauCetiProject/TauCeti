/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations.Contact.Scatter
public import TauCeti.MeasureTheory.Integral.FinMarginal
import TauCeti.Dynamics.HardSphere.Configurations.Contact.Measure

/-!
# Marginals of hard-sphere densities

Let `W` be a density of `N` hard spheres of diameter `ε` which vanishes off the closed hard-core set
`HardSphere.hardCoreSet ε N`. Its marginal of order `s ≤ N` (`TauCeti.finMarginal`) then vanishes
off the closed hard-core set of `s` particles, because particles that overlap still overlap after
further particles are added.

The marginals also inherit the specular boundary condition `W(X, V) = W(X, σ_M V)`, where `σ_M` is
the contact scattering `TauCeti.HardSphere.contactScatter`. Fix `s` particles. For `0 < ε` below
the injectivity radius, the states of the added particles for which one of them is at contact with
another particle form a null set (`TauCeti.HardSphere.ae_contactPairs_append`). Off this set the
contacts of all `N` particles are those of the `s` given ones, so that the contact scattering of the
full configuration moves only the first `s` velocities
(`TauCeti.HardSphere.contactScatter_append`), and the boundary condition passes under the integral.
For `ε ≤ 0`, and for `ε` at least the injectivity radius, the contact scattering is the identity
(`TauCeti.HardSphere.contactScatter_of_nonpos`, `TauCeti.HardSphere.contactScatter_of_radius_le`),
so there the inheritance is trivial.

## Main results

* `TauCeti.HardSphere.finMarginal_eq_zero_of_notMem_hardCoreSet`: the marginals vanish off the
  closed hard-core set.
* `TauCeti.HardSphere.finMarginal_contactScatter` and
  `TauCeti.HardSphere.finMarginal_contactScatter_of_hardCoreSet`: **specular inheritance**.

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  §4.2, (4.2.2) and the statement after (4.2.3).
-/

public section

open MeasureTheory Metric
open scoped ENNReal

namespace TauCeti.HardSphere

open _root_.HardSphere FlatPositionSpace

variable {N s : ℕ} {ε : ℝ}

section Metric

variable {X V : Type*} [PseudoMetricSpace X]

/-- The marginals of a density that vanishes off the closed hard-core set vanish off the closed
hard-core set. -/
theorem finMarginal_eq_zero_of_notMem_hardCoreSet [MeasurableSpace X] [MeasurableSpace V]
    {μ : Measure (X × V)} {W : (Fin N → X × V) → ℝ≥0∞} (hW : ∀ Z ∉ hardCoreSet ε N, W Z = 0)
    (hs : s ≤ N) {Z : Fin s → X × V} (hZ : Z ∉ hardCoreSet ε s) : finMarginal μ hs W Z = 0 := by
  refine finMarginal_eq_zero fun Z' h ↦ hW Z' fun hZ' ↦ hZ ?_
  rw [← h]
  exact comp_mem_hardCoreSet hZ' (Fin.castLEEmb hs)

end Metric

section Scatter

variable {d : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X] [BorelSpace X]
  [FlatPositionSpace d X]

/-- **Specular inheritance**: the marginals of a density that is invariant under the contact
scattering are invariant under the contact scattering. -/
theorem finMarginal_contactScatter {W : (Fin N → X × EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    (hW : ∀ Z, W (contactScatter d ε Z) = W Z)
    (hs : s ≤ N) (Z : Fin s → X × EuclideanSpace ℝ (Fin d)) :
    finMarginal volume hs W (contactScatter d ε Z) = finMarginal volume hs W Z := by
  rcases le_or_gt ε 0 with hε | hε
  · rw [contactScatter_of_nonpos hε]
  rcases le_or_gt (radius d X) (ENNReal.ofReal ε) with hρ | hρ
  · rw [contactScatter_of_radius_le hρ]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
  simp only [finMarginal_eq_lintegral_append]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_contactPairs_append hε.ne' hρ Z m] with Z' h
  rw [← contactScatter_append h, hW]

/-- **Specular inheritance for hard-sphere densities.** Let `W` vanish off the closed hard-core set
and satisfy the specular boundary condition `W(σ_M Z) = W(Z)` at every configuration of the closed
hard-core set whose contacts form a nonempty matching. Then its marginals satisfy the specular
boundary condition. -/
theorem finMarginal_contactScatter_of_hardCoreSet
    {W : (Fin N → X × EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hW : ∀ Z ∉ hardCoreSet ε N, W Z = 0)
    (hW' : ∀ Z ∈ hardCoreSet ε N, (contactPairs ε Z).Nonempty → IsContactMatching ε Z →
      W (contactScatter d ε Z) = W Z)
    (hs : s ≤ N) (Z : Fin s → X × EuclideanSpace ℝ (Fin d)) :
    finMarginal volume hs W (contactScatter d ε Z) = finMarginal volume hs W Z := by
  refine finMarginal_contactScatter (fun Y ↦ ?_) hs Z
  by_cases hY : Y ∈ hardCoreSet ε N
  · by_cases hM : IsContactMatching ε Y
    · rcases (contactPairs ε Y).eq_empty_or_nonempty with h0 | h0
      · rw [contactScatter_of_contactPairs_eq_empty h0]
      · exact hW' Y hY h0 hM
    · rw [contactScatter_of_not_isContactMatching hM]
  · rw [hW Y hY, hW]
    rwa [mem_hardCoreSet_congr (contactScatter_fst ε Y)]

end Scatter

end TauCeti.HardSphere
