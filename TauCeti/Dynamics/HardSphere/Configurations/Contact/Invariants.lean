/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations.Contact.Scatter
public import TauCeti.Dynamics.HardSphere.Configurations.Invariants

/-!
# Collision invariants of contact scattering and reversal

For a phase point `Z = (X, V)` of `N` hard spheres, the contact scattering `σ_M` of
`TauCeti.HardSphere.contactScatter` is, on each contact pair, the scattering map along the contact
normal, which conserves the momentum and the energy of the pair. So `σ_M` preserves the total
momentum `P(V) = Σ_i v_i` and the kinetic energy `H(V) = ½ Σ_i |v_i|²`
(`TauCeti.HardSphere.totalMomentum_contactScatter`,
`TauCeti.HardSphere.kineticEnergy_contactScatter`), and with them every velocity ball
`{Σ_i |v_i|² ≤ R²}` (`TauCeti.HardSphere.sum_norm_sq_contactScatter_le_iff`). The reversal
`ℛ(X, V) = (X, −σ_M V)` preserves `H` and reverses `P`
(`TauCeti.HardSphere.kineticEnergy_reversal`, `TauCeti.HardSphere.totalMomentum_reversal`).

These hold for every diameter `ε`: at a contact the normal is a unit vector or `0`
(`TauCeti.HardSphere.partnerNormal_eq_zero_or_norm_eq_one`), and both scattering maps conserve
energy; when the contacts are not a matching `σ_M` is the identity.

## References

* I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann: Hard Spheres and
  Short-range Potentials*, §2.1.3.
-/

public section

open Function

namespace TauCeti.HardSphere

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureTheory.MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X]

/-- **Contact scattering preserves total momentum**: `P(σ_M V) = P(V)`. -/
theorem totalMomentum_contactScatter (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    totalMomentum (fun i ↦ (contactScatter d ε Z i).2) = totalMomentum fun i ↦ (Z i).2 := by
  by_cases hM : IsContactMatching ε Z
  · simp only [contactScatter_snd_of_isContactMatching hM, contactVelocity_def]
    exact totalMomentum_matchingVelocityScatter _ (contactPartner_involutive hM) _ _
      fun i _ ↦ scatter_partnerNormal_contactPartner hM i
  · simp only [contactScatter_snd_of_not_isContactMatching hM]

/-- **Contact scattering preserves the sum of the squared speeds.** -/
theorem sum_norm_sq_contactScatter (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    ∑ i, ‖(contactScatter d ε Z i).2‖ ^ 2 = ∑ i, ‖(Z i).2‖ ^ 2 := by
  by_cases hM : IsContactMatching ε Z
  · simp only [contactScatter_snd_of_isContactMatching hM, contactVelocity_def]
    exact sum_norm_sq_matchingVelocityScatter _ (contactPartner_involutive hM) _ _
      (fun i _ ↦ scatter_partnerNormal_contactPartner hM i)
      fun _ hi ↦ partnerNormal_eq_zero_or_norm_eq_one hi
  · simp only [contactScatter_snd_of_not_isContactMatching hM]

/-- **Contact scattering preserves kinetic energy**: `H(σ_M V) = H(V)`. -/
theorem kineticEnergy_contactScatter (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    kineticEnergy (fun i ↦ (contactScatter d ε Z i).2) = kineticEnergy fun i ↦ (Z i).2 := by
  rw [kineticEnergy_def, kineticEnergy_def, sum_norm_sq_contactScatter]

/-- **Contact scattering preserves every velocity ball** `{Σ_i |v_i|² ≤ R²}`. -/
theorem sum_norm_sq_contactScatter_le_iff (ε R : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    ∑ i, ‖(contactScatter d ε Z i).2‖ ^ 2 ≤ R ^ 2 ↔ ∑ i, ‖(Z i).2‖ ^ 2 ≤ R ^ 2 := by
  rw [sum_norm_sq_contactScatter]

/-- **The reversal reverses total momentum**: `P(−σ_M V) = −P(V)`. -/
theorem totalMomentum_reversal (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    totalMomentum (fun i ↦ (reversal d ε Z i).2) = -totalMomentum fun i ↦ (Z i).2 := by
  simp only [reversal_snd]
  rw [show (fun i ↦ -(contactScatter d ε Z i).2) = -fun i ↦ (contactScatter d ε Z i).2 from rfl,
    totalMomentum_neg, totalMomentum_contactScatter]

/-- **The reversal preserves kinetic energy**: `H(−σ_M V) = H(V)`. -/
theorem kineticEnergy_reversal (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    kineticEnergy (fun i ↦ (reversal d ε Z i).2) = kineticEnergy fun i ↦ (Z i).2 := by
  simp only [reversal_snd]
  rw [show (fun i ↦ -(contactScatter d ε Z i).2) = -fun i ↦ (contactScatter d ε Z i).2 from rfl,
    kineticEnergy_neg, kineticEnergy_contactScatter]

end TauCeti.HardSphere
