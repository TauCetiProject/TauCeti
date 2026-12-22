/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations.Contact.Scatter
public import TauCeti.Dynamics.HardSphere.Configurations.SignedContact
public import TauCeti.Dynamics.HardSphere.FreeFlow.Basic

/-!
# Galilean invariance and velocity reversal of contacts and of the contact scattering

A common translation of the positions (`TauCeti.HardSphere.translatePositions`) and a common boost
of the velocities (`TauCeti.HardSphere.boostVelocities`) change no difference of positions or of
velocities. So they keep the contact pairs and the normal relative velocities, and commute with the
contact scattering `σ_M` (`TauCeti.HardSphere.contactScatter_translatePositions`,
`TauCeti.HardSphere.contactScatter_boostVelocities`). The contact scattering is linear in the
velocities at fixed positions, so it also commutes with the change of sign of the velocities
(`TauCeti.HardSphere.contactScatter_negVelocities`), which keeps the contact pairs and changes the
sign of the normal relative velocities. All this holds for every diameter `ε`.

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  §4.1 (the reflection law).
-/

public section

open _root_.HardSphere

namespace TauCeti.HardSphere

section Pairs

variable {N : ℕ} {Y V : Type*} [SeminormedAddCommGroup Y]

/-- A common translation of the positions keeps the contact pairs. -/
@[simp]
theorem contactPairs_translatePositions (ε : ℝ) (y : Y) (Z : Fin N → Y × V) :
    contactPairs ε (translatePositions y Z) = contactPairs ε Z := by
  rw [← contactPairs_translate ε Z y]
  congr 1
  funext i
  rw [translatePositions_apply, add_comm]

/-- A common translation of the positions keeps contact matchings. -/
@[simp]
theorem isContactMatching_translatePositions {ε : ℝ} (y : Y) (Z : Fin N → Y × V) :
    IsContactMatching ε (translatePositions y Z) ↔ IsContactMatching ε Z := by
  rw [isContactMatching_iff, isContactMatching_iff, contactPairs_translatePositions]

variable [Add V]

/-- A common boost of the velocities keeps the contact pairs. -/
@[simp]
theorem contactPairs_boostVelocities (ε : ℝ) (c : V) (Z : Fin N → Y × V) :
    contactPairs ε (boostVelocities c Z) = contactPairs ε Z :=
  contactPairs_congr fun i ↦ by rw [boostVelocities_apply]

/-- A common boost of the velocities keeps contact matchings. -/
@[simp]
theorem isContactMatching_boostVelocities {ε : ℝ} (c : V) (Z : Fin N → Y × V) :
    IsContactMatching ε (boostVelocities c Z) ↔ IsContactMatching ε Z :=
  isContactMatching_congr fun i ↦ by rw [boostVelocities_apply]

end Pairs

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureTheory.MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X]

/-- A common translation of the positions keeps the normal relative velocities. -/
@[simp]
theorem normalVelocity_translatePositions (ε : ℝ) (y : X)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    normalVelocity d ε (translatePositions y Z) i j = normalVelocity d ε Z i j := by
  simp only [normalVelocity_def, translatePositions_apply, contactNormal_add]

/-- A common boost of the velocities keeps the normal relative velocities. -/
@[simp]
theorem normalVelocity_boostVelocities (ε : ℝ) (c : EuclideanSpace ℝ (Fin d))
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    normalVelocity d ε (boostVelocities c Z) i j = normalVelocity d ε Z i j := by
  simp only [normalVelocity_def, boostVelocities_apply, add_sub_add_right_eq_sub]

/-- **The contact scattering commutes with common translations of the positions.** -/
theorem contactScatter_translatePositions (ε : ℝ) (y : X)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    contactScatter d ε (translatePositions y Z) = translatePositions y (contactScatter d ε Z) := by
  by_cases hM : IsContactMatching ε Z
  · have hp := contactPartner_eq_of_contactPairs_eq (contactPairs_translatePositions ε y Z)
    rw [contactScatter_of_isContactMatching hM,
      contactScatter_of_isContactMatching ((isContactMatching_translatePositions y Z).2 hM)]
    funext i
    simp only [contactVelocity_def, matchingVelocityScatter_apply, partnerNormal_def, hp,
      translatePositions_apply, contactNormal_add]
  · rw [contactScatter_of_not_isContactMatching hM, contactScatter_of_not_isContactMatching
      ((isContactMatching_translatePositions y Z).not.2 hM)]

/-- **The contact scattering commutes with common boosts of the velocities.** -/
theorem contactScatter_boostVelocities (ε : ℝ) (c : EuclideanSpace ℝ (Fin d))
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    contactScatter d ε (boostVelocities c Z) = boostVelocities c (contactScatter d ε Z) := by
  by_cases hM : IsContactMatching ε Z
  · have hpos : ∀ i, (Z i).1 = (boostVelocities c Z i).1 := fun i ↦ by rw [boostVelocities_apply]
    rw [contactScatter_of_isContactMatching hM,
      contactScatter_of_isContactMatching ((isContactMatching_boostVelocities c Z).2 hM),
      contactVelocity_eq_of_fst_eq hpos]
    funext i
    simp only [contactVelocity_def, matchingVelocityScatter_apply, boostVelocities_apply]
    rw [← Prod.mk_add_mk, scatter_add_diag, Prod.fst_add]
  · rw [contactScatter_of_not_isContactMatching hM, contactScatter_of_not_isContactMatching
      ((isContactMatching_boostVelocities c Z).not.2 hM)]

/-- **The contact scattering commutes with the change of sign of the velocities.** -/
theorem contactScatter_negVelocities (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    contactScatter d ε (negVelocities Z) = negVelocities (contactScatter d ε Z) := by
  -- The reversal `ℛ = −σ_M` is an involution, so `σ_M(−σ_M W) = −W`; take `W = σ_M Z`.
  have h := reversal_reversal (d := d) ε (contactScatter d ε Z)
  simp only [reversal_eq_negVelocities_comp, Function.comp_apply,
    contactScatter_contactScatter] at h
  rw [← h, negVelocities_negVelocities]

end TauCeti.HardSphere
