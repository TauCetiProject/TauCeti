/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations.CollisionNull
public import TauCeti.Dynamics.HardSphere.Configurations.Contact.Scatter
public import TauCeti.Dynamics.HardSphere.PositionSpace.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Contact scattering and reversal preserve phase volume

The contact scattering `σ_M` (`TauCeti.HardSphere.contactScatter`) changes velocities only at
configurations with a contact pair, `‖x_i − x_j‖ = ε` for some `i ≠ j`. When the position spheres
of radius `ε` are null (for the volume of a flat position space: `0 < ε` below the injectivity
radius), these configurations form a null set of the product phase measure
`P = ⨂_i μ ⊗ ν_i` (`MeasureTheory.Measure.pi_anyContact_eq_zero`). Hence, almost everywhere,

* `σ_M = id`, and
* the reversal `ℛ(X, V) = (X, −σ_M V)` (`TauCeti.HardSphere.reversal`) is the velocity
  negation `(X, V) ↦ (X, −V)` (`TauCeti.HardSphere.negVelocities`).

Both maps therefore preserve `P` and every measure absolutely continuous with respect to it, in
particular the restriction of the phase volume to the closed hard-core set `hardCoreSet ε N`; for
the reversal this needs velocity laws invariant under `v ↦ −v`, such as Lebesgue measure. The maps
`σ_M` and `ℛ` are only shown almost-everywhere measurable, which is what the image-measure
statements need.

## Main declarations

* `TauCeti.HardSphere.contactScatter_ae_eq_id`, `TauCeti.HardSphere.reversal_ae_eq_negVelocities`:
  `σ_M = id` and `ℛ = (X, −V)` off a null set.
* `TauCeti.HardSphere.map_contactScatter`, `TauCeti.HardSphere.map_reversal_restrict_hardCoreSet`:
  `σ_M` and `ℛ` preserve the phase measure and its restriction to `hardCoreSet ε N`.
* `TauCeti.HardSphere.map_contactScatter_volume_restrict_hardCoreSet`,
  `TauCeti.HardSphere.map_reversal_volume_restrict_hardCoreSet`: the same for the phase volume
  of a flat position space, `0 < ε` below the injectivity radius.

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  p. 33 (the pre-image of a post-collisional configuration).
-/

public section

open MeasureTheory Metric

namespace TauCeti.HardSphere

open _root_.HardSphere FlatPositionSpace

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X]

/-- The velocity negation `(X, V) ↦ (X, −V)` of a phase point. -/
def negVelocities {Y V : Type*} [Neg V] (Z : Fin N → Y × V) : Fin N → Y × V :=
  fun i ↦ ((Z i).1, -(Z i).2)

@[simp]
theorem negVelocities_apply {Y V : Type*} [Neg V] (Z : Fin N → Y × V) (i : Fin N) :
    negVelocities Z i = ((Z i).1, -(Z i).2) :=
  (rfl)

/-- Negating velocities keeps the closed hard-core set, which depends on positions only. -/
theorem negVelocities_preimage_hardCoreSet {Y V : Type*} [PseudoMetricSpace Y] [Neg V] (ε : ℝ) :
    negVelocities ⁻¹' hardCoreSet ε N = (hardCoreSet ε N : Set (Fin N → Y × V)) := by
  ext Z
  simp only [Set.mem_preimage, mem_hardCoreSet_iff, negVelocities_apply]

/-- Negating velocities preserves a product of position measures and velocity laws invariant
under `v ↦ −v`. -/
theorem measurePreserving_negVelocities {Y V : Type*} [MeasurableSpace Y] [MeasurableSpace V]
    [Neg V] [MeasurableNeg V] (μ : Measure Y) (ν : Fin N → Measure V) [SigmaFinite μ]
    [∀ i, SigmaFinite (ν i)] [∀ i, (ν i).IsNegInvariant] :
    MeasurePreserving negVelocities (Measure.pi fun i ↦ μ.prod (ν i))
      (Measure.pi fun i ↦ μ.prod (ν i)) :=
  measurePreserving_pi _ _ fun _ ↦ (MeasurePreserving.id μ).prod (Measure.measurePreserving_neg _)

variable {ε : ℝ}

/-- The contact scattering moves only configurations with a contact pair. -/
theorem contactScatter_eq_self_of_not_exists {Z : Fin N → X × EuclideanSpace ℝ (Fin d)}
    (h : ¬ ∃ i j, i ≠ j ∧ dist (Z i).1 (Z j).1 = ε) : contactScatter d ε Z = Z :=
  contactScatter_of_contactPairs_eq_empty (contactPairs_eq_empty_iff.2 h)

section General

variable (μ : Measure X) (ν : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite μ] [SigmaFinite ν]

/-- **The contact scattering is the identity almost everywhere** for a product phase measure
whose position spheres of radius `ε` are null. -/
theorem contactScatter_ae_eq_id (hSphere : ∀ x, μ (sphere x ε) = 0) :
    contactScatter d ε =ᵐ[Measure.pi fun _ : Fin N ↦ μ.prod ν] id := by
  refine measure_mono_null (fun Z hZ ↦ ?_) (μ.pi_anyContact_eq_zero ν hSphere N)
  by_contra h
  exact hZ (contactScatter_eq_self_of_not_exists h)

/-- **The reversal is the velocity negation almost everywhere**: `ℛ(X, V) = (X, −V)` off a null
set, for a product phase measure whose position spheres of radius `ε` are null. -/
theorem reversal_ae_eq_negVelocities (hSphere : ∀ x, μ (sphere x ε) = 0) :
    reversal d ε =ᵐ[Measure.pi fun _ : Fin N ↦ μ.prod ν] negVelocities := by
  filter_upwards [contactScatter_ae_eq_id μ ν hSphere] with Z hZ
  funext i
  rw [reversal_apply, hZ, id, negVelocities_apply]

variable {μ ν}

/-- The contact scattering is almost-everywhere measurable for every measure absolutely
continuous with respect to the phase measure. -/
theorem aemeasurable_contactScatter (hSphere : ∀ x, μ (sphere x ε) = 0)
    {m : Measure (Fin N → X × EuclideanSpace ℝ (Fin d))}
    (hm : m ≪ Measure.pi fun _ : Fin N ↦ μ.prod ν) : AEMeasurable (contactScatter d ε) m :=
  measurable_id.aemeasurable.congr
    (Filter.EventuallyEq.symm (hm.ae_le (contactScatter_ae_eq_id μ ν hSphere)))

/-- **The contact scattering preserves the phase measure**, and every measure absolutely
continuous with respect to it. -/
theorem map_contactScatter (hSphere : ∀ x, μ (sphere x ε) = 0)
    {m : Measure (Fin N → X × EuclideanSpace ℝ (Fin d))}
    (hm : m ≪ Measure.pi fun _ : Fin N ↦ μ.prod ν) : m.map (contactScatter d ε) = m := by
  rw [Measure.map_congr (hm.ae_le (contactScatter_ae_eq_id μ ν hSphere)), Measure.map_id]

/-- The reversal is almost-everywhere measurable for every measure absolutely continuous with
respect to the phase measure. -/
theorem aemeasurable_reversal (hSphere : ∀ x, μ (sphere x ε) = 0)
    {m : Measure (Fin N → X × EuclideanSpace ℝ (Fin d))}
    (hm : m ≪ Measure.pi fun _ : Fin N ↦ μ.prod ν) : AEMeasurable (reversal d ε) m := by
  have hneg : Measurable (negVelocities (N := N) (Y := X) (V := EuclideanSpace ℝ (Fin d))) := by
    unfold negVelocities
    fun_prop
  exact hneg.aemeasurable.congr
    (Filter.EventuallyEq.symm (hm.ae_le (reversal_ae_eq_negVelocities μ ν hSphere)))

/-- **The reversal preserves the phase measure** when the velocity law is invariant under
`v ↦ −v`. -/
theorem map_reversal [ν.IsNegInvariant] (hSphere : ∀ x, μ (sphere x ε) = 0) :
    (Measure.pi fun _ : Fin N ↦ μ.prod ν).map (reversal d ε) =
      Measure.pi fun _ : Fin N ↦ μ.prod ν := by
  rw [Measure.map_congr (reversal_ae_eq_negVelocities μ ν hSphere),
    (measurePreserving_negVelocities μ fun _ ↦ ν).map_eq]

/-- **The reversal preserves the phase measure restricted to the closed hard-core set** when the
velocity law is invariant under `v ↦ −v`. -/
theorem map_reversal_restrict_hardCoreSet [ν.IsNegInvariant]
    (hSphere : ∀ x, μ (sphere x ε) = 0) :
    ((Measure.pi fun _ : Fin N ↦ μ.prod ν).restrict (hardCoreSet ε N)).map (reversal d ε) =
      (Measure.pi fun _ : Fin N ↦ μ.prod ν).restrict (hardCoreSet ε N) := by
  have hs : MeasurableSet (hardCoreSet ε N : Set (Fin N → X × EuclideanSpace ℝ (Fin d))) :=
    (isClosed_hardCoreSet ε N).measurableSet
  have hneg := ((measurePreserving_negVelocities μ fun _ ↦ ν).restrict_preimage hs)
  rw [negVelocities_preimage_hardCoreSet] at hneg
  rw [Measure.map_congr (ae_restrict_of_ae (reversal_ae_eq_negVelocities μ ν hSphere)),
    hneg.map_eq]

end General

section Volume

variable (d N) in
/-- Below the injectivity radius, the contact scattering is the identity off a null set of
phase volume. -/
theorem contactScatter_ae_eq_id_volume (hε : 0 < ε) (hρ : ENNReal.ofReal ε < radius d X) :
    contactScatter (N := N) (X := X) d ε =ᵐ[volume] id := by
  have := sigmaFinite_volume (d := d) (X := X)
  simpa only [volume_pi, Measure.volume_eq_prod X (EuclideanSpace ℝ (Fin d))] using
    contactScatter_ae_eq_id (N := N) (volume : Measure X) volume
      fun x ↦ volume_sphere_eq_zero x hε hρ

variable (d N) in
/-- Below the injectivity radius, the reversal agrees with `(X, V) ↦ (X, −V)` off a null set of
phase volume. -/
theorem reversal_ae_eq_negVelocities_volume (hε : 0 < ε) (hρ : ENNReal.ofReal ε < radius d X) :
    reversal (N := N) (X := X) d ε =ᵐ[volume] negVelocities := by
  have := sigmaFinite_volume (d := d) (X := X)
  simpa only [volume_pi, Measure.volume_eq_prod X (EuclideanSpace ℝ (Fin d))] using
    reversal_ae_eq_negVelocities (N := N) (volume : Measure X) volume
      fun x ↦ volume_sphere_eq_zero x hε hρ

/-- **The contact scattering preserves phase volume on the closed hard-core set**, for
`0 < ε` below the injectivity radius. -/
theorem map_contactScatter_volume_restrict_hardCoreSet (hε : 0 < ε)
    (hρ : ENNReal.ofReal ε < radius d X) :
    (volume.restrict (hardCoreSet ε N : Set (Fin N → X × EuclideanSpace ℝ (Fin d)))).map
        (contactScatter d ε) = volume.restrict (hardCoreSet ε N) := by
  rw [Measure.map_congr (ae_restrict_of_ae (contactScatter_ae_eq_id_volume d N hε hρ)),
    Measure.map_id]

/-- **The reversal preserves phase volume on the closed hard-core set**, for `0 < ε` below the
injectivity radius. -/
theorem map_reversal_volume_restrict_hardCoreSet (hε : 0 < ε)
    (hρ : ENNReal.ofReal ε < radius d X) :
    (volume.restrict (hardCoreSet ε N : Set (Fin N → X × EuclideanSpace ℝ (Fin d)))).map
        (reversal d ε) = volume.restrict (hardCoreSet ε N) := by
  have := sigmaFinite_volume (d := d) (X := X)
  have h := map_reversal_restrict_hardCoreSet (N := N) (ε := ε) (μ := (volume : Measure X))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin d)))) fun x ↦ volume_sphere_eq_zero x hε hρ
  simpa only [volume_pi, Measure.volume_eq_prod X (EuclideanSpace ℝ (Fin d))] using h

end Volume

end TauCeti.HardSphere
