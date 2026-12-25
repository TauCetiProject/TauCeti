/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations.CollisionNull
public import TauCeti.Dynamics.HardSphere.Configurations.Contact.Scatter
public import TauCeti.Dynamics.HardSphere.Configurations.Measure
public import TauCeti.Dynamics.HardSphere.PositionSpace.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Constructions.Pi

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

Hence `σ_M` preserves every measure absolutely continuous with respect to `P`, in particular the
restriction of `P` to the closed hard-core set `hardCoreSet ε N`. When the velocity law is
invariant under `v ↦ −v`, such as Lebesgue measure, `ℛ` preserves `P` and its restriction to
`hardCoreSet ε N`. The maps `σ_M` and `ℛ` are only shown almost-everywhere measurable, which is
what the image-measure statements need.

## Main declarations

* `TauCeti.HardSphere.contactScatter_ae_eq_id`, `TauCeti.HardSphere.reversal_ae_eq_negVelocities`:
  `σ_M = id` and `ℛ = (X, −V)` off a null set.
* `TauCeti.HardSphere.map_contactScatter_eq_self`,
  `TauCeti.HardSphere.map_reversal_restrict_hardCoreSet_eq_self`: `σ_M` and `ℛ` preserve the
  phase measure and its restriction to `hardCoreSet ε N`.
* `TauCeti.HardSphere.volume_pairContact_eq_zero`: in a flat position space of positive
  dimension, a contact of two given particles at a distance `ε` below the injectivity radius
  is null.
* `TauCeti.HardSphere.map_contactScatter_volume_restrict_hardCoreSet_eq_self`,
  `TauCeti.HardSphere.map_reversal_volume_eq_self`,
  `TauCeti.HardSphere.map_reversal_volume_restrict_hardCoreSet_eq_self`: the same for the phase
  volume of a flat position space, `0 < ε` below the injectivity radius.
* `TauCeti.HardSphere.ae_contactPairs_append`: for `ε ≠ 0` below the injectivity radius, almost
  every choice of further particles adds no contact to given particles.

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

variable {ε : ℝ}

section General

variable (μ : Measure X) (ν : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite μ] [SigmaFinite ν]

/-- **The contact scattering is the identity almost everywhere** for a product phase measure
whose position spheres of radius `ε` are null. -/
theorem contactScatter_ae_eq_id (hSphere : ∀ x, μ (sphere x ε) = 0) :
    contactScatter d ε =ᵐ[Measure.pi fun _ : Fin N ↦ μ.prod ν] id := by
  refine measure_mono_null (fun Z hZ ↦ ?_) (μ.pi_anyContact_eq_zero ν hSphere N)
  by_contra h
  exact hZ (contactScatter_of_contactPairs_eq_empty (contactPairs_eq_empty_iff.2 h))

/-- **The reversal is the velocity negation almost everywhere**: `ℛ(X, V) = (X, −V)` off a null
set, for a product phase measure whose position spheres of radius `ε` are null. -/
theorem reversal_ae_eq_negVelocities (hSphere : ∀ x, μ (sphere x ε) = 0) :
    reversal d ε =ᵐ[Measure.pi fun _ : Fin N ↦ μ.prod ν] negVelocities := by
  rw [reversal_eq_negVelocities_comp]
  exact (contactScatter_ae_eq_id μ ν hSphere).fun_comp negVelocities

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
theorem map_contactScatter_eq_self (hSphere : ∀ x, μ (sphere x ε) = 0)
    {m : Measure (Fin N → X × EuclideanSpace ℝ (Fin d))}
    (hm : m ≪ Measure.pi fun _ : Fin N ↦ μ.prod ν) : m.map (contactScatter d ε) = m := by
  rw [Measure.map_congr (hm.ae_le (contactScatter_ae_eq_id μ ν hSphere)), Measure.map_id]

/-- The reversal is almost-everywhere measurable for every measure absolutely continuous with
respect to the phase measure. -/
theorem aemeasurable_reversal (hSphere : ∀ x, μ (sphere x ε) = 0)
    {m : Measure (Fin N → X × EuclideanSpace ℝ (Fin d))}
    (hm : m ≪ Measure.pi fun _ : Fin N ↦ μ.prod ν) : AEMeasurable (reversal d ε) m :=
  measurable_negVelocities.aemeasurable.congr
    (Filter.EventuallyEq.symm (hm.ae_le (reversal_ae_eq_negVelocities μ ν hSphere)))

/-- **The reversal preserves the phase measure** when the velocity law is invariant under
`v ↦ −v`. -/
theorem map_reversal_eq_self [ν.IsNegInvariant] (hSphere : ∀ x, μ (sphere x ε) = 0) :
    (Measure.pi fun _ : Fin N ↦ μ.prod ν).map (reversal d ε) =
      Measure.pi fun _ : Fin N ↦ μ.prod ν := by
  rw [Measure.map_congr (reversal_ae_eq_negVelocities μ ν hSphere),
    (measurePreserving_negVelocities μ fun _ ↦ ν).map_eq]

/-- **The reversal preserves the phase measure restricted to the closed hard-core set** when the
velocity law is invariant under `v ↦ −v`. -/
theorem map_reversal_restrict_hardCoreSet_eq_self [ν.IsNegInvariant]
    (hSphere : ∀ x, μ (sphere x ε) = 0) :
    ((Measure.pi fun _ : Fin N ↦ μ.prod ν).restrict (hardCoreSet ε N)).map (reversal d ε) =
      (Measure.pi fun _ : Fin N ↦ μ.prod ν).restrict (hardCoreSet ε N) := by
  have hs : MeasurableSet (hardCoreSet ε N : Set (Fin N → X × EuclideanSpace ℝ (Fin d))) :=
    (isClosed_hardCoreSet ε N).measurableSet
  have hneg := ((measurePreserving_negVelocities μ fun _ ↦ ν).restrict_preimage hs)
  rw [preimage_negVelocities_hardCoreSet] at hneg
  rw [Measure.map_congr (ae_restrict_of_ae (reversal_ae_eq_negVelocities μ ν hSphere)),
    hneg.map_eq]

end General

section Volume

/-- **A contact of two particles is null.** For distinct particles `i ≠ j` and a diameter `ε`
below the injectivity radius, the configurations of a flat position space in positive dimension
with `i` and `j` at distance `ε` have phase volume zero. -/
theorem volume_pairContact_eq_zero (hd : 0 < d) (hρ : ENNReal.ofReal ε < radius d X) {i j : Fin N}
    (hij : i ≠ j) :
    volume {Z : Fin N → X × EuclideanSpace ℝ (Fin d) | dist (Z i).1 (Z j).1 = ε} = 0 := by
  rcases lt_or_ge ε 0 with hε | hε
  · -- A negative distance is never attained.
    refine measure_mono_null (fun Z hZ ↦ ?_) measure_empty
    exact ((dist_nonneg.trans_eq hZ).not_gt hε).elim
  have := secondCountableTopology_of_cover (d := d) (X := X)
  have := sigmaFinite_volume (d := d) (X := X)
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [volume_pi_prod_eq_pi]
  refine Measure.pi_pairContact_eq_zero volume volume (fun x ↦ ?_) hij
  rcases hε.eq_or_lt with rfl | hε
  · refine measure_mono_null sphere_subset_closedBall ?_
    rw [volume_closedBall_eq x hρ, closedBall_zero]
    exact measure_singleton _
  · exact volume_sphere_eq_zero x hε hρ

variable (d N) in
/-- Below the injectivity radius, the contact scattering is the identity off a null set of
phase volume. -/
theorem contactScatter_ae_eq_id_volume (hε : 0 < ε) (hρ : ENNReal.ofReal ε < radius d X) :
    contactScatter (N := N) (X := X) d ε =ᵐ[volume] id := by
  have := sigmaFinite_volume (d := d) (X := X)
  rw [volume_pi_prod_eq_pi]
  exact contactScatter_ae_eq_id volume volume fun x ↦ volume_sphere_eq_zero x hε hρ

variable (d N) in
/-- Below the injectivity radius, the reversal agrees with `(X, V) ↦ (X, −V)` off a null set of
phase volume. -/
theorem reversal_ae_eq_negVelocities_volume (hε : 0 < ε) (hρ : ENNReal.ofReal ε < radius d X) :
    reversal (N := N) (X := X) d ε =ᵐ[volume] negVelocities := by
  have := sigmaFinite_volume (d := d) (X := X)
  rw [volume_pi_prod_eq_pi]
  exact reversal_ae_eq_negVelocities volume volume fun x ↦ volume_sphere_eq_zero x hε hρ

/-- **The contact scattering preserves phase volume on the closed hard-core set**, for
`0 < ε` below the injectivity radius. -/
theorem map_contactScatter_volume_restrict_hardCoreSet_eq_self (hε : 0 < ε)
    (hρ : ENNReal.ofReal ε < radius d X) :
    (volume.restrict (hardCoreSet ε N : Set (Fin N → X × EuclideanSpace ℝ (Fin d)))).map
        (contactScatter d ε) = volume.restrict (hardCoreSet ε N) := by
  rw [Measure.map_congr (ae_restrict_of_ae (contactScatter_ae_eq_id_volume d N hε hρ)),
    Measure.map_id]

/-- **The reversal preserves phase volume**, for `0 < ε` below the injectivity radius. -/
theorem map_reversal_volume_eq_self (hε : 0 < ε) (hρ : ENNReal.ofReal ε < radius d X) :
    (volume : Measure (Fin N → X × EuclideanSpace ℝ (Fin d))).map (reversal d ε) = volume := by
  have := sigmaFinite_volume (d := d) (X := X)
  rw [volume_pi_prod_eq_pi]
  exact map_reversal_eq_self fun x ↦ volume_sphere_eq_zero x hε hρ

/-- **The reversal preserves phase volume on the closed hard-core set**, for `0 < ε` below the
injectivity radius. -/
theorem map_reversal_volume_restrict_hardCoreSet_eq_self (hε : 0 < ε)
    (hρ : ENNReal.ofReal ε < radius d X) :
    (volume.restrict (hardCoreSet ε N : Set (Fin N → X × EuclideanSpace ℝ (Fin d)))).map
        (reversal d ε) = volume.restrict (hardCoreSet ε N) := by
  have := sigmaFinite_volume (d := d) (X := X)
  rw [volume_pi_prod_eq_pi]
  exact map_reversal_restrict_hardCoreSet_eq_self fun x ↦ volume_sphere_eq_zero x hε hρ

/-- **Almost every choice of added particles adds no contact**, for a diameter `ε ≠ 0` below
the injectivity radius. -/
theorem ae_contactPairs_append {s : ℕ} (hε : ε ≠ 0) (hρ : ENNReal.ofReal ε < radius d X)
    (Z : Fin s → X × EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    ∀ᵐ Z' : Fin m → X × EuclideanSpace ℝ (Fin d) ∂Measure.pi fun _ ↦ volume,
      contactPairs ε (Fin.append Z Z') = Sym2.map (Fin.castAdd m) '' contactPairs ε Z := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  have := sigmaFinite_volume (d := d) (X := X)
  have hSphere (x : X) : volume (sphere x ε) = 0 := by
    rcases hε.lt_or_gt with hε | hε
    · rw [sphere_eq_empty_of_neg hε, measure_empty]
    · exact volume_sphere_eq_zero x hε hρ
  have h1 : ∀ᵐ Z' : Fin m → X × EuclideanSpace ℝ (Fin d) ∂Measure.pi fun _ ↦ volume,
      ∀ i k, dist (Z i).1 (Z' k).1 ≠ ε := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun k ↦ ?_
    have h0 : (volume : Measure (X × EuclideanSpace ℝ (Fin d)))
        (sphere (Z i).1 ε ×ˢ Set.univ) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, hSphere, zero_mul]
    refine measure_mono_null (fun Z' hZ' ↦ ?_) (Measure.pi_eval_preimage_null _ (i := k) h0)
    exact ⟨mem_sphere_comm.1 (not_not.1 hZ'), Set.mem_univ _⟩
  have h2 := measure_eq_zero_iff_ae_notMem.1
    (Measure.pi_anyContact_eq_zero volume (volume : Measure (EuclideanSpace ℝ (Fin d))) hSphere m)
  filter_upwards [h1, h2] with Z' h1 h2
  exact contactPairs_append h1 fun k l hkl h ↦ h2 ⟨k, l, hkl, h⟩

end Volume

end TauCeti.HardSphere
