/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.FreeFlow.Basic
public import TauCeti.Dynamics.HardSphere.PositionSpace.Measure
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Invariant measures of the free flow

Free transport preserves the product of position volumes and velocity laws, since it preserves
the position volume at each fixed velocity. The velocity laws may vary between labelled particles.
-/

public section

open MeasureTheory Function

namespace TauCeti.HardSphere

open FlatPositionSpace

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X]

/-- The free motion of one particle preserves the product of the position volume and any σ-finite
velocity law. -/
theorem measurePreserving_add_cover_smul (t : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite ν] :
    MeasurePreserving (fun z : X × EuclideanSpace ℝ (Fin d) ↦ (z.1 + cover (t • z.2), z.2))
      ((volume : Measure X).prod ν) ((volume : Measure X).prod ν) := by
  let _ : SigmaFinite (volume : Measure X) := sigmaFinite_volume (d := d)
  let transport (v : EuclideanSpace ℝ (Fin d)) (x : X) := x + cover (t • v)
  have hcont : Continuous (uncurry transport) := by
    have hcover := (lipschitzWith_cover (d := d) (X := X)).continuous
    unfold transport Function.uncurry
    fun_prop
  have hg : ∀ᵐ v ∂ν, (volume : Measure X).map (transport v) = volume := by
    filter_upwards with v
    have he : transport v = (freeTransport t v : X → X) :=
      funext fun x ↦ (freeTransport_apply t v x).symm
    rw [he]
    exact (measurePreserving_freeTransport (d := d) (X := X) t v).map_eq
  have hskew := (MeasurePreserving.id ν).skew_product hcont.measurable hg
  exact (Measure.measurePreserving_swap.comp hskew).comp Measure.measurePreserving_swap

/-- The free time map preserves the product of position volumes and any σ-finite velocity laws. -/
theorem measurePreserving_freeFlow_pi (t : ℝ)
    (ν : Fin N → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving (freeFlow d X N t)
      (Measure.pi fun i ↦ (volume : Measure X).prod (ν i))
      (Measure.pi fun i ↦ (volume : Measure X).prod (ν i)) := by
  let _ : SigmaFinite (volume : Measure X) := sigmaFinite_volume (d := d)
  convert MeasureTheory.measurePreserving_pi _ _ fun i ↦
    measurePreserving_add_cover_smul (X := X) t (ν i) using 1
  funext Z i
  exact freeFlow_apply t Z i

/-- The free time map preserves the ordinary phase volume. -/
theorem measurePreserving_freeFlow (t : ℝ) :
    MeasurePreserving (freeFlow d X N t) volume volume := by
  rw [volume_pi_prod_eq_pi]
  exact measurePreserving_freeFlow_pi t fun _ ↦ volume

end TauCeti.HardSphere
