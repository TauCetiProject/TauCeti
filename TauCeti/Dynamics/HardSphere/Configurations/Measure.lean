/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations
public import TauCeti.MeasureTheory.Constructions.Pi.Restriction

/-!
# Phase-space symmetries preserving volume

Permuting the labels preserves product volume and either hard-core condition,
so it preserves the restriction of product volume to each configuration set.

The velocity negation `(X, V) ↦ (X, −V)` (`TauCeti.HardSphere.negVelocities`) keeps the closed
hard-core set and preserves a product of position measures and velocity laws invariant under
`v ↦ −v`.
-/

public section

open MeasureTheory

namespace HardSphere

variable {X V : Type*}
  [MeasureSpace X] [MeasureSpace V] [SigmaFinite (volume : Measure X)]
  [SigmaFinite (volume : Measure V)] {ε : ℝ} {N : ℕ}

variable [PseudoMetricSpace X]

/-- Relabelling preserves the product measure restricted to the closed hard-core set. -/
theorem measurePreserving_relabel_hardCoreSet (e : Equiv.Perm (Fin N)) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ X × V) e)
      (volume.restrict (hardCoreSet ε N)) (volume.restrict (hardCoreSet ε N)) :=
  measurePreserving_piCongrLeft_restrict (volume : Measure (X × V)) e _
    (comp_mem_hardCoreSet_iff e.symm)

/-- Relabelling preserves the product measure restricted to the open hard-core set. -/
theorem measurePreserving_relabel_openHardCoreSet (e : Equiv.Perm (Fin N)) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ X × V) e)
      (volume.restrict (openHardCoreSet ε N)) (volume.restrict (openHardCoreSet ε N)) :=
  measurePreserving_piCongrLeft_restrict (volume : Measure (X × V)) e _
    (comp_mem_openHardCoreSet_iff e.symm)

end HardSphere

namespace TauCeti.HardSphere

open _root_.HardSphere

variable {N : ℕ} {Y V : Type*}

/-- The phase volume is the product over the labels of position volume times velocity volume. -/
theorem volume_phase_eq_pi [MeasureSpace Y] [MeasureSpace V] :
    (volume : Measure (Fin N → Y × V)) = Measure.pi fun _ ↦ (volume : Measure Y).prod volume := by
  rw [volume_pi, Measure.volume_eq_prod]

/-- The velocity negation `(X, V) ↦ (X, −V)` of a phase point. -/
def negVelocities [Neg V] (Z : Fin N → Y × V) : Fin N → Y × V :=
  fun i ↦ ((Z i).1, -(Z i).2)

@[simp]
theorem negVelocities_apply [Neg V] (Z : Fin N → Y × V) (i : Fin N) :
    negVelocities Z i = ((Z i).1, -(Z i).2) :=
  (rfl)

@[simp]
theorem negVelocities_negVelocities [InvolutiveNeg V] (Z : Fin N → Y × V) :
    negVelocities (negVelocities Z) = Z := by
  funext i
  simp

/-- Negating velocities twice gives back the phase point. -/
theorem negVelocities_involutive [InvolutiveNeg V] :
    Function.Involutive (negVelocities (N := N) (Y := Y) (V := V)) :=
  negVelocities_negVelocities

/-- Negating velocities is measurable. -/
@[fun_prop]
theorem measurable_negVelocities [MeasurableSpace Y] [MeasurableSpace V] [Neg V]
    [MeasurableNeg V] : Measurable (negVelocities (N := N) (Y := Y) (V := V)) := by
  unfold negVelocities
  fun_prop

/-- Negating velocities keeps the closed hard-core set, which depends on positions only. -/
theorem negVelocities_preimage_hardCoreSet [PseudoMetricSpace Y] [Neg V] (ε : ℝ) :
    negVelocities ⁻¹' hardCoreSet ε N = (hardCoreSet ε N : Set (Fin N → Y × V)) := by
  ext Z
  simp only [Set.mem_preimage, mem_hardCoreSet_iff, negVelocities_apply]

/-- Negating velocities preserves a product of position measures and velocity laws invariant
under `v ↦ −v`. -/
theorem measurePreserving_negVelocities [MeasurableSpace Y] [MeasurableSpace V] [Neg V]
    [MeasurableNeg V] (μ : Measure Y) (ν : Fin N → Measure V) [SigmaFinite μ]
    [∀ i, SigmaFinite (ν i)] [∀ i, (ν i).IsNegInvariant] :
    MeasurePreserving negVelocities (Measure.pi fun i ↦ μ.prod (ν i))
      (Measure.pi fun i ↦ μ.prod (ν i)) :=
  measurePreserving_pi _ _ fun _ ↦ (MeasurePreserving.id μ).prod (Measure.measurePreserving_neg _)

end TauCeti.HardSphere
