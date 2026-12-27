/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import TauCeti.Dynamics.HardSphere.Configurations
public import TauCeti.MeasureTheory.Constructions.Pi.Restriction

/-!
# Phase-space symmetries preserving volume

Permuting the labels preserves product volume and either hard-core condition,
so it preserves the restriction of product volume to each configuration set. The closed hard-core
set is measurable (`HardSphere.measurableSet_hardCoreSet`).

The velocity negation `(X, V) ↦ (X, −V)` (`TauCeti.HardSphere.negVelocities`) is measurable and
preserves a product of position measures and velocity laws invariant under `v ↦ −v`.
-/

public section

open MeasureTheory Set

namespace HardSphere

/-- The closed hard-core set is measurable, for a measurable velocity space without a topology. -/
@[measurability]
theorem measurableSet_hardCoreSet {X V : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace V] (ε : ℝ) (N : ℕ) :
    MeasurableSet (hardCoreSet ε N : Set (Fin N → X × V)) := by
  have h : (hardCoreSet ε N : Set (Fin N → X × V)) =
      ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {Z | ε ≤ dist (Z i).1 (Z j).1} := by
    ext Z
    simp only [mem_hardCoreSet_iff, mem_iInter, mem_ofPred_eq, Pairwise]
  rw [h]
  refine .iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦ measurableSet_le measurable_const ?_
  fun_prop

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

/-- Negating velocities is measurable. -/
@[fun_prop]
theorem measurable_negVelocities [MeasurableSpace Y] [MeasurableSpace V] [Neg V]
    [MeasurableNeg V] : Measurable (negVelocities (N := N) (Y := Y) (V := V)) := by
  rw [show negVelocities = fun (Z : Fin N → Y × V) i ↦ ((Z i).1, -(Z i).2) from
    funext fun Z ↦ funext (negVelocities_apply Z)]
  fun_prop

/-- Negating velocities preserves a product of position measures and velocity laws invariant
under `v ↦ −v`. -/
theorem measurePreserving_negVelocities [MeasurableSpace Y] [MeasurableSpace V] [Neg V]
    [MeasurableNeg V] (μ : Measure Y) (ν : Fin N → Measure V) [SigmaFinite μ]
    [∀ i, SigmaFinite (ν i)] [∀ i, (ν i).IsNegInvariant] :
    MeasurePreserving negVelocities (Measure.pi fun i ↦ μ.prod (ν i))
      (Measure.pi fun i ↦ μ.prod (ν i)) := by
  rw [show negVelocities = fun (Z : Fin N → Y × V) i ↦ Prod.map id Neg.neg (Z i) from
    funext fun Z ↦ funext (negVelocities_apply Z)]
  exact measurePreserving_pi _ _ fun _ ↦
    (MeasurePreserving.id μ).prod (Measure.measurePreserving_neg _)

end TauCeti.HardSphere
