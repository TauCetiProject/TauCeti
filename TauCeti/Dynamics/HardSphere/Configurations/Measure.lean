/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations
public import TauCeti.MeasureTheory.Constructions.Pi.Restriction
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Relabelling hard-core configurations preserves volume

Permuting the labels preserves product volume and either hard-core condition,
so it preserves the restriction of product volume to each configuration set.
Any measure-preserving phase map fixing every position likewise preserves the restriction to a
measurable closed hard-core set. Negating velocities is measurable and preserves product volume.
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

namespace MeasureTheory.MeasurePreserving

open _root_.HardSphere

variable {X V : Type*} [MeasurableSpace X] [MeasurableSpace V] {ε : ℝ} {N : ℕ}
  [PseudoMetricSpace X]

/-- A measure-preserving phase map that fixes every position preserves the measure restricted to
a measurable closed hard-core set. -/
theorem restrict_hardCoreSet {μ : Measure (Fin N → X × V)}
    {f : (Fin N → X × V) → Fin N → X × V} (hf : MeasurePreserving f μ μ)
    (hpos : ∀ Z i, (f Z i).1 = (Z i).1)
    (hs : MeasurableSet (hardCoreSet ε N : Set (Fin N → X × V))) :
    MeasurePreserving f (μ.restrict (hardCoreSet ε N)) (μ.restrict (hardCoreSet ε N)) := by
  have hpre : f ⁻¹' hardCoreSet ε N = hardCoreSet ε N :=
    Set.ext fun Z ↦ mem_hardCoreSet_congr_fst (hpos Z)
  simpa only [hpre] using hf.restrict_preimage hs

end MeasureTheory.MeasurePreserving


namespace TauCeti.HardSphere

/-- Negating all velocities is measurable. -/
@[fun_prop]
theorem measurable_negateVelocities {X V : Type*} {N : ℕ} [MeasurableSpace X]
    [MeasurableSpace V] [Neg V] [MeasurableNeg V] :
    Measurable (negateVelocities (X := X) (V := V) (N := N)) := by
  rw [funext negateVelocities_def]
  fun_prop

/-- Negating all velocities preserves the product phase measure built from a position measure and
a velocity measure invariant under negation. -/
theorem measurePreserving_negateVelocities {X V : Type*} {N : ℕ} [MeasurableSpace X]
    [MeasurableSpace V] [Neg V] [MeasurableNeg V] (μX : Measure X) (μV : Measure V)
    [SigmaFinite μX] [SigmaFinite μV] [μV.IsNegInvariant] :
    MeasurePreserving (negateVelocities (X := X) (V := V) (N := N))
      (Measure.pi fun _ : Fin N ↦ μX.prod μV) (Measure.pi fun _ : Fin N ↦ μX.prod μV) := by
  have hfun : negateVelocities (X := X) (V := V) (N := N) =
      fun Z i ↦ ((Z i).fst, -(Z i).snd) :=
    funext negateVelocities_def
  rw [hfun]
  exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦
    (MeasurePreserving.id μX).prod (Measure.measurePreserving_neg μV)

end TauCeti.HardSphere
