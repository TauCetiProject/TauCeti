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
Any volume-preserving phase map fixing every position likewise preserves the restriction to the
closed hard-core set, and negating velocities preserves product volume.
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

variable {X V : Type*} [MeasureSpace X] [MeasureSpace V] {ε : ℝ} {N : ℕ}
  [PseudoMetricSpace X] [TopologicalSpace V] [OpensMeasurableSpace (Fin N → X × V)]

/-- A volume-preserving phase map that fixes every position preserves the product measure
restricted to the closed hard-core set. -/
theorem restrict_hardCoreSet {f : (Fin N → X × V) → Fin N → X × V}
    (hf : MeasurePreserving f
      (Measure.pi fun _ : Fin N ↦ (volume : Measure X).prod (volume : Measure V))
      (Measure.pi fun _ : Fin N ↦ (volume : Measure X).prod (volume : Measure V)))
    (hpos : ∀ Z i, (f Z i).1 = (Z i).1) :
    MeasurePreserving f (volume.restrict (hardCoreSet ε N))
      (volume.restrict (hardCoreSet ε N)) := by
  have hpre : f ⁻¹' hardCoreSet ε N = hardCoreSet ε N := by
    ext Z
    simp only [Set.mem_preimage, mem_hardCoreSet_iff, hpos]
  simpa only [hpre, volume_pi, Measure.volume_eq_prod X V] using
    hf.restrict_preimage (isClosed_hardCoreSet ε N).measurableSet

end MeasureTheory.MeasurePreserving


namespace TauCeti.HardSphere

/-- Negating all velocities preserves the product phase volume when velocity volume is invariant
under negation. -/
theorem measurePreserving_negateVelocities {X V : Type*} {N : ℕ} [MeasureSpace X] [MeasureSpace V]
    [Neg V] [MeasurableNeg V] [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure V)]
    [(volume : Measure V).IsNegInvariant] :
    MeasurePreserving (negateVelocities (X := X) (V := V) (N := N))
      (Measure.pi fun _ : Fin N ↦ (volume : Measure X).prod (volume : Measure V))
      (Measure.pi fun _ : Fin N ↦ (volume : Measure X).prod (volume : Measure V)) := by
  have hfun : negateVelocities (X := X) (V := V) (N := N) =
      fun Z i ↦ ((Z i).fst, -(Z i).snd) :=
    funext negateVelocities_def
  rw [hfun]
  exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦
    (MeasurePreserving.id (volume : Measure X)).prod
      (Measure.measurePreserving_neg (volume : Measure V))

end TauCeti.HardSphere
