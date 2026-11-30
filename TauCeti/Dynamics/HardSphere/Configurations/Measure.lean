/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations
public import TauCeti.MeasureTheory.Constructions.Pi.Restriction

/-!
# Relabelling hard-core configurations preserves volume

Permuting the labels preserves product volume and either hard-core condition,
so it preserves the restriction of product volume to each configuration set.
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
