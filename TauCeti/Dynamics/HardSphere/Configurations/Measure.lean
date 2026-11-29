/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Relabelling hard-core configurations preserves volume

Permuting the labels preserves product volume and either hard-core condition,
so it preserves the restriction of product volume to each configuration set.
-/

public section

open Function MeasureTheory Set

namespace HardSphere

variable {X V : Type*}
  [MeasureSpace X] [MeasureSpace V] [SigmaFinite (volume : Measure X)]
  [SigmaFinite (volume : Measure V)] {ε : ℝ} {N : ℕ}

private theorem measurePreserving_relabel_restrict (e : Equiv.Perm (Fin N))
    (s : Set (Fin N → X × V)) (h : ∀ Z, Z ∘ e.symm ∈ s ↔ Z ∈ s) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ X × V) e)
      (volume.restrict s) (volume.restrict s) := by
  let f := MeasurableEquiv.piCongrLeft (fun _ ↦ X × V) e
  have hf : MeasurePreserving f := volume_measurePreserving_piCongrLeft _ e
  have hfun (Z : Fin N → X × V) : f Z = Z ∘ e.symm := by
    funext i
    simp only [f, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
      eq_rec_constant, Function.comp_apply]
  have hs : f ⁻¹' s = s := by
    ext Z
    rw [mem_preimage, hfun, h Z]
  refine ⟨hf.measurable, ?_⟩
  rw [← hs, ← f.restrict_map, hf.map_eq, hs]

variable [PseudoMetricSpace X]

/-- Relabelling preserves the product measure restricted to the closed hard-core set. -/
theorem measurePreserving_relabel_hardCoreSet (e : Equiv.Perm (Fin N)) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ X × V) e)
      (volume.restrict (hardCoreSet ε N)) (volume.restrict (hardCoreSet ε N)) :=
  measurePreserving_relabel_restrict e _ (comp_mem_hardCoreSet_iff e.symm)

/-- Relabelling preserves the product measure restricted to the open hard-core set. -/
theorem measurePreserving_relabel_openHardCoreSet (e : Equiv.Perm (Fin N)) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ X × V) e)
      (volume.restrict (openHardCoreSet ε N)) (volume.restrict (openHardCoreSet ε N)) :=
  measurePreserving_relabel_restrict e _ (comp_mem_openHardCoreSet_iff e.symm)

end HardSphere
