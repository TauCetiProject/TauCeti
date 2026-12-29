/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Coset
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Hom

/-!
# The map of weights of a morphism of Cartan data on cosets of the root lattice

Let `φ : D → D'` be a morphism of Cartan data, with transpose `φ^* : X' → X` on weights. The map
`φ^*` need not be injective, but it is injective on each coset of the root lattice, because it maps
the simple roots of `D'` to those of `D`, which are linearly independent.

## Main results

* `TauCeti.CartanDatum.Hom.injOn_weightMap_rootCoset`: `φ^*` is injective on each coset of the root
  lattice.
-/

public section

namespace TauCeti.CartanDatum.Hom

variable {ι X Y X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : CartanDatum ι X Y} {D' : CartanDatum ι X' Y'} (φ : Hom D D')

/-- The map `φ^*` is injective on each coset of the root lattice of `D'`. -/
theorem injOn_weightMap_rootCoset (c : X' ⧸ Submodule.span ℤ (Set.range D'.root)) :
    Set.InjOn φ.weightMap (D'.rootCoset ⁻¹' {c}) := fun x hx x' hx' h => by
  obtain ⟨a, ha⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp
    (D'.rootCoset_eq_rootCoset_iff.mp (hx.trans hx'.symm))
  rw [← Finsupp.linearCombination_apply] at ha
  have h0 : Finsupp.linearCombination ℤ D.root a = 0 := by
    rw [← φ.weightMap_linearCombination_root, ha, map_sub, h, sub_self]
  rw [linearIndependent_iff.mp D.linearIndependent_root a h0, map_zero] at ha
  exact sub_eq_zero.mp ha.symm

end TauCeti.CartanDatum.Hom
