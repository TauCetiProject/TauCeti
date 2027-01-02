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
  have hd := Submodule.range_ker_disjoint (f := φ.weightMap) (v := D'.root)
    (by simpa [Function.comp_def] using D.linearIndependent_root)
  exact sub_eq_zero.mp (LinearMap.disjoint_ker.mp hd _
    (D'.rootCoset_eq_rootCoset_iff.mp (hx.trans hx'.symm)) (by rw [map_sub, h, sub_self]))

end TauCeti.CartanDatum.Hom
