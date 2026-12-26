/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Direct images of ideal sheaves along isomorphisms

For an isomorphism of schemes `e : X ≅ Y`, the direct image of an ideal sheaf along `e` is its
inverse image along the inverse of `e`. So properties of ideal sheaves which are stable under
inverse images, such as being an effective Cartier divisor, pass to direct images along
isomorphisms.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.map_hom_eq_comap_inv`: `I.map e.hom = I.comap e.inv`;
* `AlgebraicGeometry.Scheme.IdealSheafData.map_inv_eq_comap_hom`: `I.map e.inv = I.comap e.hom`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}}

/-- The direct image of an ideal sheaf along an isomorphism is its inverse image along the
inverse. -/
theorem map_hom_eq_comap_inv (I : X.IdealSheafData) (e : X ≅ Y) :
    I.map e.hom = I.comap e.inv := by
  apply le_antisymm
  · have h : ((I.map e.hom).comap e.hom).comap e.inv ≤ I.comap e.inv :=
      comap_mono e.inv (I.comap_map_le e.hom)
    rwa [← comap_comp, e.inv_hom_id, comap_id] at h
  · rw [le_map_iff_comap_le, ← comap_comp, e.hom_inv_id, comap_id]

/-- The direct image of an ideal sheaf along the inverse of an isomorphism is its inverse image
along the isomorphism. -/
theorem map_inv_eq_comap_hom (I : Y.IdealSheafData) (e : X ≅ Y) :
    I.map e.inv = I.comap e.hom :=
  I.map_hom_eq_comap_inv e.symm

end AlgebraicGeometry.Scheme.IdealSheafData
