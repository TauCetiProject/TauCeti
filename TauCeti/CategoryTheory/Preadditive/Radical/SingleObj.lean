/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.SingleObj
public import TauCeti.CategoryTheory.Preadditive.Radical.Basic
public import TauCeti.CategoryTheory.Preadditive.SingleObj

import TauCeti.RingTheory.Jacobson.MulOpposite

/-!
# The radical of a one-object category

The radical of the one-object category `SingleObj R` of a ring `R` is the Jacobson radical of `R`:
on the single object, the radical of a preadditive category is the Jacobson radical of the
endomorphism ring (`TauCeti.mem_jacobsonRadical_self_iff_mem_jacobson`), and that ring is `R`.
For the category `SingleObj Aᵐᵒᵖ`, whose modules are the left `A`-modules, the radical therefore
corresponds to `Ring.jacobson A` under the identification of left ideals of `A` with left morphism
ideals (`TauCeti.LeftMorphismIdeal.singleObjOrderIso`), by left-right symmetry of the Jacobson
radical.

## Main results

* `TauCeti.mem_jacobsonRadical_singleObj_iff`: a morphism of `SingleObj R` is radical exactly when
  it lies in `Ring.jacobson R`.
* `TauCeti.LeftMorphismIdeal.singleObjOrderIso_jacobson`: the left morphism ideal of
  `SingleObj Aᵐᵒᵖ` corresponding to `Ring.jacobson A` is the radical.
-/

public section

open CategoryTheory

namespace TauCeti

/-- **The radical of a one-object category is the Jacobson radical of its ring.** -/
theorem mem_jacobsonRadical_singleObj_iff {R : Type*} [Ring R] {X Y : SingleObj R} {f : X ⟶ Y} :
    f ∈ jacobsonRadical X Y ↔ f ∈ Ring.jacobson R := by
  -- The single object has endomorphism ring `R`; transport the radical along that isomorphism.
  let e := SingleObj.toEndRingEquiv R
  have h := mem_jacobsonRadical_self_iff_mem_jacobson (f := e f)
  rw [SingleObj.toEndRingEquiv_apply] at h
  refine h.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : RingHomSurjective e.symm.toRingHom := ⟨e.symm.surjective⟩
    simpa [e] using Ring.le_comap_jacobson e.symm.toRingHom h
  · have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
    simpa [e] using Ring.le_comap_jacobson e.toRingHom h

/-- The radical of `SingleObj Aᵐᵒᵖ` corresponds to the Jacobson radical of `A` under the
identification of left ideals of `A` with left morphism ideals of `SingleObj Aᵐᵒᵖ`. -/
theorem LeftMorphismIdeal.singleObjOrderIso_jacobson (A : Type*) [Ring A] :
    singleObjOrderIso A (Ring.jacobson A) = (jacobsonRadicalIdeal (SingleObj Aᵐᵒᵖ) :) := by
  ext X Y f
  rw [mem_singleObjOrderIso_hom, MorphismIdeal.toLeftMorphismIdeal_hom, jacobsonRadicalIdeal_hom,
    mem_jacobsonRadical_singleObj_iff, Ring.mem_jacobson_mulOpposite_iff]

end TauCeti
