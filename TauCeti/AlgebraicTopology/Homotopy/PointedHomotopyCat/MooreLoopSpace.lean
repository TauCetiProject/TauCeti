/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat
public import TauCeti.Topology.Category.BasedTopologicalSpace.MooreLoopSpace
import TauCeti.Topology.PathSpace.Moore.Homotopy

/-!
# The Moore loop space functor on the pointed homotopy category

The Moore loop space functor `TauCeti.BasedTopologicalSpace.mooreLoopSpace` on based spaces carries
pointed-homotopic maps to pointed-homotopic maps, so it descends to an endofunctor
`TauCeti.PointedHomotopyCat.mooreLoopSpace` of the pointed homotopy category, sending the class of a
based map `f` to the class of `Ωᴹ f`.

## Main declarations

* `TauCeti.BasedTopologicalSpace.homotopicRel_mooreLoopSpace_map`: the maps of Moore loop spaces
  induced by pointed-homotopic based maps are pointed homotopic.
* `TauCeti.PointedHomotopyCat.mooreLoopSpace`: the Moore loop space functor on the pointed homotopy
  category.
* `TauCeti.PointedHomotopyCat.quotient_comp_mooreLoopSpace`: it commutes with the quotient functor
  from based spaces.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.3 (loop spaces) and
  Section 4.J, p. 470 (Moore loops).
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace TauCeti

namespace BasedTopologicalSpace

variable {X Y : BasedTopologicalSpace.{u}}

/-- **The Moore loop space functor preserves pointed homotopy.** -/
theorem homotopicRel_mooreLoopSpace_map {f g : X ⟶ Y} (h : homotopicRel f g) :
    homotopicRel (mooreLoopSpace.map f) (mooreLoopSpace.map g) := by
  rw [homotopicRel_iff] at h ⊢
  rw [mooreLoopSpace_map_toContinuousMap, mooreLoopSpace_map_toContinuousMap,
    mooreLoopSpace_obj_basepoint]
  exact MooreLoopSpace.homotopicRel_map h _ _

end BasedTopologicalSpace

namespace PointedHomotopyCat

/-- The **Moore loop space functor on the pointed homotopy category**: the pointed homotopy class of
a based map `f` goes to that of `Ωᴹ f`. -/
@[expose] def mooreLoopSpace : PointedHomotopyCat.{u} ⥤ PointedHomotopyCat.{u} :=
  CategoryTheory.Quotient.lift _ (BasedTopologicalSpace.mooreLoopSpace ⋙ quotient)
    fun _ _ _ _ h ↦ (quotient_map_eq_iff _ _).2
      (BasedTopologicalSpace.homotopicRel_iff.1
        (BasedTopologicalSpace.homotopicRel_mooreLoopSpace_map h))

/-- The Moore loop space functor on the pointed homotopy category is induced by that of based
spaces: it commutes with the quotient functor. -/
theorem quotient_comp_mooreLoopSpace :
    quotient.{u} ⋙ mooreLoopSpace = BasedTopologicalSpace.mooreLoopSpace ⋙ quotient :=
  CategoryTheory.Quotient.lift_spec _ _ _

@[simp]
theorem mooreLoopSpace_obj_quotient_obj (X : BasedTopologicalSpace.{u}) :
    mooreLoopSpace.obj (quotient.obj X) =
      quotient.obj (BasedTopologicalSpace.mooreLoopSpace.obj X) :=
  (rfl)

@[simp]
theorem mooreLoopSpace_map_quotient_map {X Y : BasedTopologicalSpace.{u}} (f : X ⟶ Y) :
    mooreLoopSpace.map (quotient.map f) =
      quotient.map (BasedTopologicalSpace.mooreLoopSpace.map f) :=
  (rfl)

end PointedHomotopyCat

end TauCeti
