/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat
public import TauCeti.Topology.PathSpace.Moore
import TauCeti.Topology.PathSpace.Moore.Homotopy

/-!
# The Moore loop space functor on the pointed homotopy category

The Moore loop space `Ωᴹ X` of a based space, based at the constant loop of length zero, is a
functor `TauCeti.BasedTopologicalSpace.mooreLoopSpace` from based spaces to based spaces, sending a
based map to postcomposition with it. It carries pointed-homotopic maps to pointed-homotopic maps,
so it descends to an endofunctor `TauCeti.PointedHomotopyCat.mooreLoopSpace` of the pointed homotopy
category.

## Main declarations

* `TauCeti.BasedTopologicalSpace.mooreLoopSpace`: the Moore loop space functor on based spaces.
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

/-- The **Moore loop space functor** on based spaces: a based space `(X, x₀)` goes to its Moore loop
space at `x₀`, based at the constant loop of length zero, and a based map goes to postcomposition
with it. -/
@[expose, implicit_reducible]
def mooreLoopSpace : BasedTopologicalSpace.{u} ⥤ BasedTopologicalSpace.{u} where
  obj X := ⟨MooreLoopSpace X.carrier X.basepoint, 1⟩
  map f := ⟨(MooreLoopSpace.map f.toContinuousMap f.map_basepoint).toContinuousMap,
    map_one (MooreLoopSpace.map f.toContinuousMap f.map_basepoint)⟩
  map_id X := Hom.ext <| by
    simp only [id_eq_hom_id, Hom.toContinuousMap_id]
    exact congrArg ContinuousMonoidHom.toContinuousMap MooreLoopSpace.map_id
  map_comp f g := Hom.ext <| by
    simp only [comp_eq_hom_comp, Hom.toContinuousMap_comp]
    exact congrArg ContinuousMonoidHom.toContinuousMap (MooreLoopSpace.map_comp _ _ _ _)

variable {X Y : BasedTopologicalSpace.{u}}

@[simp]
theorem mooreLoopSpace_obj_basepoint (X : BasedTopologicalSpace.{u}) :
    (mooreLoopSpace.obj X).basepoint = (1 : MooreLoopSpace X.carrier X.basepoint) :=
  (rfl)

@[simp]
theorem mooreLoopSpace_map_toContinuousMap (f : X ⟶ Y) :
    (mooreLoopSpace.map f).toContinuousMap =
      (MooreLoopSpace.map f.toContinuousMap f.map_basepoint).toContinuousMap :=
  (rfl)

/-- **The Moore loop space functor preserves pointed homotopy.** -/
theorem homotopicRel_mooreLoopSpace_map {f g : X ⟶ Y} (h : homotopicRel f g) :
    homotopicRel (mooreLoopSpace.map f) (mooreLoopSpace.map g) :=
  homotopicRel_iff.2 (MooreLoopSpace.homotopicRel_map (homotopicRel_iff.1 h) _ _)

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
