/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CWComplex
public import TauCeti.AlgebraicTopology.JamesReducedProduct.Basic
import TauCeti.AlgebraicTopology.JamesReducedProduct.CWComplex
import TauCeti.AlgebraicTopology.JamesReducedProduct.Homotopy
import TauCeti.Topology.CWComplex.Classical.Zero

/-!
# The James reduced product on the pointed homotopy category

The James reduced product `J X` of a based space, based at the empty word, is a functor
`TauCeti.BasedTopologicalSpace.jamesReducedProduct` from based spaces to based spaces, sending a
based map `f` to the map applying `f` to every letter. It carries pointed-homotopic maps to
pointed-homotopic maps, so it descends to an endofunctor
`TauCeti.PointedHomotopyCat.jamesReducedProduct` of the pointed homotopy category.

The James reduced product of a pointed CW complex is a pointed CW complex, whose cells are products
of cells of the original complex and in which the empty word is a `0`-cell. So the functor restricts
to an endofunctor `TauCeti.PointedCWHomotopyCat.jamesReducedProduct` of the pointed homotopy
category of pointed CW complexes.

## Main declarations

* `TauCeti.BasedTopologicalSpace.jamesReducedProduct`: the James reduced product functor on based
  spaces.
* `TauCeti.PointedHomotopyCat.jamesReducedProduct`: the James reduced product functor on the pointed
  homotopy category.
* `TauCeti.BasedTopologicalSpace.isPointedCW_jamesReducedProduct`: the James reduced product of a
  pointed CW complex is a pointed CW complex.
* `TauCeti.PointedCWHomotopyCat.jamesReducedProduct`: the James reduced product functor on the
  pointed homotopy category of pointed CW complexes.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.2, p. 224, and
  Section 4.J.
-/

public section

noncomputable section

universe u

open CategoryTheory Set Topology

namespace TauCeti

namespace BasedTopologicalSpace

/-- The **James reduced product functor** on based spaces: a based space `(X, x₀)` goes to `J X`,
based at the empty word, and a based map `f` goes to the map applying `f` to every letter. -/
@[expose, implicit_reducible]
def jamesReducedProduct : BasedTopologicalSpace.{u} ⥤ BasedTopologicalSpace.{u} where
  obj X := ⟨JamesReducedProduct X.carrier X.basepoint, 1⟩
  map f := ⟨(JamesReducedProduct.map f.toContinuousMap f.map_basepoint).toContinuousMap,
    map_one (JamesReducedProduct.map f.toContinuousMap f.map_basepoint)⟩
  map_id X := Hom.ext <| by
    simp only [id_eq_hom_id, Hom.toContinuousMap_id]
    exact congrArg ContinuousMonoidHom.toContinuousMap JamesReducedProduct.map_id
  map_comp f g := Hom.ext <| by
    simp only [comp_eq_hom_comp, Hom.toContinuousMap_comp]
    exact congrArg ContinuousMonoidHom.toContinuousMap (JamesReducedProduct.map_comp _ _ _ _)

variable {X Y : BasedTopologicalSpace.{u}}

@[simp]
theorem jamesReducedProduct_obj_basepoint (X : BasedTopologicalSpace.{u}) :
    (jamesReducedProduct.obj X).basepoint = (1 : JamesReducedProduct X.carrier X.basepoint) :=
  (rfl)

@[simp]
theorem jamesReducedProduct_map_toContinuousMap (f : X ⟶ Y) :
    (jamesReducedProduct.map f).toContinuousMap =
      (JamesReducedProduct.map f.toContinuousMap f.map_basepoint).toContinuousMap :=
  (rfl)

/-- **The James reduced product functor preserves pointed homotopy.** -/
theorem homotopicRel_jamesReducedProduct_map {f g : X ⟶ Y} (h : homotopicRel f g) :
    homotopicRel (jamesReducedProduct.map f) (jamesReducedProduct.map g) :=
  homotopicRel_iff.2 (JamesReducedProduct.homotopicRel_map _ (homotopicRel_iff.1 h))

/-- The James reduced product of a pointed CW complex is a pointed CW complex. -/
lemma isPointedCW_jamesReducedProduct (hX : isPointedCW X) :
    isPointedCW (jamesReducedProduct.obj X) := by
  obtain ⟨_, _, h⟩ := (isPointedCW_iff X).1 hX
  have hw₀ := mem_skeletonLT_one_iff.1 h
  exact (isPointedCW_iff _).2
    ⟨inferInstanceAs (T2Space (JamesReducedProduct X.carrier X.basepoint)),
      JamesReducedProduct.cwComplex hw₀, JamesReducedProduct.one_mem_skeletonLT_one hw₀⟩

end BasedTopologicalSpace

namespace PointedHomotopyCat

/-- The **James reduced product functor on the pointed homotopy category**: the pointed homotopy
class of a based map `f` goes to that of `J f`. -/
@[expose] def jamesReducedProduct : PointedHomotopyCat.{u} ⥤ PointedHomotopyCat.{u} :=
  CategoryTheory.Quotient.lift _ (BasedTopologicalSpace.jamesReducedProduct ⋙ quotient)
    fun _ _ _ _ h ↦ (quotient_map_eq_iff _ _).2
      (BasedTopologicalSpace.homotopicRel_iff.1
        (BasedTopologicalSpace.homotopicRel_jamesReducedProduct_map h))

/-- The James reduced product on the pointed homotopy category is induced by that of based spaces:
it commutes with the quotient functor. -/
theorem quotient_comp_jamesReducedProduct :
    quotient.{u} ⋙ jamesReducedProduct = BasedTopologicalSpace.jamesReducedProduct ⋙ quotient :=
  CategoryTheory.Quotient.lift_spec _ _ _

@[simp]
theorem jamesReducedProduct_obj_quotient_obj (X : BasedTopologicalSpace.{u}) :
    jamesReducedProduct.obj (quotient.obj X) =
      quotient.obj (BasedTopologicalSpace.jamesReducedProduct.obj X) :=
  (rfl)

@[simp]
theorem jamesReducedProduct_map_quotient_map {X Y : BasedTopologicalSpace.{u}} (f : X ⟶ Y) :
    jamesReducedProduct.map (quotient.map f) =
      quotient.map (BasedTopologicalSpace.jamesReducedProduct.map f) :=
  (rfl)

end PointedHomotopyCat

namespace PointedCWHomotopyCat

open BasedTopologicalSpace

/-- The **James reduced product** endofunctor of `TauCeti.PointedCWHomotopyCat`, restricting the
James reduced product of the pointed homotopy category. -/
@[expose] def jamesReducedProduct : PointedCWHomotopyCat.{u} ⥤ PointedCWHomotopyCat.{u} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ PointedHomotopyCat.jamesReducedProduct)
    fun X ↦ isPointedCW_jamesReducedProduct X.property

@[simp]
lemma jamesReducedProduct_obj_of (X : BasedTopologicalSpace.{u}) (hX : isPointedCW X) :
    jamesReducedProduct.obj (of X hX) =
      of (BasedTopologicalSpace.jamesReducedProduct.obj X) (isPointedCW_jamesReducedProduct hX) :=
  (rfl)

@[simp]
lemma jamesReducedProduct_map_homMk {X Y : BasedTopologicalSpace.{u}} {hX : isPointedCW X}
    {hY : isPointedCW Y} (f : X ⟶ Y) :
    jamesReducedProduct.map (homMk (hX := hX) (hY := hY) f) =
      homMk (BasedTopologicalSpace.jamesReducedProduct.map f) :=
  (rfl)

end PointedCWHomotopyCat

end TauCeti
