/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.CategoryTheory.ConnectedComponents
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic

/-!
# Connected components of the nerve of a category

The vertices of the nerve of a category `C` are the objects of `C`, and its edges are the arrows
(`CategoryTheory.nerve.homEquiv`). Two vertices lie in the same connected component when a chain of
edges joins them, each edge traversed in either direction. So the connected components of
`nerve C` are the connected components of `C`, the classes of objects under zigzags of arrows
(`CategoryTheory.nerve.π₀Equiv`). The component of the vertex of an object `X` corresponds to the
component of `X` (`CategoryTheory.nerve.π₀Equiv_symm_mk`), and the identification is natural in
functors (`CategoryTheory.nerve.π₀Equiv_mapπ₀_nerveMap`). In particular, the vertices of two objects
lie in the same connected component exactly when the objects are joined by a zigzag
(`CategoryTheory.nerve.π₀_mk_nerveEquiv_symm_eq_iff`).

## References

* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter IV, Lemma 3.3.
-/

public section

open SSet Simplicial

universe v u

namespace CategoryTheory.nerve

variable {C : Type u} [Category.{v} C]

/-- Objects joined by a zigzag of arrows give vertices of the nerve in the same connected
component. -/
private lemma π₀_mk_eq_of_zigzag {X Y : C} (h : Zigzag X Y) :
    (π₀.mk (nerveEquiv.symm X) : π₀ (nerve C)) = π₀.mk (nerveEquiv.symm Y) := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ := h
    · exact ih.trans (π₀.sound (edgeMk f))
    · exact ih.trans (π₀.sound (edgeMk f)).symm

variable (C) in
/-- The connected components of the nerve of a category are the connected components of the
category: the component of a vertex corresponds to the component of its object. -/
def π₀Equiv : π₀ (nerve C) ≃ ConnectedComponents C where
  toFun := π₀.lift (fun x ↦ ConnectedComponents.mk (nerveEquiv x))
    fun _ _ e ↦ Quotient.sound (Zigzag.of_hom (homEquiv e))
  invFun := Quotient.lift (fun X ↦ (π₀.mk (nerveEquiv.symm X) : π₀ (nerve C)))
    fun _ _ ↦ π₀_mk_eq_of_zigzag
  left_inv c := by
    induction c using π₀.rec with | mk x => ?_
    exact congrArg π₀.mk (nerveEquiv.symm_apply_apply x)
  right_inv c := by
    induction c using Quotient.inductionOn with | h X => ?_
    exact congrArg ConnectedComponents.mk (nerveEquiv.apply_symm_apply X)

/-- The component of a vertex of the nerve corresponds to the component of its object. -/
@[simp]
lemma π₀Equiv_mk (x : (nerve C) _⦋0⦌) :
    π₀Equiv C (π₀.mk x) = ConnectedComponents.mk (nerveEquiv x) :=
  (rfl)

/-- The component of the vertex of an object corresponds to the component of the object. -/
@[simp]
lemma π₀Equiv_mk_nerveEquiv_symm (X : C) :
    π₀Equiv C (π₀.mk (nerveEquiv.symm X)) = ConnectedComponents.mk X :=
  congrArg ConnectedComponents.mk (nerveEquiv.apply_symm_apply X)

/-- The component of an object corresponds to the component of its vertex of the nerve. -/
@[simp]
lemma π₀Equiv_symm_mk (X : C) :
    (π₀Equiv C).symm (ConnectedComponents.mk X) = (π₀.mk (nerveEquiv.symm X) : π₀ (nerve C)) :=
  (rfl)

/-- The vertices of two objects lie in the same connected component of the nerve exactly when the
objects are joined by a zigzag of arrows. -/
theorem π₀_mk_nerveEquiv_symm_eq_iff {X Y : C} :
    (π₀.mk (nerveEquiv.symm X) : π₀ (nerve C)) = π₀.mk (nerveEquiv.symm Y) ↔ Zigzag X Y := by
  rw [← (π₀Equiv C).injective.eq_iff, π₀Equiv_mk_nerveEquiv_symm, π₀Equiv_mk_nerveEquiv_symm]
  exact Quotient.eq

/-- The identification of the connected components of nerves with those of categories is natural:
the map of components induced by the nerve of a functor `F` corresponds to
`F.mapConnectedComponents`. -/
theorem π₀Equiv_mapπ₀_nerveMap {D : Type u} [Category.{v} D] (F : C ⥤ D) (c : π₀ (nerve C)) :
    π₀Equiv D (mapπ₀ (nerveMap F) c) = F.mapConnectedComponents (π₀Equiv C c) := by
  induction c using π₀.rec with | mk x => ?_
  rw [mapπ₀_mk, π₀Equiv_mk, π₀Equiv_mk]
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  rw [nerveMap_app_nerveEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (F.mapConnectedComponents_mk X).symm

end CategoryTheory.nerve
