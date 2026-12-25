/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Descent

/-!
# Lifted points of functors on algebras

For a functor `W` on `k`-algebras with values in `Type u`, `uliftPoints W` is the functor
`A ↦ ULift.{u + 1} (W(A))`, with values in `Type (u + 1)`. Categories such as `p`-adic tests and
Hodge–Tate pairs live in `Type (u + 1)`, and cohomology over them uses coefficients in
`AddCommGrpCat.{u + 1}`, so the points of `W` are lifted to that universe.

## Main declarations

* `TauCeti.FunctorOfPoints.uliftPoints`: the lifted points `A ↦ ULift (W(A))`.
* `TauCeti.FunctorOfPoints.uliftPointsMap`: the map on lifted points induced by `f : X ⟶ Y`.
* `TauCeti.FunctorOfPoints.isZariskiLocallyTop_range_uliftPointsMap`: if a subfunctor `V` of `X`
  is Zariski-locally everything, so is the range of its lifted points.
-/

public section

universe u

open CategoryTheory Opposite

namespace TauCeti.FunctorOfPoints

variable {k : Type u} [CommRing k]

section

variable (W : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u)

/-- The points of `W`, lifted to `Type (u + 1)`. -/
abbrev uliftPoints : CommAlgCat.{u} k ⥤ Type (u + 1) :=
  opOp _ ⋙ W ⋙ uliftFunctor.{u + 1}

/-- On maps, `uliftPoints W` acts as `W`. -/
@[simp]
lemma uliftPoints_map_up {A B : CommAlgCat.{u} k} (φ : A ⟶ B) (x : W.obj (op (op A))) :
    (uliftPoints W).map φ (ULift.up x) = ULift.up (W.map φ.op.op x) :=
  rfl

end

/-- The map `uliftPoints X ⟶ uliftPoints Y` induced by a map `f : X ⟶ Y` of functors on
`k`-algebras. -/
abbrev uliftPointsMap {X Y : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} (f : X ⟶ Y) :
    uliftPoints X ⟶ uliftPoints Y :=
  Functor.whiskerLeft (opOp _) (Functor.whiskerRight f uliftFunctor.{u + 1})

/-- On components, `uliftPointsMap f` acts as `f`. -/
@[simp]
lemma uliftPointsMap_app_up {X Y : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (A : CommAlgCat.{u} k) (x : X.obj (op (op A))) :
    (uliftPointsMap f).app A (ULift.up x) = ULift.up (f.app (op (op A)) x) :=
  rfl

/-- The inclusion of a subfunctor is injective on lifted points. -/
lemma uliftPointsMap_ι_app_injective {X : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} (V : Subfunctor X)
    (A : CommAlgCat.{u} k) : Function.Injective ((uliftPointsMap V.ι).app A) :=
  fun _ _ h ↦ ULift.ext (Subtype.ext (congrArg ULift.down h))

/-- If `V` is Zariski-locally everything, so is the range of its lifted points in `G ⋙ X`, for
the rings of `G`. -/
theorem isZariskiLocallyTop_range_uliftPointsMap {C : Type*} [Category* C]
    (G : C ⥤ CommAlgCat.{u} k) {X : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {V : Subfunctor X}
    (hV : (V.whiskerLeft (opOp _)).IsZariskiLocallyTop
      (forget₂ (CommAlgCat.{u} k) CommRingCat.{u})) :
    (Subfunctor.range (Functor.whiskerLeft G (uliftPointsMap V.ι))).IsZariskiLocallyTop
      (G ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat.{u}) := by
  refine (hV.ulift.{u + 1}.whiskerLeft G).mono fun A x hx ↦ ?_
  exact ⟨ULift.up ⟨x.down, (Subfunctor.mem_whiskerLeft_obj_iff _ _ _).1
    ((Subfunctor.mem_ulift_obj_iff _ _).1 ((Subfunctor.mem_whiskerLeft_obj_iff _ _ _).1 hx))⟩,
    uliftPointsMap_app_up V.ι _ _⟩

end TauCeti.FunctorOfPoints
