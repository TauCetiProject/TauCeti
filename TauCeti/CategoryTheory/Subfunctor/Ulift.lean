/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.CategoryTheory.Subfunctor.Basic

/-!
# Raising the universe of a subfunctor

A subfunctor `U` of `V : C ⥤ Type s` gives a subfunctor `CategoryTheory.Subfunctor.ulift U` of
`V ⋙ uliftFunctor`, whose sections are those with `down` in `U`. Raising preserves and reflects
the order (`CategoryTheory.Subfunctor.ulift_le_ulift_iff`, `CategoryTheory.Subfunctor.ulift_mono`),
gives every subfunctor of `V ⋙ uliftFunctor` (`CategoryTheory.Subfunctor.ulift_surjective`),
and commutes with intersections, unions, ranges and preimages
(`CategoryTheory.Subfunctor.ulift_inf`, `CategoryTheory.Subfunctor.ulift_sup`,
`CategoryTheory.Subfunctor.ulift_range`, `CategoryTheory.Subfunctor.ulift_preimage`). The functor
underlying `U.ulift` is `U ⋙ uliftFunctor` (`CategoryTheory.Subfunctor.uliftToFunctorIso`).
-/

public section

universe w s v u

namespace CategoryTheory.Subfunctor

variable {C : Type u} [Category.{v} C] {V V' : C ⥤ Type s}

/-- The subfunctor `U` of `V`, seen in `V ⋙ uliftFunctor`. -/
@[expose]
def ulift (U : Subfunctor V) : Subfunctor (V ⋙ uliftFunctor.{w}) where
  obj c := {x | x.down ∈ U.obj c}
  map f _ hx := U.map f hx

/-- A section lies in `U.ulift` exactly when its `down` lies in `U`. -/
@[simp]
lemma mem_ulift_obj_iff (U : Subfunctor V) {c : C} (x : ULift.{w} (V.obj c)) :
    x ∈ (U.ulift.{w}).obj c ↔ x.down ∈ U.obj c :=
  (Iff.rfl)

/-- Raising subfunctors preserves and reflects the order. -/
@[simp]
lemma ulift_le_ulift_iff {U U' : Subfunctor V} : U.ulift.{w} ≤ U'.ulift.{w} ↔ U ≤ U' :=
  ⟨fun h c x hx ↦ h c (a := ULift.up x) hx, fun h c _ hx ↦ h c hx⟩

/-- Raising subfunctors is monotone. -/
lemma ulift_mono {U U' : Subfunctor V} (h : U ≤ U') : U.ulift.{w} ≤ U'.ulift :=
  fun c x hx ↦ (U'.mem_ulift_obj_iff x).2 (h c ((U.mem_ulift_obj_iff x).1 hx))

/-- Every subfunctor of `V ⋙ uliftFunctor` is raised from a subfunctor of `V`. -/
lemma ulift_surjective : Function.Surjective (ulift.{w} (V := V)) := by
  intro G
  -- By definition `V ⋙ uliftFunctor` sends `f` to the map `ULift.up x ↦ ULift.up (V.map f x)`, so
  -- the sections `x` with `ULift.up x` in `G` form a subfunctor of `V`.
  let U : Subfunctor V :=
    { obj c := {x | ULift.up x ∈ G.obj c}
      map f _ hx := G.map f hx }
  exact ⟨U, Subfunctor.ext (funext fun c ↦ Set.ext fun x ↦ U.mem_ulift_obj_iff x)⟩

/-- Raising commutes with intersections of subfunctors. -/
@[simp]
lemma ulift_inf (U U' : Subfunctor V) : (U ⊓ U').ulift.{w} = U.ulift ⊓ U'.ulift :=
  rfl

/-- Raising commutes with unions of subfunctors. -/
@[simp]
lemma ulift_sup (U U' : Subfunctor V) : (U ⊔ U').ulift.{w} = U.ulift ⊔ U'.ulift := by
  ext c x
  exact (mem_ulift_obj_iff _ x).trans
    (or_congr (mem_ulift_obj_iff U x) (mem_ulift_obj_iff U' x)).symm

/-- Raising the range of `u` gives the range of the raised map. -/
@[simp]
lemma ulift_range (u : V' ⟶ V) :
    (range u).ulift.{w} = range (Functor.whiskerRight u uliftFunctor.{w}) := by
  ext c x
  refine (mem_ulift_obj_iff _ x).trans ⟨fun ⟨y, hy⟩ ↦ ⟨ULift.up y, ULift.ext hy⟩, ?_⟩
  rintro ⟨y, rfl⟩
  exact ⟨y.down, rfl⟩

/-- Raising the preimage of `U` under `u` gives the preimage of `U.ulift` under the raised map. -/
@[simp]
lemma ulift_preimage (U : Subfunctor V) (u : V' ⟶ V) :
    (U.preimage u).ulift.{w} = U.ulift.preimage (Functor.whiskerRight u uliftFunctor.{w}) := by
  ext c x
  exact (mem_ulift_obj_iff _ x).trans (mem_ulift_obj_iff.{w} U _).symm

/-- A map of pairs `(V', U') ⟶ (V, U)` raises to a map of the raised pairs. -/
lemma ulift_le_preimage {U' : Subfunctor V'} {U : Subfunctor V} {u : V' ⟶ V}
    (h : U' ≤ U.preimage u) :
    U'.ulift.{w} ≤ (U.ulift.{w}).preimage (Functor.whiskerRight u uliftFunctor.{w}) :=
  (ulift_mono h).trans_eq (ulift_preimage U u)

/-- The functor of the subfunctor `U.ulift` is `U ⋙ uliftFunctor`. -/
def uliftToFunctorIso (U : Subfunctor V) :
    (U.ulift.{w}).toFunctor ≅ U.toFunctor ⋙ uliftFunctor.{w} :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun x := ⟨⟨x.val.down, x.property⟩⟩
      invFun x := ⟨⟨x.down.val⟩, x.down.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ ↦ rfl

/-- `uliftToFunctorIso` is compatible with the inclusions into `V ⋙ uliftFunctor`. -/
@[reassoc (attr := simp)]
lemma uliftToFunctorIso_hom_whiskerRight_ι (U : Subfunctor V) :
    (U.uliftToFunctorIso.{w}).hom ≫ Functor.whiskerRight U.ι uliftFunctor.{w} = (U.ulift.{w}).ι :=
  (rfl)

end CategoryTheory.Subfunctor
