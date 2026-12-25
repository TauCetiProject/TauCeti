/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.RingTheory.Idempotents.SquareRootOne
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.Algebra.Module.Basic

/-!
# The odd part for an involution of the identity functor

Let `C` be an `R`-linear category, where `2` is invertible in `R`, and let `z` be a natural
endomorphism of the identity functor of `C`. The endomorphism `TauCeti.oddPart R z X` of `X` is
`⅟2 • (𝟙 X - z.app X)`. It is natural in `X`. If `z ≫ z = 𝟙`, it is idempotent, and it is the
projection onto the part of `X` on which `z` acts by `-1`. The part itself need not exist in `C`.

An additive functor that carries `z` to `z'` carries the odd part for `z` to the odd part for `z'`
(`TauCeti.map_oddPart`).
-/

public noncomputable section

open CategoryTheory

universe v v' u u' w

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] {R : Type w} [CommRing R] [Linear R C]

variable (R) [Invertible (2 : R)] (z : 𝟭 C ⟶ 𝟭 C)

/-- The endomorphism `⅟2 • (𝟙 X - z.app X)` of `X`, the component at `X` of `⅟2 • (𝟙 - z)`; it is
natural in `X` (`oddPart_naturality`). When `z ≫ z = 𝟙` it is idempotent and projects `X` onto the
part on which `z` acts by `-1`. It is `TauCeti.halfOneAdd` in the endomorphism algebra of `X`. -/
def oddPart (X : C) : X ⟶ X :=
  (halfOneAdd R (-End.of (z.app X)) : End X).asHom

theorem oddPart_def (X : C) :
    letI zX : X ⟶ X := z.app X
    oddPart R z X = (⅟2 : R) • (𝟙 X - zX) := by
  rw [oddPart, halfOneAdd_def, End.smul_asHom, End.add_asHom, End.neg_asHom, End.one_asHom,
    ← sub_eq_add_neg]

/-- `oddPart_def` with a scalar in place of the subtraction, for computations with scalars. -/
private theorem oddPart_eq (X : C) :
    letI zX : X ⟶ X := z.app X
    oddPart R z X = (⅟2 : R) • (𝟙 X + (-1 : R) • zX) := by
  rw [oddPart_def, neg_one_smul, ← sub_eq_add_neg]

variable {z}

@[reassoc]
theorem oddPart_naturality {X Y : C} (f : X ⟶ Y) : f ≫ oddPart R z Y = oddPart R z X ≫ f := by
  have h : f ≫ (z.app Y : Y ⟶ Y) = (z.app X : X ⟶ X) ≫ f := z.naturality f
  simp only [oddPart_eq, Linear.comp_smul, Linear.smul_comp, Preadditive.comp_add,
    Preadditive.add_comp, Category.comp_id, Category.id_comp, h]

theorem oddPart_comp_oddPart (hz : z ≫ z = 𝟙 _) (X : C) :
    oddPart R z X ≫ oddPart R z X = oddPart R z X := by
  have h : (End.of (z.app X) : End X) * (End.of (z.app X) : End X) = 1 :=
    End.ext (congrArg (fun t : 𝟭 C ⟶ 𝟭 C => t.app X) hz)
  exact congrArg End.asHom (isIdempotentElem_halfOneAdd_neg R h)

/-- `z` acts by `-1` on the odd part. -/
@[reassoc]
theorem oddPart_comp_app (hz : z ≫ z = 𝟙 _) (X : C) :
    oddPart R z X ≫ (z.app X : X ⟶ X) = -oddPart R z X := by
  have h : (End.of (z.app X) : End X) * (End.of (z.app X) : End X) = 1 :=
    End.ext (congrArg (fun t : 𝟭 C ⟶ 𝟭 C => t.app X) hz)
  exact congrArg End.asHom (mul_halfOneAdd_neg R h)

/-- `z` acts by `-1` on the odd part. -/
@[reassoc]
theorem app_comp_oddPart (hz : z ≫ z = 𝟙 _) (X : C) :
    (z.app X : X ⟶ X) ≫ oddPart R z X = -oddPart R z X :=
  (oddPart_naturality R (z.app X : X ⟶ X)).trans (oddPart_comp_app R hz X)

/-- On an object on which `z` acts by `-1`, the odd part is everything. -/
theorem oddPart_eq_id_of_app_eq_neg_id {X : C} (h : z.app X = -𝟙 X) : oddPart R z X = 𝟙 X := by
  have h2 : (⅟2 : R) * 2 = 1 := invOf_mul_self 2
  rw [oddPart_eq, h]
  match_scalars
  linear_combination h2

/-- On an object on which `z` acts by `1`, the odd part is zero. -/
theorem oddPart_eq_zero_of_app_eq_id {X : C} (h : z.app X = 𝟙 X) : oddPart R z X = 0 := by
  rw [oddPart_eq, h]
  module

section Map

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D] (F : C ⥤ D) [F.Additive]

/-- An additive functor that carries `z` to `z'` carries the odd part for `z` to that for `z'`. -/
theorem map_oddPart {z' : 𝟭 D ⟶ 𝟭 D} {X : C} (h : F.map (z.app X) = z'.app (F.obj X)) :
    F.map (oddPart R z X) = oddPart R z' (F.obj X) := by
  have h2 (f : X ⟶ X) : F.map ((⅟2 : R) • f) = (⅟2 : R) • F.map f :=
    map_invOf_two_smul F.mapAddHom R R f
  rw [oddPart_def, oddPart_def, h2, ← h, F.map_sub, F.map_id]

end Map

end TauCeti
