/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action.Along
public import TauCeti.CategoryTheory.Sites.GroupoidObject.AddAction

/-!
# Restricting a groupoid object along a functor

A groupoid object `G = (X, R, s, t, e, c, i)` in presheaves of sets on `C` restricts along a functor
`P : D ⥤ C` to a groupoid object in presheaves on `D`, whose sections over `T` are those of `G` over
`P.obj T`.

Let an additive group object `E` of `C` act on `X`, and let an additive group object `E'` of `D` act
on `X'`. Morphisms `p : P.obj E' ⟶ E` and `q : P.obj X' ⟶ X` which are compatible with the additions
and the actions on points (`TauCeti.CategoryTheory.AddModObj.IsCompatibleAlong`) give a morphism
from the action groupoid of `E'` on `X'` to the restriction of the action groupoid of `E` on `X`. It
is bijective on sections if `p` and `q` make `E'` and `X'` represent the restrictions of `E` and
`X`. For the functor `Over.map g` between slices the last condition says that `E'` and `X'` are the
base changes of `E` and `X` along `g`.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.precomp P G`: the restriction of `G` along `P`.
* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.homPrecomp`: the morphism of groupoid objects
  given by `p` and `q`.

## References

* [Stacks Project, Section 39.13](https://stacks.math.columbia.edu/tag/022L)
-/

public section

universe w v₁ v u₁ u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj AddMonObj

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- The restriction of a groupoid object `G` in presheaves on `C` along a functor `P : D ⥤ C`: its
sections over `T` are the sections of `G` over `P.obj T`. It is an abbreviation because its sections
are, by definition, sections of `G`. -/
abbrev GroupoidObject.precomp {D : Type u₁} [Category.{v₁} D] (P : D ⥤ C)
    (G : GroupoidObject.{w} C) : GroupoidObject.{w} D where
  X := P.op ⋙ G.X
  R := P.op ⋙ G.R
  s := P.op.whiskerLeft G.s
  t := P.op.whiskerLeft G.t
  e := P.op.whiskerLeft G.e
  i := P.op.whiskerLeft G.i
  c _ f g h := G.c f g h
  map_c _ _ φ := G.map_c (P.op.map φ)
  s_e _ := G.s_e (U := P.op.obj _)
  t_e _ := G.t_e (U := P.op.obj _)
  s_c _ := G.s_c (U := P.op.obj _)
  t_c _ := G.t_c (U := P.op.obj _)
  e_c _ := G.e_c (U := P.op.obj _)
  c_e _ := G.c_e (U := P.op.obj _)
  c_assoc _ := G.c_assoc (U := P.op.obj _)
  s_i _ := G.s_i (U := P.op.obj _)
  t_i _ := G.t_i (U := P.op.obj _)
  c_i _ := G.c_i (U := P.op.obj _)
  i_c _ := G.i_c (U := P.op.obj _)

namespace AddModObj

variable [CartesianMonoidalCategory C] {D : Type u₁} [Category.{v} D]
  [CartesianMonoidalCategory D] {P : D ⥤ C}

namespace actionGroupoid

variable {E' X' : D} {E X : C} [AddGrpObj E'] [AddModObj E' X'] [AddGrpObj E] [AddModObj E X]
  {p : P.obj E' ⟶ E} {q : P.obj X' ⟶ X}

/-- The morphism from the action groupoid of `E'` on `X'` to the restriction along `P` of the action
groupoid of `E` on `X`, given by compatible morphisms `p : P.obj E' ⟶ E` and `q : P.obj X' ⟶ X`. It
sends a point `x` of `X'` to `P.map x ≫ q`, and an arrow `(e, x)` to
`(P.map e ≫ p, P.map x ≫ q)`. -/
@[expose]
def homPrecomp (h : IsCompatibleAlong p q) :
    GroupoidObject.Hom (actionGroupoid E' X') ((actionGroupoid E X).precomp P) where
  homX :=
    { app U := ↾fun x : unop U ⟶ X' ↦ P.map x ≫ q
      naturality U V φ := by
        ext (x : unop U ⟶ X')
        exact show P.map (φ.unop ≫ x) ≫ q = P.map φ.unop ≫ P.map x ≫ q by simp }
  homR :=
    { app U := ↾fun r : unop U ⟶ E' ⊗ X' ↦
        lift (P.map (r ≫ fst E' X') ≫ p) (P.map (r ≫ snd E' X') ≫ q)
      naturality U V φ := by
        ext (r : unop U ⟶ E' ⊗ X')
        exact show lift (P.map ((φ.unop ≫ r) ≫ fst E' X') ≫ p)
            (P.map ((φ.unop ≫ r) ≫ snd E' X') ≫ q) =
          P.map φ.unop ≫ lift (P.map (r ≫ fst E' X') ≫ p) (P.map (r ≫ snd E' X') ≫ q) by
          simp [comp_lift] }
  -- As for `actionGroupoid`, `show` unfolds sections of representable presheaves to morphisms.
  s_homR U := fun (r : unop U ⟶ E' ⊗ X') ↦
    show lift (P.map (r ≫ fst E' X') ≫ p) (P.map (r ≫ snd E' X') ≫ q) ≫ snd E X =
      P.map (r ≫ snd E' X') ≫ q by simp
  t_homR U := fun (r : unop U ⟶ E' ⊗ X') ↦
    show lift (P.map (r ≫ fst E' X') ≫ p) (P.map (r ≫ snd E' X') ≫ q) ≫ δ[E,X] =
      P.map (r ≫ δ[E',X']) ≫ q by
    rw [comp_vadd_eq_fst_vadd_snd, comp_vadd_eq_fst_vadd_snd r, h.map_vadd, lift_fst, lift_snd]
  homR_c U := fun (r r' : unop U ⟶ E' ⊗ X') _ ↦
    show lift (P.map (lift (r' ≫ fst E' X' + r ≫ fst E' X') (r ≫ snd E' X') ≫ fst E' X') ≫ p)
        (P.map (lift (r' ≫ fst E' X' + r ≫ fst E' X') (r ≫ snd E' X') ≫ snd E' X') ≫ q) =
      lift (lift (P.map (r' ≫ fst E' X') ≫ p) (P.map (r' ≫ snd E' X') ≫ q) ≫ fst E X +
          lift (P.map (r ≫ fst E' X') ≫ p) (P.map (r ≫ snd E' X') ≫ q) ≫ fst E X)
        (lift (P.map (r ≫ fst E' X') ≫ p) (P.map (r ≫ snd E' X') ≫ q) ≫ snd E X) by
    simp only [lift_fst, lift_snd, h.map_add]

/-- The morphism `homPrecomp` sends a point `x` of `X'` to `P.map x ≫ q`. It is not a `simp` lemma
because `simp` unfolds the sections of the abbreviation `actionGroupoid`. -/
lemma homPrecomp_homX_app (h : IsCompatibleAlong p q) {T : D} (x : T ⟶ X') :
    (homPrecomp h).homX.app (op T) x = P.map x ≫ q :=
  (rfl)

/-- The morphism `homPrecomp` sends an arrow `(e, x)` to `(P.map e ≫ p, P.map x ≫ q)`. -/
lemma homPrecomp_homR_app (h : IsCompatibleAlong p q) {T : D} (r : T ⟶ E' ⊗ X') :
    (homPrecomp h).homR.app (op T) r =
      lift (P.map (r ≫ fst E' X') ≫ p) (P.map (r ≫ snd E' X') ≫ q) :=
  (rfl)

/-- If `q` makes `X'` represent the restriction of `X` along `P`, then `homPrecomp` is bijective on
objects. -/
lemma bijective_homPrecomp_homX_app (h : IsCompatibleAlong p q)
    (hq : ∀ T : D, Function.Bijective fun x : T ⟶ X' ↦ P.map x ≫ q) (U : Dᵒᵖ) :
    Function.Bijective ((homPrecomp h).homX.app U) :=
  hq U.unop

/-- If `p` and `q` make `E'` and `X'` represent the restrictions of `E` and `X` along `P`, then
`homPrecomp` is bijective on arrows. -/
lemma bijective_homPrecomp_homR_app (h : IsCompatibleAlong p q)
    (hp : ∀ T : D, Function.Bijective fun e : T ⟶ E' ↦ P.map e ≫ p)
    (hq : ∀ T : D, Function.Bijective fun x : T ⟶ X' ↦ P.map x ≫ q) (U : Dᵒᵖ) :
    Function.Bijective ((homPrecomp h).homR.app U) := by
  refine ⟨fun (r r' : unop U ⟶ E' ⊗ X') hr ↦ ?_, fun (r : P.obj (unop U) ⟶ E ⊗ X) ↦ ?_⟩
  · have hr' := (homPrecomp_homR_app h r).symm.trans (hr.trans (homPrecomp_homR_app h r'))
    refine CartesianMonoidalCategory.hom_ext _ _ ((hp _).1 ?_) ((hq _).1 ?_)
    · simpa using congr($hr' ≫ fst E X)
    · simpa using congr($hr' ≫ snd E X)
  · obtain ⟨e, he⟩ := (hp _).2 (r ≫ fst E X)
    obtain ⟨x, hx⟩ := (hq _).2 (r ≫ snd E X)
    refine ⟨lift e x, (homPrecomp_homR_app h _).trans ?_⟩
    dsimp only at he hx
    rw [lift_fst, lift_snd, he, hx, lift_comp_fst_snd]

end actionGroupoid

end AddModObj

end TauCeti.CategoryTheory
