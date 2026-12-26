/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import TauCeti.CategoryTheory.Functor.Whiskering

/-!
# Bifunctors on a reflective subcategory

Let `R : C ⥤ D` be the inclusion of a reflective subcategory, with left adjoint `L` and unit `η`,
and let `T : D ⥤ D ⥤ D` be a bifunctor, for instance a tensor product. The *reflected bifunctor*
sends `M` and `N` in `C` to `L (T (R M) (R N))` (`CategoryTheory.Functor.reflectedBifunctor`).

Suppose that `L` inverts the maps `T (η X) Y` and `T X (η Y)`. In Day's reflection theorem this is
one of the equivalent conditions under which a closed monoidal structure on `D` passes to `C`. Then
`L` takes `T` to the reflected bifunctor: `L (T X Y) ≅ L (T (R (L X)) (R (L Y)))`
(`CategoryTheory.Adjunction.reflectedBifunctorIso`). Furthermore, an isomorphism of `T` with its
flip induces one for the reflected bifunctor
(`CategoryTheory.Functor.reflectedBifunctorBraiding`), and if `U` is a left or right unit for `T`,
then `L U` is one for the reflected bifunctor (`CategoryTheory.Adjunction.reflectedLeftUnitor`,
`CategoryTheory.Adjunction.reflectedRightUnitor`). The comparison of `T` with the reflected
bifunctor is compatible with these isomorphisms.

Only the bifunctor, its units and a braiding are considered, so `T` need not be part of a monoidal
structure. Associativity is not treated.

## References

* B. Day, *A reflection theorem for closed categories*, J. Pure Appl. Algebra 2 (1972), 1–11.
-/

public section

noncomputable section

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D]

/-- The bifunctor `(M, N) ↦ L (T (R M) (R N))` on `C` obtained from a bifunctor `T` on `D`. Here
`R : C ⥤ D` is typically the inclusion of a reflective subcategory and `L` its left adjoint. -/
abbrev Functor.reflectedBifunctor (T : D ⥤ D ⥤ D) (L : D ⥤ C) (R : C ⥤ D) : C ⥤ C ⥤ C :=
  (((Functor.whiskeringLeft₂ C).obj R).obj R).obj (T ⋙ (Functor.whiskeringRight _ _ _).obj L)

/-- An isomorphism between a bifunctor `T` and its flip, such as a braiding, induces one between the
reflected bifunctor and its flip. -/
def Functor.reflectedBifunctorBraiding {T : D ⥤ D ⥤ D} (τ : T ≅ T.flip) (L : D ⥤ C) (R : C ⥤ D) :
    T.reflectedBifunctor L R ≅ (T.reflectedBifunctor L R).flip :=
  (((Functor.whiskeringLeft₂ C).obj R).obj R).mapIso
    (Functor.isoWhiskerRight τ ((Functor.whiskeringRight _ _ _).obj L))

/-- The components of `reflectedBifunctorBraiding`. -/
@[simp]
theorem Functor.reflectedBifunctorBraiding_hom_app_app {T : D ⥤ D ⥤ D} (τ : T ≅ T.flip)
    (L : D ⥤ C) (R : C ⥤ D) (M N : C) :
    ((Functor.reflectedBifunctorBraiding τ L R).hom.app M).app N =
      L.map ((τ.hom.app (R.obj M)).app (R.obj N)) :=
  (rfl)

/-- The components of the inverse of `reflectedBifunctorBraiding`. -/
@[simp]
theorem Functor.reflectedBifunctorBraiding_inv_app_app {T : D ⥤ D ⥤ D} (τ : T ≅ T.flip)
    (L : D ⥤ C) (R : C ⥤ D) (M N : C) :
    ((Functor.reflectedBifunctorBraiding τ L R).inv.app M).app N =
      L.map ((τ.inv.app (R.obj M)).app (R.obj N)) :=
  (rfl)

namespace Adjunction

variable {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R) (T : D ⥤ D ⥤ D)

section Comparison

variable [∀ X Y, IsIso (L.map ((T.map (adj.unit.app X)).app Y))]
  [∀ X Y, IsIso (L.map ((T.obj X).map (adj.unit.app Y)))]

-- The next two lemmas restate the hypotheses for the bifunctor `(X, Y) ↦ L (T X Y)`.
omit [∀ X Y, IsIso (L.map ((T.obj X).map (adj.unit.app Y)))] in
private lemma isIso_whiskeringRight_map_unit_app (X : D) :
    IsIso ((T ⋙ (Functor.whiskeringRight _ _ _).obj L).map (adj.unit.app X)) := by
  have (Y : D) : IsIso (((T ⋙ (Functor.whiskeringRight _ _ _).obj L).map
      (adj.unit.app X)).app Y) :=
    ‹∀ X Y, IsIso (L.map ((T.map (adj.unit.app X)).app Y))› X Y
  exact NatIso.isIso_of_isIso_app _

omit [∀ X Y, IsIso (L.map ((T.map (adj.unit.app X)).app Y))] in
private lemma isIso_whiskeringRight_obj_map_unit_app (X Y : D) :
    IsIso (((T ⋙ (Functor.whiskeringRight _ _ _).obj L).obj X).map (adj.unit.app Y)) :=
  ‹∀ X Y, IsIso (L.map ((T.obj X).map (adj.unit.app Y)))› X Y

/-- If `L` inverts the maps `T (η X) Y` and `T X (η Y)` for the unit `η` of `L ⊣ R`, then `L` takes
`T` to the reflected bifunctor: `L (T X Y) ≅ L (T (R (L X)) (R (L Y)))`, naturally in `X` and
`Y`. -/
def reflectedBifunctorIso : T ⋙ (Functor.whiskeringRight _ _ _).obj L ≅
    (((Functor.whiskeringLeft₂ C).obj L).obj L).obj (T.reflectedBifunctor L R) :=
  letI F := T ⋙ (Functor.whiskeringRight _ _ _).obj L
  haveI (X : D) : IsIso (F.map (adj.unit.app X)) := adj.isIso_whiskeringRight_map_unit_app T X
  haveI (X Y : D) : IsIso ((F.obj X).map (adj.unit.app Y)) :=
    adj.isIso_whiskeringRight_obj_map_unit_app T X Y
  F.whiskeringLeft₂IsoOfIsIso (H := L ⋙ R) adj.unit adj.unit

/-- The isomorphism `reflectedBifunctorIso` is induced by the units `X ⟶ R (L X)` and
`Y ⟶ R (L Y)`. -/
@[simp]
theorem reflectedBifunctorIso_hom_app_app (X Y : D) :
    ((adj.reflectedBifunctorIso T).hom.app X).app Y =
      L.map ((T.map (adj.unit.app X)).app Y) ≫
        L.map ((T.obj (R.obj (L.obj X))).map (adj.unit.app Y)) := by
  simp [reflectedBifunctorIso]

variable {T} in
/-- The isomorphism `reflectedBifunctorIso` intertwines an isomorphism of `T` with its flip and the
induced isomorphism of the reflected bifunctor with its flip. -/
@[reassoc]
theorem reflectedBifunctorIso_hom_app_app_braiding (τ : T ≅ T.flip) (X Y : D) :
    ((adj.reflectedBifunctorIso T).hom.app X).app Y ≫
        ((Functor.reflectedBifunctorBraiding τ L R).hom.app (L.obj X)).app (L.obj Y) =
      L.map ((τ.hom.app X).app Y) ≫ ((adj.reflectedBifunctorIso T).hom.app Y).app X := by
  simp only [reflectedBifunctorIso_hom_app_app, Functor.reflectedBifunctorBraiding_hom_app_app,
    ← Functor.map_comp, Category.assoc]
  exact congrArg _ (NatTrans.naturality₂_of_flip τ.hom _ _)

end Comparison

section LeftUnit

variable {T} {U : D} (e : T.obj U ≅ 𝟭 D) [∀ Y, IsIso (L.map ((T.map (adj.unit.app U)).app Y))]

/-- If `U` is a left unit for `T` and `L` inverts the maps `T (η U) Y`, then
`L (T (R (L U)) Y) ≅ L Y`, naturally in `Y`. -/
def reflectorLeftUnitor : T.obj (R.obj (L.obj U)) ⋙ L ≅ L :=
  haveI (Y : D) : IsIso ((Functor.whiskerRight (T.map (adj.unit.app U)) L).app Y) :=
    ‹∀ Y, IsIso (L.map ((T.map (adj.unit.app U)).app Y))› Y
  haveI := NatIso.isIso_of_isIso_app (Functor.whiskerRight (T.map (adj.unit.app U)) L)
  (asIso (Functor.whiskerRight (T.map (adj.unit.app U)) L)).symm ≪≫
    Functor.isoWhiskerRight e L ≪≫ L.leftUnitor

/-- The isomorphism `reflectorLeftUnitor` is induced by the left unitor of `T`. -/
@[reassoc (attr := simp)]
theorem map_unit_comp_reflectorLeftUnitor_hom_app (Y : D) :
    L.map ((T.map (adj.unit.app U)).app Y) ≫ (adj.reflectorLeftUnitor e).hom.app Y =
      L.map (e.hom.app Y) := by
  simp [reflectorLeftUnitor]

variable [R.Full] [R.Faithful]

/-- If `U` is a left unit for `T`, then `L U` is a left unit for the reflected bifunctor. -/
def reflectedLeftUnitor : (T.reflectedBifunctor L R).obj (L.obj U) ≅ 𝟭 C :=
  Functor.isoWhiskerLeft R (adj.reflectorLeftUnitor e) ≪≫ asIso adj.counit

/-- The left unitor of the reflected bifunctor is `reflectorLeftUnitor`, followed by the
counit. -/
theorem reflectedLeftUnitor_hom_app (M : C) :
    (adj.reflectedLeftUnitor e).hom.app M =
      (adj.reflectorLeftUnitor e).hom.app (R.obj M) ≫ adj.counit.app M :=
  (rfl)

/-- For an object `M` of the reflective subcategory, the left unitor `T U M ≅ M` factors through the
left unitor of the reflected bifunctor. -/
@[reassoc]
theorem unit_app_comp_map_reflectedLeftUnitor_hom_app (M : C) :
    (T.map (adj.unit.app U)).app (R.obj M) ≫ adj.unit.app _ ≫
        R.map ((adj.reflectedLeftUnitor e).hom.app M) = e.hom.app (R.obj M) := by
  refine (adj.homEquiv _ _).symm.injective ?_
  simp [homEquiv_counit, reflectedLeftUnitor_hom_app]

omit [∀ Y, IsIso (L.map ((T.map (adj.unit.app U)).app Y))] in
/-- The isomorphism `reflectedBifunctorIso` intertwines the left unitors of `T` and of the reflected
bifunctor. -/
@[reassoc]
theorem reflectedBifunctorIso_left_unitality [∀ X Y, IsIso (L.map ((T.map (adj.unit.app X)).app Y))]
    [∀ X Y, IsIso (L.map ((T.obj X).map (adj.unit.app Y)))] (X : D) :
    ((adj.reflectedBifunctorIso T).hom.app U).app X ≫
        (adj.reflectedLeftUnitor e).hom.app (L.obj X) = L.map (e.hom.app X) := by
  have h := (adj.reflectorLeftUnitor e).hom.naturality_assoc (adj.unit.app X)
    (adj.counit.app (L.obj X))
  dsimp at h
  simp [reflectedLeftUnitor_hom_app, h]

end LeftUnit

section RightUnit

variable {T} {U : D} (e : T.flip.obj U ≅ 𝟭 D) [∀ X, IsIso (L.map ((T.obj X).map (adj.unit.app U)))]

/-- If `U` is a right unit for `T` and `L` inverts the maps `T X (η U)`, then
`L (T X (R (L U))) ≅ L X`, naturally in `X`. -/
def reflectorRightUnitor : T.flip.obj (R.obj (L.obj U)) ⋙ L ≅ L :=
  haveI (X : D) : IsIso (L.map ((T.flip.map (adj.unit.app U)).app X)) :=
    ‹∀ X, IsIso (L.map ((T.obj X).map (adj.unit.app U)))› X
  adj.reflectorLeftUnitor e

/-- The isomorphism `reflectorRightUnitor` is induced by the right unitor of `T`. -/
@[reassoc (attr := simp)]
theorem map_unit_comp_reflectorRightUnitor_hom_app (X : D) :
    L.map ((T.obj X).map (adj.unit.app U)) ≫ (adj.reflectorRightUnitor e).hom.app X =
      L.map (e.hom.app X) :=
  haveI (X : D) : IsIso (L.map ((T.flip.map (adj.unit.app U)).app X)) :=
    ‹∀ X, IsIso (L.map ((T.obj X).map (adj.unit.app U)))› X
  adj.map_unit_comp_reflectorLeftUnitor_hom_app e X

variable [R.Full] [R.Faithful]

/-- If `U` is a right unit for `T`, then `L U` is a right unit for the reflected bifunctor. -/
def reflectedRightUnitor : (T.reflectedBifunctor L R).flip.obj (L.obj U) ≅ 𝟭 C :=
  Functor.isoWhiskerLeft R (adj.reflectorRightUnitor e) ≪≫ asIso adj.counit

/-- The right unitor of the reflected bifunctor is `reflectorRightUnitor`, followed by the
counit. -/
theorem reflectedRightUnitor_hom_app (M : C) :
    (adj.reflectedRightUnitor e).hom.app M =
      (adj.reflectorRightUnitor e).hom.app (R.obj M) ≫ adj.counit.app M :=
  (rfl)

/-- For an object `M` of the reflective subcategory, the right unitor `T M U ≅ M` factors through
the right unitor of the reflected bifunctor. -/
@[reassoc]
theorem unit_app_comp_map_reflectedRightUnitor_hom_app (M : C) :
    (T.obj (R.obj M)).map (adj.unit.app U) ≫ adj.unit.app _ ≫
        R.map ((adj.reflectedRightUnitor e).hom.app M) = e.hom.app (R.obj M) :=
  haveI (X : D) : IsIso (L.map ((T.flip.map (adj.unit.app U)).app X)) :=
    ‹∀ X, IsIso (L.map ((T.obj X).map (adj.unit.app U)))› X
  adj.unit_app_comp_map_reflectedLeftUnitor_hom_app e M

omit [∀ X, IsIso (L.map ((T.obj X).map (adj.unit.app U)))] in
/-- The isomorphism `reflectedBifunctorIso` intertwines the right unitors of `T` and of the
reflected bifunctor. -/
@[reassoc]
theorem reflectedBifunctorIso_right_unitality
    [∀ X Y, IsIso (L.map ((T.map (adj.unit.app X)).app Y))]
    [∀ X Y, IsIso (L.map ((T.obj X).map (adj.unit.app Y)))] (X : D) :
    ((adj.reflectedBifunctorIso T).hom.app X).app U ≫
        (adj.reflectedRightUnitor e).hom.app (L.obj X) = L.map (e.hom.app X) := by
  have h := congr(L.map $(e.hom.naturality (adj.unit.app X)))
  dsimp at h
  rw [L.map_comp, L.map_comp] at h
  simp [reflectedRightUnitor_hom_app, reassoc_of% h]

end RightUnit

end Adjunction

end CategoryTheory
