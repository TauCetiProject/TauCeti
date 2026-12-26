/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Projections of comma categories and their adjoints

When the left component of the domain and its image are initial, the right
component alone determines a square. Dually, one can project to the left when
the right component of the codomain and its image are terminal.

The first projection `Comma L (𝟭 T) ⥤ A` of the category of arrows `L a ⟶ t` has a left adjoint,
the full embedding `a ↦ (a, L a, 𝟙)` (`CategoryTheory.Comma.fstAdjunction`), whose composite with
the second projection is `L`.

If `d` is a terminal object of `D`, the projection `CostructuredArrow F d ⥤ C` for a functor
`F : C ⥤ D` is an equivalence (`CategoryTheory.CostructuredArrow.equivalenceOfIsTerminal`), and
dually for the arrows from an initial object
(`CategoryTheory.StructuredArrow.equivalenceOfIsInitial`).
-/

public section

namespace CategoryTheory.Comma

open Limits

variable {A B T : Type*} [Category* A] [Category* B] [Category* T]
    {L : A ⥤ T} {R : B ⥤ T} {X Y : Comma L R}

/-- A morphism out of a comma object with initial left component is determined
freely by its right component if the image of the left component is initial. -/
@[to_dual (reorder := X Y) fst_map_bijective_of_isTerminal
/-- A morphism into a comma object with terminal right component is determined
freely by its left component if the image of the right component is terminal. -/]
theorem snd_map_bijective_of_isInitial (h : IsInitial X.left) (hl : IsInitial (L.obj X.left)) :
    Function.Bijective ((snd L R).map (X := X) (Y := Y)) :=
  ⟨fun f g he ↦ hom_ext f g (h.hom_ext _ _) he,
    fun f ↦ ⟨⟨h.to _, f, hl.hom_ext _ _⟩, rfl⟩⟩

section Fst

variable (L)

/-- The functor `A ⥤ Comma L (𝟭 T)` sending `a` to the identity arrow of `L.obj a`. It is left
adjoint to the first projection, see `CategoryTheory.Comma.fstAdjunction`. -/
@[expose, simps]
def idArrow : A ⥤ Comma L (𝟭 T) where
  obj a := ⟨a, L.obj a, 𝟙 _⟩
  map f := ⟨f, L.map f, by simp⟩

/-- The identity arrow of `L.obj a` has target `L.obj a`. -/
@[simp]
lemma idArrow_comp_snd : idArrow L ⋙ snd L (𝟭 T) = L := (rfl)

/-- The identity arrow of `L.obj a` comes from `a`. -/
@[simp]
lemma idArrow_comp_fst : idArrow L ⋙ fst L (𝟭 T) = 𝟭 A := (rfl)

/-- The functor `a ↦ (a, L a, 𝟙)` is left adjoint to the first projection `Comma L (𝟭 T) ⥤ A`: a
morphism from the identity arrow of `L.obj a` to an arrow `f : L.obj a' ⟶ t` is determined by a
morphism `a ⟶ a'`. -/
def fstAdjunction : idArrow L ⊣ fst L (𝟭 T) :=
  .mkOfHomEquiv
    { homEquiv _ X :=
        { toFun f := f.left
          invFun g := ⟨g, L.map g ≫ X.hom, (Category.id_comp _).symm⟩
          left_inv f := hom_ext _ _ rfl (f.w.trans (Category.id_comp _))
          right_inv _ := rfl }
      homEquiv_naturality_left_symm _ _ := hom_ext _ _ rfl (L.map_comp_assoc _ _ _)
      homEquiv_naturality_right _ _ := rfl }

@[simp]
lemma fstAdjunction_unit_app (a : A) : (fstAdjunction L).unit.app a = 𝟙 a := (rfl)

@[simp]
lemma fstAdjunction_counit_app_left (X : Comma L (𝟭 T)) :
    ((fstAdjunction L).counit.app X).left = 𝟙 X.left := (rfl)

/-- The counit of the adjunction at an arrow `f : L.obj a ⟶ t` is the morphism `(𝟙, f)` from the
identity arrow of `L.obj a`. -/
@[simp]
lemma fstAdjunction_counit_app_right (X : Comma L (𝟭 T)) :
    ((fstAdjunction L).counit.app X).right = X.hom :=
  -- The left-hand side is `L.map (𝟙 X.left) ≫ X.hom` by definition.
  (congrArg (· ≫ X.hom) (L.map_id X.left)).trans (Category.id_comp X.hom)

end Fst

/-- A square from the identity on the image of an object is determined freely
by its left component. The right component is forced by commutativity. -/
theorem fst_map_bijective_of_id (F : A ⥤ B) (X : A) (Y : Comma F (𝟭 B)) :
    Function.Bijective ((fst F (𝟭 B)).map (X := ⟨X, F.obj X, 𝟙 _⟩) (Y := Y)) := by
  have he : ⇑((fstAdjunction F).homEquiv X Y) =
      (fst F (𝟭 B)).map (X := (idArrow F).obj X) (Y := Y) := by
    funext f
    rw [Adjunction.homEquiv_apply, fstAdjunction_unit_app]
    exact Category.id_comp f.left
  -- The identity square in the statement is the object of `idArrow F` at X.
  exact he ▸ ((fstAdjunction F).homEquiv X Y).bijective

end CategoryTheory.Comma

namespace CategoryTheory

open Limits

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {d : D}

/-- If `d` is terminal, then the projection from the category of arrows `F.obj c ⟶ d` to the source
category of `F` is an equivalence. -/
@[expose, simps]
def CostructuredArrow.equivalenceOfIsTerminal (hd : IsTerminal d) : CostructuredArrow F d ≌ C where
  functor := proj F d
  inverse := { obj c := mk (hd.from (F.obj c)), map f := homMk f (hd.hom_ext _ _) }
  unitIso := NatIso.ofComponents fun _ ↦ isoMk (.refl _) (hd.hom_ext _ _)
  counitIso := NatIso.ofComponents fun _ ↦ .refl _

/-- If `d` is initial, then the projection from the category of arrows `d ⟶ F.obj c` to the source
category of `F` is an equivalence. -/
@[expose, simps]
def StructuredArrow.equivalenceOfIsInitial (hd : IsInitial d) : StructuredArrow d F ≌ C where
  functor := proj d F
  inverse := { obj c := mk (hd.to (F.obj c)), map f := homMk f (hd.hom_ext _ _) }
  unitIso := NatIso.ofComponents fun _ ↦ isoMk (.refl _) (hd.hom_ext _ _)
  counitIso := NatIso.ofComponents fun _ ↦ .refl _

end CategoryTheory
