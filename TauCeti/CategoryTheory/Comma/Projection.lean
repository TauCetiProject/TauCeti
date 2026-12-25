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

If `b` is a terminal object of `B`, then `Comma L R` retracts onto its fibre over `b`, the category
`CostructuredArrow L (R b)`: composing the structure maps with the maps to `R b` is left adjoint to
the inclusion of the fibre (`CategoryTheory.Comma.toCostructuredArrowAdjunction`).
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

end Fst

section Terminal

variable (L R)

/-- The inclusion in `Comma L R` of its fibre over an object `b` of `B`, the category of arrows
`L a ⟶ R b`. -/
@[expose, simps]
def ofCostructuredArrow (b : B) : CostructuredArrow L (R.obj b) ⥤ Comma L R where
  obj Y := ⟨Y.left, b, Y.hom⟩
  map f := ⟨f.left, 𝟙 b, by simp⟩

variable {b : B} (hb : IsTerminal b)

/-- For a terminal object `b` of `B`, the functor from `Comma L R` to the category of arrows
`L a ⟶ R b` composing the structure map `L a ⟶ R b'` of an object with `R b' ⟶ R b`. -/
@[expose, simps! obj_left obj_hom map_left]
def toCostructuredArrow : Comma L R ⥤ CostructuredArrow L (R.obj b) where
  obj X := .mk (X.hom ≫ R.map (hb.from X.right))
  map f := CostructuredArrow.homMk f.left (by
    simp [← Functor.map_comp, hb.hom_ext (f.right ≫ hb.from _) (hb.from _)])

/-- For a terminal object `b` of `B`, composing with the maps to `R b` is left adjoint to the
inclusion in `Comma L R` of its fibre over `b`. -/
def toCostructuredArrowAdjunction :
    toCostructuredArrow L R hb ⊣ ofCostructuredArrow L R b :=
  .mkOfHomEquiv
    { homEquiv X _ :=
        { toFun f := ⟨f.left, hb.from _, CostructuredArrow.w f⟩
          invFun g := CostructuredArrow.homMk g.left
            (g.w.trans congr(X.hom ≫ R.map $(hb.hom_ext g.right (hb.from _))))
          left_inv _ := rfl
          right_inv _ := hom_ext _ _ rfl (hb.hom_ext _ _) }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := hom_ext _ _ rfl (hb.hom_ext _ _) }

end Terminal

end CategoryTheory.Comma
