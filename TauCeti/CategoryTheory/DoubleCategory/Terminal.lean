/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.PUnit
public import TauCeti.CategoryTheory.DoubleCategory.CommutativeSquares
public import TauCeti.CategoryTheory.DoubleCategory.Functor

/-!
# The terminal strict double category

The commutative squares of the one-object discrete category `Discrete PUnit` form a
terminal strict double category `TauCeti.StrictDoubleCategory.terminal`: every strict
double category admits a unique strict double functor to it.

Its cells, horizontal and vertical arrows, and objects are all unique up to unique
equality, so any two terminal strict double categories at possibly different universes
are strictly double isomorphic.
-/

public section

universe s s₁ s₂ u u₁ u₂ h h₁ h₂ v v₁ v₂ w

namespace TauCeti.StrictDoubleCategory

open CategoryTheory DoubleCategoryStruct

/-- The terminal strict double category at object and edge universe `u`: commutative
squares in the one-object discrete category `Discrete PUnit.{u + 1}`. -/
abbrev terminal : StrictDoubleCategory.{0} (Discrete PUnit.{u + 1})
    (inferInstance : Category.{u} (Discrete PUnit.{u + 1}))
    (inferInstance : Category.{u} (Discrete PUnit.{u + 1})) :=
  commutativeSquares (Discrete PUnit.{u + 1})

namespace terminal

/-- Every boundary in `terminal` carries a unique cell. -/
noncomputable instance uniqueCell {a b c d : Discrete PUnit.{u + 1}}
    (p : a ⟶ b) (q : c ⟶ d) (l : a ⟶ c) (r : b ⟶ d) :
    Unique (terminal.{u}.Cell p q l r) where
  default := (commutativeSquares.cellEquiv p q l r).symm ⟨Subsingleton.elim _ _⟩
  uniq _ := Subsingleton.elim _ _

variable {O : Type u} {H : Category.{h} O} {V : Category.{v} O}

/-- The unique strict double functor from any strict double category into `terminal`. -/
noncomputable def toTerminal (D : StrictDoubleCategory.{s} O H V) :
    StrictDoubleFunctor D terminal.{w} where
  obj _ := Discrete.mk PUnit.unit
  hMap _ := 𝟙 (Discrete.mk PUnit.unit)
  hMap_id _ := rfl
  hMap_comp _ _ := (Category.id_comp (𝟙 (Discrete.mk PUnit.unit))).symm
  vMap _ := 𝟙 (Discrete.mk PUnit.unit)
  vMap_id _ := rfl
  vMap_comp _ _ := (Category.id_comp (𝟙 (Discrete.mk PUnit.unit))).symm
  map _ := default
  map_hId _ := Subsingleton.elim _ _
  map_vId _ := Subsingleton.elim _ _
  map_hComp _ _ := Subsingleton.elim _ _
  map_vComp _ _ := Subsingleton.elim _ _

@[simp]
theorem toTerminal_obj (D : StrictDoubleCategory.{s} O H V) (a : O) :
    (toTerminal D).obj a = (Discrete.mk PUnit.unit : Discrete PUnit.{w + 1}) := (rfl)

@[simp]
theorem toTerminal_hMap (D : StrictDoubleCategory.{s} O H V) {a b : O} (f : Edge H a b) :
    (toTerminal D).hMap f = 𝟙 (Discrete.mk PUnit.unit : Discrete PUnit.{w + 1}) := (rfl)

@[simp]
theorem toTerminal_vMap (D : StrictDoubleCategory.{s} O H V) {a b : O} (f : Edge V a b) :
    (toTerminal D).vMap f = 𝟙 (Discrete.mk PUnit.unit : Discrete PUnit.{w + 1}) := (rfl)

@[simp]
theorem toTerminal_map (D : StrictDoubleCategory.{s} O H V) {a b c d : O}
    {p : Edge H a b} {q : Edge H c d} {l : Edge V a c} {r : Edge V b d}
    (α : D.Cell p q l r) :
    (toTerminal D).map α = (default : terminal.{w}.Cell _ _ _ _) := (rfl)

/-- Any two strict double functors into `terminal` are equal. -/
theorem functor_ext {D : StrictDoubleCategory.{s} O H V}
    (F G : StrictDoubleFunctor D terminal.{w}) : F = G := by
  rcases F with ⟨Fo, Fh, -, -, Fv, -, -, Fm, -, -, -, -⟩
  rcases G with ⟨Go, Gh, -, -, Gv, -, -, Gm, -, -, -, -⟩
  obtain rfl : Fo = Go := funext fun _ ↦ Subsingleton.elim _ _
  obtain rfl : @Fh = @Gh := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
  obtain rfl : @Fv = @Gv := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
  obtain rfl : @Fm = @Gm := by
    funext a b c d p q l r α
    exact Subsingleton.elim _ _
  rfl

/-- `terminal` has a unique strict double functor from every strict double category. -/
noncomputable instance uniqueFunctor (D : StrictDoubleCategory.{s} O H V) :
    Unique (StrictDoubleFunctor D terminal.{w}) where
  default := toTerminal D
  uniq F := functor_ext F (toTerminal D)

@[simp]
theorem comp_toTerminal {O₁ : Type u₁} {H₁ : Category.{h₁} O₁} {V₁ : Category.{v₁} O₁}
    {O₂ : Type u₂} {H₂ : Category.{h₂} O₂} {V₂ : Category.{v₂} O₂}
    {D₁ : StrictDoubleCategory.{s₁} O₁ H₁ V₁} {D₂ : StrictDoubleCategory.{s₂} O₂ H₂ V₂}
    (F : StrictDoubleFunctor D₁ D₂) :
    F.comp (toTerminal D₂) = toTerminal D₁ :=
  functor_ext _ _

@[simp]
theorem toTerminal_self :
    toTerminal terminal.{u} = StrictDoubleFunctor.id terminal.{u} :=
  functor_ext _ _

/-- Any two universe instances of `terminal` are strictly double isomorphic. -/
noncomputable def iso : StrictDoubleIso terminal.{u₁} terminal.{u₂} where
  hom := toTerminal _
  inv := toTerminal _
  hom_inv_id := functor_ext _ _
  inv_hom_id := functor_ext _ _

@[simp]
theorem iso_hom : iso.{u₁, u₂}.hom = toTerminal terminal.{u₁} := (rfl)

@[simp]
theorem iso_inv : iso.{u₁, u₂}.inv = toTerminal terminal.{u₂} := (rfl)

end terminal

end TauCeti.StrictDoubleCategory
