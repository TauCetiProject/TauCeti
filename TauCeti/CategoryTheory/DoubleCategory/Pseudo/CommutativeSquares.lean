/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import TauCeti.CategoryTheory.DoubleCategory.CommutativeSquares
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Strict

/-!
# The pseudo double category of commutative squares

For the double category of commutative squares `TauCeti.CommSqDouble C` of a category `C`,
every cell type is a subsingleton, `LooseBicat (CommSqDouble C)` is locally discrete, and mutually
inverse strict pseudofunctors identify `LooseBicat (CommSqDouble C)` with `LocallyDiscrete C`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §2.
-/

public section

universe u v

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-- The strict pseudo double category of commutative squares in a category `C`. -/
abbrev CommSqDouble (C : Type u) [Category.{v} C] :=
  OfStrictDouble (StrictDoubleCategory.commutativeSquares C)

namespace CommSqDouble

variable {C : Type u} [Category.{v} C]

/-- A commutative square has at most one cell. -/
instance subsingletonCell {a b c d : CommSqDouble C}
    (m : Loose a b) (n : Loose c d) (f : a ⟶ c) (g : b ⟶ d) :
    Subsingleton (Cell m n f g) :=
  inferInstanceAs (Subsingleton ((StrictDoubleCategory.commutativeSquares C).Cell m n f g))

/-- A tight arrow in `CommSqDouble C` is an isomorphism iff it is an isomorphism in `C`. -/
theorem isIso_iff {a b : CommSqDouble C} (f : a ⟶ b) :
    IsIso f ↔ IsIso (C := C) f :=
  ⟨fun ⟨⟨g, hu, hc⟩⟩ => ⟨⟨g, hu, hc⟩⟩, fun ⟨⟨g, hu, hc⟩⟩ => ⟨⟨g, hu, hc⟩⟩⟩

/-- A globular commutative square identifies its two loose edges. -/
theorem eq_of_hom {a b : LooseBicat (CommSqDouble C)} {m n : a ⟶ b} (α : m ⟶ n) :
    m = n := by
  have h := StrictDoubleCategory.commutativeSquares.w α
  simpa using h

/-- The loose bicategory of commutative squares is locally discrete. -/
instance isLocallyDiscreteLooseBicat :
    Bicategory.IsLocallyDiscrete (LooseBicat (CommSqDouble C)) := fun _ _ ↦
  { subsingleton := fun _ _ ↦
      inferInstanceAs (Subsingleton ((StrictDoubleCategory.commutativeSquares C).Cell _ _ _ _))
    eq_of_hom := eq_of_hom }

variable (C)

/-- The strict pseudofunctor identifying `LooseBicat (CommSqDouble C)` with `LocallyDiscrete C`. -/
@[expose]
def toLocallyDiscrete :
    StrictPseudofunctor (LooseBicat (CommSqDouble C)) (LocallyDiscrete C) :=
  StrictPseudofunctor.mk'' {
    obj a := ⟨a.obj.obj⟩
    map f := f.toLoc
    map₂ α := eqToHom (Discrete.ext (eq_of_hom α))
    map₂_id _ := Subsingleton.elim _ _
    map₂_comp _ _ := Subsingleton.elim _ _
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left _ _ _ _ := Subsingleton.elim _ _
    map₂_whisker_right _ _ := Subsingleton.elim _ _ }

/-- The inverse strict pseudofunctor identifying `LocallyDiscrete C` with
`LooseBicat (CommSqDouble C)`. -/
@[expose]
noncomputable def ofLocallyDiscrete :
    StrictPseudofunctor (LocallyDiscrete C) (LooseBicat (CommSqDouble C)) :=
  StrictPseudofunctor.mk'' {
    obj a := ⟨⟨a.as⟩⟩
    map f := f.as
    map₂ α := (StrictDoubleCategory.commutativeSquares.cellEquiv _ _ _ _).symm
      ⟨by simp [Discrete.eq_of_hom α]⟩
    map₂_id _ := Subsingleton.elim _ _
    map₂_comp _ _ := Subsingleton.elim _ _
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left _ _ _ _ := Subsingleton.elim _ _
    map₂_whisker_right _ _ := Subsingleton.elim _ _ }

@[simp]
theorem toLocallyDiscrete_obj (a : LooseBicat (CommSqDouble C)) :
    (toLocallyDiscrete C).obj a = ⟨a.obj.obj⟩ :=
  (rfl)

@[simp]
theorem toLocallyDiscrete_map {a b : LooseBicat (CommSqDouble C)} (f : a ⟶ b) :
    (toLocallyDiscrete C).map f = f.toLoc :=
  (rfl)

/-- On cells the comparison sends the commutative square to its equality of loose edges. -/
@[simp]
theorem toLocallyDiscrete_map₂ {a b : LooseBicat (CommSqDouble C)}
    {m n : a ⟶ b} (α : m ⟶ n) :
    (toLocallyDiscrete C).map₂ α = eqToHom (Discrete.ext (eq_of_hom α)) :=
  rfl

@[simp]
theorem ofLocallyDiscrete_obj (a : LocallyDiscrete C) :
    (ofLocallyDiscrete C).obj a = ⟨⟨a.as⟩⟩ :=
  (rfl)

@[simp]
theorem ofLocallyDiscrete_map {a b : LocallyDiscrete C} (f : a ⟶ b) :
    (ofLocallyDiscrete C).map f = f.as :=
  (rfl)

/-- On cells the inverse comparison recovers the commutative square from its edge equality. -/
@[simp]
theorem ofLocallyDiscrete_map₂ {a b : LocallyDiscrete C} {m n : a ⟶ b} (α : m ⟶ n) :
    (ofLocallyDiscrete C).map₂ α =
      (StrictDoubleCategory.commutativeSquares.cellEquiv m.as n.as (𝟙 a.as) (𝟙 b.as)).symm
        ⟨by simp [Discrete.eq_of_hom α]⟩ :=
  (rfl)

/-- The strict pseudofunctors to and from `LocallyDiscrete C` compose to the identity
on the loose bicategory of commutative squares. -/
@[simp]
theorem toLocallyDiscrete_comp_ofLocallyDiscrete :
    (toLocallyDiscrete C).comp (ofLocallyDiscrete C) = StrictPseudofunctor.id _ :=
  -- After the projection equations, the cell equality follows from uniqueness of square cells.
  StrictPseudofunctor.hext (fun _ ↦ rfl) (fun _ ↦ .rfl) (fun _ ↦ by
    simp only [StrictPseudofunctor.comp_map₂, StrictPseudofunctor.id_map₂]
    exact heq_of_eq (Subsingleton.elim _ _))

/-- The strict pseudofunctors from and to `LocallyDiscrete C` compose to its identity. -/
@[simp]
theorem ofLocallyDiscrete_comp_toLocallyDiscrete :
    (ofLocallyDiscrete C).comp (toLocallyDiscrete C) = StrictPseudofunctor.id _ :=
  -- After the projection equations, the cell equality follows from uniqueness of square cells.
  StrictPseudofunctor.hext (fun _ ↦ rfl) (fun _ ↦ .rfl) (fun _ ↦ by
    simp only [StrictPseudofunctor.comp_map₂, StrictPseudofunctor.id_map₂]
    exact heq_of_eq (Subsingleton.elim _ _))

end CommSqDouble

end TauCeti
