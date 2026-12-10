/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Terminal
public import Mathlib.CategoryTheory.IsoCat

/-!
# The terminal universal property for pseudo double categories

Every pseudo double category admits a unique pseudo double functor to the terminal double
category, and this functor is strict. Between any two such functors there is exactly one
tight transformation. Thus the category of pseudo double functors into the terminal double
category is isomorphic to the discrete singleton category. This is the nullary product
universal property in the strict 2-category of pseudo double categories.

The unbundled constructions allow independent universes for the source and target.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738, §2 and Proposition 6.17.
-/

public section

universe u v w x u' w' x'

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct

namespace StrictPseudoDoubleFunctor

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- The strict double functor to the terminal pseudo double category. -/
def toTerminal : StrictPseudoDoubleFunctor D (Discrete PUnit.{u' + 1}) where
  toFunctor := Functor.star D
  mapLoose _ := PUnit.unit
  mapCell _ := PUnit.unit
  mapCell_id _ := rfl
  mapCell_vcomp _ _ _ _ := rfl
  mapUnit _ := CellIso.refl _
  mapComp _ _ := CellIso.refl _
  mapUnit_naturality _ := rfl
  mapComp_naturality _ _ := rfl
  mapComp_assoc _ _ _ := rfl
  mapUnit_left _ := rfl
  mapUnit_right _ := rfl
  mapLoose_id _ := rfl
  mapLoose_comp _ _ := rfl
  mapUnit_eq_eqToIso _ := (GlobularIso.eqToIso_rfl _).symm
  mapComp_eq_eqToIso _ _ := (GlobularIso.eqToIso_rfl _).symm

@[simp]
theorem toTerminal_toFunctor :
    (toTerminal.{u, v, w, x, u', w', x'} D).toFunctor = Functor.star D := (rfl)

@[simp]
theorem toTerminal_mapLoose {a b : D} (m : Loose a b) :
    (toTerminal.{u, v, w, x, u', w', x'} D).mapLoose m = PUnit.unit := (rfl)

@[simp]
theorem toTerminal_mapCell {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    (toTerminal.{u, v, w, x, u', w', x'} D).mapCell α = PUnit.unit := (rfl)

end StrictPseudoDoubleFunctor

namespace PseudoDoubleFunctor

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Pseudo double functors into the terminal double category are equal. -/
instance subsingletonToTerminal :
    Subsingleton (PseudoDoubleFunctor.{u, v, w, x, u', u', w', x'}
      D (Discrete PUnit.{u' + 1})) where
  allEq F G := by
    apply ext_toLax
    refine LaxDoubleFunctor.hext ?_ (fun _ ↦ heq_of_eq (Subsingleton.elim _ _))
      (fun _ _ ↦ heq_of_eq (Subsingleton.elim _ _))
    exact PrelaxDoubleFunctor.hext (Functor.punit_ext' _ _)
      (fun _ ↦ heq_of_eq (Subsingleton.elim _ _))
      (fun _ ↦ heq_of_eq (Subsingleton.elim _ _))

/-- The canonical pseudo double functor to the terminal double category is the strict one. -/
instance uniqueToTerminal :
    Unique (PseudoDoubleFunctor.{u, v, w, x, u', u', w', x'}
      D (Discrete PUnit.{u' + 1})) :=
  uniqueOfSubsingleton
    (StrictPseudoDoubleFunctor.toTerminal.{u, v, w, x, u', w', x'} D).toPseudoDoubleFunctor

/-- There is exactly one tight transformation between pseudo double functors to the terminal
double category. -/
instance uniqueToTerminalHom
    (F G : PseudoDoubleFunctor.{u, v, w, x, u', u', w', x'}
      D (Discrete PUnit.{u' + 1})) : Unique (F ⟶ G) where
  default :=
    { app _ := eqToHom (Subsingleton.elim _ _)
      naturality := by intros; exact Subsingleton.elim _ _
      appLoose _ := PUnit.unit
      naturality_cell _ := rfl
      mapUnit_compat _ := rfl
      mapComp_compat _ _ := rfl }
  uniq _ := LaxTightTrans.ext (fun _ ↦ Subsingleton.elim _ _)
    (fun _ ↦ Subsingleton.elim _ _)

/-- The hom-category into the terminal double category is isomorphic to a singleton category. -/
def terminalHomIso :
    IsoCat (PseudoDoubleFunctor.{u, v, w, x, u', u', w', x'}
      D (Discrete PUnit.{u' + 1})) (Discrete PUnit.{u' + 1}) where
  functor := Functor.star _
  inverse := Functor.fromPUnit
    (StrictPseudoDoubleFunctor.toTerminal.{u, v, w, x, u', w', x'} D).toPseudoDoubleFunctor
  unit_eq := Functor.ext (fun _ ↦ Subsingleton.elim _ _)
    (fun _ _ _ ↦ Subsingleton.elim _ _)
  counit_eq := Functor.punit_ext' _ _

@[simp]
theorem terminalHomIso_functor :
    (terminalHomIso.{u, v, w, x, u', w', x'} D).functor = Functor.star _ := (rfl)

@[simp]
theorem terminalHomIso_inverse :
    (terminalHomIso.{u, v, w, x, u', w', x'} D).inverse = Functor.fromPUnit
      (StrictPseudoDoubleFunctor.toTerminal.{u, v, w, x, u', w', x'} D).toPseudoDoubleFunctor :=
  (rfl)

end PseudoDoubleFunctor

namespace StrictPseudoDoubleFunctor

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- There is exactly one strict double functor to the terminal double category. -/
instance uniqueToTerminal :
    Unique (StrictPseudoDoubleFunctor.{u, v, w, x, u', u', w', x'}
      D (Discrete PUnit.{u' + 1})) where
  default := toTerminal D
  uniq _ := ext_toPseudo (Subsingleton.elim _ _)

variable {D} {E : Type*} [Category* E] [PseudoDoubleCategory E]

@[simp]
theorem comp_toTerminal (F : StrictPseudoDoubleFunctor D E) :
    F.comp (toTerminal.{_, _, _, _, u', w', x'} E) = toTerminal D :=
  Subsingleton.elim _ _

@[simp]
theorem toTerminal_self :
    toTerminal.{u', u', w', x', u', w', x'} (Discrete PUnit.{u' + 1}) =
      id (Discrete PUnit.{u' + 1}) :=
  Subsingleton.elim _ _

end StrictPseudoDoubleFunctor

namespace DblCat

/-- The terminal pseudo double category, bundled with arbitrary loose-arrow and cell universes. -/
-- Exposed to recover the tight and pseudo double category instances from the bundled object.
@[expose, implicit_reducible]
def terminal : DblCat.{u, u, w, x} := of (Discrete PUnit.{u + 1})

/-- The terminal universal property, including tight transformations, as an isomorphism of
hom-categories in `DblCat`. -/
def terminalHomIso (D : DblCat.{u, u, w, x}) :
    IsoCat (D ⟶ terminal.{u, w, x}) (Discrete PUnit.{u + 1}) :=
  PseudoDoubleFunctor.terminalHomIso D

@[simp]
theorem terminalHomIso_functor (D : DblCat.{u, u, w, x}) :
    (terminalHomIso D).functor = Functor.star _ := (rfl)

@[simp]
theorem terminalHomIso_inverse (D : DblCat.{u, u, w, x}) :
    (terminalHomIso D).inverse = Functor.fromPUnit
      (StrictPseudoDoubleFunctor.toTerminal D).toPseudoDoubleFunctor := (rfl)

end DblCat

end TauCeti
