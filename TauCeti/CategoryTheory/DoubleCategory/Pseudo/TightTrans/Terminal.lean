/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Terminal
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Pseudo
public import Mathlib.CategoryTheory.IsoCat

/-!
# Tight transformations into the terminal pseudo double category

Between any two pseudo double functors into the terminal pseudo double category `Discrete PUnit`,
there is a unique tight transformation (`PseudoDoubleFunctor.uniqueToTerminalHom`). Thus the
category of pseudo double functors into `Discrete PUnit` is isomorphic to the discrete singleton
category (`PseudoDoubleFunctor.terminalHomIso`), with independent universes for source and target.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738, §2 and Proposition 6.17.
-/

public section

universe u v w x u' w' x'

namespace TauCeti

open CategoryTheory

namespace PseudoDoubleFunctor

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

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

end TauCeti
