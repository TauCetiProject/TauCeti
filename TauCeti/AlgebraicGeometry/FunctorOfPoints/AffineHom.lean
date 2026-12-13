/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Monoidal
public import TauCeti.CategoryTheory.MorphismProperty.Representable.Basic

/-!
# Affine morphisms of functors on the algebraic affine site

A morphism `α : G ⟶ F` of presheaves on the algebraic affine site `(CommAlgCat R)ᵒᵖ` is *affine*
(`TauCeti.FunctorOfPoints.IsAffineHom`) if for every point `h_A ⟶ F` the pullback of `α` is
represented by an `R`-algebra, that is, `α` is relatively representable for the Yoneda embedding
(Mathlib's `Functor.relativelyRepresentable`). The definition uses relative representability, not
open or closed subfunctors.

Since `IsAffineHom` is an abbreviation for `yoneda.relativelyRepresentable`, Mathlib's API applies
directly: isomorphisms are affine (`Functor.relativelyRepresentable.of_isIso`), and affine
morphisms are stable under composition (`MorphismProperty.comp_mem`, from the `IsMultiplicative`
instance) and base change (`MorphismProperty.of_isPullback`, from the `IsStableUnderBaseChange`
instance). Every morphism `h_B ⟶ h_A` of representable functors is affine, since algebras have
pushouts (`Functor.relativelyRepresentable.map`). A morphism to `h_A` is affine exactly when its
source is representable (Tau Ceti's general
`Functor.relativelyRepresentable.yoneda_iff_isRepresentable`). In particular, since `h_R` is the
terminal functor (`isTerminalYonedaSelf`), the affine morphisms to the terminal functor are exactly
those from the functors `h_A` of `R`-algebras (`isAffineHom_isTerminal_from_iff`).

## References

* Demazure–Gabriel, *Groupes algébriques*, I, §2, no. 3.
* [Stacks Project, Section 01LQ](https://stacks.math.columbia.edu/tag/01LQ), for the relative
  spectrum in the locally ringed space setting.
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]

/-- A morphism `α : G ⟶ F` of presheaves on the algebraic affine site is *affine* if its pullback
along every point `h_A ⟶ F` is represented by an algebra. -/
abbrev IsAffineHom {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (α : G ⟶ F) : Prop :=
  yoneda.relativelyRepresentable α

variable (R) in
/-- The functor `h_R` of the base ring, represented by the initial `R`-algebra, is terminal. -/
noncomputable def isTerminalYonedaSelf :
    IsTerminal (yoneda.obj (op (CommAlgCat.of R R)) : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) :=
  IsTerminal.isTerminalObj yoneda _ (CommAlgCat.isInitialSelf (R := R)).op

/-- Over the terminal functor `∗`, the affine morphisms are exactly those from representable
functors `h_A`. -/
lemma isAffineHom_isTerminal_from_iff {T : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (hT : IsTerminal T)
    (G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) : IsAffineHom (hT.from G) ↔ G.IsRepresentable :=
  Functor.relativelyRepresentable.isTerminal_from_iff_isRepresentable
    (CommAlgCat.isInitialSelf (R := R)).op hT G

end TauCeti.FunctorOfPoints
