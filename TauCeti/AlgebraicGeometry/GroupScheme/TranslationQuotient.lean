/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Quotient
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.EffectiveEpi.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The group law on an fppf quotient by translations

Let `G` be a commutative group scheme over `S` and `i : H ⟶ G` a morphism of schemes over `S`.
If `p : G ⟶ Q` is flat, surjective and locally of finite presentation, and its kernel pair is the
translation relation along `i`, then the group law of `G` descends to `Q` and `p` is a
homomorphism (`TauCeti.GroupScheme.exists_commGrpObj_of_isKernelPair_translation_of_flat`). This
is `TauCeti.exists_commGrpObj_of_isKernelPair_translation` in `Over S`: the square and the cube of
`p` are again fppf covers, hence effective epimorphisms.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G H Q : Over S} [GrpObj G] [IsCommMonObj G] (i : H ⟶ G) (p : G ⟶ Q)

/-- **The group law descends to an fppf quotient by translations.** If the kernel pair of a flat,
surjective morphism `p : G ⟶ Q` locally of finite presentation is the translation relation along
`i : H ⟶ G`, then `Q` is a commutative group scheme and `p` is a homomorphism. No group structure
on `H` is needed. -/
theorem exists_commGrpObj_of_isKernelPair_translation_of_flat
    (h : IsKernelPair p (fst G H) (translationAlong i))
    [Flat p.left] [Surjective p.left] [LocallyOfFinitePresentation p.left] :
    ∃ (_ : GrpObj Q), IsCommMonObj Q ∧ IsMonHom p := by
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  -- the square and the cube of `p` are fppf covers, hence effective epimorphisms
  have : Flat (p ⊗ₘ p).left := MorphismProperty.tensorHom_left _ inferInstance inferInstance
  have : Surjective (p ⊗ₘ p).left := MorphismProperty.tensorHom_left _ inferInstance inferInstance
  have : LocallyOfFinitePresentation (p ⊗ₘ p).left :=
    MorphismProperty.tensorHom_left _ inferInstance inferInstance
  have : Flat ((p ⊗ₘ p) ⊗ₘ p).left :=
    MorphismProperty.tensorHom_left _ inferInstance inferInstance
  have : Surjective ((p ⊗ₘ p) ⊗ₘ p).left :=
    MorphismProperty.tensorHom_left _ inferInstance inferInstance
  have : LocallyOfFinitePresentation ((p ⊗ₘ p) ⊗ₘ p).left :=
    MorphismProperty.tensorHom_left _ inferInstance inferInstance
  exact exists_commGrpObj_of_isKernelPair_translation i p h

end TauCeti.GroupScheme
