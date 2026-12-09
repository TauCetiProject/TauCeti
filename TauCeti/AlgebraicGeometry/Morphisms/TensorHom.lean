/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Tensor products of morphisms of schemes over a base

For morphisms `a` and `b` of schemes over `S`, the underlying morphism of `a ⊗ₘ b` is the induced
morphism of fibre products over `S`. It is flat, surjective or locally of finite presentation when
the underlying morphisms of `a` and `b` are, because each of these properties is stable under base
change and composition (`CategoryTheory.MorphismProperty.tensorHom_left`). These are instances, so
instance search finds them for iterated tensor powers such as `(p ⊗ₘ p) ⊗ₘ p` of an fppf cover.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {S : Scheme.{u}} {X Y U V : Over S} (a : X ⟶ Y) (b : U ⟶ V)

/-- The tensor product of morphisms over `S` with flat underlying morphisms has flat underlying
morphism. -/
instance flat_tensorHom_left [Flat a.left] [Flat b.left] : Flat (a ⊗ₘ b).left :=
  MorphismProperty.tensorHom_left _ inferInstance inferInstance

/-- The tensor product of morphisms over `S` with surjective underlying morphisms has surjective
underlying morphism. -/
instance surjective_tensorHom_left [Surjective a.left] [Surjective b.left] :
    Surjective (a ⊗ₘ b).left :=
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  MorphismProperty.tensorHom_left _ inferInstance inferInstance

/-- The tensor product of morphisms over `S` whose underlying morphisms are locally of finite
presentation has underlying morphism locally of finite presentation. -/
instance locallyOfFinitePresentation_tensorHom_left [LocallyOfFinitePresentation a.left]
    [LocallyOfFinitePresentation b.left] : LocallyOfFinitePresentation (a ⊗ₘ b).left :=
  MorphismProperty.tensorHom_left _ inferInstance inferInstance

end TauCeti.AlgebraicGeometry
