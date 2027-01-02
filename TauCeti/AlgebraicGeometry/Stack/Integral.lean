/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.PointSet.Topology
public import TauCeti.AlgebraicGeometry.Stack.SmoothLocalProperty

/-!
# Integral stacks

A stack `X` is *integral* if it is reduced and its space of points `|X|` is irreducible, so in
particular nonempty. Being reduced includes the existence of a smooth atlas, so this is the usual
notion for algebraic stacks.

An atlas of an integral stack need not be integral, or even connected: integrality is not a
smooth-local property. In the other direction a stack with an integral atlas is integral.

## Main definitions

* `TauCeti.AlgebraicGeometry.IsIntegralStack X`: the stack `X` is integral.

## Main results

* `TauCeti.AlgebraicGeometry.isIntegralStack_ofScheme_iff`: agreement with integral schemes.
* `TauCeti.AlgebraicGeometry.isIntegralStack_iff_of_isEquivalence`: invariance under equivalence.
* `TauCeti.AlgebraicGeometry.SmoothAtlas.isIntegralStack`: stacks with an integral atlas.
-/

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack SchPseudofunctor
open StackInGroupoids (ofScheme)

universe u

/-- A stack is *integral* if it is reduced and its space of points is irreducible. -/
structure IsIntegralStack (X : SchPseudofunctor.{u}) : Prop where
  /-- An integral stack is reduced. -/
  isReducedStack : IsReducedStack X
  /-- The space of points of an integral stack is irreducible. -/
  irreducibleSpace : IrreducibleSpace X.pointSet

variable {X Y : SchPseudofunctor.{u}} {U : Scheme.{u}}

/-- A stack is integral exactly when it is reduced with an irreducible space of points. -/
theorem isIntegralStack_iff :
    IsIntegralStack X ↔ IsReducedStack X ∧ IrreducibleSpace X.pointSet :=
  ⟨fun h ↦ ⟨h.isReducedStack, h.irreducibleSpace⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- **Agreement for schemes**: the stack of a scheme is integral exactly when the scheme is. -/
theorem isIntegralStack_ofScheme_iff :
    IsIntegralStack (ofScheme U).toSchPseudofunctor ↔ IsIntegral U := by
  rw [isIntegralStack_iff, isReducedStack_ofScheme_iff,
    ← (schemeHomeomorphPointSet U).irreducibleSpace_iff,
    isIntegral_iff_irreducibleSpace_and_isReduced, and_comm]

/-- Equivalent stacks are integral simultaneously. -/
theorem isIntegralStack_iff_of_isEquivalence (f : X ⟶ Y)
    [∀ S, (f.app S).toFunctor.IsEquivalence] : IsIntegralStack X ↔ IsIntegralStack Y := by
  rw [isIntegralStack_iff, isIntegralStack_iff]
  exact and_congr (hasSmoothLocalProperty_iff_of_isEquivalence f)
    (pointSetHomeomorphOfIsEquivalence f).irreducibleSpace_iff

/-- A stack with a smooth atlas by an integral scheme is integral. -/
theorem SmoothAtlas.isIntegralStack [IsIntegral U] {a : (ofScheme U).toSchPseudofunctor ⟶ X}
    (ha : SmoothAtlas a) : IsIntegralStack X where
  isReducedStack := ha.hasSmoothLocalProperty_iff.2 inferInstance
  irreducibleSpace :=
    ha.pointSetOfHom_surjective.irreducibleSpace (continuous_pointSetOfHom a)

end TauCeti.AlgebraicGeometry
