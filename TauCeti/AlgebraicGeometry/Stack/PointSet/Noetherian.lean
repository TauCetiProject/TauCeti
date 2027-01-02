/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.NoetherianSpace
public import TauCeti.AlgebraicGeometry.Stack.PointSet.Compact
public import TauCeti.AlgebraicGeometry.Stack.SmoothLocalProperty

/-!
# Stacks with a Noetherian space of points

The space of points `|X|` of a stack `X` is a Noetherian space if `X` has a smooth atlas by a scheme
whose underlying space is Noetherian, because it is a continuous image of the atlas. In particular
`|X|` is Noetherian if `X` is locally Noetherian and `|X|` is quasi-compact, for instance if `X` has
an atlas by an affine scheme of finite type over a field. It then has finitely many irreducible
components.

## Main results

* `TauCeti.AlgebraicGeometry.SmoothAtlas.noetherianSpace_pointSet`: stacks with an atlas by a
  scheme with Noetherian underlying space.
* `TauCeti.AlgebraicGeometry.IsLocallyNoetherianStack.noetherianSpace_pointSet_iff`: the space of
  points of a locally Noetherian stack is Noetherian exactly when it is quasi-compact.
* `TauCeti.AlgebraicGeometry.noetherianSpace_pointSet_ofScheme_iff`: agreement with schemes.
* `TauCeti.AlgebraicGeometry.noetherianSpace_pointSet_iff_of_isEquivalence`: invariance under
  equivalence.
-/

public section

open CategoryTheory Bicategory TopologicalSpace
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack SchPseudofunctor
open StackInGroupoids (ofScheme)

universe u

variable {X Y : SchPseudofunctor.{u}} {U : Scheme.{u}}

/-- Equivalent stacks have Noetherian spaces of points simultaneously. -/
theorem noetherianSpace_pointSet_iff_of_isEquivalence (κ : X ⟶ Y)
    [∀ S, (κ.app S).toFunctor.IsEquivalence] :
    NoetherianSpace X.pointSet ↔ NoetherianSpace Y.pointSet :=
  noetherianSpace_iff_of_homeomorph (pointSetHomeomorphOfIsEquivalence κ)

/-- The target of a morphism of stacks which is surjective on points has a Noetherian space of
points if the source does. -/
theorem noetherianSpace_pointSet_of_surjective [NoetherianSpace X.pointSet] {f : X ⟶ Y}
    (hf : Function.Surjective (pointSetMap f)) : NoetherianSpace Y.pointSet :=
  noetherianSpace_of_surjective _ (continuous_pointSetMap f) hf

/-- The space of points of the stack of a scheme is Noetherian exactly when the space of the scheme
is. -/
@[simp]
theorem noetherianSpace_pointSet_ofScheme_iff :
    NoetherianSpace (ofScheme U).toSchPseudofunctor.pointSet ↔ NoetherianSpace U :=
  noetherianSpace_iff_of_homeomorph (schemeHomeomorphPointSet U).symm

/-- **Noetherian atlases.** A stack with a smooth atlas by a scheme whose underlying space is
Noetherian, for instance by a Noetherian scheme, has a Noetherian space of points. -/
theorem SmoothAtlas.noetherianSpace_pointSet [NoetherianSpace U]
    {a : (ofScheme U).toSchPseudofunctor ⟶ X} (ha : SmoothAtlas a) : NoetherianSpace X.pointSet :=
  noetherianSpace_of_surjective _ (continuous_pointSetOfHom a) ha.pointSetOfHom_surjective

/-- The space of points of a locally Noetherian stack is Noetherian exactly when it is
quasi-compact. -/
theorem IsLocallyNoetherianStack.noetherianSpace_pointSet_iff (hX : IsLocallyNoetherianStack X) :
    NoetherianSpace X.pointSet ↔ CompactSpace X.pointSet := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  obtain ⟨U, a, ha, -⟩ := hasSmoothLocalProperty_iff.1 hX
  obtain ⟨W, hW, _⟩ := ha.exists_compactSpace
  have : IsLocallyNoetherian W := hX.prop_of_smoothSpace (V := W) hW.smoothSpace
  have : IsNoetherian W := { }
  exact hW.noetherianSpace_pointSet

end TauCeti.AlgebraicGeometry
