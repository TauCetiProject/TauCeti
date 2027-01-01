/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
public import TauCeti.CategoryTheory.Preadditive.Endomorphism

/-!
# Base change of endomorphisms of commutative group schemes

A commutative group scheme `G` over `S` is a commutative group object of `Over S`, and an action
of a ring `O` on it is a ring homomorphism `ρ : O →+* End (CommGrp.mk G)`. Base change along
`s : T ⟶ S` is a ring homomorphism of endomorphism rings, so `ρ` induces the action
`(endBaseChange s G).comp ρ` on `(Over.pullback s).obj G`.

For an abelian scheme `A` this is `endBaseChange s A.toOver`, whose target is the endomorphism ring
of `A.baseChange s` by definition.

## Main definitions

* `TauCeti.GroupScheme.endBaseChange`: base change as a ring homomorphism of endomorphism rings
  of commutative group schemes.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.Obj

universe u

namespace TauCeti.GroupScheme

variable {S T : Scheme.{u}} (s : T ⟶ S) {G : Over S} [GrpObj G] [IsCommMonObj G]

variable (G) in
/-- Base change along `s : T ⟶ S` as a ring homomorphism from the endomorphism ring of a
commutative group scheme `G` over `S` to that of `(Over.pullback s).obj G`: the ring homomorphism
`Functor.mapEndRingHom` of `(Over.pullback s).mapCommGrp`, whose target
`End ((Over.pullback s).mapCommGrp.obj (CommGrp.mk G))` is `End (CommGrp.mk ((Over.pullback s).obj
G))` by definition. Stating the target in the second form fixes the group structure on
`(Over.pullback s).obj G` to the one found by instance search, which `IsLieChart` uses. -/
noncomputable def endBaseChange :
    End (CommGrp.mk G) →+* End (CommGrp.mk ((Over.pullback s).obj G)) :=
  (Over.pullback s).mapCommGrp.mapEndRingHom (CommGrp.mk G)

/-- The base change of an endomorphism `e` of `G`, as a morphism of commutative group objects, is
the image of `e` under the pullback functor. -/
theorem endBaseChange_apply_asHom (e : End (CommGrp.mk G)) :
    (endBaseChange s G e).asHom = (Over.pullback s).mapCommGrp.map e.asHom :=
  Functor.mapEndRingHom_apply_asHom (Over.pullback s).mapCommGrp _ e

/-- The base change of an endomorphism `e` of `G` is the pullback of its underlying morphism. -/
@[simp]
theorem endBaseChange_apply_asHom_hom_hom_hom (e : End (CommGrp.mk G)) :
    (endBaseChange s G e).asHom.hom.hom.hom = (Over.pullback s).map e.asHom.hom.hom.hom :=
  -- `mapCommGrp` applies the functor to the underlying morphism of a homomorphism
  congrArg (fun h ↦ h.hom.hom.hom) (endBaseChange_apply_asHom s e)

end TauCeti.GroupScheme
