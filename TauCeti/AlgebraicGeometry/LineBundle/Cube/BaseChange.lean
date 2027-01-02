/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Monoid
public import TauCeti.AlgebraicGeometry.LineBundle.Cube.Basic

/-!
# The cube class under base change with the base as the first factor

For a monoid scheme `G` over `S` and a morphism `g : S' ⟶ S`, a line-bundle class on `G` with
trivial cube class pulls back to a class with trivial cube class on `S' ×_S G`, with the monoid
structure `TauCeti.GroupScheme.baseChangeMonObj`. This is
`LineBundleClass.cubeClass_pullback_fst_eq_one`, the statement for the base change
`(Over.pullback g).obj G` with the factors in the other order, transported along the pullback
symmetry, which is an isomorphism of monoid schemes.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonObj
open TauCeti.GroupScheme
open scoped CategoryTheory.Obj

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

attribute [local instance] baseChangeMonObj

variable {S S' : Scheme.{u}} {G : Over S} [MonObj G]

/-- A trivial cube class stays trivial under pullback along the projection `S' ×_S G ⟶ G` of the
base change of `G` along `g : S' ⟶ S`. -/
-- Rewrite before simp unfolds the underlying schemes of the base change.
@[simp↓]
theorem cubeClass_pullback_snd_eq_one (g : S' ⟶ S) {c : LineBundleClass G.left}
    (hc : cubeClass c = 1) :
    cubeClass (G := Over.mk (pullback.fst g G.hom)) (pullback (pullback.snd g G.hom) c) = 1 := by
  have h := cubeClass_pullback_eq_one
    (Over.isoMk (pullbackSymmetry g G.hom) (pullbackSymmetry_hom_comp_snd g G.hom) :
      Over.mk (pullback.fst g G.hom) ≅ (Over.pullback g).obj G).hom
    (cubeClass_pullback_fst_eq_one g hc)
  simpa only [Over.isoMk_hom_left, pullback_comp, pullbackSymmetry_hom_comp_fst] using h

end TauCeti.AlgebraicGeometry.LineBundleClass
