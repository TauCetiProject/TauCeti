/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Affine

/-!
# The module of invariant differentials of a group scheme

Let `f : G ⟶ S` be a group scheme with unit section `e : S ⟶ G`. Its module of invariant
differentials is `ω_{G/S} = e^* Ω_{G/S}`, a module on `S`. The definition uses only the unit
section, so it is made for monoid schemes, and there is no condition on `f` or on `S`.

## Main definitions

* `TauCeti.GroupScheme.invariantDifferentials G`: the module `ω_{G/S} = e^* Ω_{G/S}` on `S`.

## Main results

* `TauCeti.GroupScheme.isZero_invariantDifferentials`: `ω_{G/S}` vanishes if `G` is formally
  unramified over `S`.
* `TauCeti.GroupScheme.invariantDifferentials_congr`: `ω_{G/S}` depends on the monoid structure
  only through its unit section.

The rank of `ω_{G/S}` for smooth `G` is in
`TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Rank`.

## References

* [The Stacks Project, Tag 047I](https://stacks.math.columbia.edu/tag/047I), where `e^* Ω_{G/S}`
  appears in the isomorphism `Ω_{G/S} ≅ f^* e^* Ω_{G/S}`. That isomorphism is not proved here.
-/

public section

open CategoryTheory Limits MonObj AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

noncomputable section

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} (G : Over S) [MonObj G]

/-- The module of **invariant differentials** `ω_{G/S} = e^* Ω_{G/S}` of a group scheme `G` over
`S`, where `e : S ⟶ G` is the unit section. -/
def invariantDifferentials : S.Modules :=
  (Modules.pullback η[G].left).obj G.hom.relativeDifferentials

/-- The module `ω_{G/S}` is the pullback of `Ω_{G/S}` along the unit section. -/
lemma invariantDifferentials_def :
    invariantDifferentials G = (Modules.pullback η[G].left).obj G.hom.relativeDifferentials :=
  (rfl)

/-- The definition of `ω_{G/S}` as an isomorphism `e^* Ω_{G/S} ≅ ω_{G/S}`. -/
def invariantDifferentialsIso :
    (Modules.pullback η[G].left).obj G.hom.relativeDifferentials ≅ invariantDifferentials G :=
  Iso.refl _

/-- The module of invariant differentials depends on the monoid structure only through its unit
section. -/
theorem invariantDifferentials_congr {S : Scheme.{u}} {G : Over S} (h h' : MonObj G)
    (hh : @MonObj.one (Over S) _ _ G h = @MonObj.one (Over S) _ _ G h') :
    @invariantDifferentials S G h = @invariantDifferentials S G h' := by
  rw [@invariantDifferentials_def S G h, @invariantDifferentials_def S G h', hh]

/-- The module of invariant differentials vanishes if the sheaf of relative differentials does. -/
theorem isZero_invariantDifferentials_of_isZero_relativeDifferentials
    (h : IsZero G.hom.relativeDifferentials) :
    IsZero (invariantDifferentials G) :=
  ((Modules.pullback η[G].left).map_isZero h).of_iso (invariantDifferentialsIso G).symm

/-- The module of invariant differentials of a formally unramified group scheme, for example of an
étale one, is zero. -/
theorem isZero_invariantDifferentials [FormallyUnramified G.hom] :
    IsZero (invariantDifferentials G) :=
  isZero_invariantDifferentials_of_isZero_relativeDifferentials G G.hom.isZero_relativeDifferentials

end TauCeti.GroupScheme
