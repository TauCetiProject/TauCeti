/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic

/-!
# Base change of exterior powers of relative differentials

For any cartesian square of schemes `X' ⟶ X` over `Y' ⟶ Y`, the pullback of the `q`-th exterior
power `⋀^q Ω_{X/Y}` is canonically isomorphic to `⋀^q Ω_{X'/Y'}`:
`g'^* (⋀^q Ω_{X/Y}) ≅ ⋀^q Ω_{X'/Y'}`. No flatness or finiteness assumption is needed, and the base
schemes `Y`, `Y'` are arbitrary (not required to be affine). In particular, for the Frobenius twist
square `X^{(p)} = X ×_S S` along `F_{abs, S} : S ⟶ S`, this gives the canonical isomorphism
`σ_{X/S}^* (⋀^q Ω_{X/S}) ≅ ⋀^q Ω_{X^{(p)}/S}` ([Kat72, (2.0.1)]).

## Main definitions

* `CategoryTheory.IsPullback.exteriorPowerRelativeDifferentialsBaseChangeIso`: the base-change
  isomorphism `g'^* (⋀^q Ω_{X/Y}) ≅ ⋀^q Ω_{X'/Y'}`.

## Main results

* `CategoryTheory.IsPullback.exteriorPowerRelativeDifferentialsBaseChangeIso_hom`: formula for the
  forward map.
* `CategoryTheory.IsPullback.exteriorPowerRelativeDifferentialsBaseChangeIso_inv_comp`: inverse
  characterization via `relativeDifferentialsBaseChangeIso`.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

namespace CategoryTheory.IsPullback

universe u

noncomputable section

variable {X Y X' Y' : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

/-- **Exterior powers of relative differentials commute with arbitrary base change.** For any
cartesian square `H : IsPullback g' f' f g` of schemes, the pullback of `⋀^q Ω_{X/Y}` along `g'`
is canonically isomorphic to `⋀^q Ω_{X'/Y'}`. -/
def exteriorPowerRelativeDifferentialsBaseChangeIso (H : IsPullback g' f' f g) (q : ℕ) :
    (Modules.pullback g').obj ((Modules.exteriorPower q).obj f.relativeDifferentials)
      ≅ (Modules.exteriorPower q).obj f'.relativeDifferentials :=
  f.relativeDifferentials.pullbackExteriorPowerIso g' q ≪≫
    (Modules.exteriorPower q).mapIso H.relativeDifferentialsBaseChangeIso

/-- The forward map of `exteriorPowerRelativeDifferentialsBaseChangeIso` is the exterior-power
pullback comparison followed by `⋀^q` of `relativeDifferentialsPullbackHom`. -/
@[simp]
lemma exteriorPowerRelativeDifferentialsBaseChangeIso_hom (H : IsPullback g' f' f g) (q : ℕ) :
    (H.exteriorPowerRelativeDifferentialsBaseChangeIso q).hom =
      (Modules.pullbackExteriorPowerComparison g' q).app f.relativeDifferentials ≫
        (Modules.exteriorPower q).map H.toCommSq.relativeDifferentialsPullbackHom := by
  simp [exteriorPowerRelativeDifferentialsBaseChangeIso]

/-- Composing the inverse of `exteriorPowerRelativeDifferentialsBaseChangeIso` with the exterior
power pullback comparison yields `⋀^q` of `H.relativeDifferentialsBaseChangeIso.inv`. -/
@[reassoc (attr := simp)]
lemma exteriorPowerRelativeDifferentialsBaseChangeIso_inv_comp (H : IsPullback g' f' f g)
    (q : ℕ) :
    (H.exteriorPowerRelativeDifferentialsBaseChangeIso q).inv ≫
        (Modules.pullbackExteriorPowerComparison g' q).app f.relativeDifferentials =
      (Modules.exteriorPower q).map H.relativeDifferentialsBaseChangeIso.inv := by
  simp [exteriorPowerRelativeDifferentialsBaseChangeIso,
    ← Modules.pullbackExteriorPowerIso_hom]

end

end CategoryTheory.IsPullback
