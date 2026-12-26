/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Contraction.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal

import TauCeti.AlgebraicGeometry.Morphisms.Modification.IsoLocus
import TauCeti.AlgebraicGeometry.Normalization.Proper

/-!
# Modifications of normal integral schemes are contractions

Let `Y` be a normal integral scheme and `f : X ⟶ Y` a modification, a proper morphism which is an
isomorphism over a dense open of `Y` with dense preimage, from a reduced scheme `X`. Then
`𝒪_Y ≅ f_* 𝒪_X`: the map `Γ(Y, U) → Γ(X, f ⁻¹ U)` is bijective for every open `U` of `Y`, so `f`
is a contraction (`TauCeti.AlgebraicGeometry.IsModification.isContraction`). This is the form of
Zariski's main theorem used in the resolution of singularities of surfaces: modifications with
reduced source do not change the functions on a normal integral scheme, whose structure sheaf is
the direct image of theirs.

The morphism `f` factors as `X ⟶ Y'` followed by `Y' ⟶ Y`, through the relative normalization
`Y'` of `Y` in `X`. The first map is a contraction because `f` is proper
(`AlgebraicGeometry.Scheme.Hom.isContraction_toNormalization`), and the second is an isomorphism
because `Y` is normal and `f` is a modification with reduced source
(`AlgebraicGeometry.Scheme.Hom.isIso_fromNormalization_of_isModification`).

Reducedness of the source cannot be dropped: over `Y = Spec k[t]`, the finite morphism from
`Spec k[t, e] ⧸ (e², t e)` is an isomorphism over `D(t)`, whose preimage is dense, but `e` is a
global function of the source that does not come from `Y`.

## Main results

* `TauCeti.AlgebraicGeometry.IsModification.isContraction`: a modification with reduced source of
  a normal integral scheme is a contraction.

## References

* [Stacks Project, Lemma 29.54.8](https://stacks.math.columbia.edu/tag/0AB1), the case of a finite
  modification.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, proof of Corollary III.11.4.
-/

public section

open CategoryTheory MorphismProperty AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.IsModification

universe u

variable {X Y : Scheme.{u}}

/-- **A modification with reduced source of a normal integral scheme is a contraction** (Zariski's
main theorem). If `Y` is a normal integral scheme, `X` is reduced and `f : X ⟶ Y` is a
modification, then the map `Γ(Y, U) → Γ(X, f ⁻¹ U)` is an isomorphism for every open `U` of `Y`,
so `𝒪_Y ≅ f_* 𝒪_X`. -/
theorem isContraction [IsReduced X] [IsIntegral Y] [IsNormalScheme Y] (f : X ⟶ Y)
    [IsModification f] : IsContraction f := by
  have := f.isIso_fromNormalization_of_isModification
  rw [← f.toNormalization_fromNormalization]
  infer_instance

end TauCeti.AlgebraicGeometry.IsModification
