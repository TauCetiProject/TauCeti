/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.Irreducible
public import TauCeti.AlgebraicGeometry.Morphisms.Integral.Normal
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Restrict

import TauCeti.AlgebraicGeometry.Morphisms.Modification.Contraction

/-!
# Finite modifications with reduced source of normal integral schemes are isomorphisms

A normal integral scheme admits no nontrivial finite modification with reduced source (Stacks,
Lemma 29.54.8 (0AB1)). Indeed, every modification `f : X ⟶ Y` with reduced source of a normal
integral scheme is a contraction, `𝒪_Y ≅ f_* 𝒪_X`
(`TauCeti.AlgebraicGeometry.IsModification.isContraction`), and an affine contraction is an
isomorphism (`TauCeti.AlgebraicGeometry.isContraction_iff_isIso`).

Reducedness of the source cannot be dropped: over `Y = Spec k[t]`, the finite morphism from
`Spec k[t, e] ⧸ (e², t e)` is an isomorphism over `D(t)`, whose preimage is dense, but it is not an
isomorphism.

## Main results

* `TauCeti.AlgebraicGeometry.IsModification.isIso_of_isFinite`: a finite modification with reduced
  source of a normal integral scheme is an isomorphism.

## References

* [Stacks Project, Lemma 29.54.8](https://stacks.math.columbia.edu/tag/0AB1).
-/

public section

open CategoryTheory MorphismProperty AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.IsModification

universe u

variable {X Y : Scheme.{u}}

/-- **A finite modification with reduced source of a normal integral scheme is an isomorphism.**
If `Y` is a normal integral scheme, `X` is reduced and `f : X ⟶ Y` is a finite modification, then
`f` is an isomorphism. Stacks, Lemma 29.54.8 (0AB1), where `X` is assumed integral. -/
@[stacks 0AB1]
theorem isIso_of_isFinite [IsReduced X] [IsIntegral Y] [IsNormalScheme Y] (f : X ⟶ Y)
    [IsModification f] [IsFinite f] : IsIso f :=
  (isContraction_iff_isIso f).mp (isContraction f)

end TauCeti.AlgebraicGeometry.IsModification
