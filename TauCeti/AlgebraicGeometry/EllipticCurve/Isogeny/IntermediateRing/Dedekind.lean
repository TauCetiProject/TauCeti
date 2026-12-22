/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
-- Proof-only: module-finiteness and normality of the intermediate ring.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Finite
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.IntegrallyClosed

/-!
# The intermediate ring is a Dedekind domain

For an isogeny `φ : Isogeny W₁ W₂`, the intermediate ring — the integral closure of
`W₂.CoordinateRing` in `W₁.FunctionField` — is a Dedekind domain. Nothing is assumed about the
function-field extension beyond what the isogeny already gives, so **inseparable isogenies are
covered, Frobenius included**; and nothing is assumed about the target, whose coordinate ring need
not be normal.

This is what the relative ideal norm asks of the *middle* ring: `ClassGroup.relNorm`, and through
it `ClassGroup.extendedRelNormHom`, is stated over a module-finite extension of Dedekind domains,
so `Isogeny.pushClass` needs `φ.intermediateRing` to be Dedekind and not merely normal.

## Main results

* `TauCeti.Isogeny.isDedekindDomain_intermediateRing`: `φ.intermediateRing` is a Dedekind domain.

## Design

Being *Dedekind* is a conjunction — integrally closed, Noetherian, dimension at most one. The first
part is `Isogeny.isIntegrallyClosed_intermediateRing`, which is formal: integrality is transitive.
The other two come from `F[X]`: `W₂.CoordinateRing` is finite over it, and
`Isogeny.moduleFinite_intermediateRing`, the separability-free finite-normalization theorem, makes
the intermediate ring finite over `W₂.CoordinateRing`.

The conclusion does not mention the algebra structures and the tower that name the extension
`W₂.FunctionField ≤ W₁.FunctionField`, so they are built from `φ` inside the proof rather than asked
of the caller.

## Provenance

D. Angdinata's isogeny development carries the `IntermediateRing` with `intermediateRingFinite`
and `intermediateRingIsIntegrallyClosed`, on the way to `pushClass` and `toPointHom`; the Dedekind
property is what those two facts are combined for. That development's hypotheses are minimal —
neither fact needs separability — and dropping separability here keeps the Dedekind property in
line with them.

AINTLIB proves the same statement about the same object as
`NormConormIntegralClosure.instDedekindB` (`github.com/CBirkbeck/AINTLIB`, Apache-2.0,
`HasseWeil/Curves/NormConormIntegralClosure.lean`, by Chris Birkbeck), for
`B := integralClosure C₂.CoordinateRing C₁.FunctionField`, but only in the separable case and by the
trace-pairing route of Mathlib's `IsIntegralClosure.isDedekindDomain`, which is not used here.
-/

public section

open Polynomial

namespace TauCeti

namespace Isogeny

variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}

/-- **The intermediate ring is a Dedekind domain.** It is integrally closed, and it is finite over
`W₂.CoordinateRing`, hence over `F[X]`, so it is Noetherian of dimension at most one.

No separability of the function-field extension is assumed, so this covers inseparable isogenies,
Frobenius included, exactly as `Isogeny.isIntegrallyClosed_intermediateRing` does. The coordinate
ring of the target need not be integrally closed. -/
theorem isDedekindDomain_intermediateRing (φ : Isogeny W₁ W₂) :
    IsDedekindDomain φ.intermediateRing := by
  -- the algebra structures and their towers are the canonical ones built from `φ`
  let _ : Algebra W₂.CoordinateRing W₁.FunctionField := φ.pullback.toRingHom.toAlgebra
  let _ : Algebra W₂.FunctionField W₁.FunctionField := φ.fieldPullback.toRingHom.toAlgebra
  have h (x) : algebraMap W₂.CoordinateRing W₁.FunctionField x = φ.pullback x := rfl
  have := φ.isScalarTower_coordinateRing_of_algebraMap_eq_pullback h
  let _ : Algebra W₂.CoordinateRing φ.intermediateRing := φ.pullbackToIntermediateRing.toAlgebra
  have := φ.isScalarTower_intermediateRing rfl h
  have := φ.isIntegrallyClosed_intermediateRing
  have : Module.Finite W₂.CoordinateRing φ.intermediateRing := φ.moduleFinite_intermediateRing h
  -- dimension at most one passes from `F[X]` to the target coordinate ring and then up
  have : Algebra.IsIntegral F[X] W₂.CoordinateRing := .of_finite _ _
  have : Ring.DimensionLEOne W₂.CoordinateRing := .of_isIntegral F[X] _
  have : Algebra.IsIntegral W₂.CoordinateRing φ.intermediateRing := .of_finite _ _
  exact { __ := IsNoetherianRing.of_finite W₂.CoordinateRing φ.intermediateRing
          __ := Ring.DimensionLEOne.of_isIntegral W₂.CoordinateRing φ.intermediateRing }

end Isogeny

end TauCeti
