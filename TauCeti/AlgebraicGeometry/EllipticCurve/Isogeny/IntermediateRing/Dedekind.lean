/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
-- Proof-only: the target coordinate ring has dimension at most one.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRing
-- Proof-only: `finiteDimensional_functionField` is used inside the proof, not in the statement.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Degree
-- Proof-only: the separability-free Dedekind route for an integral closure, used in the proof.
import TauCeti.RingTheory.DedekindDomain.IntegralClosure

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

The conclusion comes from `TauCeti.IsIntegralClosure.isDedekindDomain`: the integral closure of a
Noetherian domain of dimension at most one in a finite extension of its fraction field is Dedekind,
by Krull–Akizuki and without separability. The base need not be normal, so all that is used about
the target is that `W₂.CoordinateRing` is finite over `F[X]`, which gives both properties.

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
`B := integralClosure C₂.CoordinateRing C₁.FunctionField`, but only in the separable case and by
the trace-pairing route of Mathlib's `IsIntegralClosure.isDedekindDomain`. What is adapted here is
the reduction to `intermediateRing` as this repository defines it — through the corestricted
pullback and `Isogeny.isIntegralClosure_intermediateRing` — rather than to Mathlib's literal
`integralClosure` subalgebra.
-/

public section

namespace TauCeti

namespace Isogeny

variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}

/-- **The intermediate ring is a Dedekind domain.** It is the integral closure of
`W₂.CoordinateRing`, a Noetherian domain of dimension at most one, in the finite extension
`W₁.FunctionField` of its fraction field.

No separability of the function-field extension is assumed, so this covers inseparable isogenies,
Frobenius included, exactly as `Isogeny.isIntegrallyClosed_intermediateRing` does. The coordinate
ring of the target need not be integrally closed. -/
theorem isDedekindDomain_intermediateRing (φ : Isogeny W₁ W₂) :
    IsDedekindDomain φ.intermediateRing := by
  -- the algebra structures and their towers are the canonical ones built from `φ`
  let _ : Algebra W₂.CoordinateRing W₁.FunctionField := φ.pullback.toRingHom.toAlgebra
  let _ : Algebra W₂.FunctionField W₁.FunctionField := φ.fieldPullback.toRingHom.toAlgebra
  have h (x) : algebraMap W₂.CoordinateRing W₁.FunctionField x = φ.pullback x :=
    DFunLike.congr_fun (RingHom.algebraMap_toAlgebra φ.pullback.toRingHom) x
  have := φ.isScalarTower_coordinateRing_of_algebraMap_eq_pullback h
  let _ := φ.pullbackToIntermediateRing.toAlgebra
  have := φ.isScalarTower_intermediateRing rfl h
  have := φ.isIntegralClosure_intermediateRing h
  have := φ.finiteDimensional_functionField (φ.algebraMap_functionField_eq_fieldPullback h)
  have := W₂.dimensionLEOne_coordinateRing
  exact TauCeti.IsIntegralClosure.isDedekindDomain W₂.CoordinateRing W₂.FunctionField
    W₁.FunctionField φ.intermediateRing

end Isogeny

end TauCeti
