/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.SeparableClosure
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring

/-!
# Geometric endomorphisms of elliptic curves

`WeierstrassCurve.GeometricEnd` is the ring of endomorphisms over the separable closure, using
`TauCeti.Isogeny.Hom` on the base-changed curve. `WeierstrassCurve.GeometricEndIsomorphicTo`
records an abstract ring identification, and
`WeierstrassCurve.geometricEndIsomorphicTo_iff_of_ringEquiv` transports it along an equivalence.
-/

public section

namespace WeierstrassCurve

open TauCeti.Isogeny

variable {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]

/-- **The geometric endomorphism ring** of `W`: the endomorphisms of its base change to the
separable closure `SeparableClosure F`. It contains the endomorphisms defined over `F`, through
base change `TauCeti.Isogeny.Hom.mapRingHom`, and may be strictly larger. -/
abbrev GeometricEnd : Type _ :=
  Hom (W.baseChange (SeparableClosure F)).toAffine (W.baseChange (SeparableClosure F)).toAffine

/-- The geometric endomorphism ring is isomorphic to `R`. This does not assert that
there are endomorphisms other than integer multiplication or choose an equivalence. -/
def GeometricEndIsomorphicTo (R : Type*) [Ring R] : Prop :=
  Nonempty (W.GeometricEnd ≃+* R)

/-- A ring equivalence witnesses the identification of the geometric endomorphism ring. -/
theorem geometricEndIsomorphicTo_iff (R : Type*) [Ring R] :
    W.GeometricEndIsomorphicTo R ↔ Nonempty (W.GeometricEnd ≃+* R) :=
  Iff.rfl

/-- The identification of the geometric endomorphism ring transports along a ring equivalence. -/
theorem geometricEndIsomorphicTo_iff_of_ringEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    W.GeometricEndIsomorphicTo R ↔ W.GeometricEndIsomorphicTo S := by
  rw [geometricEndIsomorphicTo_iff, geometricEndIsomorphicTo_iff]
  exact ⟨fun ⟨f⟩ ↦ ⟨f.trans e⟩, fun ⟨f⟩ ↦ ⟨f.trans e.symm⟩⟩

end WeierstrassCurve

end
