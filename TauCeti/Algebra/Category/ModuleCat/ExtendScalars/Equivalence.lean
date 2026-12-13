/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Extension of scalars along a ring isomorphism

Restriction of scalars along a ring isomorphism is an equivalence. Its left adjoint, extension
of scalars, is therefore also an equivalence. In particular it preserves limits of every shape.
-/

public section

universe u v w

namespace ModuleCat

/-- Extending scalars along a ring isomorphism gives an equivalence of module categories. -/
instance extendScalars_isEquivalence_of_ringEquiv {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] (e : R ≃+* S) :
    (extendScalars.{u, v, max w v} e.toRingHom).IsEquivalence :=
  (extendRestrictScalarsAdj e.toRingHom).isEquivalence_left_of_isEquivalence_right

/-- The same equivalence, for the ring isomorphism coerced to a ring homomorphism. -/
instance extendScalars_isEquivalence_of_coe_ringEquiv {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] (e : R ≃+* S) :
    (extendScalars.{u, v, max w v} (e : R →+* S)).IsEquivalence :=
  extendScalars_isEquivalence_of_ringEquiv e

end ModuleCat
