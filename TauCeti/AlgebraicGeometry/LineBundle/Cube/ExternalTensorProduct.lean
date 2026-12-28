/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Cube.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ExternalTensorProduct

/-!
# The cube class of an external tensor product

The external tensor product of line bundles with trivial cube class on monoid schemes
again has trivial cube class. This is the condition used to form its Mumford morphism
into `Pic⁰`.
-/

public section

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

/-- External tensor product preserves triviality of the cube class on monoid schemes. -/
theorem cubeClass_mk_externalTensorProduct_eq_one {S : Scheme.{u}} {A B : Over S}
    [MonObj A] [MonObj B] {L : InvertibleSheaf A.left} {M : InvertibleSheaf B.left}
    (hL : cubeClass (mk L) = 1) (hM : cubeClass (mk M) = 1) :
    cubeClass (mk (L.externalTensorProduct M)) = 1 := by
  rw [mk_externalTensorProduct, map_mul, cubeClass_pullback_eq_one (fst A B) hL,
    cubeClass_pullback_eq_one (snd A B) hM, mul_one]

end TauCeti.AlgebraicGeometry.LineBundleClass
