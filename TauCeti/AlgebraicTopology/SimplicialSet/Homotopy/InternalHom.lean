/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Swap

/-!
# Homotopies into internal homs

This file complements the constructions of simplicial homotopies in
`TauCeti/AlgebraicTopology/SimplicialSet/Homotopy/Basic.lean`.

* `SSet.Homotopy.ihomSwap`: homotopic maps `K ⟶ Fun(X, Z)` correspond to homotopic maps
  `X ⟶ Fun(K, Z)` under the exchange `CategoryTheory.MonoidalClosed.ihomSwapEquiv` of the two
  arguments.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed

open scoped Simplicial

universe u

namespace SSet.Homotopy

variable {X K Z : SSet.{u}} {f g : K ⟶ (ihom X).obj Z}

/-- A homotopy between maps `K ⟶ Fun(X, Z)` gives a homotopy between the corresponding maps
`X ⟶ Fun(K, Z)`. -/
noncomputable def ihomSwap (H : Homotopy f g) :
    Homotopy (ihomSwapEquiv X K Z f) (ihomSwapEquiv X K Z g) :=
  .mk' (H.uncurry.precomp (β_ K X).hom).curry.h
    (by rw [ihomSwapEquiv_apply, Homotopy.h₀]) (by rw [ihomSwapEquiv_apply, Homotopy.h₁])

/-- The exchanged homotopy is obtained by uncurrying, braiding and currying. -/
@[simp]
lemma ihomSwap_h (H : Homotopy f g) :
    H.ihomSwap.h = (H.uncurry.precomp (β_ K X).hom).curry.h :=
  (rfl)

end SSet.Homotopy
