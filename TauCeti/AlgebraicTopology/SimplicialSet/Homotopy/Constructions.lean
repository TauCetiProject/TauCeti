/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Swap

/-!
# Homotopies into pullbacks and into internal homs

Two constructions of simplicial homotopies, complementing those of
`TauCeti/AlgebraicTopology/SimplicialSet/Homotopy/Basic.lean`.

* `SSet.Homotopy.ofIsPullback`: homotopies between the two components of maps `k l : K ⟶ P` to a
  pullback `P` which agree over the base give a homotopy from `k` to `l`. Its composites with the
  projections are the given homotopies (`SSet.Homotopy.ofIsPullback_h_fst`,
  `SSet.Homotopy.ofIsPullback_h_snd`).
* `SSet.Homotopy.ihomSwap`: homotopic maps `K ⟶ Fun(X, Z)` correspond to homotopic maps
  `X ⟶ Fun(K, Z)` under the exchange `CategoryTheory.MonoidalClosed.ihomSwapEquiv` of the two
  arguments.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed

open scoped Simplicial

universe u

namespace SSet.Homotopy

section Pullback

variable {E X Y P K : SSet.{u}} {fst : P ⟶ E} {snd : P ⟶ Y} {p : E ⟶ X} {w : Y ⟶ X}
  {k l : K ⟶ P}

/-- Homotopies between the components of two maps `k l : K ⟶ P` to a pullback, which agree over the
base, combine to a homotopy from `k` to `l`. -/
noncomputable def ofIsPullback (sq : IsPullback fst snd p w) (H : Homotopy (k ≫ fst) (l ≫ fst))
    (H' : Homotopy (k ≫ snd) (l ≫ snd)) (h : H.h ≫ p = H'.h ≫ w) : Homotopy k l :=
  .mk' (sq.lift H.h H'.h h) (sq.hom_ext (by simp) (by simp)) (sq.hom_ext (by simp) (by simp))

variable (sq : IsPullback fst snd p w) (H : Homotopy (k ≫ fst) (l ≫ fst))
  (H' : Homotopy (k ≫ snd) (l ≫ snd)) (h : H.h ≫ p = H'.h ≫ w)

/-- The first component of a homotopy into a pullback is the first given homotopy. -/
@[reassoc (attr := simp)]
lemma ofIsPullback_h_fst : (ofIsPullback sq H H' h).h ≫ fst = H.h :=
  sq.lift_fst _ _ _

/-- The second component of a homotopy into a pullback is the second given homotopy. -/
@[reassoc (attr := simp)]
lemma ofIsPullback_h_snd : (ofIsPullback sq H H' h).h ≫ snd = H'.h :=
  sq.lift_snd _ _ _

end Pullback

section InternalHom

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

end InternalHom

end SSet.Homotopy
