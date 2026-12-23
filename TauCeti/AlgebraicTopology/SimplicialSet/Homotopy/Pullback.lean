/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic

/-!
# Homotopies into pullbacks

This file complements the constructions of simplicial homotopies in
`TauCeti/AlgebraicTopology/SimplicialSet/Homotopy/Basic.lean`.

* `SSet.Homotopy.ofIsPullback`: homotopies between the two components of maps `k l : K ⟶ P` to a
  pullback `P` which agree over the base give a homotopy from `k` to `l`. Its composites with the
  projections are the given homotopies (`SSet.Homotopy.ofIsPullback_h_fst`,
  `SSet.Homotopy.ofIsPullback_h_snd`).
-/

public section

open CategoryTheory

universe u

namespace SSet.Homotopy

variable {E X Y P K : SSet.{u}} {fst : P ⟶ E} {snd : P ⟶ Y} {p : E ⟶ X} {w : Y ⟶ X}
  {k l : K ⟶ P}

/-- Homotopies between the components of two maps `k l : K ⟶ P` to a pullback, which agree over the
base, combine to a homotopy from `k` to `l`. -/
noncomputable def ofIsPullback (sq : IsPullback fst snd p w) (H : Homotopy (k ≫ fst) (l ≫ fst))
    (H' : Homotopy (k ≫ snd) (l ≫ snd)) (h : H.h ≫ p = H'.h ≫ w) : Homotopy k l :=
  .mk' (sq.lift H.h H'.h h) (sq.hom_ext (by simp) (by simp)) (sq.hom_ext (by simp) (by simp))

/-- The first component of a homotopy into a pullback is the first given homotopy. -/
@[reassoc (attr := simp)]
lemma ofIsPullback_h_fst (sq : IsPullback fst snd p w) (H : Homotopy (k ≫ fst) (l ≫ fst))
    (H' : Homotopy (k ≫ snd) (l ≫ snd)) (h : H.h ≫ p = H'.h ≫ w) :
    (ofIsPullback sq H H' h).h ≫ fst = H.h :=
  sq.lift_fst _ _ _

/-- The second component of a homotopy into a pullback is the second given homotopy. -/
@[reassoc (attr := simp)]
lemma ofIsPullback_h_snd (sq : IsPullback fst snd p w) (H : Homotopy (k ≫ fst) (l ≫ fst))
    (H' : Homotopy (k ≫ snd) (l ≫ snd)) (h : H.h ≫ p = H'.h ≫ w) :
    (ofIsPullback sq H H' h).h ≫ snd = H'.h :=
  sq.lift_snd _ _ _

end SSet.Homotopy
