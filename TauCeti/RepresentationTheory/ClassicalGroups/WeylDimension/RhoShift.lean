/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.Basic
import Mathlib.Order.Fin.Basic

/-!
# Dominant weights from strictly decreasing rows

Adding back the index to a strictly decreasing integer row gives a dominant weight.
This lets one evaluate the Weyl dimension on a row given in shifted coordinates.
-/

public section

namespace TauCeti.DominantWeight

/-- Recover a dominant weight from its strictly decreasing rho-shifted row. -/
def ofRhoShift {n : ℕ} (l : Fin n → ℤ) (hl : StrictAnti l) : DominantWeight n where
  val i := l i + i
  property := by
    cases n with
    | zero => exact fun i ↦ i.elim0
    | succ n =>
      apply Fin.antitone_iff_succ_le.mpr
      intro i
      have h := hl (Fin.castSucc_lt_succ (i := i))
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_succ]
      omega

/-- The recovered dominant weight adds the index to each entry. -/
@[simp] theorem ofRhoShift_val {n : ℕ} (l : Fin n → ℤ) (hl : StrictAnti l) (i : Fin n) :
    (ofRhoShift l hl).val i = l i + i := (rfl)

/-- The recovered dominant weight has the prescribed shifted coordinates. -/
@[simp] theorem rhoShift_ofRhoShift {n : ℕ} (l : Fin n → ℤ) (hl : StrictAnti l) :
    (ofRhoShift l hl).rhoShift = l := by
  funext i
  simp

/-- Recovering a dominant weight from its shifted coordinates returns that weight. -/
@[simp] theorem ofRhoShift_rhoShift {n : ℕ} (l : DominantWeight n) :
    ofRhoShift l.rhoShift l.rhoShift_strictAnti = l := by
  ext i
  simp

end TauCeti.DominantWeight
