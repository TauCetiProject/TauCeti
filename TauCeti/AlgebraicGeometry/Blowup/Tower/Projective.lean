/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Ample
public import TauCeti.AlgebraicGeometry.Blowup.Tower.Basic

/-!
# Projectivity along blowup towers

A tower of blowups over a locally Noetherian projective scheme over an affine base preserves
projectivity over that base (`TauCeti.AlgebraicGeometry.BlowupTower.isProjectiveOver`).
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

variable {X Y : Scheme.{u}} {n : ℕ}

/-- Projectivity over an affine base is preserved along any blowup tower over a locally
Noetherian base. -/
theorem isProjectiveOver (R : Type u) [CommRing R] [IsLocallyNoetherian X]
    [hX : X.Over (Spec (.of R))] [X.IsProjectiveOver R] {T : BlowupTower X n Y}
    [hY : Y.Over (Spec (.of R))] [h : T.toBase.IsOver (Spec (.of R))] : Y.IsProjectiveOver R := by
  refine inductionOnOver (S := Spec (.of R))
    (motive := fun {_} {Y} _ [_] [_] ↦ Y.IsProjectiveOver R) T ?_ ?_
  · infer_instance
  · intro _ _ T I _ _
    dsimp only
    intro hI ih
    have := T.isLocallyNoetherian
    exact I.isProjectiveOver_blowup R

end TauCeti.AlgebraicGeometry.BlowupTower
