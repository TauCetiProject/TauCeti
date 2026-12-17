/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Ample
public import TauCeti.AlgebraicGeometry.Blowup.Tower.Basic
import TauCeti.CategoryTheory.Comma.Over.OverClass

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
    [hY : Y.Over (Spec (.of R))] [T.toBase.IsOver (Spec (.of R))] : Y.IsProjectiveOver R := by
  revert hY ‹T.toBase.IsOver (Spec (.of R))›
  induction T with
  | nil =>
    intro hY h
    have hOver : hX = hY := OverClass.ext (by simpa [toBase_nil] using h.comp_over)
    subst hOver
    infer_instance
  | snoc T I ih =>
    intro hY h
    have := T.isLocallyNoetherian
    let : _ := (⟨T.toBase ≫ X ↘ Spec (.of R)⟩ : Scheme.Over _ (Spec (.of R)))
    have : T.toBase.IsOver (Spec (.of R)) := ⟨rfl⟩
    have := ih
    have : I.blowupToBase.IsOver (Spec (.of R)) :=
      ⟨by rw [← h.comp_over, toBase_snoc, Category.assoc]; rfl⟩
    exact I.isProjectiveOver_blowup R

end TauCeti.AlgebraicGeometry.BlowupTower
