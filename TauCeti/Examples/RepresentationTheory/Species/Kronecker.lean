/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Kronecker.Basic
public import TauCeti.RepresentationTheory.Species.Crushing
import Mathlib.LinearAlgebra.Pi

/-!
# Crushing the Kronecker quiver

With the regular bimodule on each of the two arrows, crushing gives the bimodule
`D × D` with both actions componentwise. Its two ranks are two, whereas a single
regular arrow would have ranks one.
-/

public noncomputable section

namespace TauCeti.Quiver.Kronecker

open _root_.DirectSum QuiverSpecies

variable (D : Type*) [DivisionRing D]

/-- Coordinates of the crushed bimodule in the order of the two Kronecker arrows. -/
def crushedArrowEquiv :
    ((regular (Kronecker (Fin 2)) D).crush.M src tgt) ≃ₗ[D] D × D :=
  DirectSum.linearEquivFunOnFintype D (Fin 2) (fun _ ↦ D) ≪≫ₗ LinearEquiv.finTwoArrow D D

/-- Each coordinate reads the coefficient of the corresponding arrow. -/
@[simp]
theorem crushedArrowEquiv_apply (m : (regular (Kronecker (Fin 2)) D).crush.M src tgt) :
    crushedArrowEquiv D m = (m (arrow 0), m (arrow 1)) := by
  rw [arrow_def, arrow_def]
  simp only [crushedArrowEquiv, LinearEquiv.trans_apply, LinearEquiv.finTwoArrow_apply,
    DirectSum.linearEquivFunOnFintype_apply]

/-- The left-linear coordinate map respects the right action as well. -/
theorem crushedArrowEquiv_smul (d : Dᵐᵒᵖ)
    (m : (regular (Kronecker (Fin 2)) D).crush.M src tgt) :
    crushedArrowEquiv D (d • m) = d • crushedArrowEquiv D m := by
  rw [crushedArrowEquiv_apply, crushedArrowEquiv_apply, Prod.smul_mk]
  exact Prod.ext (DirectSum.smul_apply d m _) (DirectSum.smul_apply d m _)

/-- Both the right rank at the source and the left rank at the target are two. -/
theorem valuation_crush_regular :
    (regular (Kronecker (Fin 2)) D).crush.valuation src tgt = (2, 2) := by
  simp [Nat.card_eq_fintype_card]

end TauCeti.Quiver.Kronecker
