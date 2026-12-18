/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Tower.ResidueDegree
public import TauCeti.AlgebraicGeometry.Blowup.Point.Smooth
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField

/-!
# Smoothness of towers of blow-ups at rational points
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

variable {X Y : Scheme.{u}} {n : ℕ}

namespace IsRegularPointTower

variable (k : Type u) [Field k] [hX : X.Over (Spec (.of k))]

/-- **Smoothness of a regular point tower with rational centres.** Blowing up closed points of
residue degree one on a smooth surface over `k` preserves smoothness of relative dimension two. -/
theorem smoothOfRelativeDimension_of_centreResidueDegree_eq_one
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))] {T : BlowupTower X n Y}
    (hT : IsRegularPointTower X T) [hY : Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]
    (hdeg : ∀ i, hT.centreResidueDegree k i = 1) :
    SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k)) := by
  refine inductionOnOver (S := Spec (.of k)) (motive := fun {_} {Y} T [_] [_] ↦
    ∀ (hT : IsRegularPointTower X T), (∀ i, hT.centreResidueDegree k i = 1) →
      SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k))) T ?_ ?_ hT hdeg
  · intro _ _; infer_instance
  · intro n Y T I _ h _ _ hcomp ih ht hdeg
    obtain ⟨hT, p, hp, hreg, hdim, rfl⟩ := snoc_iff.mp ht
    obtain ⟨hprefix, hlast⟩ := hT.centreResidueDegree_eq_one_of_snoc k hp hreg hdim hdeg
    have := ih hT hprefix
    have hsm := Scheme.Hom.smoothOfRelativeDimension_blowupToBase_comp_of_residueDegree_eq_one
      (Y ↘ Spec (.of k)) hp hlast _
      (Scheme.ker_fromSpecResidueField_eq_vanishingIdeal p)
    have heq := h.comp_over; rw [toBase_snoc, Category.assoc] at heq
    rw [← heq]; exact hsm

end IsRegularPointTower

end TauCeti.AlgebraicGeometry.BlowupTower
