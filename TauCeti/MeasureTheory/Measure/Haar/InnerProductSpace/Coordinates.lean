/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Volume under coordinate splitting

Splitting a finite Euclidean space along a predicate sends volume to the product of the
coordinate volumes. This allows Fubini's theorem to be applied to parallel sections.
-/

public section

open MeasureTheory in
/-- Splitting Euclidean coordinates by a decidable predicate preserves volume. -/
theorem EuclideanSpace.volume_preserving_sumComplEquivProd {ι : Type*} [Fintype ι]
    (p : ι → Prop) [DecidablePred p] : MeasurePreserving (sumComplEquivProd ℝ p) := by
  have h := ((PiLp.volume_preserving_toLp {i // p i}).prod
    (PiLp.volume_preserving_toLp {i // ¬p i})).comp
      ((volume_preserving_piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) p).comp
        (PiLp.volume_preserving_ofLp ι))
  convert h using 1
  ext x i <;> simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
