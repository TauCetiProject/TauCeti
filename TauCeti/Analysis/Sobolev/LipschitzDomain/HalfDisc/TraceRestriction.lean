/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.HalfDisc.FlatTrace
public import TauCeti.Analysis.Sobolev.Trace.Extension

/-!
# Restricting a half-space trace to the diameter of a half-disc

Restriction from the open upper half-space to a half-disc preserves the native Sobolev trace on
the flat diameter. In the tangential coordinate the normalized Hausdorff measure of this segment
is Lebesgue measure on the closed diameter interval. The comparison follows by checking
restrictions of ambient test functions and using their density in half-space Sobolev space.

## Main declaration

* `TauCeti.W1p.halfDiscFlatTrace_restrictL_halfSpace_ae`: in tangential coordinates, the flat
  trace of a restricted half-space function agrees almost everywhere on the diameter with its
  half-space trace.
-/

public section

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace TauCeti

local notation "X" => WithLp 2 (ℝ × ℝ)
local notation "H" => normalHalfSpace (E := ℝ) 0
local notation "W" => W1p (volume : Measure X)
local notation "I[" r "]" => volume.restrict (Icc (-r) r)
private def flatTraceMeasure (r : ℝ) : Measure X :=
  ((μHE[Module.finrank ℝ ℝ] : Measure X).restrict
    (frontier (halfDisc r : Set X))).restrict (halfDiscFlatSegment r)

private def flatPoint (y : ℝ) : X := WithLp.toLp 2 (0, y)

/-- A model half-disc lies in the open upper half-space. -/
theorem halfDisc_le_normalHalfSpace (r : ℝ) : halfDisc r ≤ H := by
  intro x hx
  exact (mem_normalHalfSpace 0 x).2 (mem_halfDisc.1 hx).2

private theorem flatPoint_measurePreserving (r : ℝ) :
    MeasurePreserving flatPoint (I[r]) (flatTraceMeasure r) :=
  ⟨(WithLp.isometry_toLp_prodMk_left 2 (β := ℝ) (0 : ℝ)).continuous.measurable, by
    rw [flatTraceMeasure, restrict_frontier_restrict_halfDiscFlatSegment,
      euclideanHausdorffMeasure_restrict_halfDiscFlatSegment]
    rfl⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℝ}

/-- Restricting a half-space Sobolev function to a half-disc preserves its flat trace on the
diameter. The trace is expressed in the tangential Lebesgue coordinate. -/
theorem W1p.halfDiscFlatTrace_restrictL_halfSpace_ae (hp : p ≠ ⊤) (u : W H p) :
    (fun y ↦ W1p.halfDiscFlatTrace hp r
      (W1p.restrictL (halfDisc_le_normalHalfSpace r) u) (WithLp.toLp 2 (0, y))) =ᵐ[I[r]]
      W1p.halfSpaceTrace hp 0 u := by
  -- Read the diameter through the same parametrization as the measure-preserving pullback.
  change (fun y ↦ W1p.halfDiscFlatTrace hp r
    (W1p.restrictL (halfDisc_le_normalHalfSpace r) u) (flatPoint y)) =ᵐ[I[r]]
      W1p.halfSpaceTrace hp 0 u
  let A : W H p →L[ℝ] Lp ℝ p (I[r]) :=
    (Lp.compMeasurePreservingₗᵢ ℝ flatPoint (flatPoint_measurePreserving r)).toContinuousLinearMap
      |>.comp ((W1p.halfDiscFlatTrace hp r).comp (W1p.restrictL (halfDisc_le_normalHalfSpace r)))
  let B : W H p →L[ℝ] Lp ℝ p (I[r]) :=
    (LpToLpRestrictCLM ℝ ℝ ℝ volume p (Icc (-r) r)).comp (W1p.halfSpaceTrace hp 0)
  have hA (v : W H p) : A v =ᵐ[I[r]] fun y ↦ W1p.halfDiscFlatTrace hp r
      (W1p.restrictL (halfDisc_le_normalHalfSpace r) v) (flatPoint y) :=
    Lp.coeFn_compMeasurePreserving _ (flatPoint_measurePreserving r)
  have hB (v : W H p) : B v =ᵐ[I[r]] W1p.halfSpaceTrace hp 0 v :=
    LpToLpRestrictCLM_coeFn ℝ _ _
  have heq : A u = B u := by
    refine (W1p.denseRange_restrictL_ofTestFunctionₗ_normalHalfSpace hp 0).induction_on u
      (isClosed_eq A.continuous B.continuous) ?_
    intro φ
    let v := W1p.restrictL (le_top : H ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ)
    change A v = B v
    apply Lp.ext
    refine (hA v).trans ((?_ : _ =ᵐ[I[r]] fun y ↦ φ (flatPoint y)).trans
      ((?_ : B v =ᵐ[I[r]] fun y ↦ φ (flatPoint y)).symm))
    · have hv : W1p.value (W1p.restrictL (halfDisc_le_normalHalfSpace r) v) =ᵐ[
          volume.restrict (halfDisc r : Set X)] φ := by
        dsimp only [v]
        rw [W1p.restrictL_restrictL]
        exact W1p.value_restrictL_ofTestFunctionₗ_ae _ _
      have hφ := W1p.halfDiscFlatTrace_ae_eq_of_continuousOn hp φ.continuous.continuousOn hv
      have hm := flatPoint_measurePreserving r
      rw [flatTraceMeasure, restrict_frontier_restrict_halfDiscFlatSegment] at hm
      exact hm.quasiMeasurePreserving.ae hφ
    · refine (hB v).trans (ae_restrict_of_ae ?_)
      dsimp only [v]
      rw [W1p.halfSpaceTrace_restrictL]
      exact W1p.hyperplaneTrace_ofTestFunction_apply_ae hp 0 φ
  have hu := hB u
  rw [← heq] at hu
  exact (hA u).symm.trans hu

end TauCeti
