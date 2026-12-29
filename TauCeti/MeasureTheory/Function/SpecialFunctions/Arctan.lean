/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.MeasureTheory.Measure.Haar.Submersion

/-!
# The arctangent and Lebesgue-null sets

The arctangent pulls Lebesgue-null sets back to Lebesgue-null sets
(`Real.quasiMeasurePreserving_arctan`), since it is `C¹` with nowhere vanishing derivative. So a
property of almost every angle `θ` holds at `θ = arctan x` for almost every slope `x`.
-/

public section

open MeasureTheory Set

namespace Real

/-- The arctangent is quasi-measure-preserving for Lebesgue measure: the preimage of a null set is
null. -/
theorem quasiMeasurePreserving_arctan :
    QuasiMeasurePreserving arctan volume volume := by
  have h := TauCeti.quasiMeasurePreserving_restrict_of_surjective_fderiv (volume : Measure ℝ)
    (volume : Measure ℝ) (A := univ) (Ω := univ) (θ := arctan)
    (fun _ _ ↦ contDiff_arctan.contDiffAt) (fun x _ ↦ ?_) (mapsTo_univ _ _)
  · simpa only [Measure.restrict_univ] using h
  · rw [(hasDerivAt_arctan x).hasFDerivAt.fderiv]
    refine LinearMap.surjective_iff_ne_zero.2 fun h₀ ↦ ?_
    have hx : 1 + x ^ 2 ≠ 0 := by positivity
    simpa [hx] using DFunLike.congr_fun h₀ 1

end Real
