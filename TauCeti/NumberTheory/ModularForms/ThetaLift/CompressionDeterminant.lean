/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.FullLattice
public import TauCeti.NumberTheory.ModularForms.ThetaLift.ProjectionDenominator
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Compression determinants from a projection denominator bound

An operator taking integral vectors of a subspace into the integral part of the admissible
space has a bounded determinant after orthogonal compression to that subspace.

This packages the denominator-clearing step of the
[RH formalization](https://github.com/leanprover-community/riemann-hypothesis/blob/aeeb0836a93e06a2641d55f346b9cc43c66b1f58/src/New/OneLift/LiftVolumeHeight.lean#L640-L672)
(`New.Data.IsComparisonOperator.norm_padic_det_liftCompression_le`).
-/

public section

open Module

namespace TauCeti.ThetaLift

/-- A projection denominator bound bounds the determinant of the orthogonal compression of
any operator that sends integral vectors of `Z` into the integral part of `admissible`. -/
theorem DenominatorLe.norm_det_orthogonalCompression_le
    {ι E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedField K] [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime] {place : ℂ →+* K} {b : Basis ι ℂ E}
    {Z admissible : Submodule ℂ E} {r : ℕ} {β : ℝ}
    (h : DenominatorLe p place b Z admissible r β) (U : Module.End ℂ E)
    (hU : ∀ z : Z, (z : E) ∈ coordinateIntegralLattice place b →
      U z ∈ coordinateIntegralLattice place b ∧ U z ∈ admissible) :
    ‖place (LinearMap.det (Z.orthogonalCompression U))‖ ≤
      Real.exp (((finrank ℂ Z * r : ℕ) : ℝ) * β) := by
  have := Module.Finite.finite_basis b
  obtain ⟨Λ, hdet, hΛ⟩ := denominatorLe_def.mp h
  refine place.norm_det_orthogonalCompression_le (coordinateIntegralSubmodule place b) Z U Λ _ ?_ ?_
  · simpa only [neg_mul] using hdet
  · intro z hz
    obtain ⟨hint, hadm⟩ :=
      hU z (mem_coordinateIntegralLattice.mpr (mem_coordinateIntegralSubmodule.mp hz))
    exact mem_coordinateIntegralSubmodule.mpr
      (mem_coordinateIntegralLattice.mp (hΛ (U z) hint hadm).1)

end TauCeti.ThetaLift
