/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw
import Mathlib.Analysis.Normed.Module.Completion
import TauCeti.Analysis.Normed.Module.RealStructure
import TauCeti.Probability.RandomSums.CoefficientLaw.Unit
import TauCeti.Probability.RandomSums.Norm.Map
import TauCeti.Probability.RandomSums.Norm.Realification

/-!
# Comparing unit laws with real signs

The random norms for a unit probability law and for real signs bound each other
up to the factor `π / 2` at every moment from one to infinity
(`MeasureTheory.Measure.IsUnitLaw.lawNorm_le_pi_div_two_mul_rademacherMeasure` and
`MeasureTheory.Measure.IsUnitLaw.lawNorm_rademacherMeasure_le_pi_div_two_mul`). Over `ℂ` this is the
comparison of phases with signs, and over `ℝ` the two norms are equal.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public section

open TauCeti TauCeti.Probability UniformSpace
open scoped ENNReal Real

namespace MeasureTheory.Measure

universe w

variable {𝕜 E : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜}
  [IsProbabilityMeasure ν] {ι : Type w} [Fintype ι] {s : ℝ≥0∞}

private theorem IsUnitLaw.lawNorm_bounds_rademacherMeasure_of_normed [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] (hν : IsUnitLaw ν) (hs : 1 ≤ s) (x : ι → E) :
    lawNorm ν s x ≤ ENNReal.ofReal (π / 2) * lawNorm rademacherMeasure s x ∧
      lawNorm rademacherMeasure s x ≤ ENNReal.ofReal (π / 2) * lawNorm ν s x := by
  have huniq := Subsingleton.elim ‹NormedSpace ℝ E›
  rcases IsUnitLaw.exists_lawNorm_eq_rademacherMeasure_or_phaseLaw.{w} hν E with
    ⟨i, h⟩ | ⟨_, h⟩
  · obtain rfl := huniq i
    rw [h ι s x, and_self]
    exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 Real.one_le_pi_div_two)
  · obtain rfl := huniq NormedSpace.complexToReal
    rw [h ι s x]
    exact ⟨lawNorm_phaseLaw_le_pi_div_two_mul_rademacherMeasure hs x,
      lawNorm_rademacherMeasure_le_pi_div_two_mul_phaseLaw hs x⟩

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]

private theorem IsUnitLaw.lawNorm_bounds_rademacherMeasure (hν : IsUnitLaw ν) (hs : 1 ≤ s)
    (x : ι → E) :
    lawNorm ν s x ≤ ENNReal.ofReal (π / 2) * lawNorm rademacherMeasure s x ∧
      lawNorm rademacherMeasure s x ≤ ENNReal.ofReal (π / 2) * lawNorm ν s x := by
  rw [← LinearIsometry.lawNorm_comp (Completion.toComplₗᵢ (𝕜 := 𝕜) (E := E)),
    ← LinearIsometry.lawNorm_comp (Completion.toComplₗᵢ (𝕜 := ℝ) (E := E)),
    Completion.coe_toComplₗᵢ, Completion.coe_toComplₗᵢ]
  exact hν.lawNorm_bounds_rademacherMeasure_of_normed hs (fun i ↦ (x i : Completion E))

/-- **Unit laws against signs.** Over `𝕜 = ℝ` or `ℂ`, the random norm with a unit probability law is
at most `π / 2` times the real-sign norm, for moments at least one. -/
theorem IsUnitLaw.lawNorm_le_pi_div_two_mul_rademacherMeasure (hν : IsUnitLaw ν) (hs : 1 ≤ s)
    (x : ι → E) :
    lawNorm ν s x ≤ ENNReal.ofReal (π / 2) * lawNorm rademacherMeasure s x :=
  (hν.lawNorm_bounds_rademacherMeasure hs x).1

/-- **Signs against unit laws.** Over `𝕜 = ℝ` or `ℂ`, the real-sign norm is at most `π / 2` times
the random norm with a unit probability law, for moments at least one. -/
theorem IsUnitLaw.lawNorm_rademacherMeasure_le_pi_div_two_mul (hν : IsUnitLaw ν) (hs : 1 ≤ s)
    (x : ι → E) :
    lawNorm rademacherMeasure s x ≤ ENNReal.ofReal (π / 2) * lawNorm ν s x :=
  (hν.lawNorm_bounds_rademacherMeasure hs x).2

end MeasureTheory.Measure
