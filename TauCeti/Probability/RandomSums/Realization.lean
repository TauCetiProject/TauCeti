/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
public import Mathlib.Probability.HasLaw

/-!
# Realizations of finite coefficient norms

The product-law norm `MeasureTheory.Measure.lawNorm` can be evaluated on any independent
realization of the coefficient law. The identity
`ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_eq_lawNorm` transfers finite coefficient
estimates to random sums on an arbitrary underlying probability space.

Coefficients need only be almost everywhere measurable. All extended moment exponents
are allowed, including infinity and the quasi-norm range below one. The vector space
may be seminormed and incomplete, and needs no chosen measurable-space structure.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§6.1–6.2.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.iIndepFun

/-- A sum with independent coefficients of law `ν` has the product-law coefficient norm
at every extended moment exponent. No moment assumption on the coefficients is needed. -/
theorem eLpNorm_sum_smul_eq_lawNorm
    {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {P : Measure Ω} {ν : Measure 𝕜} {a : ι → Ω → 𝕜}
    (hi : iIndepFun a P) (ha : ∀ i, HasLaw (a i) ν P) (p : ℝ≥0∞) (x : ι → E) :
    eLpNorm (fun ω ↦ ∑ i, a i ω • x i) p P = ν.lawNorm p x := by
  have hlaw := hi.hasLaw_pi ha
  have hm : StronglyMeasurable (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) := by fun_prop
  rw [Measure.lawNorm_def, ← hlaw.map_eq]
  exact (eLpNorm_map_measure
    (by simpa only [hlaw.map_eq] using hm.aestronglyMeasurable) hlaw.aemeasurable).symm

end ProbabilityTheory.iIndepFun
