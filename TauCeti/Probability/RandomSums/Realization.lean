/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.MomentBound.Basic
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

For real or complex scalars, `TauCeti.MomentBound` for the coefficient law compares two
moments of every finite subsum with independent coefficients via
`ProbabilityTheory.iIndepFun.eLpNorm_finsetSum_smul_le_of_momentBound`. The index type is
arbitrary, and the target may again be seminormed and incomplete.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§6.1–6.2.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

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

/-- A finite subsum of an arbitrary independent family has the product-law coefficient
norm indexed by the chosen finset. -/
theorem eLpNorm_finsetSum_smul_eq_lawNorm
    {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω]
    [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {P : Measure Ω} {ν : Measure 𝕜} {a : ι → Ω → 𝕜}
    (hi : iIndepFun a P) (ha : ∀ i, HasLaw (a i) ν P) (p : ℝ≥0∞) (x : ι → E) (s : Finset ι) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, a i ω • x i) p P = ν.lawNorm p (fun i : s ↦ x i) := by
  simpa only [← Finset.sum_coe_sort s, Finset.restrict_def] using
    (hi.restrict s).eLpNorm_sum_smul_eq_lawNorm (fun i ↦ ha i) p (fun i : s ↦ x i)

/-- A moment multiplier for a coefficient law compares two moments of every finite sum with
independent coefficients of that law. -/
theorem eLpNorm_finsetSum_smul_le_of_momentBound
    {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {μ : Measure Ω} {ν : Measure 𝕜} {a : ι → Ω → 𝕜} {p q : ℝ≥0∞} {K : ℝ≥0}
    (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) ν μ) (hb : TauCeti.MomentBound ν E q p K)
    (x : ι → E) (s : Finset ι) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, a i ω • x i) q μ ≤
      K * eLpNorm (fun ω ↦ ∑ i ∈ s, a i ω • x i) p μ := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, _⟩
  · simp
  have := hi.isProbabilityMeasure
  have : IsProbabilityMeasure ν := (ha i).isProbabilityMeasure_iff.1 inferInstance
  rw [hi.eLpNorm_finsetSum_smul_eq_lawNorm ha, hi.eLpNorm_finsetSum_smul_eq_lawNorm ha,
    Measure.lawNorm_def, Measure.lawNorm_def]
  exact hb.eLpNorm_sum_smul_le (fun i : s ↦ x i)

end ProbabilityTheory.iIndepFun
