/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.MomentBound.Basic
public import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.IdentDistribIndep
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Realizations of finite coefficient norms

The product-law norm `MeasureTheory.Measure.lawNorm` can be evaluated on any independent
realization of the coefficient law. The identity
`ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_eq_lawNorm` transfers finite coefficient
estimates to random sums on an arbitrary underlying probability space. For a real exponent
`0 ≤ q`, `ProbabilityTheory.iIndepFun.lintegral_enorm_sum_smul_rpow_eq_lawNorm_rpow` states it for
the `q`-th moment of the sum.
More generally, `ProbabilityTheory.iIndepFun.eLpNorm_finsetSum_smul_eq_of_identDistrib`
compares two realizations even when the marginal laws vary with the index.

Coefficients need only be almost everywhere measurable. All extended moment exponents
are allowed, including infinity and the quasi-norm range below one. The vector space
may be seminormed and incomplete, and needs no chosen measurable-space structure.

`ProbabilityTheory.iIndepFun.eNorm_sum_toSpanSingleton_compLp_eq_lawNorm` gives the
corresponding identity for finite sums of elementary tensors in `Lᵖ`.

For real or complex scalars, `TauCeti.MomentBound` for the coefficient law compares two
moments of every finite subsum with independent coefficients via
`ProbabilityTheory.iIndepFun.eLpNorm_finsetSum_smul_le_of_momentBound`. The index type is
arbitrary, and the target may again be seminormed and incomplete.
For sums of elementary tensors in `Lp`,
`ProbabilityTheory.iIndepFun.norm_sum_compLp_toSpanSingleton_le_of_momentBound`
allows different realizations of the same law on the two sides.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§6.1–6.2.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory.iIndepFun

/-- Two independent families with matching marginal laws give the same seminorm for
each finite sum with fixed vector coefficients, at every extended exponent. -/
theorem eLpNorm_finsetSum_smul_eq_of_identDistrib
    {Ω Ω' ι 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {μ : Measure Ω} {ν : Measure Ω'} {a : ι → Ω → 𝕜} {b : ι → Ω' → 𝕜}
    (hi : iIndepFun a μ) (hj : iIndepFun b ν) (he : ∀ i, IdentDistrib (a i) (b i) μ ν)
    (p : ℝ≥0∞) (x : ι → E) (s : Finset ι) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, a i ω • x i) p μ =
      eLpNorm (fun ω ↦ ∑ i ∈ s, b i ω • x i) p ν := by
  have h := IdentDistrib.pi (fun i : s ↦ he i) (hi.restrict s) (hj.restrict s)
  have hm : StronglyMeasurable (fun z : s → 𝕜 ↦ ∑ i, z i • x i) := by fun_prop
  have ha := eLpNorm_map_measure (p := p) hm.aestronglyMeasurable h.aemeasurable_fst
  rw [h.map_eq] at ha
  simpa only [← Finset.sum_coe_sort s, Function.comp_def, Finset.restrict_def] using
    ha.symm.trans (eLpNorm_map_measure hm.aestronglyMeasurable h.aemeasurable_snd)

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

/-- For `0 ≤ q`, the `q`-th moment of a sum with independent coefficients of law `ν` is the `q`-th
power of the product-law coefficient norm. No moment assumption on the coefficients is needed. -/
theorem lintegral_enorm_sum_smul_rpow_eq_lawNorm_rpow
    {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {P : Measure Ω} {ν : Measure 𝕜} {a : ι → Ω → 𝕜}
    (hi : iIndepFun a P) (ha : ∀ i, HasLaw (a i) ν P) {q : ℝ} (hq : 0 ≤ q) (x : ι → E) :
    ∫⁻ ω, ‖∑ i, a i ω • x i‖ₑ ^ q ∂P = ν.lawNorm (.ofReal q) x ^ q := by
  rcases hq.eq_or_lt with rfl | hq
  · have := hi.isProbabilityMeasure
    simp
  have hm : AEStronglyMeasurable (fun ω ↦ ∑ i, a i ω • x i) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (ha i).aemeasurable.aestronglyMeasurable.smul_const (x i)
  have h := lintegral_rpow_enorm_eq_eLpNorm_rpow (p := .ofReal q) (by simpa using hq)
    ENNReal.ofReal_ne_top hm
  rwa [ENNReal.toReal_ofReal hq.le, hi.eLpNorm_sum_smul_eq_lawNorm ha] at h

/-- The extended norm of a finite sum of elementary tensors with independent scalar
coordinates of common law `g` is the product-law norm of the restricted tuple. -/
theorem eNorm_sum_toSpanSingleton_compLp_eq_lawNorm
    {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [NontriviallyNormedField 𝕜]
    [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure Ω} {p : ℝ≥0∞}
    {a : ι → Lp 𝕜 p μ} (hi : iIndepFun (fun i ↦ ⇑(a i)) μ)
    {g : Measure 𝕜} (ha : ∀ i, HasLaw (a i) g μ) (x : ι → E) (s : Finset ι) :
    ‖∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)‖ₑ =
      g.lawNorm p (fun i : s ↦ x i) := by
  rw [Lp.eNorm_def, eLpNorm_congr_ae (Lp.coeFn_sum_toSpanSingleton_compLp s a x)]
  simpa only [← Finset.sum_coe_sort s, Finset.restrict_def] using
    (hi.restrict s).eLpNorm_sum_smul_eq_lawNorm (fun i ↦ ha i) p (fun i : s ↦ x i)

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

open ContinuousLinearMap in
/-- A moment multiplier compares finite sums in two independent realizations of the same
law, with the same vector coefficients but possibly different exponents and base measures. -/
theorem norm_sum_compLp_toSpanSingleton_le_of_momentBound
    {Ω Ω' ι 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {μ : Measure Ω} {ν : Measure Ω'} {ρ : Measure 𝕜} {p q : ℝ≥0∞} {A : ℝ≥0}
    {a : ι → Lp 𝕜 p μ} {b : ι → Lp 𝕜 q ν}
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hj : iIndepFun (fun i ↦ ⇑(b i)) ν)
    (ha : ∀ i, HasLaw (a i) ρ μ) (hb : ∀ i, HasLaw (b i) ρ ν)
    (hA : TauCeti.MomentBound ρ E q p A) (s : Finset ι) (x : ι → E) :
    ‖∑ i ∈ s, (toSpanSingleton 𝕜 (x i)).compLp (b i)‖ ≤
      A * ‖∑ i ∈ s, (toSpanSingleton 𝕜 (x i)).compLp (a i)‖ := by
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.coe_toReal A, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (by finiteness)
  rw [eLpNorm_congr_ae (Lp.coeFn_sum_toSpanSingleton_compLp s b x),
    eLpNorm_congr_ae (Lp.coeFn_sum_toSpanSingleton_compLp s a x),
    ← hi.eLpNorm_finsetSum_smul_eq_of_identDistrib hj (fun i ↦ (ha i).identDistrib (hb i)) q x s]
  exact hi.eLpNorm_finsetSum_smul_le_of_momentBound ha hA x s

end ProbabilityTheory.iIndepFun
