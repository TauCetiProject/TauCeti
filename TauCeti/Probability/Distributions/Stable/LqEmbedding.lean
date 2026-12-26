/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import TauCeti.Probability.Distributions.Stable.RandomMeasure
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.DenseSpan
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport
import TauCeti.Probability.Distributions.Gaussian.HilbertEmbedding
import TauCeti.Probability.Distributions.Stable.Moments
import TauCeti.Probability.Distributions.Stable.Operations
import TauCeti.Probability.HasLaw

/-!
# Isometric copies of `L^q` inside `Lᵖ` through stable random measures

For `1 ≤ p < q ≤ 2`, the real space `L^q(ν)` of a measure space embeds linearly and isometrically
into `Lᵖ(P)` for every atomless standard Borel probability space `(Ω, P)`, as soon as the
indicators of countably many sets of finite measure span a dense subspace of `L^q(ν)`. Let `W` be
a symmetric `q`-stable random measure with control measure `ν`
(`MeasureTheory.Measure.exists_hasLaw_sum_mul_stableMeasure_of_nullSingleton`). The variable
`∑ i, t i * W (B i)` has the centered symmetric `q`-stable law whose scale is the `L^q(ν)` norm
of `∑ i, t i * 1_{B i}`, so its `Lᵖ` norm is that scale times the `Lᵖ` norm `c` of the standard
`q`-stable law, which is finite because `p < q`. Hence `1_{B i} ↦ c⁻¹ W (B i)` is isometric on
the span of the indicators, and extends to the closure.

For a separable measure `ν`, the sets of finite measure in a countable measure-dense family give
such indicators, so `L^q(ν)` embeds isometrically into `Lᵖ(P)`; this covers every standard Borel
probability space `(Ω', P')`. Together with the case `p = q` and the Gaussian embedding of `L²`
for `p > 2`
(`MeasureTheory.Measure.exists_linearIsometry_Lp_two_Lp_real_of_nullSingleton`), this gives
`L^q(P') ↪ Lᵖ(P)` for every pair `1 ≤ p ≤ q ≤ 2`, and for `q = 2` with `p` finite. In
particular `L^q(0, 1)` embeds isometrically into `Lᵖ(0, 1)` for these exponents.

## Main results

* `MeasureTheory.Measure.exists_linearIsometry_Lp_Lp_real_of_dense_span`: for `1 ≤ p < q ≤ 2`,
  `L^q(ν)` embeds isometrically into `Lᵖ(P)` when the indicators of countably many sets of finite
  measure span a dense subspace of `L^q(ν)`.
* `MeasureTheory.Measure.exists_linearIsometry_Lp_Lp_real_of_isSeparable`: for `1 ≤ p < q ≤ 2`,
  `L^q(ν)` embeds isometrically into `Lᵖ(P)` for every separable measure `ν`.
* `MeasureTheory.Measure.exists_linearIsometry_Lp_Lp_real_of_nullSingleton`: `L^q(P')` embeds
  isometrically into `Lᵖ(P)` for every standard Borel probability space `(Ω', P')`, when
  `1 ≤ p ≤ q ≤ 2`, or `q = 2` and `p` is finite.

## References

* T. H. McNicholl, *Continuous logic and embeddings of Lebesgue spaces*, Theorems 1.2 and 2.3,
  arXiv:1805.11561.
* G. Samorodnitsky and M. S. Taqqu, *Stable Non-Gaussian Random Processes*, Chapman & Hall
  (1994), §3.5 (stochastic integrals with respect to stable random measures).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P] [NullSingletonClass P] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] [NullSingletonClass P] [Fact (1 ≤ p)] in
/-- A finite combination of the variables of a symmetric `α`-stable random measure has `Lᵖ`
norm equal to the `Lᵖ` norm of the standard law `stableMeasure α 0 1 0` times the `L^α` norm of
the corresponding combination of indicators. -/
private theorem norm_sum_smul_toLp_eq {S : Type*} [MeasurableSpace S] {ν : Measure S}
    {ι : Type*} {B : ι → Set S} (hB : ∀ i, MeasurableSet (B i))
    (hfin : ∀ i, ν (B i) ≠ ∞) (hq : q ≠ ∞) {W : ι → Ω → ℝ}
    (hW : ∀ (s : Finset ι) (t : ι → ℝ), HasLaw (fun ω ↦ ∑ i ∈ s, t i * W i ω)
      (stableMeasure q.toReal 0 (eLpNorm (fun x ↦ ∑ i ∈ s, t i * (B i).indicator 1 x)
        (ENNReal.ofReal q.toReal) ν).toNNReal 0) P)
    (hWmem : ∀ i, MemLp (W i) p P) (s : Finset ι) (t : ι → ℝ) :
    ‖∑ i ∈ s, t i • (hWmem i).toLp (W i)‖ = (eLpNorm id p (stableMeasure q.toReal 0 1 0)).toReal *
      ‖∑ i ∈ s, t i • indicatorConstLp q (hB i).nullMeasurableSet (hfin i) (1 : ℝ)‖ := by
  have h := hW s t
  rw [← stableMeasure_one_zero_map_affine] at h
  simp only [zero_add] at h
  have hv : eLpNorm (fun x ↦ ∑ i ∈ s, t i * (B i).indicator 1 x) q ν =
      ‖∑ i ∈ s, t i • indicatorConstLp q (hB i).nullMeasurableSet (hfin i) (1 : ℝ)‖ₑ := by
    rw [Lp.eNorm_sum_smul_eq_eLpNorm]
    refine eLpNorm_congr_ae ?_
    filter_upwards [(Filter.eventually_all_finset s).2 fun i _ ↦ indicatorConstLp_coeFn (p := q)
      (hs := (hB i).nullMeasurableSet) (hμs := hfin i) (c := (1 : ℝ))] with x hx
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [hx i hi, smul_eq_mul, Pi.one_def]
  have hw : (fun ω ↦ ∑ i ∈ s, t i • (hWmem i).toLp (W i) ω) =ᵐ[P]
      fun ω ↦ ∑ i ∈ s, t i * W i ω := by
    filter_upwards [(Filter.eventually_all_finset s).2 fun i _ ↦ (hWmem i).coeFn_toLp] with ω hω
    exact Finset.sum_congr rfl fun i hi ↦ by simp only [hω i hi, smul_eq_mul]
  rw [Lp.norm_sum_smul_eq_toReal_eLpNorm, eLpNorm_congr_ae hw,
    h.eLpNorm_eq_enorm_mul_of_map_mul, ENNReal.ofReal_toReal hq, hv]
  simp [ENNReal.toReal_mul, mul_comm]

/-- **`L^q` inside `Lᵖ` through a stable random measure.** Let `1 ≤ p < q ≤ 2`. If the indicators
of countably many sets of finite `ν`-measure span a dense subspace of the real space `L^q(ν)`,
then `L^q(ν)` embeds linearly and isometrically into `Lᵖ(P)` for every atomless standard Borel
probability space `(Ω, P)`. -/
theorem exists_linearIsometry_Lp_Lp_real_of_dense_span {S : Type*} [MeasurableSpace S]
    (ν : Measure S) {ι : Type*} [Countable ι] {B : ι → Set S} (hB : ∀ i, MeasurableSet (B i))
    (hfin : ∀ i, ν (B i) ≠ ∞)
    (hdense : Dense (Submodule.span ℝ (Set.range fun i ↦
      indicatorConstLp q (hB i).nullMeasurableSet (hfin i) (1 : ℝ)) : Set (Lp ℝ q ν)))
    (hpq : p < q) (hq : q ≤ 2) :
    Nonempty (Lp ℝ q ν →ₗᵢ[ℝ] Lp ℝ p P) := by
  have hq_top : q ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hq
  have hp : p ≠ ∞ := ne_top_of_lt hpq
  have hα : q.toReal ∈ Ioc 0 2 :=
    ⟨ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq_top,
      by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hq⟩
  -- Stable laws of index `q` have finite `p`-th moments.
  have hmem (s : ℝ≥0) : MemLp id p (stableMeasure q.toReal 0 s 0) :=
    (memLp_id_stableMeasure_iff hα (by norm_num) hp).2
      (Or.inr (Or.inr (ENNReal.toReal_strict_mono hq_top hpq)))
  set c := (eLpNorm id p (stableMeasure q.toReal 0 1 0)).toReal with hc_def
  have hc : 0 < c := toReal_eLpNorm_id_stableMeasure_pos hα (by norm_num) 0 one_ne_zero
    (zero_lt_one.trans_le Fact.out).ne' hp (ENNReal.toReal_strict_mono hq_top hpq)
  obtain ⟨W, -, hW⟩ := P.exists_hasLaw_sum_mul_stableMeasure_of_nullSingleton (ν := ν) hα hB hfin
  have hWmem (i : ι) : MemLp (W i) p P := by
    have h := hW {i} 1
    simp only [Finset.sum_singleton, Pi.one_apply, one_mul] at h
    exact h.memLp (hmem _)
  -- `1_{B i} ↦ c⁻¹ W i` preserves the norms of finite combinations.
  let e : (ι →₀ ℝ) →ₗ[ℝ] Lp ℝ q ν :=
    Finsupp.linearCombination ℝ fun i ↦ indicatorConstLp q (hB i).nullMeasurableSet (hfin i) 1
  let f : (ι →₀ ℝ) →ₗ[ℝ] Lp ℝ p P :=
    c⁻¹ • Finsupp.linearCombination ℝ fun i ↦ (hWmem i).toLp (W i)
  have he : DenseRange e := by
    rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination]
    exact hdense
  have hf (a : ι →₀ ℝ) : ‖f a‖ = ‖e a‖ := by
    simp only [f, e, LinearMap.smul_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      norm_smul, norm_sum_smul_toLp_eq P hB hfin hq_top hW hWmem, ← hc_def, norm_inv,
      Real.norm_of_nonneg hc.le]
    field_simp
  exact ⟨f.extendOfIsometry he hf⟩

/-- **`L^q` of a separable measure inside `Lᵖ`.** Let `1 ≤ p < q ≤ 2`. For every separable measure
`ν`, the real space `L^q(ν)` embeds linearly and isometrically into `Lᵖ(P)` for every atomless
standard Borel probability space `(Ω, P)`: the indicators of the sets of finite measure in a
countable measure-dense family span a dense subspace of `L^q(ν)`
(`MeasureTheory.Measure.MeasureDense.topologicalClosure_span_indicatorConstLp_eq_top`). -/
theorem exists_linearIsometry_Lp_Lp_real_of_isSeparable {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsSeparable ν] (hpq : p < q) (hq : q ≤ 2) :
    Nonempty (Lp ℝ q ν →ₗᵢ[ℝ] Lp ℝ p P) := by
  have hq_top : q ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hq
  obtain ⟨𝒜, h𝒜c, h𝒜⟩ := exists_countable_measureDense ν
  let ι := {s : Set S // s ∈ 𝒜 ∧ ν s ≠ ∞}
  have : Countable ι := (h𝒜c.mono (s₁ := {s | s ∈ 𝒜 ∧ ν s ≠ ∞}) fun _ h ↦ h.1).to_subtype
  have hB (s : ι) : MeasurableSet s.val := h𝒜.measurable s.val s.property.1
  refine P.exists_linearIsometry_Lp_Lp_real_of_dense_span ν hB (fun s ↦ s.property.2) ?_ hpq hq
  -- The indicators of the members of `𝒜` of finite measure span a dense subspace.
  have hD : (Submodule.span ℝ {(1 : ℝ)}).topologicalClosure = ⊤ :=
    eq_top_mono (Submodule.le_topologicalClosure _) Ideal.span_singleton_one
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff,
    ← h𝒜.topologicalClosure_span_indicatorConstLp_eq_top hq_top hD]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
  rintro - ⟨s, hs, -, hμs, c, rfl, rfl⟩
  exact Submodule.subset_span ⟨⟨s, hs, hμs⟩, rfl⟩

/-- **Lebesgue spaces inside Lebesgue spaces.** Let `(Ω', P')` be a standard Borel probability
space and `(Ω, P)` an atomless one. If `1 ≤ p ≤ q ≤ 2`, or `q = 2` and `p` is finite, then the
real space `L^q(P')` embeds linearly and isometrically into `Lᵖ(P)`. This applies in particular
to `L^q(0, 1)` inside `Lᵖ(0, 1)`. -/
theorem exists_linearIsometry_Lp_Lp_real_of_nullSingleton {Ω' : Type*} [MeasurableSpace Ω']
    [StandardBorelSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (h : (p ≤ q ∧ q ≤ 2) ∨ (q = 2 ∧ p ≠ ∞)) : Nonempty (Lp ℝ q P' →ₗᵢ[ℝ] Lp ℝ p P) := by
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · -- `p < q ≤ 2`: the probability measure `P'` is separable.
    exact P.exists_linearIsometry_Lp_Lp_real_of_isSeparable P' hlt
      (h.elim And.right fun h ↦ h.1.le)
  · -- `p = q`: compose with a measure-preserving map from `(Ω, P)` onto `(Ω', P')`.
    obtain ⟨T, hT⟩ := exists_measurePreserving_of_nullSingleton P P'
    exact ⟨Lp.compMeasurePreservingₗᵢ ℝ T hT⟩
  · -- `2 = q < p < ∞`: the Gaussian embedding of `L²`.
    obtain ⟨rfl, hp⟩ := h.resolve_left fun h ↦ lt_irrefl _ (h.1.trans_lt hgt)
    exact P.exists_linearIsometry_Lp_two_Lp_real_of_nullSingleton P' hp

end MeasureTheory.Measure
