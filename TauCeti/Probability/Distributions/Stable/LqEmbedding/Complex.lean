/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import TauCeti.Probability.Distributions.Stable.RandomMeasure.Complex
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.DenseSpan
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport
import TauCeti.Probability.Distributions.Gaussian.HilbertEmbedding
import TauCeti.Probability.HasLaw

/-!
# Complex Lebesgue spaces embedded isometrically into lower exponents

For `1 ≤ p < q < 2`, a separable measure `ν` admits a complex linear isometric embedding
`L^q(ν) → Lᵖ(P)` for every atomless standard Borel probability space `(Ω, P)`. An isotropic
complex `q`-stable random measure sends each finite combination of indicators to a random
variable whose `Lᵖ` norm is its `L^q(ν)` norm times a positive constant. Normalizing gives an
isometry on the dense span, and Mathlib's `LinearMap.extendOfIsometry` extends it to `L^q(ν)`.

For standard Borel probability source spaces, the equal-exponent case follows by transport.
The Gaussian embedding of `L²` covers `q = 2` at every finite `p`, giving in particular the
complex linear isometric embedding of `L^q(0,1)` into `Lᵖ(0,1)` for `1 ≤ p ≤ q ≤ 2`.

## References

* T. H. McNicholl, *Continuous logic and embeddings of Lebesgue spaces*, Theorems 1.2 and 2.3,
  arXiv:1805.11561.
* G. Samorodnitsky and M. S. Taqqu, *Stable Non-Gaussian Random Processes*, Chapman & Hall,
  1994, §3.5 (integration against stable random measures).
* The dense-span extension argument adapts the real construction by the Tau Ceti contributors
  in https://github.com/TauCetiProject/TauCeti/pull/55070, using the isotropic complex law.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P] [NullSingletonClass P] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] [NullSingletonClass P] [Fact (1 ≤ p)] in
/-- A finite combination of the increments of an isotropic complex stable random measure has `Lᵖ`
norm equal to the `Lᵖ` norm of the standard isotropic complex stable law times the `L^q` norm of
the corresponding combination of indicators. -/
private theorem norm_sum_smul_toLp_eq {S : Type*} [MeasurableSpace S] {ν : Measure S}
    {ι : Type*} {B : ι → Set S} (hB : ∀ i, MeasurableSet (B i))
    (hfin : ∀ i, ν (B i) ≠ ∞) (hq : q ≠ ∞) {W : ι → Ω → ℂ}
    (hW : ∀ (s : Finset ι) (t : ι → ℂ), HasLaw (fun ω ↦ ∑ i ∈ s, t i * W i ω)
      ((isotropicComplexStableMeasure q.toReal).map fun z ↦
        (((eLpNorm (fun x ↦ ∑ i ∈ s, t i * (B i).indicator 1 x)
          (ENNReal.ofReal q.toReal) ν).toNNReal : ℝ≥0) : ℂ) * z) P)
    (hWmem : ∀ i, MemLp (W i) p P) (s : Finset ι) (t : ι → ℂ) :
    ‖∑ i ∈ s, t i • (hWmem i).toLp (W i)‖ =
      (eLpNorm id p (isotropicComplexStableMeasure q.toReal)).toReal *
      ‖∑ i ∈ s, t i • indicatorConstLp q (hB i).nullMeasurableSet (hfin i) (1 : ℂ)‖ := by
  have h := hW s t
  have hv : eLpNorm (fun x ↦ ∑ i ∈ s, t i * (B i).indicator 1 x) q ν =
      ‖∑ i ∈ s, t i • indicatorConstLp q (hB i).nullMeasurableSet (hfin i) (1 : ℂ)‖ₑ := by
    rw [Lp.eNorm_sum_smul_eq_eLpNorm]
    refine eLpNorm_congr_ae ?_
    filter_upwards [(Filter.eventually_all_finset s).2 fun i _ ↦ indicatorConstLp_coeFn (p := q)
      (hs := (hB i).nullMeasurableSet) (hμs := hfin i) (c := (1 : ℂ))] with x hx
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [hx i hi, smul_eq_mul, Pi.one_def]
  have hw : (fun ω ↦ ∑ i ∈ s, t i • (hWmem i).toLp (W i) ω) =ᵐ[P]
      fun ω ↦ ∑ i ∈ s, t i * W i ω := by
    filter_upwards [(Filter.eventually_all_finset s).2 fun i _ ↦ (hWmem i).coeFn_toLp] with ω hω
    exact Finset.sum_congr rfl fun i hi ↦ by simp only [hω i hi, smul_eq_mul]
  rw [Lp.norm_sum_smul_eq_toReal_eLpNorm, eLpNorm_congr_ae hw,
    h.eLpNorm_eq_enorm_mul_of_map_mul, ENNReal.ofReal_toReal hq, hv]
  simp [ENNReal.toReal_mul, mul_comm]

/-- **`L^q` inside `Lᵖ` through a stable random measure.** Let `1 ≤ p < q < 2`. If the indicators
of countably many sets of finite `ν`-measure span a dense subspace of the complex space `L^q(ν)`,
then `L^q(ν)` embeds linearly and isometrically into `Lᵖ(P)` for every atomless standard Borel
probability space `(Ω, P)`. -/
theorem exists_linearIsometry_Lp_Lp_complex_of_dense_span {S : Type*} [MeasurableSpace S]
    (ν : Measure S) {ι : Type*} [Countable ι] {B : ι → Set S} (hB : ∀ i, MeasurableSet (B i))
    (hfin : ∀ i, ν (B i) ≠ ∞)
    (hdense : Dense (Submodule.span ℂ (Set.range fun i ↦
      indicatorConstLp q (hB i).nullMeasurableSet (hfin i) (1 : ℂ)) : Set (Lp ℂ q ν)))
    (hpq : p < q) (hq : q < 2) :
    Nonempty (Lp ℂ q ν →ₗᵢ[ℂ] Lp ℂ p P) := by
  have hq_top : q ≠ ∞ := ne_top_of_lt hq
  have hp : p ≠ ∞ := ne_top_of_lt hpq
  have hα : q.toReal ∈ Ioo 0 2 :=
    ⟨ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq_top,
      by simpa using ENNReal.toReal_strict_mono ENNReal.ofNat_ne_top hq⟩
  have hmoment := memLp_id_isotropicComplexStableMeasure hα hp
    (ENNReal.toReal_strict_mono hq_top hpq)
  have hmem (s : ℝ≥0) : MemLp id p ((isotropicComplexStableMeasure q.toReal).map
      fun z ↦ (s : ℂ) * z) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2 (hmoment.const_mul _)
  set c := (eLpNorm id p (isotropicComplexStableMeasure q.toReal)).toReal with hc_def
  have hc : 0 < c := toReal_eLpNorm_id_isotropicComplexStableMeasure_pos hα
    (zero_lt_one.trans_le Fact.out).ne' hp (ENNReal.toReal_strict_mono hq_top hpq)
  obtain ⟨W, -, hW⟩ :=
    P.exists_hasLaw_sum_mul_isotropicComplexStableMeasure_of_nullSingleton (ν := ν) hα hB hfin
  have hWmem (i : ι) : MemLp (W i) p P := by
    have h := hW {i} 1
    simp only [Finset.sum_singleton, Pi.one_apply, one_mul] at h
    exact h.memLp (hmem _)
  -- `1_{B i} ↦ c⁻¹ W i` preserves the norms of finite combinations.
  let e : (ι →₀ ℂ) →ₗ[ℂ] Lp ℂ q ν :=
    Finsupp.linearCombination ℂ fun i ↦ indicatorConstLp q (hB i).nullMeasurableSet (hfin i) 1
  let f : (ι →₀ ℂ) →ₗ[ℂ] Lp ℂ p P :=
    (c⁻¹ : ℂ) • Finsupp.linearCombination ℂ fun i ↦ (hWmem i).toLp (W i)
  have he : DenseRange e := by
    rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination]
    exact hdense
  have hf (a : ι →₀ ℂ) : ‖f a‖ = ‖e a‖ := by
    simp only [f, e, LinearMap.smul_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      norm_smul, norm_sum_smul_toLp_eq P hB hfin hq_top hW hWmem, ← hc_def, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hc.le]
    field_simp
  exact ⟨f.extendOfIsometry he hf⟩

/-- **`L^q` of a separable measure inside `Lᵖ`.** Let `1 ≤ p < q < 2`. For every separable measure
`ν`, the complex space `L^q(ν)` embeds linearly and isometrically into `Lᵖ(P)` for every atomless
standard Borel probability space `(Ω, P)`: the indicators of the sets of finite measure in a
countable measure-dense family span a dense subspace of `L^q(ν)`
(`MeasureTheory.Measure.MeasureDense.topologicalClosure_span_indicatorConstLp_eq_top`). -/
theorem exists_linearIsometry_Lp_Lp_complex_of_isSeparable {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsSeparable ν] (hpq : p < q) (hq : q < 2) :
    Nonempty (Lp ℂ q ν →ₗᵢ[ℂ] Lp ℂ p P) := by
  have hq_top : q ≠ ∞ := ne_top_of_lt hq
  obtain ⟨𝒜, h𝒜c, h𝒜⟩ := exists_countable_measureDense ν
  let ι := {s : Set S // s ∈ 𝒜 ∧ ν s ≠ ∞}
  have : Countable ι := (h𝒜c.mono (s₁ := {s | s ∈ 𝒜 ∧ ν s ≠ ∞}) fun _ h ↦ h.1).to_subtype
  have hB (s : ι) : MeasurableSet s.val := h𝒜.measurable s.val s.property.1
  refine P.exists_linearIsometry_Lp_Lp_complex_of_dense_span ν hB (fun s ↦ s.property.2) ?_ hpq hq
  -- The indicators of the members of `𝒜` of finite measure span a dense subspace.
  have hD : (Submodule.span ℂ {(1 : ℂ)}).topologicalClosure = ⊤ :=
    eq_top_mono (Submodule.le_topologicalClosure _) Ideal.span_singleton_one
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff,
    ← h𝒜.topologicalClosure_span_indicatorConstLp_eq_top hq_top hD]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
  rintro - ⟨s, hs, -, hμs, c, rfl, rfl⟩
  exact Submodule.subset_span ⟨⟨s, hs, hμs⟩, rfl⟩

/-- **Lebesgue spaces inside Lebesgue spaces.** Let `(Ω', P')` be a standard Borel probability
space and `(Ω, P)` an atomless one. If `1 ≤ p ≤ q ≤ 2`, or `q = 2` and `p` is finite, then the
complex space `L^q(P')` embeds linearly and isometrically into `Lᵖ(P)`. This applies in particular
to `L^q(0, 1)` inside `Lᵖ(0, 1)`. -/
theorem exists_linearIsometry_Lp_Lp_complex_of_nullSingleton {Ω' : Type*} [MeasurableSpace Ω']
    [StandardBorelSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (h : (p ≤ q ∧ q ≤ 2) ∨ (q = 2 ∧ p ≠ ∞)) : Nonempty (Lp ℂ q P' →ₗᵢ[ℂ] Lp ℂ p P) := by
  by_cases hq : q = 2
  · subst q
    have hp : p ≠ ∞ := h.elim (fun h ↦ ne_top_of_le_ne_top ENNReal.ofNat_ne_top h.1) And.right
    exact P.exists_linearIsometry_Lp_two_Lp_complex_of_nullSingleton P' hp
  have hrange : p ≤ q ∧ q < 2 := by
    obtain h | h := h
    · exact ⟨h.1, lt_of_le_of_ne h.2 hq⟩
    · exact (hq h.1).elim
  rcases hrange.1.eq_or_lt with rfl | hlt
  · obtain ⟨T, hT⟩ := exists_measurePreserving_of_nullSingleton P P'
    exact ⟨Lp.compMeasurePreservingₗᵢ ℂ T hT⟩
  · exact P.exists_linearIsometry_Lp_Lp_complex_of_isSeparable P' hlt hrange.2

end MeasureTheory.Measure
