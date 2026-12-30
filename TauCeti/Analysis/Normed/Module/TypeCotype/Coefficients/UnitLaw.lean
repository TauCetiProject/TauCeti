/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Normed.Module.TypeCotype.Coefficients
import TauCeti.Analysis.Normed.Module.TypeCotype.Symmetric
import TauCeti.Analysis.Normed.Module.TypeCotype.Synthesis.Comparison
import TauCeti.Analysis.Normed.Module.TypeCotype.Synthesis.Randomized
import TauCeti.Probability.Process.JohnNirenberg.UnitSum
import TauCeti.Probability.RandomSums.UnitRandomization

/-!
# Function coefficients at an arbitrary inner moment

Let `u` be a unit probability law on `𝕜 = ℝ` or `ℂ`, such as uniform signs or phases, and write
`H_a(x) = lawNorm u a x` for the `Lᵃ` norm of the random sum `∑ i, uᵢ xᵢ`. For scalar functions
`fᵢ` on a measure space, this file bounds the `Lᵇ` norm in `t` of the random norm
`H_a((fᵢ(t) xᵢ)ᵢ)` by `H_2(x)` times the largest `Lᵇ` norm of the `fᵢ`, for every finite `a`, in
three situations:

* `E` has cotype `1 ≤ q < b`;
* `b = ∞`, for every normed space `E`;
* `E` has cotype `2` and `b = 2`.

The constant depends on `u`, `E` and the exponents only
(`TauCeti.TypeCotype.exists_eLpNorm_lawNorm_smul_le`). Without the endpoint `b = q = 2` this is
`TauCeti.TypeCotype.eLpNorm_lawNorm_smul_le`, or the contraction principle for `b = ∞`, combined
with the comparison of moments for unit laws. At the endpoint the randomized synthesis estimate for
Gaussian cotype two replaces the first of these, and Gaussian sums are bounded by unit sums.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.2, pp. 77–85.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {u : Measure 𝕜} [IsProbabilityMeasure u] {a b q : ℝ≥0∞}

/-- The function `t ↦ H_a((fᵢ(t) xᵢ)ᵢ)` is almost everywhere strongly measurable if the
coefficients have finite `Lᵇ` seminorms. -/
private theorem aestronglyMeasurable_lawNorm_smul {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype ι] {f : ι → Ω → 𝕜} {A : ℝ≥0} (hf : ∀ i, eLpNorm (f i) b μ ≤ A)
    (x : ι → E) :
    AEStronglyMeasurable (fun t ↦ lawNorm u a (fun i ↦ f i t • x i)) μ :=
  ((measurable_lawNorm_smul x).comp_aemeasurable (AEMeasurable.of_eval fun i ↦
    (aestronglyMeasurable_of_eLpNorm_ne_top
      (ne_top_of_le_ne_top ENNReal.coe_ne_top (hf i))).aemeasurable)).aestronglyMeasurable

universe v w

/-- The estimate for `b = ∞`, at an inner moment `a ≥ 1`. -/
private theorem eLpNorm_top_lawNorm_smul_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] (hu : IsUnitLaw u) (ha : 1 ≤ a) {f : ι → Ω → 𝕜} {A : ℝ≥0}
    (hf : ∀ i, eLpNorm (f i) ∞ μ ≤ A) (x : ι → E) :
    eLpNorm (fun t ↦ lawNorm u a (fun i ↦ f i t • x i)) ∞ μ ≤ A * lawNorm u a x := by
  rw [eLpNorm_exponent_top (aestronglyMeasurable_lawNorm_smul hf x)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  have hbd (i : ι) : ∀ᵐ t ∂μ, ‖f i t‖ ≤ A := by
    have hfi := aestronglyMeasurable_of_eLpNorm_ne_top
      (ne_top_of_le_ne_top ENNReal.coe_ne_top (hf i))
    have h := hf i
    rw [eLpNorm_exponent_top hfi] at h
    filter_upwards [ae_le_eLpNormEssSup (f := f i) (μ := μ)] with t ht
    rw [← coe_nnNorm, NNReal.coe_le_coe, ← ENNReal.coe_le_coe, ← eNorm_eq_nnNorm]
    exact ht.trans h
  filter_upwards [ae_all_iff.2 hbd] with t ht
  rw [eNorm_eq_self]
  exact lawNorm_smul_le_of_forall_norm_le hu.symmetricLaw ha (a := fun i ↦ f i t) ht x

/-- The endpoint estimate at cotype two. -/
private theorem eLpNorm_two_lawNorm_smul_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] (hu : IsUnitLaw u) {C : ℝ≥0} (hC : cot E u 2 2 ≤ C) {f : ι → Ω → 𝕜} {A : ℝ≥0}
    (hf : ∀ i, eLpNorm (f i) 2 μ ≤ A) (x : ι → E) :
    eLpNorm (fun t ↦ lawNorm u 2 (fun i ↦ f i t • x i)) 2 μ ≤
      C * A * (ENNReal.ofReal (4 * √(Real.log (2 * C))) * lawNorm u 2 x) := by
  obtain ⟨g, hg⟩ := exists_isStandardGaussianLaw (𝕜 := 𝕜)
  have := hg.isProbabilityMeasure
  have hCg : cot E g 2 2 ≤ C := by
    have h := eLpNorm_mul_cot_le_cot (E := E) hg.symmetricLaw hu.ae_norm_eq_one one_le_two
    rw [hg.eLpNorm_id_two, one_mul] at h
    exact h.trans hC
  have h := hg.eLpNorm_lawNorm_smul_le_cot_mul_lawNorm (hu.memLp_id 2) hu.integral_id hf x
  rw [hu.eLpNorm_id two_ne_zero, mul_one] at h
  exact h.trans (mul_le_mul' (mul_le_mul' hCg le_rfl)
    (lawNorm_two_le_four_mul_sqrt_log_mul hg hu hCg x))

/-- The estimate for cotype `q < b < ∞`, at the inner moment `q`. -/
private theorem exists_eLpNorm_lawNorm_smul_le_of_lt (hu : IsUnitLaw u) (hq : 1 ≤ q)
    (hqb : q < b) (hb : b ≠ ∞) (hcot : cot E u q q < ∞) :
    ∃ C : ℝ≥0, ∀ {Ω : Type w} [MeasurableSpace Ω] (μ : Measure Ω) {ι : Type v} [Fintype ι]
      (f : ι → Ω → 𝕜) (x : ι → E) (A : ℝ≥0), (∀ i, eLpNorm (f i) b μ ≤ A) →
        eLpNorm (fun t ↦ lawNorm u q (fun i ↦ f i t • x i)) b μ ≤ C * A * lawNorm u 2 x := by
  obtain ⟨K, hK⟩ := hu.exists_forall_momentBound hqb.ne_top one_le_two
  obtain ⟨q, rfl⟩ : ∃ q' : ℝ, q = .ofReal q' := ⟨q.toReal, (ENNReal.ofReal_toReal hqb.ne_top).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b' : ℝ, b = .ofReal b' := ⟨b.toReal, (ENNReal.ofReal_toReal hb).symm⟩
  have hq₁ : 1 ≤ q := ENNReal.one_le_ofReal.1 hq
  have hqb' : q < b := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).1 hqb
  let L : ℝ≥0 := (q ^ (1 / q) * lorentzEmbeddingConstant q b).toNNReal
  let C : ℝ≥0 := (cot E u (.ofReal q) (.ofReal q)).toNNReal
  refine ⟨L * C * K, fun μ ι _ f x A hf ↦ ?_⟩
  calc _ ≤ L * C * lawNorm u (.ofReal q) x * ⨆ i, eLpNorm (f i) (.ofReal b) μ :=
        eLpNorm_lawNorm_smul_le hu.symmetricLaw (hu.ae_norm_eq_one.mono fun _ h ↦ h.le) hq₁ hqb'
          (ENNReal.coe_toNNReal hcot.ne).ge f x
    _ ≤ L * C * (K * lawNorm u 2 x) * A := by
        gcongr
        · simpa only [lawNorm_def] using (hK E).eLpNorm_sum_smul_le x
        · exact iSup_le hf
    _ = _ := by push_cast; ring

variable (E) in
/-- **Function coefficients at an arbitrary inner moment.** Let `u` be a unit probability law and
`a < ∞`. Suppose that `E` has cotype `q` for `u` with `1 ≤ q < b`, or that `b = ∞`, or that `E` has
cotype `q = 2` and `b = 2`. Then there is a finite constant `C` such that for scalar functions `fᵢ`
on any measure space with `‖fᵢ‖_b ≤ A` and vectors `xᵢ` of `E`,
`‖t ↦ H_a((fᵢ(t) xᵢ)ᵢ)‖_b ≤ C A H_2(x)`, where `H_a = lawNorm u a`. -/
theorem exists_eLpNorm_lawNorm_smul_le (hu : IsUnitLaw u) (ha : a ≠ ∞)
    (h : (1 ≤ q ∧ q < b ∧ cot E u q q < ∞) ∨ b = ∞ ∨ (b = 2 ∧ cot E u 2 2 < ∞)) :
    ∃ C : ℝ≥0, ∀ {Ω : Type w} [MeasurableSpace Ω] (μ : Measure Ω) {ι : Type v} [Fintype ι]
      (f : ι → Ω → 𝕜) (x : ι → E) (A : ℝ≥0), (∀ i, eLpNorm (f i) b μ ≤ A) →
        eLpNorm (fun t ↦ lawNorm u a (fun i ↦ f i t • x i)) b μ ≤ C * A * lawNorm u 2 x := by
  -- It suffices to prove the estimate for one inner moment `c ≥ 1`.
  suffices H : ∃ c : ℝ≥0∞, 1 ≤ c ∧ ∃ C : ℝ≥0, ∀ {Ω : Type w} [MeasurableSpace Ω] (μ : Measure Ω)
      {ι : Type v} [Fintype ι] (f : ι → Ω → 𝕜) (x : ι → E) (A : ℝ≥0),
      (∀ i, eLpNorm (f i) b μ ≤ A) →
        eLpNorm (fun t ↦ lawNorm u c (fun i ↦ f i t • x i)) b μ ≤ C * A * lawNorm u 2 x by
    obtain ⟨c, hc, C, hC⟩ := H
    obtain ⟨K, hK⟩ := hu.exists_forall_momentBound ha hc
    refine ⟨K * C, fun μ ι _ f x A hf ↦ ?_⟩
    calc eLpNorm (fun t ↦ lawNorm u a (fun i ↦ f i t • x i)) b μ
        ≤ K * eLpNorm (fun t ↦ lawNorm u c (fun i ↦ f i t • x i)) b μ :=
          eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' b (aestronglyMeasurable_lawNorm_smul hf x)
            (.of_forall fun t ↦ by
              simpa only [eNorm_eq_self, lawNorm_def] using
                (hK E).eLpNorm_sum_smul_le fun i ↦ f i t • x i)
      _ ≤ K * (C * A * lawNorm u 2 x) := by gcongr; exact hC μ f x A hf
      _ = _ := by push_cast; ring
  rcases eq_or_ne b ∞ with rfl | hb
  · exact ⟨2, one_le_two, 1, fun μ ι _ f x A hf ↦ by
      simpa using eLpNorm_top_lawNorm_smul_le hu one_le_two hf x⟩
  rcases h with ⟨hq, hqb, hcot⟩ | rfl | ⟨rfl, hcot⟩
  · exact ⟨q, hq, exists_eLpNorm_lawNorm_smul_le_of_lt hu hq hqb hb hcot⟩
  · exact absurd rfl hb
  · refine ⟨2, one_le_two, (cot E u 2 2).toNNReal *
      (4 * √(Real.log (2 * (cot E u 2 2).toNNReal))).toNNReal, fun μ ι _ f x A hf ↦ ?_⟩
    refine (eLpNorm_two_lawNorm_smul_le hu (ENNReal.coe_toNNReal hcot.ne).ge hf x).trans_eq ?_
    rw [ENNReal.ofReal]
    push_cast
    ring

end TauCeti.TypeCotype
