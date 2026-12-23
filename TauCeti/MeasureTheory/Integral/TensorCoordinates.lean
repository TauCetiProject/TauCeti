/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Module.BoundedCoefficients
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-!
# Independent tensor coordinate experiments

For an outer coordinate family `x i` and inner vectors `b i t`, the tensor coordinate norm
is the norm of the sum of `‖b i t‖ • x i`. Sampling an independent inner experiment for each
outer coordinate gives a lower integral estimate: if all inner experiments have mean norm
`M`, the averaged tensor norm is at least `M` times the outer norm. The same estimate holds
after integrating the outer coefficients on a second measure space.

For a sign-invariant outer family, uniformly bounded inner experiments give the corresponding
upper essential-supremum estimate. These are the numerator and denominator estimates for
multiplication of coordinate Stein constants. Independence is used only through the product
law of the inner samples; the inner spaces and laws may differ between coordinates.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, Theorem 3.5, equations (10)–(12).
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {T : ι → Type*} [∀ i, MeasurableSpace (T i)]
  {ν : (i : ι) → Measure (T i)} [∀ i, IsProbabilityMeasure (ν i)]
  {Y : ι → Type*} [∀ i, SeminormedAddCommGroup (Y i)]
  (x : ι → E) {b : (i : ι) → T i → Y i}

/-- Independent inner coordinate experiments with a common mean norm give the product
lower bound for the averaged tensor coordinate norm. No unconditionality is needed. -/
theorem mul_norm_sum_le_integral_norm_sum_comp_eval
    (hb : ∀ i, Integrable (fun t ↦ ‖b i t‖) (ν i)) {M : ℝ}
    (hM : ∀ i, ∫ t, ‖b i t‖ ∂ν i = M) :
    M * ‖∑ i, x i‖ ≤ ∫ t, ‖∑ i, ‖b i (t i)‖ • x i‖ ∂Measure.pi ν := by
  have hint (i : ι) : Integrable
      (fun t : (i : ι) → T i ↦ ‖b i (t i)‖ • x i) (Measure.pi ν) :=
    (integrable_comp_eval (hb i)).smul_const (x i)
  calc
    _ ≤ ‖M • ∑ i, x i‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _)
    _ = ‖∫ t, ∑ i, ‖b i (t i)‖ • x i ∂Measure.pi ν‖ := by
      rw [integral_finsetSum _ (fun i _ ↦ hint i)]
      simp only [integral_smul_const, integral_comp_eval (hb _).aestronglyMeasurable,
        hM, Finset.smul_sum]
    _ ≤ _ := norm_integral_le_integral_norm _

variable {Ω 𝕜 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]

/-- Averaging also over the outer experiment preserves the product lower bound. Only the
scalar coefficients and inner norms must be integrable; no unconditionality is needed. -/
theorem mul_integral_norm_sum_le_integral_integral_norm_sum_comp_eval
    (hb : ∀ i, Integrable (fun t ↦ ‖b i t‖) (ν i)) {M : ℝ}
    (hM : ∀ i, ∫ t, ‖b i t‖ ∂ν i = M) {a : ι → Ω → 𝕜}
    (ha : ∀ i, Integrable (a i) μ) :
    M * (∫ ω, ‖∑ i, a i ω • x i‖ ∂μ) ≤
      ∫ ω, ∫ t, ‖∑ i, ‖b i (t i)‖ • a i ω • x i‖ ∂Measure.pi ν ∂μ := by
  have houter : Integrable (fun ω ↦ ‖∑ i, a i ω • x i‖) μ :=
    (integrable_finsetSum _ fun i _ ↦ (ha i).smul_const (x i)).norm
  have hprod : Integrable (fun z : Ω × ((i : ι) → T i) ↦
      ∑ i, ‖b i (z.2 i)‖ • a i z.1 • x i) (μ.prod (Measure.pi ν)) := by
    apply integrable_finsetSum
    intro i _
    exact ((ha i).smul_prod ((integrable_comp_eval (hb i)).smul_const (x i))).congr
      (.of_forall fun z ↦ (smul_comm (‖b i (z.2 i)‖) (a i z.1) (x i)).symm)
  rw [← integral_const_mul]
  exact integral_mono (houter.const_mul M) hprod.norm.integral_prod_left
    (fun ω ↦ mul_norm_sum_le_integral_norm_sum_comp_eval (fun i ↦ a i ω • x i) hb hM)

omit [CompleteSpace E] [SMulCommClass ℝ 𝕜 E] in
/-- Uniformly bounded inner coordinate experiments give the product upper bound for
all outer `Lᵖ` seminorms, including the essential supremum. The outer coordinate family
is invariant under real signs; the coefficients need not be bounded or integrable. -/
theorem eLpNorm_sum_norm_smul_comp_eval_le
    (hx : ∀ (c : ι → 𝕜) (ε : ι → ℝ), (∀ i, ‖ε i‖ = 1) →
      ‖∑ i, ε i • c i • x i‖ = ‖∑ i, c i • x i‖)
    (hb : ∀ i, AEStronglyMeasurable (fun t ↦ ‖b i t‖) (ν i)) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ i, ∀ᵐ t ∂ν i, ‖b i t‖ ≤ B) {a : ι → Ω → 𝕜}
    (ha : ∀ i, AEStronglyMeasurable (a i) μ) (p : ℝ≥0∞) :
    eLpNorm (fun z : Ω × ((i : ι) → T i) ↦
      ∑ i, ‖b i (z.2 i)‖ • a i z.1 • x i) p (μ.prod (Measure.pi ν)) ≤
        ENNReal.ofReal B * eLpNorm (fun ω ↦ ∑ i, a i ω • x i) p μ := by
  have heval (i : ι) : AEStronglyMeasurable
      (fun t : (i : ι) → T i ↦ ‖b i (t i)‖) (Measure.pi ν) :=
    (hb i).comp_measurePreserving (measurePreserving_eval ν i)
  have hmeas : AEStronglyMeasurable (fun z : Ω × ((i : ι) → T i) ↦
      ∑ i, ‖b i (z.2 i)‖ • a i z.1 • x i) (μ.prod (Measure.pi ν)) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      ((heval i).comp_snd).smul ((ha i).comp_fst.smul_const (x i))
  have hall : ∀ᵐ t ∂Measure.pi ν, ∀ i, ‖b i (t i)‖ ≤ B := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval ν i).quasiMeasurePreserving.ae (hbound i)
  have hle : ∀ᵐ z ∂μ.prod (Measure.pi ν),
      ‖∑ i, ‖b i (z.2 i)‖ • a i z.1 • x i‖ ≤ B * ‖∑ i, a i z.1 • x i‖ := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hall] with z hz
    have h := norm_sum_smul_le_of_forall_norm_eq_one (𝕜 := ℝ)
      (s := Finset.univ) (v := fun i ↦ a i z.1 • x i)
      (fun ε hε ↦ (hx (fun i ↦ a i z.1) ε hε).le) hB
      (a := fun i ↦ ‖b i (z.2 i)‖) (fun i _ ↦ by simpa using hz i)
    exact h
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas hle p
  have hfst : eLpNorm (fun z : Ω × ((i : ι) → T i) ↦ ∑ i, a i z.1 • x i)
      p (μ.prod (Measure.pi ν)) = eLpNorm (fun ω ↦ ∑ i, a i ω • x i) p μ :=
    eLpNorm_comp_measurePreserving
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        (ha i).smul_const (x i)) measurePreserving_fst
  exact h.trans_eq (congrArg (ENNReal.ofReal B * ·) hfst)

end TauCeti
