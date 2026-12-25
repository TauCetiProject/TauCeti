/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Normed.Module.BoundedCoefficients
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bochner.Finset

/-!
# Independent tensor coordinate experiments

For an outer coordinate family `x i` and real inner weights `r i t`, consider the norm
of the sum of `r i t • x i`. Sampling an independent inner experiment for each outer
coordinate gives a lower integral estimate: if all inner weights have mean `M`, the
averaged norm is at least `M` times the outer norm. The same estimate holds for integrable
vector-valued outer functions on a second measure space. Taking `r i t = ‖b i t‖` gives
the tensor coordinate norm used for multiplication of coordinate Stein constants.

For an outer family whose signed sums are bounded by its unsigned sum almost everywhere,
uniformly bounded inner weights give the corresponding upper estimate at every extended
exponent, including the essential supremum. Signs are represented by `ℤˣ`, as in the
coordinate Stein inequalities. These are the numerator and denominator estimates for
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
  {T : ι → Type*} [∀ i, MeasurableSpace (T i)]
  {ν : (i : ι) → Measure (T i)} [∀ i, IsProbabilityMeasure (ν i)]
  {r : (i : ι) → T i → ℝ}

/-- Independent real inner weights with a common mean give the product lower bound for
the averaged norm of a weighted coordinate sum. No unconditionality or completeness is needed. -/
theorem mul_norm_sum_le_integral_norm_sum_comp_eval (x : ι → E)
    (hr : ∀ i, Integrable (r i) (ν i)) {M : ℝ}
    (hM : ∀ i, ∫ t, r i t ∂ν i = M) :
    M * ‖∑ i, x i‖ ≤ ∫ t, ‖∑ i, r i (t i) • x i‖ ∂Measure.pi ν := by
  calc
    _ ≤ ‖M • ∑ i, x i‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _)
    _ = ‖∑ i, (∫ t, r i (t i) ∂Measure.pi ν) • x i‖ := by
      simp only [integral_comp_eval (hr _).aestronglyMeasurable, hM, Finset.smul_sum]
    _ ≤ _ := norm_sum_integral_smul_le_integral_norm
      (fun i ↦ integrable_comp_eval (hr i)) x

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ι → Ω → E}

/-- Averaging also over integrable vector-valued outer functions preserves the product
lower bound. No unconditionality or completeness is needed. -/
theorem mul_integral_norm_sum_le_integral_integral_norm_sum_comp_eval
    (hr : ∀ i, Integrable (r i) (ν i)) {M : ℝ}
    (hM : ∀ i, ∫ t, r i t ∂ν i = M) (hf : ∀ i, Integrable (f i) μ) :
    M * (∫ ω, ‖∑ i, f i ω‖ ∂μ) ≤
      ∫ ω, ∫ t, ‖∑ i, r i (t i) • f i ω‖ ∂Measure.pi ν ∂μ := by
  have houter : Integrable (fun ω ↦ ‖∑ i, f i ω‖) μ :=
    (integrable_finsetSum _ fun i _ ↦ hf i).norm
  have hprod : Integrable (fun z : Ω × ((i : ι) → T i) ↦
      ∑ i, r i (z.2 i) • f i z.1) (μ.prod (Measure.pi ν)) := by
    apply integrable_finsetSum
    intro i _
    exact Integrable.op_fst_snd (op := fun v r ↦ r • v)
      (continuous_snd.smul continuous_fst)
      ⟨1, fun v r ↦ by simp [norm_smul, mul_comm]⟩
      (hf i) (integrable_comp_eval (hr i))
  rw [← integral_const_mul]
  exact integral_mono (houter.const_mul M) hprod.norm.integral_prod_left
    (fun ω ↦ mul_norm_sum_le_integral_norm_sum_comp_eval (fun i ↦ f i ω) hr hM)

/-- Uniformly bounded real inner weights give the product upper bound for all outer
`Lᵖ` seminorms, including the essential supremum. Signed outer sums need only be bounded
by the unsigned sum almost everywhere; outer functions need not be bounded or integrable. -/
theorem eLpNorm_sum_smul_comp_eval_le
    (hx : ∀ᵐ ω ∂μ, ∀ ε : ι → ℤˣ, ‖∑ i, ε i • f i ω‖ ≤ ‖∑ i, f i ω‖)
    (hr : ∀ i, AEStronglyMeasurable (r i) (ν i)) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ i, ∀ᵐ t ∂ν i, |r i t| ≤ B)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (p : ℝ≥0∞) :
    eLpNorm (fun z : Ω × ((i : ι) → T i) ↦
      ∑ i, r i (z.2 i) • f i z.1) p (μ.prod (Measure.pi ν)) ≤
        ENNReal.ofReal B * eLpNorm (fun ω ↦ ∑ i, f i ω) p μ := by
  have heval (i : ι) : AEStronglyMeasurable
      (fun t : (i : ι) → T i ↦ r i (t i)) (Measure.pi ν) :=
    (hr i).comp_measurePreserving (measurePreserving_eval ν i)
  have hmeas : AEStronglyMeasurable (fun z : Ω × ((i : ι) → T i) ↦
      ∑ i, r i (z.2 i) • f i z.1) (μ.prod (Measure.pi ν)) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      ((heval i).comp_snd).smul ((hf i).comp_fst)
  have hall := Measure.ae_pi_of_ae hbound
  have hle : ∀ᵐ z ∂μ.prod (Measure.pi ν),
      ‖∑ i, r i (z.2 i) • f i z.1‖ ≤ B * ‖∑ i, f i z.1‖ := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hall,
      Measure.quasiMeasurePreserving_fst.ae hx] with z hz hxz
    have hsign (ε : ι → ℝ) (hε : ∀ i, ‖ε i‖ = 1) :
        ‖∑ i, ε i • f i z.1‖ ≤ ‖∑ i, f i z.1‖ := by
      let δ : ι → ℤˣ := fun i ↦ if ε i = 1 then 1 else -1
      have heq (i : ι) : ε i • f i z.1 = δ i • f i z.1 := by
        rcases eq_or_eq_neg_of_abs_eq (by simpa only [Real.norm_eq_abs] using hε i) with h | h <;>
          norm_num [δ, h]
      simpa only [heq] using hxz δ
    exact norm_sum_smul_le_of_forall_norm_eq_one (𝕜 := ℝ)
      (s := Finset.univ) (v := fun i ↦ f i z.1) hsign hB
      (a := fun i ↦ r i (z.2 i)) (fun i _ ↦ by simpa using hz i)
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas hle p
  have hfst : eLpNorm (fun z : Ω × ((i : ι) → T i) ↦ ∑ i, f i z.1)
      p (μ.prod (Measure.pi ν)) = eLpNorm (fun ω ↦ ∑ i, f i ω) p μ :=
    eLpNorm_comp_measurePreserving
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ hf i) measurePreserving_fst
  exact h.trans_eq (congrArg (ENNReal.ofReal B * ·) hfst)

end TauCeti
