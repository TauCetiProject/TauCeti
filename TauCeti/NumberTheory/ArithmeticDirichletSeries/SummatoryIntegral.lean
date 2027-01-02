/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Integrals.MellinWeight
public import TauCeti.Order.Northcott.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Restrict.Basic
import TauCeti.Order.Northcott.Countable

/-!
# Integrals of summatory functions against a kernel

For a Northcott function `N : ι → ℕ`, a weight `w : ι → E` with summatory function
`A = summatory N w`, a scalar kernel `k` and a measure `μ` on `ℝ` with null singletons, the index
`i` contributes `k t • w i` to `k t • A(t)` exactly on the ray `[N i, ∞)`. Integrating each index
over its own ray gives

`∫_a^∞ k t • A(t) dμ(t) = ∑ᵢ (∫_{max a (N i)}^∞ k t dμ(t)) • w i`

for `k` with values in `ℝ`, `ℂ` or any complete real normed ring acting on the Banach space in which
`w` takes values, if `k` is integrable on each ray `(max a (N i), ∞)` and the integrals of `‖k‖`
over these rays, weighted by `‖w i‖`, are summable. Absolute convergence of the series on the right
is not enough, because `k` may cancel within a ray. No growth bound on `A` is assumed.

For Lebesgue measure and the kernel `t ^ (-1 - α)` with `α > 0` and `a = 1`, this writes an
absolutely convergent Dirichlet series `∑ᵢ (N i) ^ (-α) • w i`, where `w` vanishes wherever `N`
does, as the Mellin integral of its summatory function. The complex powers used for `LSeries` are
treated in `TauCeti.NumberTheory.LSeries.Summatory.Mellin`, and the series over primes with
logarithmic weights in `TauCeti.NumberTheory.Chebyshev.WeightedPrimeMellin`.

## Main results

* `TauCeti.integrableOn_smul_summatory`: under the two conditions on `k` and `w` above,
  `k t • A(t)` is integrable on `(a, ∞)`. Here `k` and `w` may take values in
  seminormed groups, the first acting on the second.
* `TauCeti.hasSum_integral_Ioi_smul`: the integral formula above.
* `TauCeti.integral_norm_smul_summatory_le`: under the same two conditions, the integral of
  `‖k t • A(t)‖` over `(a, ∞)` is at most the sum over `i` of the integral of `‖k‖` over
  `(max a (N i), ∞)`, times `‖w i‖`.
* `TauCeti.lintegral_mul_summatory`: the formula for `ℝ≥0∞`-valued kernels and weights, where `k`
  only has to be almost everywhere measurable on each ray.
* `TauCeti.integrableOn_rpow_smul_summatory` and `TauCeti.hasSum_rpow_neg_smul`: if
  `∑ᵢ (N i) ^ (-α) • w i` converges absolutely, `α > 0`, and `w` vanishes where `N` does, then its
  sum is the absolutely convergent integral `α ∫_1^∞ t ^ (-1 - α) • A(t) dt`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {ι : Type*} (N : ι → ℕ) [Northcott N] {μ : Measure ℝ} [NullSingletonClass μ] {a : ℝ}

omit [Northcott N] in
/-- The contribution of the index `i` to `k t • summatory N w t`: it lives on the ray
`[N i, ∞)`. -/
private noncomputable def summatoryRay {R E : Type*} [Zero E] [SMul R E] (k : ℝ → R) (w : ι → E)
    (i : ι) : ℝ → E :=
  (Ici (N i : ℝ)).indicator fun t ↦ k t • w i

private theorem hasSum_summatoryRay {R E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [DistribSMul R E] (k : ℝ → R) (w : ι → E) (t : ℝ) :
    HasSum (fun i ↦ summatoryRay N k w i t) (k t • summatory N w t) := by
  simp only [summatoryRay]
  rw [summatory_apply, Finset.smul_sum, ← Finset.sum_congr rfl fun i hi ↦
    indicator_of_mem (mem_Ici.mpr ((mem_normLE N).mp hi)) fun t : ℝ ↦ k t • w i]
  exact hasSum_sum_of_ne_finset_zero fun i hi ↦
    indicator_of_notMem (fun h ↦ hi ((mem_normLE N).mpr h)) _

/-- **Tonelli for summatory functions.** For a kernel `k` and a weight `w` with values in `ℝ≥0∞`,
the integral of `k t * summatory N w t` over `(a, ∞)` is the sum over the indices `i` of the
integral of `k` over `(max a (N i), ∞)`, times `w i`. -/
theorem lintegral_mul_summatory {k : ℝ → ℝ≥0∞}
    (hk : ∀ i, AEMeasurable k (μ.restrict (Ioi (max a (N i))))) (w : ι → ℝ≥0∞) :
    ∫⁻ t in Ioi a, k t * summatory N w t ∂μ =
      ∑' i, (∫⁻ t in Ioi (max a (N i)), k t ∂μ) * w i := by
  have := Northcott.countable N
  have hsum (t : ℝ) : k t * summatory N w t = ∑' i, summatoryRay N k w i t := by
    rw [(hasSum_summatoryRay N k w t).tsum_eq, smul_eq_mul]
  simp_rw [hsum, summatoryRay, smul_eq_mul]
  rw [lintegral_tsum fun i ↦ (aemeasurable_indicator_iff measurableSet_Ici).mpr
    (Measure.restrict_Ioi_restrict_Ici μ a (N i) ▸ (hk i).mul_const (w i))]
  exact tsum_congr fun i ↦ by
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_Ioi_restrict_Ici,
      lintegral_mul_const'' _ (hk i)]

/-! ### Kernels with values in a normed group or ring -/

section Integrable

variable {R E : Type*} [SeminormedAddCommGroup R] [SeminormedAddCommGroup E] [DistribSMul R E]
  [IsBoundedSMul R E] {k : ℝ → R} {w : ι → E}

omit [Northcott N] in
private theorem integrableOn_summatoryRay {i : ι} (hk : IntegrableOn k (Ioi (max a (N i))) μ)
    (w : ι → E) : IntegrableOn (summatoryRay N k w i) (Ioi a) μ := by
  have hm := hk.aestronglyMeasurable.smul_const (w i)
  rw [IntegrableOn, summatoryRay, integrable_indicator_iff measurableSet_Ici, IntegrableOn,
    Measure.restrict_Ioi_restrict_Ici, ← hm.integrable_norm_iff]
  exact ((hk.aestronglyMeasurable.integrable_norm_iff.mpr hk).mul_const ‖w i‖).mono' hm.norm
    (.of_forall fun _ ↦ (norm_norm _).trans_le (norm_smul_le _ _))

/-- If `k` is integrable on each ray `(max a (N i), ∞)` and the integrals of `‖k‖` over these rays,
weighted by `‖w i‖`, are summable, then `t ↦ k t • summatory N w t` is integrable on `(a, ∞)`. -/
theorem integrableOn_smul_summatory (hk : ∀ i, IntegrableOn k (Ioi (max a (N i))) μ)
    (h : Summable fun i ↦ (∫ t in Ioi (max a (N i)), ‖k t‖ ∂μ) * ‖w i‖) :
    IntegrableOn (fun t ↦ k t • summatory N w t) (Ioi a) μ := by
  have := Northcott.countable N
  -- `MeasureTheory.aestronglyMeasurable_of_ae_hasSum` is stated for normed groups only.
  refine ⟨aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (fun s ↦ Finset.aestronglyMeasurable_fun_sum s fun i _ ↦
      (integrableOn_summatoryRay N (hk i) w).aestronglyMeasurable)
    (.of_forall fun t ↦ by
      simpa only [HasSum, SummationFilter.unconditional_filter] using
        hasSum_summatoryRay N k w t), hasFiniteIntegral_iff_eNorm.2 ?_⟩
  calc ∫⁻ t in Ioi a, ‖k t • summatory N w t‖ₑ ∂μ
      ≤ ∫⁻ t in Ioi a, ‖k t‖ₑ * summatory N (fun i ↦ ‖w i‖ₑ) t ∂μ := by
        refine lintegral_mono fun t ↦ eNorm_smul_le.trans ?_
        rw [summatory_apply, summatory_apply]
        gcongr
        exact eNorm_sum_le _ _
    _ = ∑' i, (∫⁻ t in Ioi (max a (N i)), ‖k t‖ₑ ∂μ) * ‖w i‖ₑ :=
        lintegral_mul_summatory N (fun i ↦ (hk i).aestronglyMeasurable.eNorm) _
    _ = ∑' i, ENNReal.ofReal ((∫ t in Ioi (max a (N i)), ‖k t‖ ∂μ) * ‖w i‖) :=
        tsum_congr fun i ↦ by
          rw [ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _), ofReal_norm,
            ofReal_integral_eq_lintegral_ofReal
              ((hk i).aestronglyMeasurable.integrable_norm_iff.mpr (hk i))
              (.of_forall fun _ ↦ norm_nonneg _)]
          simp_rw [ofReal_norm]
    _ < ∞ := h.tsum_ofReal_lt_top

end Integrable

/-- **The integral of a summatory function against a kernel.** Under the hypotheses of
`TauCeti.integrableOn_smul_summatory`, for a kernel with values in a complete real normed ring `R`,
such as `ℝ` or `ℂ`, and weights in a Banach space on which `R` acts, the integral of
`k t • summatory N w t` over `(a, ∞)` is the sum over the indices `i` of the integral of `k` over
`(max a (N i), ∞)`, acting on `w i`. -/
theorem hasSum_integral_Ioi_smul {R E : Type*} [NormedRing R] [NormedSpace ℝ R] [CompleteSpace R]
    [NormedAddCommGroup E] [Module R E] [IsBoundedSMul R E] [NormedSpace ℝ E] [CompleteSpace E]
    {k : ℝ → R} {w : ι → E} (hk : ∀ i, IntegrableOn k (Ioi (max a (N i))) μ)
    (h : Summable fun i ↦ (∫ t in Ioi (max a (N i)), ‖k t‖ ∂μ) * ‖w i‖) :
    HasSum (fun i ↦ (∫ t in Ioi (max a (N i)), k t ∂μ) • w i)
      (∫ t in Ioi a, k t • summatory N w t ∂μ) := by
  have := Northcott.countable N
  have hnorm : Summable fun i ↦ ∫ t in Ioi a, ‖summatoryRay N k w i t‖ ∂μ := by
    refine h.of_nonneg_of_le (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun i ↦ ?_
    simp_rw [summatoryRay, norm_indicator_eq_indicator_norm]
    rw [integral_indicator measurableSet_Ici, Measure.restrict_Ioi_restrict_Ici,
      ← integral_mul_const]
    exact integral_mono ((hk i).smul_const _).norm ((hk i).norm.mul_const _)
      fun t ↦ norm_smul_le _ _
  have key := hasSum_integral_of_summable_integral_norm
    (fun i ↦ integrableOn_summatoryRay N (hk i) w) hnorm
  simp_rw [(hasSum_summatoryRay N k w _).tsum_eq] at key
  refine key.congr_fun fun i ↦ ?_
  rw [summatoryRay, integral_indicator measurableSet_Ici, Measure.restrict_Ioi_restrict_Ici]
  -- A continuous additive map is real linear, so no compatibility of the two actions is needed.
  have hcont : Continuous ((smulAddHom R E).flip (w i)) :=
    (by fun_prop : Continuous fun r : R ↦ r • w i).congr fun r ↦ by
      simp only [AddMonoidHom.flip_apply, smulAddHom_apply]
  simpa only [AddMonoidHom.flip_apply, smulAddHom_apply] using
    (((smulAddHom R E).flip (w i)).integral_comp_comm hcont (hk i)).symm

/-- Under the hypotheses of `TauCeti.integrableOn_smul_summatory`, the integral of the norm of
`k t • summatory N w t` over `(a, ∞)` is at most the sum over the indices `i` of the integral of
`‖k‖` over `(max a (N i), ∞)`, times `‖w i‖`. -/
theorem integral_norm_smul_summatory_le {R E : Type*} [SeminormedAddCommGroup R]
    [SeminormedAddCommGroup E] [DistribSMul R E] [IsBoundedSMul R E] {k : ℝ → R} {w : ι → E}
    (hk : ∀ i, IntegrableOn k (Ioi (max a (N i))) μ)
    (h : Summable fun i ↦ (∫ t in Ioi (max a (N i)), ‖k t‖ ∂μ) * ‖w i‖) :
    ∫ t in Ioi a, ‖k t • summatory N w t‖ ∂μ ≤
      ∑' i, (∫ t in Ioi (max a (N i)), ‖k t‖ ∂μ) * ‖w i‖ := by
  have hk' (i : ι) : IntegrableOn (fun t ↦ ‖k t‖) (Ioi (max a (N i))) μ :=
    (hk i).aestronglyMeasurable.integrable_norm_iff.mpr (hk i)
  have h' : Summable fun i ↦ (∫ t in Ioi (max a (N i)), ‖‖k t‖‖ ∂μ) * ‖‖w i‖‖ := by
    simpa only [norm_norm] using h
  have hint := integrableOn_smul_summatory N hk' h'
  have hsum := hasSum_integral_Ioi_smul N hk' h'
  simp only [smul_eq_mul] at hint hsum
  refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hint
    (.of_forall fun t ↦ ?_)).trans_eq hsum.tsum_eq.symm
  refine (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [summatory_apply, summatory_apply]
  exact norm_sum_le _ _

/-! ### Real powers -/

section Mellin

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ} {w : ι → E}

private theorem integral_Ioi_max_one_rpow (hα : 0 < α) (r : ℝ) :
    ∫ t in Ioi (max 1 r), t ^ (-1 - α) = α⁻¹ * max 1 r ^ (-α) := by
  have h : -1 - α + 1 = -α := by ring
  rw [integral_Ioi_rpow_of_lt (by linarith) (zero_lt_one.trans_le (le_max_left _ _)), h,
    neg_div_neg_eq, div_eq_inv_mul]

private theorem integrableOn_Ioi_max_one_rpow (hα : 0 < α) (r : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-1 - α)) (Ioi (max 1 r)) :=
  integrableOn_Ioi_rpow_of_lt (by linarith) (zero_lt_one.trans_le (le_max_left _ _))

/-- Only finitely many indices have `N i = 0`, so replacing `N i` by `max 1 (N i)` does not affect
summability. -/
private theorem summable_integral_norm_rpow_mul_norm (hα : 0 < α)
    (h : Summable fun i ↦ ‖(N i : ℝ) ^ (-α) • w i‖) :
    Summable fun i ↦ (∫ t in Ioi (max 1 (N i : ℝ)), ‖t ^ (-1 - α)‖) * ‖w i‖ := by
  have hnorm (r : ℝ) : ∫ t in Ioi (max 1 r), ‖t ^ (-1 - α)‖ = α⁻¹ * max 1 r ^ (-α) := by
    rw [← integral_Ioi_max_one_rpow hα r]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ Real.norm_of_nonneg ?_
    exact Real.rpow_nonneg (zero_le_one.trans ((le_max_left _ _).trans (mem_Ioi.mp ht).le)) _
  simp_rw [hnorm, mul_assoc]
  refine Summable.mul_left _ (h.congr_cofinite ?_)
  filter_upwards [(Northcott.finite_le (h := N) 0).compl_mem_cofinite] with i hi
  have hi : (1 : ℝ) ≤ N i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h ↦ hi h.le
  rw [max_eq_right hi, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

/-- If `∑ᵢ (N i) ^ (-α) • w i` converges absolutely for some `α > 0`, then
`t ↦ t ^ (-1 - α) • summatory N w t` is integrable on `(1, ∞)`. -/
theorem integrableOn_rpow_smul_summatory (hα : 0 < α)
    (h : Summable fun i ↦ ‖(N i : ℝ) ^ (-α) • w i‖) :
    IntegrableOn (fun t ↦ t ^ (-1 - α) • summatory N w t) (Ioi 1) :=
  integrableOn_smul_summatory N (fun i ↦ integrableOn_Ioi_max_one_rpow hα (N i))
    (summable_integral_norm_rpow_mul_norm N hα h)

/-- **A Dirichlet series as the integral of its summatory function.** If
`∑ᵢ (N i) ^ (-α) • w i` converges absolutely for some `α > 0`, and `w i = 0` whenever `N i = 0`,
then its sum is `α ∫_1^∞ t ^ (-1 - α) • A(t) dt`, where `A = summatory N w`. For complex sequences
on `ℕ` and complex exponents, see `LSeriesSummable.integral_summatory_mul_cpow`. -/
theorem hasSum_rpow_neg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {w : ι → E} (hw₀ : ∀ i, N i = 0 → w i = 0)
    (hα : 0 < α) (h : Summable fun i ↦ ‖(N i : ℝ) ^ (-α) • w i‖) :
    HasSum (fun i ↦ (N i : ℝ) ^ (-α) • w i) (mellinWeightIntegral α (summatory N w)) := by
  rw [mellinWeightIntegral_def]
  have key := hasSum_integral_Ioi_smul (R := ℝ) (E := E) N
    (fun i ↦ integrableOn_Ioi_max_one_rpow hα (N i)) (summable_integral_norm_rpow_mul_norm N hα h)
  refine (key.const_smul α).congr_fun fun i ↦ ?_
  rw [integral_Ioi_max_one_rpow hα, mul_smul, smul_inv_smul₀ hα.ne']
  rcases Nat.eq_zero_or_pos (N i) with hi | hi
  · rw [hw₀ i hi, smul_zero, smul_zero]
  · rw [max_eq_right (Nat.one_le_cast.mpr hi)]

end Mellin

end TauCeti
