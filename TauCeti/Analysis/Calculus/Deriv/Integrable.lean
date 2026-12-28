/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.Deriv.IncrementLIntegral

/-!
# Integrability of ordinary derivatives

For a `K`-Lipschitz map `f : ℝ → F` vanishing on `[R, ∞)` with `0 ≤ R`, the weighted squared
derivative `r ↦ r ^ k * ‖deriv f r‖ ^ 2` (and `r ↦ r ^ k * (deriv f r) ^ 2` when `F = ℝ`)
is integrable on `(0, ∞)`. An a.e.-strongly measurable function differentiable at a point `x`
satisfies Dini's condition there: its difference quotient at `x` is integrable near `x`. If the
function is locally integrable, the difference quotient is integrable on every bounded interval.
If a twice differentiable function on the line and its second derivative are integrable, so is its
first derivative.

## Main results

* `LipschitzWith.integrableOn_pow_mul_norm_deriv_sq`: `Ioi 0`-integrability of
  `r ^ k * ‖deriv f r‖ ^ 2` for a Lipschitz map vanishing on `[R, ∞)`.
* `LipschitzWith.integrableOn_pow_mul_deriv_sq`: scalar version for `f : ℝ → ℝ`.
* `DifferentiableAt.exists_intervalIntegrable_inv_smul_sub`: Dini's condition at a point of
  differentiability.
* `MeasureTheory.LocallyIntegrable.intervalIntegrable_inv_smul_sub`: for a locally integrable
  function, Dini's condition at a point of differentiability holds on every bounded interval.
* `MeasureTheory.Integrable.integrable_deriv_of_hasDerivAt`: if `f` and `f''` are integrable on the
  line, so is `f'`; `ContDiff.integrable_deriv_of_integrable_iteratedDeriv_two` is the form for
  `C²` functions, and `ContDiff.integrable_deriv_of_norm_le_div_one_add_sq` the case where `f` and
  `f''` are `O(1 / (1 + t²))`.
-/

public section

open MeasureTheory Set
open scoped NNReal Topology

namespace TauCeti

/-- For a `K`-Lipschitz map `f : ℝ → F` into a complete space vanishing on `[R, ∞)` with
`0 ≤ R`, the weighted squared derivative `r ↦ r ^ k * ‖deriv f r‖ ^ 2` is integrable on `(0, ∞)`. -/
theorem _root_.LipschitzWith.integrableOn_pow_mul_norm_deriv_sq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {k : ℕ} {K : ℝ≥0} {f : ℝ → F} (hf : LipschitzWith K f)
    {R : ℝ} (hR : 0 ≤ R) (hfR : ∀ r ≥ R, f r = 0) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * ‖deriv f r‖ ^ 2) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ r ^ k * ‖deriv f r‖ ^ 2) volume :=
    (continuous_pow k).aestronglyMeasurable.mul ((aestronglyMeasurable_deriv f volume).norm.pow 2)
  have hIoc : IntegrableOn (fun r : ℝ ↦ r ^ k * ‖deriv f r‖ ^ 2) (Ioc 0 R) := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas.restrict (R ^ k * (K : ℝ) ^ 2) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.1.le _) (sq_nonneg _))]
    have hnorm : ‖deriv f r‖ ≤ K := norm_deriv_le_of_lipschitz hf
    exact mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2 _)
      (sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg K.coe_nonneg]))
      (sq_nonneg _) (pow_nonneg hR _)
  have hIoi : IntegrableOn (fun r : ℝ ↦ r ^ k * ‖deriv f r‖ ^ 2) (Ioi R) := by
    refine integrableOn_zero.congr_fun (fun r (hr : R < r) ↦ ?_) measurableSet_Ioi
    have h0 : f =ᶠ[𝓝 r] 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hr) fun x hx ↦ hfR x hx.le
    simp [h0.deriv_eq]
  rw [← Ioc_union_Ioi_eq_Ioi hR]
  exact hIoc.union hIoi

/-- For a `K`-Lipschitz real function `f : ℝ → ℝ` vanishing on `[R, ∞)` with `0 ≤ R`, the
weighted squared derivative `r ↦ r ^ k * (deriv f r) ^ 2` is integrable on `(0, ∞)`. -/
theorem _root_.LipschitzWith.integrableOn_pow_mul_deriv_sq {k : ℕ} {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzWith K f) {R : ℝ} (hR : 0 ≤ R) (hfR : ∀ r ≥ R, f r = 0) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * (deriv f r) ^ 2) (Ioi 0) := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    hf.integrableOn_pow_mul_norm_deriv_sq (k := k) hR hfR

/-- **Dini's condition at a point of differentiability.** If `f : ℝ → E` is a.e. strongly
measurable and differentiable at `x`, then the difference quotient `v ↦ v⁻¹ • (f (x - v) - f x)`
is integrable on `[-δ, δ]` for some `δ > 0`, since it converges as `v → 0`. -/
theorem _root_.DifferentiableAt.exists_intervalIntegrable_inv_smul_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hm : AEStronglyMeasurable f volume) :
    ∃ δ > 0, IntervalIntegrable (fun v : ℝ ↦ v⁻¹ • (f (x - v) - f x)) volume (-δ) δ := by
  -- the difference quotient converges along `𝓝[≠] 0`, hence almost everywhere near `0`
  have hlim : Filter.Tendsto (fun v : ℝ ↦ v⁻¹ • (f (x - v) - f x)) (𝓝 0 ⊓ ae volume)
      (𝓝 (-deriv f x)) := by
    have h : HasDerivAt f (deriv f x) (x - 0) := by simpa using hf.hasDerivAt
    simpa using (h.comp_const_sub x 0).tendsto_slope_zero.mono_left
      (inf_le_inf_left _ (Filter.le_principal_iff.2 (Measure.ae_ne volume 0)))
  have hmeas : AEStronglyMeasurable (fun v : ℝ ↦ v⁻¹ • (f (x - v) - f x)) volume :=
    measurable_inv.aestronglyMeasurable.smul ((hm.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).sub
      aestronglyMeasurable_const)
  have hid : Filter.Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  obtain ⟨δ, hint, hδ⟩ := ((hlim.eventually_intervalIntegrable_ae
    hmeas.stronglyMeasurableAtFilter (volume.finiteAt_nhds 0)
    (by simpa using hid.neg) hid).and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ, hint⟩

/-- **Dini's condition on bounded intervals.** If `f : ℝ → E` is locally integrable and
differentiable at `x`, then the difference quotient `v ↦ v⁻¹ • (f (x + v) - f x)` is integrable on
every bounded interval, including across `0`. -/
theorem _root_.MeasureTheory.LocallyIntegrable.intervalIntegrable_inv_smul_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {x : ℝ} (hf : LocallyIntegrable f volume)
    (hd : DifferentiableAt ℝ f x) (a b : ℝ) :
    IntervalIntegrable (fun v : ℝ ↦ v⁻¹ • (f (x + v) - f x)) volume a b := by
  suffices h : LocallyIntegrable (fun v : ℝ ↦ v⁻¹ • (f (x + v) - f x)) volume from
    (h.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  intro v
  rcases eq_or_ne v 0 with rfl | hv
  · -- near `0` this is the local statement, reflected
    obtain ⟨δ, hδ, h⟩ := hd.exists_intervalIntegrable_inv_smul_sub hf.aestronglyMeasurable
    have h' : IntervalIntegrable (fun v : ℝ ↦ v⁻¹ • (f (x + v) - f x)) volume (-δ) δ := by
      simpa [Pi.neg_def] using ((IntervalIntegrable.iff_comp_neg).1 h).symm.neg
    exact ⟨Ioc (-δ) δ, Ioc_mem_nhds (neg_lt_zero.2 hδ) hδ,
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 h'⟩
  · -- away from `0` the factor `v⁻¹` is continuous
    obtain ⟨K, ⟨hK, hKc⟩, hK0⟩ := (compact_basis_nhds v).mem_iff.1 (isOpen_ne.mem_nhds hv)
    have hfK : IntegrableOn (fun v ↦ f (x + v)) K volume :=
      ((measurePreserving_add_left volume x).integrableOn_image
        (measurableEmbedding_addLeft x)).1
          (hf.integrableOn_isCompact (hKc.image (continuous_const_add x)))
    exact ⟨K, hK, (hfK.sub (integrableOn_const hKc.measure_lt_top.ne)).continuousOn_smul
      (continuousOn_inv₀.mono hK0) hKc⟩

/-- **Integrability of the middle derivative.** Let `f : ℝ → E` have derivative `f'`, and let `f'`
have derivative `f''`. If `f` and `f''` are integrable, then so is `f'`. -/
theorem _root_.MeasureTheory.Integrable.integrable_deriv_of_hasDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' f'' : ℝ → E} (hfi : Integrable f)
    (hfi'' : Integrable f'') (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) : Integrable f' := by
  have hcont : Continuous f' := continuous_iff_continuousAt.2 fun x ↦ (hf' x).continuousAt
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  -- Taylor's formula on `[t, t + 1]` bounds `f' t` by the values of `f` and the mass of `f''`.
  have hbound (t : ℝ) : ‖f' t‖ₑ ≤ (‖f (t + 1)‖ₑ + ‖f t‖ₑ) + ∫⁻ s in Icc 0 1, ‖f'' (t + s)‖ₑ := by
    have hT := eNorm_sub_sub_smul_left_le_mul_lintegral (show t ≤ t + 1 by linarith)
      (fun x _ ↦ (hf x).hasDerivWithinAt) (fun x _ ↦ (hf' x).hasDerivWithinAt)
    have hshift : ∫⁻ s in Icc t (t + 1), ‖f'' s‖ₑ = ∫⁻ s in Icc 0 1, ‖f'' (t + s)‖ₑ := by
      rw [← (measurePreserving_add_left volume t).setLIntegral_comp_preimage_emb
        (measurableEmbedding_addLeft t)]
      simp
    rw [hshift] at hT
    calc ‖f' t‖ₑ = ‖(f (t + 1) - f t) - (f (t + 1) - f t - (t + 1 - t) • f' t)‖ₑ := by simp
      _ ≤ ‖f (t + 1) - f t‖ₑ + ‖f (t + 1) - f t - (t + 1 - t) • f' t‖ₑ := eNorm_sub_le
      _ ≤ _ := add_le_add eNorm_sub_le (by simpa using hT)
  -- By Tonelli, the last term integrates to the `L¹` norm of `f''`.
  have hswap : ∫⁻ t, ∫⁻ s in Icc (0 : ℝ) 1, ‖f'' (t + s)‖ₑ = ∫⁻ t, ‖f'' t‖ₑ := by
    rw [lintegral_lintegral_swap]
    · simp [lintegral_add_right_eq_self (fun t ↦ ‖f'' t‖ₑ)]
    · exact (hfi''.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_add volume volume)).mono_measure
          (Measure.prod_mono le_rfl Measure.restrict_le_self)
  refine (lintegral_mono hbound).trans_lt ?_
  have hm1 := (hfi.comp_add_right 1).aestronglyMeasurable.eNorm
  have hm : AEMeasurable (fun t ↦ ‖f (t + 1)‖ₑ + ‖f t‖ₑ) := hm1.add hfi.aestronglyMeasurable.eNorm
  rw [lintegral_add_left' hm, lintegral_add_left' hm1, hswap]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨(hfi.comp_add_right 1).2, hfi.2⟩, hfi''.2⟩

/-- If a `C²` function on the line and its second derivative are integrable, then so is its first
derivative. -/
theorem _root_.ContDiff.integrable_deriv_of_integrable_iteratedDeriv_two {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} (hf : ContDiff ℝ 2 f)
    (hfi : Integrable f) (hfi'' : Integrable (iteratedDeriv 2 f)) : Integrable (deriv f) := by
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  rw [iteratedDeriv_succ, iteratedDeriv_one] at hfi''
  exact hfi.integrable_deriv_of_hasDerivAt hfi''
    (fun x ↦ (hf.differentiable two_ne_zero x).hasDerivAt)
    (fun x ↦ (hf'.differentiable one_ne_zero x).hasDerivAt)

/-- If `f` is `C²` on the line, and `‖f t‖` and `‖f'' t‖` are at most `A / (1 + t²)` for every `t`,
then `f'` is integrable. -/
theorem _root_.ContDiff.integrable_deriv_of_norm_le_div_one_add_sq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} (hf : ContDiff ℝ 2 f) {A : ℝ}
    (h₀ : ∀ t, ‖f t‖ ≤ A / (1 + t ^ 2)) (h₂ : ∀ t, ‖iteratedDeriv 2 f t‖ ≤ A / (1 + t ^ 2)) :
    Integrable (deriv f) := by
  have hA : Integrable fun t : ℝ ↦ A / (1 + t ^ 2) := by
    simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul A
  exact hf.integrable_deriv_of_integrable_iteratedDeriv_two
    (hA.mono' hf.continuous.aestronglyMeasurable (.of_forall h₀))
    (hA.mono' (hf.continuous_iteratedDeriv 2 le_rfl).aestronglyMeasurable (.of_forall h₂))

end TauCeti
