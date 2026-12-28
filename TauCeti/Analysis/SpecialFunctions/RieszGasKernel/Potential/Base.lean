/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# The Riesz gas potential of a measure

`gasKernelPotential` is the real potential `h(x) = ∫ g_s(x - a) dμ(a)`. It respects point
sources and scaling, and is additive at points of absolute convergence. For `s < dim E`,
the potential of a finite measure converges absolutely almost everywhere and is locally
integrable provided the source has a finite moment of order `-s` when `s < 0` or of some
positive order when `s = 0`. No moment is needed for `s > 0`.

For an s-finite source and an observation measure giving singletons mass zero, the real
kernel agrees with the extended kernel almost everywhere in both variables.

For a compactly supported finite source, the pairing formula uses joint integrability of
the translated kernel times a continuous integrable test. A test moment of order `-s` suffices
for negative exponents, any positive moment suffices for the logarithm, and positive exponents
need no extra moment.
-/

public section
noncomputable section

open MeasureTheory Module Set Metric
open scoped ENNReal

namespace TauCeti

section
variable {E : Type*} [SeminormedAddGroup E]

/-- The real potential `x ↦ ∫ g_s(x - a) dμ(a)`, integrating the real representative of the
kernel. For `0 ≤ s` the kernel contributes zero at its pole, even at atoms of the source.
The Bochner integral is zero wherever its integrand is not integrable. -/
def gasKernelPotential [MeasurableSpace E] (s : ℝ) (μ : Measure E) (x : E) : ℝ :=
  ∫ a, (gasKernel s (x - a)).toReal ∂μ

/-- Evaluate the potential by integrating the real representative. -/
theorem gasKernelPotential_apply [MeasurableSpace E] (s : ℝ) (μ : Measure E) (x : E) :
    gasKernelPotential s μ x = ∫ a, (gasKernel s (x - a)).toReal ∂μ := (rfl)

/-- The potential of a point source is the translated kernel. -/
@[simp] theorem gasKernelPotential_dirac [MeasurableSpace E] [MeasurableSingletonClass E]
    (s : ℝ) (a x : E) :
    gasKernelPotential s (Measure.dirac a) x = (gasKernel s (x - a)).toReal := by
  rw [gasKernelPotential_apply, integral_dirac]

/-- The zero measure has zero potential. -/
@[simp] theorem gasKernelPotential_zero_measure [MeasurableSpace E] (s : ℝ) (x : E) :
    gasKernelPotential s (0 : Measure E) x = 0 := by
  rw [gasKernelPotential_apply, integral_zero_measure]

/-- Scaling the measure scales its potential by the real value of the coefficient. -/
@[simp] theorem gasKernelPotential_smul_measure [MeasurableSpace E]
    (s : ℝ) (μ : Measure E) (c : ℝ≥0∞) (x : E) :
    gasKernelPotential s (c • μ) x = c.toReal * gasKernelPotential s μ x := by
  simp only [gasKernelPotential_apply, integral_smul_measure, smul_eq_mul]

/-- The potential of a sum is additive wherever both integrals converge absolutely. -/
theorem gasKernelPotential_add_measure [MeasurableSpace E] {s : ℝ} {μ ν : Measure E} {x : E}
    (hμ : Integrable (fun a ↦ (gasKernel s (x - a)).toReal) μ)
    (hν : Integrable (fun a ↦ (gasKernel s (x - a)).toReal) ν) :
    gasKernelPotential s (μ + ν) x = gasKernelPotential s μ x + gasKernelPotential s ν x := by
  simp only [gasKernelPotential_apply, integral_add_measure hμ hν]

/-- For an observation measure giving singletons mass zero and an s-finite source,
the real kernel agrees with the extended kernel at almost every observation point
and almost every source point, even when the source has atoms. -/
theorem ae_coe_toReal_gasKernel_sub [MeasurableSpace E] [MeasurableSingletonClass E]
    {ρ : Measure E} [NullSingletonClass ρ] (s : ℝ) (μ : Measure E) [SFinite μ] :
    ∀ᵐ x ∂ρ, ∀ᵐ a ∂μ, ((gasKernel s (x - a)).toReal : EReal) = gasKernel s (x - a) := by
  filter_upwards [Measure.ae_measure_singleton_eq_zero (μ := ρ) μ] with x hx0
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hx0] with a ha
  exact coe_toReal_gasKernel s (sub_ne_zero.mpr (Ne.symm ha))

end

-- Use exponent zero in the decaying case. For both the source and the test, P records
-- which moments exist. A bounded translation preserves the bound outside a larger ball.
private theorem exists_gasKernel_sub_bound {E : Type*} [SeminormedAddCommGroup E]
    {s : ℝ} (R : ℝ) {P : ℝ → Prop}
    (hm : 0 < s ∨ ∃ β : ℝ, 0 < β ∧ -s ≤ β ∧ P β) (hzero : P 0) :
    ∃ β C : ℝ, P β ∧ ∀ x y : E, ‖y‖ ≤ R → R + 1 < ‖x‖ →
      ‖(gasKernel s (x - y)).toReal‖ ≤ C * ‖x‖ ^ β := by
  obtain ⟨β, hβ0, hβs, hlog, hβ⟩ :
      ∃ β : ℝ, 0 ≤ β ∧ -s ≤ β ∧ (s = 0 → 0 < β) ∧ P β := by
    rcases hm with hs0 | ⟨β, hβ, hβs, hm⟩
    · exact ⟨0, le_rfl, (neg_neg_of_pos hs0).le, fun h ↦ (hs0.ne h.symm).elim, hzero⟩
    · exact ⟨β, hβ.le, hβs, fun _ ↦ hβ, hm⟩
  obtain ⟨C, hC, hbound⟩ := gasKernel_toReal_tail (E := E) hβs hlog
  refine ⟨β, C * 2 ^ β, hβ, fun x y hy hx ↦ ?_⟩
  have hlow : 1 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
  have hupp : ‖x - y‖ ≤ 2 * ‖x‖ := by linarith [norm_sub_le x y]
  rw [mul_assoc, ← Real.mul_rpow (by norm_num) (norm_nonneg _)]
  exact (hbound _ hlow).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) hupp hβ0) hC)

variable {E : Type*} [NormedAddCommGroup E] {s : ℝ}
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {μ : Measure E} [IsFiniteMeasure μ]

/-- The real representative of the interaction kernel is locally integrable below
the hypersingular threshold, including the logarithmic exponent. -/
theorem locallyIntegrable_gasKernel_toReal (hs : s < (finrank ℝ E : ℝ)) :
    LocallyIntegrable (fun x : E ↦ (gasKernel s x).toReal) ρ := by
  by_cases hs0 : s = 0
  · subst s
    simp_rw [gasKernel_zero_toReal]
    exact locallyIntegrable_log_norm.neg
  simp_rw [gasKernel_toReal_of_ne_zero hs0]
  simpa only [zero_sub, norm_neg, div_eq_inv_mul, Pi.smul_def, smul_eq_mul] using
    (locallyIntegrable_norm_sub_rpow (mu := ρ) (neg_lt_neg hs) (0 : E)).smul s⁻¹

/-- For `s < dim E`, additive Haar measure `ρ` and a finite measure `μ`, the real representative
of the translated kernel `(x, a) ↦ g_s(x - a)` is integrable for `ρ.prod μ` over every compact
subset of `E × E`. -/
theorem integrableOn_gasKernel_sub_toReal (hs : s < (finrank ℝ E : ℝ))
    {K : Set (E × E)} (hK : IsCompact K) :
    IntegrableOn (fun p ↦ (gasKernel s (p.1 - p.2)).toReal) K (ρ.prod μ) := by
  have hΔ := hK.image (continuous_fst.sub continuous_snd)
  have h := ((locallyIntegrable_gasKernel_toReal (ρ := ρ) hs).integrableOn_isCompact hΔ
    |>.integrable_indicator hΔ.measurableSet).comp_fst μ
  refine ((measurePreserving_sub_prod ρ μ).integrable_comp_of_integrable h).integrableOn
    |>.congr_fun ?_ hK.measurableSet
  intro p hp
  exact indicator_of_mem (mem_image_of_mem (fun q : E × E ↦ q.1 - q.2) hp)
    (fun z : E ↦ (gasKernel s z).toReal)

private theorem integrable_gasKernel_sub_restrict (hs : s < (finrank ℝ E : ℝ))
    (hμ : 0 < s ∨ ∃ β : ℝ, 0 < β ∧ -s ≤ β ∧ Integrable (fun a ↦ ‖a‖ ^ β) μ)
    {K : Set E} (hK : IsCompact K) :
    Integrable (fun p ↦ (gasKernel s (p.1 - p.2)).toReal) ((ρ.restrict K).prod μ) := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨β, C, hβ, hbound⟩ := exists_gasKernel_sub_bound (E := E) R hμ (by simp)
  let B := closedBall (0 : E) (R + 1)
  have hB : IsCompact B := isCompact_closedBall _ _
  rw [Measure.restrict_prod_eq_prod_univ, ← union_compl_self B, prod_union]
  refine integrableOn_union.mpr ⟨integrableOn_gasKernel_sub_toReal hs (hK.prod hB), ?_⟩
  have : IsFiniteMeasure (ρ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have h := (hβ.const_mul C).comp_snd (ρ.restrict K)
  rw [Measure.restrict_prod_eq_prod_univ] at h
  have hg := (locallyIntegrable_gasKernel_toReal (ρ := ρ) hs).aestronglyMeasurable
    |>.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub ρ μ)
  refine (IntegrableOn.mono_set h (prod_mono_right (subset_univ _))).mono' hg.restrict ?_
  filter_upwards [ae_restrict_mem (hK.measurableSet.prod hB.measurableSet.compl)] with p hp
  have ha : R + 1 < ‖p.2‖ := by simpa [B, mem_closedBall] using hp.2
  rw [← neg_sub, gasKernel_neg]
  exact hbound _ _ (hR _ hp.1) ha

/-- For `s < dim E`, the potential of a finite measure is locally integrable for additive
Haar measure. For `s ≤ 0`, assume a finite source moment of order `β > 0` with `-s ≤ β`. -/
theorem locallyIntegrable_gasKernelPotential (hs : s < (finrank ℝ E : ℝ))
    (hμ : 0 < s ∨ ∃ β : ℝ, 0 < β ∧ -s ≤ β ∧ Integrable (fun a ↦ ‖a‖ ^ β) μ) :
    LocallyIntegrable (gasKernelPotential s μ) ρ :=
  locallyIntegrable_iff.mpr fun _ hK ↦
    (integrable_gasKernel_sub_restrict hs hμ hK).integral_prod_left

/-- For `s < dim E`, the potential of a finite measure converges absolutely almost everywhere
for additive Haar measure. For `s ≤ 0`, assume a finite source moment of order `β > 0`
with `-s ≤ β`. -/
theorem ae_integrable_gasKernel_sub_toReal (hs : s < (finrank ℝ E : ℝ))
    (hμ : 0 < s ∨ ∃ β : ℝ, 0 < β ∧ -s ≤ β ∧ Integrable (fun a ↦ ‖a‖ ^ β) μ) :
    ∀ᵐ x ∂ρ, Integrable (fun a ↦ (gasKernel s (x - a)).toReal) μ := by
  rw [← Measure.restrict_univ (μ := ρ), ← iUnion_compactCovering, ae_restrict_iUnion_iff]
  exact fun n ↦
    (integrable_gasKernel_sub_restrict hs hμ (isCompact_compactCovering E n)).prod_right_ae

private theorem exists_moment_of_isCompact_support (s : ℝ) (hμ : IsCompact μ.support) :
    ∃ β : ℝ, 0 < β ∧ -s ≤ β ∧ Integrable (fun a ↦ ‖a‖ ^ β) μ := by
  have hβ : 0 < max (-s) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨_, hβ, le_max_left _ _, ?_⟩
  have hc : Continuous (fun a : E ↦ ‖a‖ ^ max (-s) 1) := by fun_prop
  have h := hc.continuousOn.integrableOn_compact (μ := μ) hμ
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem
    (Filter.eventually_mem_set.mpr μ.support_mem_ae)] at h

/-- For `s < dim E`, the potential of a compactly supported finite measure is locally
integrable for additive Haar measure. -/
theorem locallyIntegrable_gasKernelPotential_of_isCompact (hs : s < (finrank ℝ E : ℝ))
    (hμ : IsCompact μ.support) : LocallyIntegrable (gasKernelPotential s μ) ρ :=
  locallyIntegrable_gasKernelPotential hs (.inr (exists_moment_of_isCompact_support s hμ))

/-- For `s < dim E`, the potential of a compactly supported finite measure converges absolutely
almost everywhere for additive Haar measure. -/
theorem ae_integrable_gasKernel_sub_toReal_of_isCompact (hs : s < (finrank ℝ E : ℝ))
    (hμ : IsCompact μ.support) :
    ∀ᵐ x ∂ρ, Integrable (fun a ↦ (gasKernel s (x - a)).toReal) μ :=
  ae_integrable_gasKernel_sub_toReal hs (.inr (exists_moment_of_isCompact_support s hμ))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

/-- For `s < dim E` and a finite, compactly supported source `μ`, the function
`(x, a) ↦ g_s(x - a) • f x` is integrable for `ρ.prod μ` if `f` is continuous and integrable
for Haar measure `ρ` and, when `s ≤ 0`, has a finite absolute moment of order `β > 0`
with `β ≥ -s`. -/
theorem integrable_gasKernel_sub_toReal_smul (hs : s < (finrank ℝ E : ℝ))
    (hμ : IsCompact μ.support) (hc : Continuous f) (hi : Integrable f ρ)
    (hm : 0 < s ∨ ∃ β : ℝ, 0 < β ∧ -s ≤ β ∧ Integrable (fun x ↦ ‖x‖ ^ β • f x) ρ) :
    Integrable (fun p ↦ (gasKernel s (p.1 - p.2)).toReal • f p.1) (ρ.prod μ) := by
  obtain ⟨R, hR⟩ := hμ.isBounded.exists_norm_le
  obtain ⟨β, C, hβ, hbound⟩ := exists_gasKernel_sub_bound (E := E) R hm (by simpa using hi)
  let K := closedBall (0 : E) (R + 1) ×ˢ μ.support
  have hK : IsCompact K := (isCompact_closedBall _ _).prod hμ
  rw [← integrableOn_univ, ← union_compl_self K, integrableOn_union]
  refine ⟨(integrableOn_gasKernel_sub_toReal hs hK).smul_continuousOn
    (hc.comp continuous_fst).continuousOn hK, ?_⟩
  have hg := (locallyIntegrable_gasKernel_toReal (ρ := ρ) hs).aestronglyMeasurable
    |>.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub ρ μ)
  refine (((hβ.norm.const_mul C).comp_fst μ).restrict (s := Kᶜ)).mono'
    ((hg.smul hi.aestronglyMeasurable.comp_fst).restrict) ?_
  have ha : ∀ᵐ p : E × E ∂(ρ.prod μ), p.2 ∈ μ.support :=
    Measure.quasiMeasurePreserving_snd.ae (Filter.eventually_mem_set.mpr μ.support_mem_ae)
  filter_upwards [ae_restrict_mem hK.measurableSet.compl, ae_restrict_of_ae ha] with p hp hp₂
  have hx : R + 1 < ‖p.1‖ := by
    by_contra! hn
    exact hp ⟨by simpa [mem_closedBall] using hn, hp₂⟩
  have hg' := hbound _ _ (hR p.2 hp₂) hx
  simp only [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg p.1) β),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hg' (norm_nonneg _)

/-- For `s < dim E`, the product `x ↦ g_s(x) • f x` is integrable for Haar measure `ρ` if
`f` is continuous and integrable and, when `s ≤ 0`, has a finite absolute moment of order
`β > 0` with `β ≥ -s`. -/
theorem integrable_gasKernel_toReal_smul (hs : s < (finrank ℝ E : ℝ))
    (hc : Continuous f) (hi : Integrable f ρ)
    (hm : 0 < s ∨ ∃ β : ℝ, 0 < β ∧ -s ≤ β ∧ Integrable (fun x ↦ ‖x‖ ^ β • f x) ρ) :
    Integrable (fun x ↦ (gasKernel s x).toReal • f x) ρ := by
  have hμ := Measure.isCompact_support_dirac (0 : E)
  simpa using (integrable_gasKernel_sub_toReal_smul hs hμ hc hi hm).prod_left_ae

end TauCeti
