/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Basic
public import TauCeti.MeasureTheory.Integral.EReal.Truncation
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# The Riesz gas potential of a measure

`gasPotential` is the extended-real potential computed by lower-truncated integration.
For a finite source, it agrees with the ordinary convolution when the real representative is
integrable and, if `0 ≤ s`, the source has no atom at the observation point. Its mass-weighted
offset gives zero potential for the zero measure and linear scaling with the source
(`gasPotential_smul`). For an infinite source the offset vanishes, so the construction need not
agree with an ordinary convolution.

`gasKernelPotential` is the real potential `h(x) = ∫ g_s(x - a) dμ(a)`. It respects point
sources and scaling, and is additive at points of absolute convergence. For `s < dim E`,
the potential of a finite measure converges absolutely almost everywhere and is locally
integrable provided the source has a finite moment of order `-s` when `s < 0` or of some
positive order when `s = 0`. No moment is needed for `s > 0`.

On bounded sets the real representative of the kernel belongs to `L^q` for every finite exponent
`q` with `s * q < dim E`.

For `0 < s < dim E`, the integral of the translated kernel over a set of finite Haar measure is
bounded independently of the pole (`integrableOn_toReal_gasKernel_sub_and_setIntegral_norm_le`).

For a source finite on compact sets, the translated kernel is locally integrable on the
product of the observation and source spaces.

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
open scoped ENNReal NNReal

namespace TauCeti

section
variable {E : Type*} [SeminormedAddGroup E]

/-- The extended-real potential `h^μ = g_s ∗ μ`, defined by lower-truncated integration against
the source measure. For a finite source and an integrable real representative of the kernel, this
is the usual convolution at `x` provided `0 ≤ s → μ {x} = 0`. For an infinite source,
the total-mass offset vanishes because `(μ Set.univ).toReal = 0`, so this construction need not
agree with an ordinary convolution. -/
def gasPotential [MeasurableSpace E]
    (s : ℝ) (μ : Measure E) (x : E) : EReal :=
  truncatedIntegral (fun y ↦ gasKernel s (x - y)) μ

/-- Evaluate the gas potential as a lower-truncated integral. -/
theorem gasPotential_apply [MeasurableSpace E]
    (s : ℝ) (μ : Measure E) (x : E) :
    gasPotential s μ x = truncatedIntegral (fun y ↦ gasKernel s (x - y)) μ := (rfl)

/-- The zero measure has zero gas potential. -/
@[simp]
theorem gasPotential_zero_measure [MeasurableSpace E]
    (s : ℝ) (x : E) : gasPotential s (0 : Measure E) x = 0 := by
  rw [gasPotential_apply, truncatedIntegral_zero_measure]

/-- Scaling a source measure scales its gas potential. -/
@[simp]
theorem gasPotential_smul [MeasurableSpace E]
    (s : ℝ) (μ : Measure E) (c : ℝ≥0) (x : E) :
    gasPotential s (c • μ) x = ((c : ℝ) : EReal) * gasPotential s μ x := by
  rw [gasPotential_apply, gasPotential_apply, truncatedIntegral_smul_measure]

/-- The potential of a point source is the translated extended-real kernel. -/
@[simp]
theorem gasPotential_dirac [MeasurableSpace E] [MeasurableSingletonClass E]
    (s : ℝ) (a x : E) :
    gasPotential s (Measure.dirac a) x = gasKernel s (x - a) := by
  rw [gasPotential_apply, truncatedIntegral_dirac]

/-- The real potential `x ↦ ∫ g_s(x - a) dμ(a)`, integrating the real representative of the
kernel. For `0 ≤ s` the kernel contributes zero at its pole, even at atoms of the source.
The Bochner integral is zero wherever its integrand is not integrable. -/
def gasKernelPotential [MeasurableSpace E] (s : ℝ) (μ : Measure E) (x : E) : ℝ :=
  ∫ a, (gasKernel s (x - a)).toReal ∂μ

/-- Evaluate the potential by integrating the real representative. -/
theorem gasKernelPotential_apply [MeasurableSpace E] (s : ℝ) (μ : Measure E) (x : E) :
    gasKernelPotential s μ x = ∫ a, (gasKernel s (x - a)).toReal ∂μ := (rfl)

/-- For a finite source, an integrable real representative makes the extended-real potential agree
with the real Bochner potential. Absence of an atom at `x` is required only when `0 ≤ s`. -/
theorem gasPotential_eq_coe_gasKernelPotential [MeasurableSpace E]
    (s : ℝ) (μ : Measure E) [IsFiniteMeasure μ] (x : E)
    (hint : Integrable (fun a ↦ (gasKernel s (x - a)).toReal) μ)
    (hx : 0 ≤ s → μ {x} = 0) :
    gasPotential s μ x = (gasKernelPotential s μ x : EReal) := by
  rw [gasPotential_apply, gasKernelPotential_apply]
  apply truncatedIntegral_eq_integral hint
  rcases lt_or_ge s 0 with hs | hs
  · exact Filter.Eventually.of_forall fun a ↦ by
      rw [gasKernel_of_neg hs, EReal.toReal_coe]
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hx hs)] with a ha
    exact (coe_toReal_gasKernel s (sub_ne_zero.mpr (Ne.symm ha))).symm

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
  obtain ⟨C, hC, hbound⟩ :=
    exists_norm_toReal_gasKernel_le_mul_rpow (E := E) hβs hlog
  refine ⟨β, C * 2 ^ β, hβ, fun x y hy hx ↦ ?_⟩
  have hlow : 1 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
  have hupp : ‖x - y‖ ≤ 2 * ‖x‖ := by linarith [norm_sub_le x y]
  rw [mul_assoc, ← Real.mul_rpow (by norm_num) (norm_nonneg _)]
  exact (hbound _ hlow).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) hupp hβ0) hC)

variable {E : Type*} [NormedAddCommGroup E] {s : ℝ}
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {μ : Measure E}

/-- The real representative of the interaction kernel is locally integrable below
the hypersingular threshold, including the logarithmic exponent. -/
theorem locallyIntegrable_toReal_gasKernel (hs : s < (finrank ℝ E : ℝ)) :
    LocallyIntegrable (fun x : E ↦ (gasKernel s x).toReal) ρ := by
  by_cases hs0 : s = 0
  · subst s
    simp_rw [toReal_gasKernel_zero]
    exact locallyIntegrable_log_norm.neg
  simp_rw [toReal_gasKernel_of_ne_zero hs0]
  simpa only [zero_sub, norm_neg, div_eq_inv_mul, Pi.smul_def, smul_eq_mul] using
    (locallyIntegrable_norm_sub_rpow (mu := ρ) (neg_lt_neg hs) (0 : E)).smul s⁻¹

/-- The real representative of the interaction kernel lies in `L^q` on bounded sets for every finite
exponent `q` with `s * q < dim E`, including the logarithmic exponent `s = 0`. -/
theorem memLp_toReal_gasKernel_restrict {q : ℝ≥0∞} (hq : q ≠ ∞)
    (hsq : s * q.toReal < (finrank ℝ E : ℝ)) {K : Set E} (hK : Bornology.IsBounded K) :
    MemLp (fun x : E ↦ (gasKernel s x).toReal) q (ρ.restrict K) := by
  by_cases hs0 : s = 0
  · subst s
    simp_rw [toReal_gasKernel_zero]
    exact (hK.memLp_log_norm_restrict hq).neg
  · simp_rw [toReal_gasKernel_of_ne_zero hs0, div_eq_mul_inv]
    exact (hK.memLp_norm_rpow_restrict hq (by linarith)).mul_const s⁻¹

/-- **Uniform bound for the translated kernel.** For `0 < s < d` with `d = dim E`, and a set `A`
of finite Haar measure, the kernel with pole `a` is integrable on `A`, and its absolute integral
there is at most `(d * ρ.real (ball 0 1) / (d - s) + ρ.real A) / s`. The bound does not depend on
the pole. -/
theorem integrableOn_toReal_gasKernel_sub_and_setIntegral_norm_le (hs : 0 < s)
    (hsd : s < (finrank ℝ E : ℝ)) {A : Set E} (hA : ρ A ≠ ∞) (a : E) :
    IntegrableOn (fun x ↦ (gasKernel s (x - a)).toReal) A ρ ∧
      ∫ x in A, ‖(gasKernel s (x - a)).toReal‖ ∂ρ ≤
        ((finrank ℝ E : ℝ) * ρ.real (ball (0 : E) 1) / (finrank ℝ E - s) + ρ.real A) / s := by
  wlog hAm : MeasurableSet A generalizing A
  · have h := this (A := toMeasurable ρ A) (by rwa [measure_toMeasurable])
      (measurableSet_toMeasurable ρ A)
    rwa [IntegrableOn, Measure.restrict_toMeasurable hA, measureReal_def ρ (toMeasurable ρ A),
      measure_toMeasurable, ← measureReal_def] at h
  let χ : E → ℝ := A.indicator (fun _ ↦ 1)
  have hχ : Integrable χ ρ := (integrable_indicator_iff hAm).mpr (integrableOn_const hA)
  have hχle : ∀ᵐ x ∂ρ, ‖χ x‖ ≤ 1 := ae_of_all _ fun _ ↦
    (norm_indicator_le_norm_self ..).trans_eq (norm_one (α := ℝ))
  have hχA : ∫ x, ‖χ x‖ ∂ρ = ρ.real A := by
    simp [χ, norm_indicator_eq_indicator_norm, integral_indicator hAm]
  have h := integrable_norm_sub_rpow_mul_norm_and_integral_le hχ hχle
    (neg_nonpos.mpr hs.le) (neg_lt_neg hsd) a
  have hcut (x : E) : ‖a - x‖ ^ (-s) * ‖χ x‖ =
      A.indicator (fun y ↦ ‖y - a‖ ^ (-s)) x := by
    by_cases hx : x ∈ A <;> simp [χ, hx, norm_sub_rev a x]
  simp only [hcut] at h
  rw [integrable_indicator_iff hAm, integral_indicator hAm, hχA] at h
  have hn (x : E) : ‖(gasKernel s (x - a)).toReal‖ = ‖x - a‖ ^ (-s) / s := by
    rw [toReal_gasKernel_of_ne_zero hs.ne', Real.norm_of_nonneg (by positivity)]
  refine ⟨by simpa only [IntegrableOn, toReal_gasKernel_of_ne_zero hs.ne'] using
    h.1.div_const s, ?_⟩
  simp_rw [hn]
  rw [integral_div]
  simpa only [sub_eq_add_neg, one_mul] using div_le_div_of_nonneg_right h.2 hs.le

/-- The translated kernel is locally integrable on the product of Haar measure and
any source measure finite on compact sets, including a second Haar measure. -/
theorem locallyIntegrable_toReal_gasKernel_sub [IsFiniteMeasureOnCompacts μ]
    (hs : s < (finrank ℝ E : ℝ)) :
    LocallyIntegrable (fun p ↦ (gasKernel s (p.1 - p.2)).toReal) (ρ.prod μ) := by
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  let ν := μ.restrict (Prod.snd '' K)
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr (hK.image continuous_snd).measure_ne_top
  have hf : MeasurePreserving Prod.fst (ρ.prod ν) (ν univ • ρ) :=
    ⟨measurable_fst, Measure.map_fst_prod⟩
  have hg := (locallyIntegrable_toReal_gasKernel (ρ := ρ) hs).comp_of_map_le
    (continuous_fst.sub continuous_snd) (hf.comp (measurePreserving_sub_prod ρ ν)).map_eq.le
    (measure_ne_top _ _)
  have hsub : K ⊆ univ ×ˢ (Prod.snd '' K) := fun p hp ↦ ⟨mem_univ _, mem_image_of_mem _ hp⟩
  have heq : ρ.prod ν = (ρ.prod μ).restrict (univ ×ˢ (Prod.snd '' K)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hi := hg.integrableOn_isCompact hK
  rw [IntegrableOn, heq, Measure.restrict_restrict_of_subset hsub] at hi
  exact hi

variable [IsFiniteMeasure μ]

private theorem integrable_gasKernel_sub_restrict (hs : s < (finrank ℝ E : ℝ))
    (hμ : 0 < s ∨ ∃ β : ℝ, 0 < β ∧ -s ≤ β ∧ Integrable (fun a ↦ ‖a‖ ^ β) μ)
    {K : Set E} (hK : IsCompact K) :
    Integrable (fun p ↦ (gasKernel s (p.1 - p.2)).toReal) ((ρ.restrict K).prod μ) := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨β, C, hβ, hbound⟩ := exists_gasKernel_sub_bound (E := E) R hμ (by simp)
  let B := closedBall (0 : E) (R + 1)
  have hB : IsCompact B := isCompact_closedBall _ _
  rw [Measure.restrict_prod_eq_prod_univ, ← union_compl_self B, prod_union]
  have hg := locallyIntegrable_toReal_gasKernel_sub (ρ := ρ) (μ := μ) hs
  refine integrableOn_union.mpr ⟨hg.integrableOn_isCompact (hK.prod hB), ?_⟩
  have : IsFiniteMeasure (ρ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have h := (hβ.const_mul C).comp_snd (ρ.restrict K)
  rw [Measure.restrict_prod_eq_prod_univ] at h
  refine (IntegrableOn.mono_set h (prod_mono_right (subset_univ _))).mono'
    hg.aestronglyMeasurable.restrict ?_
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
theorem ae_integrable_toReal_gasKernel_sub (hs : s < (finrank ℝ E : ℝ))
    (hμ : 0 < s ∨ ∃ β : ℝ, 0 < β ∧ -s ≤ β ∧ Integrable (fun a ↦ ‖a‖ ^ β) μ) :
    ∀ᵐ x ∂ρ, Integrable (fun a ↦ (gasKernel s (x - a)).toReal) μ := by
  rw [← Measure.restrict_univ (μ := ρ), ← iUnion_compactCovering, ae_restrict_iUnion_iff]
  exact fun n ↦
    (integrable_gasKernel_sub_restrict hs hμ (isCompact_compactCovering E n)).prod_right_ae

/-- For `s < dim E`, the potential of a compactly supported finite measure is locally
integrable for additive Haar measure. -/
theorem locallyIntegrable_gasKernelPotential_of_isCompact_support (hs : s < (finrank ℝ E : ℝ))
    (hμ : IsCompact μ.support) : LocallyIntegrable (gasKernelPotential s μ) ρ :=
  locallyIntegrable_gasKernelPotential hs (.inr ⟨max (-s) 1, by positivity, le_max_left _ _,
    integrable_of_continuousOn_of_measure_compl_eq_zero hμ μ.measure_compl_support (by fun_prop)⟩)

/-- For `s < dim E`, the potential of a compactly supported finite measure converges absolutely
almost everywhere for additive Haar measure. -/
theorem ae_integrable_toReal_gasKernel_sub_of_isCompact_support (hs : s < (finrank ℝ E : ℝ))
    (hμ : IsCompact μ.support) :
    ∀ᵐ x ∂ρ, Integrable (fun a ↦ (gasKernel s (x - a)).toReal) μ :=
  ae_integrable_toReal_gasKernel_sub hs (.inr ⟨max (-s) 1, by positivity, le_max_left _ _,
    integrable_of_continuousOn_of_measure_compl_eq_zero hμ μ.measure_compl_support (by fun_prop)⟩)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

/-- For `s < dim E` and a finite, compactly supported source `μ`, the function
`(x, a) ↦ g_s(x - a) • f x` is integrable for `ρ.prod μ` if `f` is continuous and integrable
for Haar measure `ρ` and, when `s ≤ 0`, has a finite absolute moment of order `β > 0`
with `β ≥ -s`. -/
theorem integrable_toReal_gasKernel_sub_smul (hs : s < (finrank ℝ E : ℝ))
    (hμ : IsCompact μ.support) (hc : Continuous f) (hi : Integrable f ρ)
    (hm : 0 < s ∨ ∃ β : ℝ, 0 < β ∧ -s ≤ β ∧ Integrable (fun x ↦ ‖x‖ ^ β • f x) ρ) :
    Integrable (fun p ↦ (gasKernel s (p.1 - p.2)).toReal • f p.1) (ρ.prod μ) := by
  obtain ⟨R, hR⟩ := hμ.isBounded.exists_norm_le
  obtain ⟨β, C, hβ, hbound⟩ := exists_gasKernel_sub_bound (E := E) R hm (by simpa using hi)
  let K := closedBall (0 : E) (R + 1) ×ˢ μ.support
  have hK : IsCompact K := (isCompact_closedBall _ _).prod hμ
  rw [← integrableOn_univ, ← union_compl_self K, integrableOn_union]
  have hg := locallyIntegrable_toReal_gasKernel_sub (ρ := ρ) (μ := μ) hs
  refine ⟨(hg.integrableOn_isCompact hK).smul_continuousOn
    (hc.comp continuous_fst).continuousOn hK, ?_⟩
  refine (((hβ.norm.const_mul C).comp_fst μ).restrict (s := Kᶜ)).mono'
    ((hg.aestronglyMeasurable.smul hi.aestronglyMeasurable.comp_fst).restrict) ?_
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
theorem integrable_toReal_gasKernel_smul (hs : s < (finrank ℝ E : ℝ))
    (hc : Continuous f) (hi : Integrable f ρ)
    (hm : 0 < s ∨ ∃ β : ℝ, 0 < β ∧ -s ≤ β ∧ Integrable (fun x ↦ ‖x‖ ^ β • f x) ρ) :
    Integrable (fun x ↦ (gasKernel s x).toReal • f x) ρ := by
  have hμ := Measure.isCompact_support_dirac (0 : E)
  simpa using (integrable_toReal_gasKernel_sub_smul hs hμ hc hi hm).prod_left_ae

end TauCeti
