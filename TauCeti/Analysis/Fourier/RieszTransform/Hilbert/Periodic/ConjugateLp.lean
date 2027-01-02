/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.PrincipalValue
public import TauCeti.Analysis.Normed.Module.UMD.Basic
import TauCeti.Analysis.Fourier.AddCircle.Convolution
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Annular.AlmostEverywhere
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.Normed.Module.UMD.ChangeExponent.Basic
import TauCeti.Analysis.Normed.Module.UMD.Hilbert.Basic
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Bounds
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto
import TauCeti.MeasureTheory.Group.SmallSets
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# The conjugate function on `Lᵖ` of the circle

The conjugate function `TauCeti.circleConjugate f` of a function `f` on the circle `ℝ / ℤ` is the
principal value `f~ (x) = p.v. ∫_{-1/2}^{1/2} f (x - t) cot (π t) dt`, the limit of the truncations
`TauCeti.circleConjugateTruncated f ε` over `ε < |t| ≤ 1/2`, and `0` where the limit does not
exist. For `f ∈ Lᵖ` with `1 < p ≤ ∞` the limit exists almost everywhere, and the Fourier
coefficients of `f~` are those of `f` multiplied by `-i sign m`. For `1 < p < ∞` the function `f~`
is in `Lᵖ` and the truncations converge to it in `Lᵖ` (**M. Riesz's theorem** for the principal
value). Hence `(f~)~ = -f + c₀(f)` almost everywhere, where `c₀(f)` is the mean of `f`.

The values are in a UMD space, which is expressed by the finiteness `UMD.beta ℝ E 2 ≠ ∞` of the
real-sign UMD constant at the exponent `2`; this does not depend on the exponent in `(1, ∞)`. Real
and complex inner product spaces have this property (`TauCeti.UMD.beta_real_two_ne_top`), and for
them the results are stated separately, without this hypothesis.

The proof compares the circle with the line. On `|t| ≤ 1/2` the kernels `cot (π t)` and `(π t)⁻¹`
differ by a bounded function, so that on one period the truncations of the conjugate function
differ from those of the Hilbert transform of `f`, cut off outside two periods, by integrals that
converge uniformly. The truncations on the line converge almost everywhere and in `Lᵖ` by
`TauCeti.exists_memLp_tendsto_eLpNorm_ae_tendsto_integral_hilbertKernel`. The truncations on the
circle are convolutions, hence Fourier multipliers, and the limit of their multipliers is read off
from the characters (`TauCeti.hasCircleConjugateAt_fourier`).

## Main results

* `TauCeti.integrable_circleConjugateTruncated`,
  `TauCeti.fourierCoeff_circleConjugateTruncated`: the truncations of an integrable function are
  integrable, and are Fourier multipliers.
* `TauCeti.ae_hasCircleConjugateAt_of_beta_ne_top`, `TauCeti.ae_hasCircleConjugateAt_of_memLp`:
  existence of the conjugate function almost everywhere, for `f ∈ Lᵖ`, `1 < p ≤ ∞`.
* `TauCeti.memLp_circleConjugate_of_beta_ne_top`, `TauCeti.memLp_circleConjugate`: `f~ ∈ Lᵖ` for
  `f ∈ Lᵖ`, `1 < p < ∞`.
* `TauCeti.tendsto_eLpNorm_circleConjugateTruncated_sub_of_beta_ne_top`,
  `TauCeti.tendsto_eLpNorm_circleConjugateTruncated_sub`: convergence of the truncations in `Lᵖ`,
  `1 < p < ∞`.
* `TauCeti.fourierCoeff_circleConjugate_of_beta_ne_top`, `TauCeti.fourierCoeff_circleConjugate`:
  the Fourier coefficients of `f~`, for `f ∈ Lᵖ`, `1 < p ≤ ∞`.
* `TauCeti.circleConjugate_ae_eq_of_fourierCoeff`: `f~` is the only integrable function with these
  coefficients, up to null sets.
* `TauCeti.circleConjugate_circleConjugate_ae_eq_of_beta_ne_top`,
  `TauCeti.circleConjugate_circleConjugate_ae_eq`: the inversion formula, for `f ∈ Lᵖ`,
  `1 < p ≤ ∞`, with values in a Banach space.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, Definition 4.1.5,
  p. 245, Theorem 4.1.7, p. 247, and Exercise 4.1.2, p. 253.
* F. W. King, *Hilbert Transforms*, Vol. 1, Cambridge University Press, 2009, (6.81)–(6.82),
  pp. 302–303.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1.
-/

public section

open MeasureTheory Filter Set Topology
open AddCircle (haarAddCircle)
open scoped Real ENNReal NNReal Convolution

namespace TauCeti

/-! ### The truncations as convolutions on the circle -/

section Kernel

/-- The kernel `cot (π t)`, `ε < |t|`, of a truncation, as a function on the circle. -/
private noncomputable def circleConjugateKernel (ε : ℝ) : AddCircle (1 : ℝ) → ℝ :=
  AddCircle.liftIoc 1 (-(1 / 2)) ({t : ℝ | ε < |t|}.indicator fun t ↦ Real.cot (π * t))

private theorem measurableSet_lt_abs (ε : ℝ) : MeasurableSet {t : ℝ | ε < |t|} :=
  measurableSet_lt measurable_const measurable_norm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : AddCircle (1 : ℝ) → E} {ε : ℝ}

/-- Up to a null set, the domain of a truncation is `{t | ε < |t|}` in the period
`(-1/2, 1/2]`. -/
private theorem setOf_lt_abs_and_abs_le_ae_eq (ε : ℝ) :
    {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2} =ᵐ[volume]
      ({t : ℝ | ε < |t|} ∩ Ioc (-(1 / 2)) (-(1 / 2) + 1) : Set ℝ) := by
  have h : {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2} = {t : ℝ | ε < |t|} ∩ Icc (-(1 / 2)) (-(1 / 2) + 1) := by
    ext t
    rw [mem_inter_iff, mem_Icc, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← abs_le,
      mem_ofPred_eq, mem_ofPred_eq]
  rw [h]
  exact EventuallyEqSet.rfl.inter Ioc_ae_eq_Icc.symm

/-- A truncation is the convolution with its kernel. -/
private theorem circleConjugateTruncated_eq_integral (f : AddCircle (1 : ℝ) → E) (ε : ℝ)
    (x : AddCircle (1 : ℝ)) : circleConjugateTruncated f ε x =
      ∫ y, circleConjugateKernel ε y • f (x - y) ∂haarAddCircle := by
  rw [← UnitAddCircle.volume_eq_haarAddCircle, ← UnitAddCircle.integral_preimage (-(1 / 2)),
    circleConjugateTruncated_def, setIntegral_congr_set (setOf_lt_abs_and_abs_le_ae_eq ε),
    ← Measure.restrict_restrict (measurableSet_lt_abs ε),
    ← integral_indicator (measurableSet_lt_abs ε)]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  simp only [circleConjugateKernel, AddCircle.liftIoc_coe_apply ht]
  by_cases h : t ∈ {t : ℝ | ε < |t|} <;> simp [h]

/-- For `ε > 0` the kernel of a truncation is integrable. -/
private theorem integrable_circleConjugateKernel (hε : 0 < ε) :
    Integrable (circleConjugateKernel ε) haarAddCircle := by
  have h := integrableOn_cot_smul_comp_sub (integrable_const (1 : ℝ)) 0 hε
  rw [integrableOn_congr_set_ae (setOf_lt_abs_and_abs_le_ae_eq ε), IntegrableOn,
    ← Measure.restrict_restrict (measurableSet_lt_abs ε), ← IntegrableOn,
    ← integrable_indicator_iff (measurableSet_lt_abs ε)] at h
  simp only [smul_eq_mul, mul_one] at h
  rw [← UnitAddCircle.volume_eq_haarAddCircle]
  exact ((measurePreserving_subtypeVal measurableSet_Ioc).comp
    (AddCircle.measurePreserving_equivIoc 1)).integrable_comp_of_integrable h

/-- For integrable `f` and `ε > 0` the truncated conjugate function is integrable. -/
theorem integrable_circleConjugateTruncated (hf : Integrable f haarAddCircle) (hε : 0 < ε) :
    Integrable (circleConjugateTruncated f ε) haarAddCircle := by
  rw [funext (circleConjugateTruncated_eq_integral f ε)]
  exact (integrable_circleConjugateKernel hε).integrable_convolution (.lsmul ℝ ℝ) hf

/-- **The truncations are Fourier multipliers**: for integrable `f` and `ε > 0` the `m`-th
Fourier coefficient of `f~_ε` is that of `f` multiplied by the value at `0` of the truncated
conjugate function of the character `e_m`. -/
theorem fourierCoeff_circleConjugateTruncated {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : AddCircle (1 : ℝ) → F} (hf : Integrable f haarAddCircle) (hε : 0 < ε) (m : ℤ) :
    AddCircle.fourierCoeff (circleConjugateTruncated f ε) m =
      circleConjugateTruncated (fun y ↦ AddCircle.fourier (T := 1) m y) ε 0 •
        AddCircle.fourierCoeff f m := by
  by_cases hF : CompleteSpace F
  swap
  · simp [AddCircle.fourierCoeff, integral_of_not_completeSpace hF]
  have hK : Integrable (fun y ↦ (circleConjugateKernel ε y : ℂ)) haarAddCircle :=
    (integrable_circleConjugateKernel hε).ofReal
  have h := hK.fourierCoeff_convolution (B := .lsmul ℂ ℂ) hf m
  rw [ContinuousLinearMap.lsmul_apply] at h
  convert h using 2
  · ext x
    simp [circleConjugateTruncated_eq_integral, convolution_def, Complex.coe_smul]
  · rw [circleConjugateTruncated_eq_integral, AddCircle.fourierCoeff]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [zero_sub, AddCircle.fourier_apply, smul_neg, neg_smul, smul_eq_mul,
      Complex.real_smul, mul_comm]

end Kernel

/-! ### Comparison with the line -/

section Line

/-- The difference of the kernels `cot (π t)`, `|t| ≤ 1/2`, on the circle and `(π t)⁻¹` on the
line. -/
private noncomputable def conjugateKernelDiff (t : ℝ) : ℝ :=
  {t : ℝ | |t| ≤ 1 / 2}.indicator (fun t ↦ Real.cot (π * t)) t - (π * t)⁻¹

private theorem measurable_conjugateKernelDiff : Measurable conjugateKernelDiff :=
  (Measurable.indicator (by fun_prop) (measurableSet_le measurable_norm measurable_const)).sub
    (by fun_prop)

/-- The two kernels differ by a bounded function. -/
private theorem abs_conjugateKernelDiff_le (t : ℝ) : |conjugateKernelDiff t| ≤ 1 := by
  have hπt : |π * t| = π * |t| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  rw [conjugateKernelDiff]
  by_cases ht : t ∈ {t : ℝ | |t| ≤ 1 / 2}
  · rw [indicator_of_mem ht]
    rw [mem_ofPred_eq] at ht
    refine (Real.abs_cot_sub_inv_le (by rw [hπt]; nlinarith [Real.pi_pos])).trans ?_
    rw [hπt]
    nlinarith [Real.pi_pos, Real.pi_le_four]
  · rw [indicator_of_notMem ht, zero_sub, abs_neg, abs_inv, hπt]
    rw [mem_ofPred_eq, not_le] at ht
    exact inv_le_one_of_one_le₀ (by nlinarith [Real.two_le_pi])

variable {E : Type*} [NormedAddCommGroup E] {f : AddCircle (1 : ℝ) → E} {p : ℝ≥0∞} {s ε : ℝ}

/-- The function `f` on the circle, read on the two periods `(-1, 1]` of the line and extended
by `0`. -/
private noncomputable def twoPeriods (f : AddCircle (1 : ℝ) → E) : ℝ → E :=
  (Ioc (-1) 1).indicator fun s ↦ f s

private theorem memLp_twoPeriods (hf : MemLp f p haarAddCircle) : MemLp (twoPeriods f) p := by
  have h := UnitAddCircle.map_coe_restrict_Ioc (-1) 2
  rw [show (-1 : ℝ) + (2 : ℕ) = 1 by norm_num] at h
  refine (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).2 ?_
  refine MemLp.comp_of_map (g := f) ?_ AddCircle.measurable_mk'.aemeasurable
  rw [h]
  exact hf.smul_measure (by simp)

private theorem integrable_twoPeriods (hf : Integrable f haarAddCircle) :
    Integrable (twoPeriods f) :=
  memLp_one_iff_integrable.1 (memLp_twoPeriods (memLp_one_iff_integrable.2 hf))

variable [NormedSpace ℝ E]

/-- The integrand of the bounded part is integrable. -/
private theorem integrable_conjugateKernelDiff_smul (hf : Integrable f haarAddCircle) (s : ℝ) :
    Integrable fun t ↦ conjugateKernelDiff t • twoPeriods f (s - t) :=
  ((integrable_twoPeriods hf).comp_sub_left s).bdd_smul 1
    measurable_conjugateKernelDiff.aestronglyMeasurable (.of_forall abs_conjugateKernelDiff_le)

/-- **Localization.** For `s ∈ (-1/2, 1/2]` and `0 < ε < 1/2`, the truncated conjugate function
of `f` at the point `s` of the circle is the doubly truncated Hilbert transform of `twoPeriods f`
at `s`, plus an integral against the bounded kernel. -/
private theorem circleConjugateTruncated_eq_add (hf : Integrable f haarAddCircle)
    (hs : s ∈ Ioc (-(1 / 2) : ℝ) (1 / 2)) (hε : 0 < ε) (hε' : ε < 1 / 2) :
    circleConjugateTruncated f ε (s : AddCircle (1 : ℝ)) =
      (∫ t in {t : ℝ | ε < |t| ∧ |t| < ε⁻¹}, (π * t)⁻¹ • twoPeriods f (s - t)) +
        ((∫ t, conjugateKernelDiff t • twoPeriods f (s - t)) -
          ∫ t in {t : ℝ | |t| ≤ ε}, conjugateKernelDiff t • twoPeriods f (s - t)) := by
  have hD := integrable_conjugateKernelDiff_smul hf s
  have hS : {t : ℝ | |t| ≤ ε}ᶜ = {t : ℝ | ε < |t|} := by ext t; simp
  have hSm := measurableSet_lt_abs ε
  have hinv : IntegrableOn (fun t ↦ (π * t)⁻¹ • twoPeriods f (s - t)) {t : ℝ | ε < |t|} := by
    refine ((integrable_twoPeriods hf).comp_sub_left s).integrableOn.bdd_smul (π * ε)⁻¹
      (by fun_prop : Measurable _).aestronglyMeasurable
      (ae_restrict_of_forall_mem hSm fun t (ht : ε < |t|) ↦ ?_)
    rw [norm_inv, norm_mul, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
    gcongr
  -- the outer cutoff `ε⁻¹ > 2` is beyond the support
  have houter : ∫ t in {t : ℝ | ε < |t| ∧ |t| < ε⁻¹}, (π * t)⁻¹ • twoPeriods f (s - t) =
      ∫ t in {t : ℝ | ε < |t|}, (π * t)⁻¹ • twoPeriods f (s - t) := by
    have hsub : {t : ℝ | ε < |t| ∧ |t| < ε⁻¹} ⊆ {t : ℝ | ε < |t|} := fun t ht ↦ ht.1
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSm hsub fun t ht ↦ ?_).symm
    have h2 : 2 ≤ |t| := by
      have h : ε⁻¹ ≤ |t| := by simpa [ht.1.out] using ht.2
      exact ((le_inv_comm₀ two_pos hε).2 (by linarith)).trans h
    rw [twoPeriods, indicator_of_notMem, smul_zero]
    rintro ⟨h₁, h₂⟩
    have := abs_le.2 ⟨(by linarith [hs.1] : -(3 / 2) ≤ t), by linarith [hs.2]⟩
    linarith
  have hIε : MeasurableSet {t : ℝ | |t| ≤ ε} := measurableSet_le measurable_norm measurable_const
  rw [houter, sub_eq_of_eq_add' (integral_add_compl hIε hD).symm, hS,
    ← integral_add hinv hD.integrableOn, circleConjugateTruncated_def]
  have hset : {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2} = {t : ℝ | |t| ≤ 1 / 2} ∩ {t : ℝ | ε < |t|} := by
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq, and_comm]
  have hIm : MeasurableSet {t : ℝ | |t| ≤ 1 / 2} :=
    measurableSet_le measurable_norm measurable_const
  rw [hset, ← Measure.restrict_restrict hIm, ← integral_indicator hIm]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [← add_smul, conjugateKernelDiff, add_sub_cancel]
  by_cases ht : t ∈ {t : ℝ | |t| ≤ 1 / 2}
  · have h := abs_le.1 ht.out
    rw [indicator_of_mem ht, indicator_of_mem ht, twoPeriods,
      indicator_of_mem (mem_Ioc.2 ⟨by linarith [hs.1, h.2], by linarith [hs.2, h.1]⟩),
      AddCircle.coe_sub]
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, zero_smul]

/-- The bounded parts are measurable. -/
private theorem aestronglyMeasurable_setIntegral_conjugateKernelDiff
    (hf : Integrable f haarAddCircle) {S : Set ℝ} (hS : MeasurableSet S) :
    AEStronglyMeasurable fun s ↦ ∫ t in S, conjugateKernelDiff t • twoPeriods f (s - t) := by
  have hg := (integrable_twoPeriods hf).aestronglyMeasurable
  have h := (AEStronglyMeasurable.convolution_integrand (μ := volume) (ν := volume) (.lsmul ℝ ℝ)
    (measurable_conjugateKernelDiff.indicator hS).aestronglyMeasurable hg).integral_prod_right'
  refine h.congr (.of_forall fun s ↦ ?_)
  dsimp only
  rw [← integral_indicator hS]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ S <;> simp [ht]

/-- The bounded part of the localization is in `Lᵖ` of the period. -/
private theorem memLp_integral_conjugateKernelDiff (hf : Integrable f haarAddCircle) :
    MemLp (fun s ↦ ∫ t, conjugateKernelDiff t • twoPeriods f (s - t)) p
      (volume.restrict (Ioc (-(1 / 2)) (1 / 2))) := by
  have hm := aestronglyMeasurable_setIntegral_conjugateKernelDiff hf MeasurableSet.univ
  simp only [Measure.restrict_univ] at hm
  refine .of_bound hm.restrict (∫ t, ‖twoPeriods f t‖) (.of_forall fun s ↦ ?_)
  rw [← integral_sub_left_eq_self (fun t ↦ ‖twoPeriods f t‖) volume s]
  refine norm_integral_le_of_norm_le ((integrable_twoPeriods hf).comp_sub_left s).norm
    (.of_forall fun t ↦ ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_conjugateKernelDiff_le t)

/-- The part over `|t| ≤ ε` of the bounded part tends to zero uniformly. -/
private theorem tendstoUniformly_setIntegral_conjugateKernelDiff
    (hf : Integrable f haarAddCircle) :
    TendstoUniformly (fun ε s ↦ ∫ t in {t : ℝ | |t| ≤ ε},
      conjugateKernelDiff t • twoPeriods f (s - t)) (fun _ ↦ 0) (𝓝[>] 0) := by
  refine (integrable_twoPeriods hf).tendstoUniformly_setIntegral_smul_sub_left
    (.of_forall abs_conjugateKernelDiff_le) ?_
  have h (ε : ℝ) : {t : ℝ | |t| ≤ ε} = Metric.closedBall 0 ε := by
    ext t
    simp
  simp only [Function.comp_def, h, Real.volume_closedBall]
  refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
  simpa using ENNReal.tendsto_ofReal ((continuous_const_mul (2 : ℝ)).tendsto 0)

end Line

/-! ### Almost everywhere existence and convergence in `Lᵖ` -/

section UMD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : AddCircle (1 : ℝ) → E}
  {p : ℝ≥0∞}

/-- In a space that is not complete every truncation is `0`, and so is the conjugate function. -/
private theorem circleConjugateTruncated_of_not_completeSpace (h : ¬CompleteSpace E)
    (f : AddCircle (1 : ℝ) → E) (ε : ℝ) : circleConjugateTruncated f ε = 0 := by
  ext x
  rw [circleConjugateTruncated_def, integral_of_not_completeSpace h, Pi.zero_apply]

private theorem hasCircleConjugateAt_zero_of_not_completeSpace (h : ¬CompleteSpace E)
    (f : AddCircle (1 : ℝ) → E) (x : AddCircle (1 : ℝ)) : HasCircleConjugateAt f 0 x := by
  simp [hasCircleConjugateAt_iff, circleConjugateTruncated_of_not_completeSpace h]

/-- The Hilbert transforms of `twoPeriods f`, truncated to `ε < |t| < ε⁻¹`, converge almost
everywhere and in `Lᵖ` to a function in `Lᵖ`. -/
private theorem exists_memLp_tendsto_twoPeriods [CompleteSpace E] (hE : UMD.beta ℝ E 2 ≠ ∞)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hf : MemLp f p haarAddCircle) :
    ∃ G : ℝ → E, MemLp G p ∧
      (∀ᵐ s, Tendsto (fun ε ↦ ∫ t in {t : ℝ | ε < |t| ∧ |t| < ε⁻¹},
        (π * t)⁻¹ • twoPeriods f (s - t)) (𝓝[>] 0) (𝓝 (G s))) ∧
      Tendsto (fun ε ↦ eLpNorm ((fun s ↦ ∫ t in {t : ℝ | ε < |t| ∧ |t| < ε⁻¹},
        (π * t)⁻¹ • twoPeriods f (s - t)) - G) p) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, UMD.CubeBound ℝ E p C := by
    have h := UMD.beta_ne_top_of_exponent (𝕜 := ℝ) (E := E) (q := 2) (p := p.toReal) one_le_two
      (by simpa using ENNReal.toReal_strict_mono hp_top hp) (by simpa using hE)
    rw [ENNReal.ofReal_toReal hp_top] at h
    exact ⟨_, UMD.cubeBound_beta_toNNReal h⟩
  obtain ⟨G, hG, -, hGlim, hGae⟩ :=
    exists_memLp_tendsto_eLpNorm_ae_tendsto_integral_hilbertKernel hp hp_top
      (hC.randomBound hp.le hp_top false) (hC.randomBound hp.le hp_top true) (memLp_twoPeriods hf)
  -- drive both cutoffs by `ε`
  have hcut : Tendsto (fun ε : ℝ ↦ (ε, ε⁻¹)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ atTop) :=
    tendsto_id.prodMk tendsto_inv_nhdsGT_zero
  refine ⟨G, hG, ?_, ?_⟩
  · filter_upwards [hGae] with s hs
    exact hs.comp hcut
  · simpa only [Function.comp_def] using hGlim.comp hcut

/-- The conjugate function on the period `(-1/2, 1/2]` of the line: the truncations converge
almost everywhere and in `Lᵖ` to a function in `Lᵖ`. -/
private theorem exists_memLp_ae_hasCircleConjugateAt_restrict (hE : UMD.beta ℝ E 2 ≠ ∞)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hf : MemLp f p haarAddCircle) :
    ∃ F : ℝ → E, MemLp F p (volume.restrict (Ioc (-(1 / 2)) (1 / 2))) ∧
      (∀ᵐ s ∂volume.restrict (Ioc (-(1 / 2) : ℝ) (1 / 2)), HasCircleConjugateAt f (F s) s) ∧
      Tendsto (fun ε ↦ eLpNorm ((fun s : ℝ ↦ circleConjugateTruncated f ε s) - F) p
        (volume.restrict (Ioc (-(1 / 2)) (1 / 2)))) (𝓝[>] 0) (𝓝 0) := by
  by_cases hEc : CompleteSpace E
  swap
  · exact ⟨0, MemLp.zero, .of_forall fun s ↦
      hasCircleConjugateAt_zero_of_not_completeSpace hEc f s, by
      simp [circleConjugateTruncated_of_not_completeSpace hEc, Pi.zero_def]⟩
  have hf₁ : Integrable f haarAddCircle := hf.integrable hp.le
  obtain ⟨G, hG, hGae, hGlim⟩ := exists_memLp_tendsto_twoPeriods hE hp hp_top hf
  set I : Set ℝ := Ioc (-(1 / 2)) (1 / 2)
  set A : ℝ → ℝ → E := fun ε s ↦
    ∫ t in {t : ℝ | ε < |t| ∧ |t| < ε⁻¹}, (π * t)⁻¹ • twoPeriods f (s - t)
  set B : ℝ → E := fun s ↦ ∫ t, conjugateKernelDiff t • twoPeriods f (s - t)
  set D : ℝ → ℝ → E := fun ε s ↦
    ∫ t in {t : ℝ | |t| ≤ ε}, conjugateKernelDiff t • twoPeriods f (s - t)
  have hD : TendstoUniformly D (fun _ ↦ 0) (𝓝[>] 0) :=
    tendstoUniformly_setIntegral_conjugateKernelDiff hf₁
  have hloc : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ s ∈ I,
      circleConjugateTruncated f ε (s : AddCircle (1 : ℝ)) = A ε s + (B s - D ε s) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε s hs
    exact circleConjugateTruncated_eq_add hf₁ hs hε.1 hε.2
  refine ⟨G + B, (hG.restrict I).add (memLp_integral_conjugateKernelDiff hf₁), ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae hGae, ae_restrict_mem measurableSet_Ioc] with s hs hsI
    have h := hs.add ((tendsto_const_nhds (x := B s)).sub (hD.tendsto_at s))
    rw [sub_zero] at h
    exact hasCircleConjugateAt_iff.2 (h.congr' (hloc.mono fun ε hε ↦ (hε s hsI).symm))
  · have hA : Tendsto (fun ε ↦ eLpNorm (A ε - G) p (volume.restrict I)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGlim
        (fun _ ↦ zero_le) fun ε ↦ eLpNorm_restrict_le _ _ _ _
    have hD' : Tendsto (fun ε ↦ eLpNorm (D ε) p (volume.restrict I)) (𝓝[>] 0) (𝓝 0) := by
      have hDm (ε : ℝ) : AEStronglyMeasurable (D ε) (volume.restrict I) :=
        (aestronglyMeasurable_setIntegral_conjugateKernelDiff hf₁
          (measurableSet_le measurable_norm measurable_const)).restrict
      have h := tendsto_eLpNorm_top_sub_of_tendstoUniformlyOn (μ := volume) (K := I)
        measurableSet_Ioc (.of_forall hDm) aestronglyMeasurable_const hD.tendstoUniformlyOn
      exact tendsto_eLpNorm_zero_of_exponent_le le_top
        (by simpa only [Pi.sub_def, sub_zero] using h)
    have h := hA.add hD'
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hloc] with ε hε
    refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_sub_le hp.le)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [Pi.sub_apply, Pi.add_apply, hε s hs]
    abel

/-- Existence almost everywhere, membership in `Lᵖ` and convergence in `Lᵖ`, for
`1 < p < ∞`. -/
private theorem circleConjugate_spec (hE : UMD.beta ℝ E 2 ≠ ∞) (hp : 1 < p) (hp_top : p ≠ ∞)
    (hf : MemLp f p haarAddCircle) :
    (∀ᵐ x ∂haarAddCircle, HasCircleConjugateAt f (circleConjugate f x) x) ∧
      MemLp (circleConjugate f) p haarAddCircle ∧
      Tendsto (fun ε ↦ eLpNorm (circleConjugateTruncated f ε - circleConjugate f) p
        haarAddCircle) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨F, hF, hae, hlim⟩ :=
    exists_memLp_ae_hasCircleConjugateAt_restrict hE hp hp_top hf
  -- read the circle in the period `[-1/2, 1/2)`
  let φ : AddCircle (1 : ℝ) → ℝ := fun x ↦ AddCircle.equivIco 1 (-(1 / 2)) x
  have hφ : MeasurePreserving φ haarAddCircle (volume.restrict (Ioc (-(1 / 2)) (1 / 2))) := by
    refine ⟨AddCircle.measurable_coe_equivIco _, ?_⟩
    rw [← UnitAddCircle.volume_eq_haarAddCircle, AddCircle.map_coe_equivIco_volume,
      Measure.restrict_congr_set Ico_ae_eq_Ioc]
    norm_num
  have hφx (x : AddCircle (1 : ℝ)) : (φ x : AddCircle (1 : ℝ)) = x := AddCircle.coe_equivIco
  have hae' : ∀ᵐ x ∂haarAddCircle, HasCircleConjugateAt f (F (φ x)) x := by
    simpa only [hφx] using hφ.quasiMeasurePreserving.ae hae
  have heq : circleConjugate f =ᵐ[haarAddCircle] F ∘ φ :=
    hae'.mono fun x hx ↦ hx.circleConjugate_eq
  refine ⟨hae'.mono fun x hx ↦ hasCircleConjugateAt_circleConjugate_iff.2 ⟨_, hx⟩,
    (memLp_congr_ae heq).2 (hF.comp_measurePreserving hφ), hlim.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hm : AEStronglyMeasurable (fun s : ℝ ↦ circleConjugateTruncated f ε s)
      (volume.restrict (Ioc (-(1 / 2)) (1 / 2))) := by
    have h := (integrable_circleConjugateTruncated (hf.integrable hp.le) hε).aestronglyMeasurable
    rw [← UnitAddCircle.volume_eq_haarAddCircle] at h
    have hmk := UnitAddCircle.measurePreserving_mk (-(1 / 2))
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hmk
    exact h.comp_measurePreserving hmk
  rw [← eLpNorm_comp_measurePreserving (hm.sub hF.aestronglyMeasurable) hφ]
  refine eLpNorm_congr_ae (heq.mono fun x hx ↦ ?_)
  simp only [Function.comp_apply, Pi.sub_apply, hφx, hx]

/-- **Almost everywhere existence of the conjugate function.** Let `f ∈ Lᵖ`, `1 < p ≤ ∞`, on the
circle, with values in a UMD space, that is, a space with a finite UMD constant at the exponent
`2`. Then the truncated conjugate functions of `f` converge at almost every point. -/
theorem ae_hasCircleConjugateAt_of_beta_ne_top (hE : UMD.beta ℝ E 2 ≠ ∞) (hp : 1 < p)
    (hf : MemLp f p haarAddCircle) :
    ∀ᵐ x ∂haarAddCircle, HasCircleConjugateAt f (circleConjugate f x) x :=
  (circleConjugate_spec hE (lt_min hp ENNReal.one_lt_two)
    (ne_top_of_le_ne_top ENNReal.ofNat_ne_top (min_le_right _ _))
    (hf.mono_exponent (min_le_left _ _))).1

/-- For `f ∈ Lᵖ`, `1 < p < ∞`, with values in a UMD space, the conjugate function of `f` is in
`Lᵖ`. -/
theorem memLp_circleConjugate_of_beta_ne_top (hE : UMD.beta ℝ E 2 ≠ ∞) (hp : 1 < p)
    (hp_top : p ≠ ∞) (hf : MemLp f p haarAddCircle) :
    MemLp (circleConjugate f) p haarAddCircle :=
  (circleConjugate_spec hE hp hp_top hf).2.1

/-- **Convergence of the truncations in `Lᵖ`.** For `f ∈ Lᵖ`, `1 < p < ∞`, with values in a UMD
space, the truncated conjugate functions of `f` converge in `Lᵖ` to the conjugate function. -/
theorem tendsto_eLpNorm_circleConjugateTruncated_sub_of_beta_ne_top (hE : UMD.beta ℝ E 2 ≠ ∞)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hf : MemLp f p haarAddCircle) :
    Tendsto (fun ε ↦ eLpNorm (fun x ↦ circleConjugateTruncated f ε x - circleConjugate f x) p
      haarAddCircle) (𝓝[>] 0) (𝓝 0) :=
  (circleConjugate_spec hE hp hp_top hf).2.2

end UMD

/-! ### The Fourier multiplier -/

section Multiplier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : AddCircle (1 : ℝ) → E}
  {p : ℝ≥0∞}

/-- **The conjugate function is a Fourier multiplier.** For `f ∈ Lᵖ`, `1 < p ≤ ∞`, with values in a
complex UMD space, the `m`-th Fourier coefficient of the conjugate function is that of `f`
multiplied by `Int.periodicHilbertSymbol m = -i sign m`. -/
theorem fourierCoeff_circleConjugate_of_beta_ne_top (hE : UMD.beta ℝ E 2 ≠ ∞) (hp : 1 < p)
    (hf : MemLp f p haarAddCircle) (m : ℤ) :
    AddCircle.fourierCoeff (circleConjugate f) m =
      Int.periodicHilbertSymbol m • AddCircle.fourierCoeff f m := by
  wlog hp_top : p ≠ ∞ generalizing p
  · obtain rfl := not_ne_iff.1 hp_top
    exact this ENNReal.one_lt_two (hf.mono_exponent le_top) ENNReal.ofNat_ne_top
  have hf₁ := hf.integrable hp.le
  have hc := (memLp_circleConjugate_of_beta_ne_top hE hp hp_top hf).integrable hp.le
  -- the coefficients of the truncations converge to those of the conjugate function
  have hlim : Tendsto (fun ε ↦ AddCircle.fourierCoeff (circleConjugateTruncated f ε) m)
      (𝓝[>] 0) (𝓝 (AddCircle.fourierCoeff (circleConjugate f) m)) := by
    rw [tendsto_iff_eNorm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_eLpNorm_circleConjugateTruncated_sub_of_beta_ne_top hE hp hp_top hf)
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← fourierCoeff_sub (integrable_circleConjugateTruncated hf₁ hε) hc]
    exact (eNorm_fourierCoeff_le_eLpNorm_one _ m).trans (eLpNorm_le_eLpNorm_of_exponent_le hp.le)
  -- and the multipliers of the truncations converge to the symbol, by the case of characters
  have hsymb := (hasCircleConjugateAt_iff.1 (hasCircleConjugateAt_fourier m 0)).smul_const
    (AddCircle.fourierCoeff f m)
  rw [AddCircle.fourier_eval_zero, mul_one, ← Int.periodicHilbertSymbol_eq_neg_I_mul_sign] at hsymb
  refine tendsto_nhds_unique hlim (hsymb.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (fourierCoeff_circleConjugateTruncated hf₁ hε m).symm

/-- **Identification of the conjugate function.** Let `f ∈ Lᵖ`, `1 < p ≤ ∞`, with values in a
complex UMD Banach space. An integrable function whose Fourier coefficients are those of `f`
multiplied by `-i sign m` is the conjugate function of `f` almost everywhere. -/
theorem circleConjugate_ae_eq_of_fourierCoeff [CompleteSpace E] (hE : UMD.beta ℝ E 2 ≠ ∞)
    (hp : 1 < p) (hf : MemLp f p haarAddCircle) (hg : Integrable g haarAddCircle)
    (h : ∀ m, AddCircle.fourierCoeff g m =
      Int.periodicHilbertSymbol m • AddCircle.fourierCoeff f m) :
    circleConjugate f =ᵐ[haarAddCircle] g := by
  have hc : Integrable (circleConjugate f) haarAddCircle :=
    (memLp_circleConjugate_of_beta_ne_top hE (lt_min hp ENNReal.one_lt_two)
      (ne_top_of_le_ne_top ENNReal.ofNat_ne_top (min_le_right _ _))
      (hf.mono_exponent (min_le_left _ _))).integrable (le_min hp.le one_le_two)
  exact hc.ae_eq_of_forall_fourierCoeff_eq hg fun m ↦
    (fourierCoeff_circleConjugate_of_beta_ne_top hE hp hf m).trans (h m).symm

/-- **Inversion.** For `f ∈ Lᵖ`, `1 < p ≤ ∞`, with values in a complex UMD Banach space, the
conjugate function of the conjugate function of `f` is `-f` plus the mean of `f`. -/
theorem circleConjugate_circleConjugate_ae_eq_of_beta_ne_top [CompleteSpace E]
    (hE : UMD.beta ℝ E 2 ≠ ∞) (hp : 1 < p) (hf : MemLp f p haarAddCircle) :
    circleConjugate (circleConjugate f) =ᵐ[haarAddCircle]
      fun x ↦ -f x + AddCircle.fourierCoeff f 0 := by
  wlog hp_top : p ≠ ∞ generalizing p
  · obtain rfl := not_ne_iff.1 hp_top
    exact this ENNReal.one_lt_two (hf.mono_exponent le_top) ENNReal.ofNat_ne_top
  have hf₁ := hf.integrable hp.le
  refine circleConjugate_ae_eq_of_fourierCoeff hE hp
    (memLp_circleConjugate_of_beta_ne_top hE hp hp_top hf) (hf₁.neg.add (integrable_const _))
    fun m ↦ ?_
  simp only [neg_add_eq_sub]
  rw [fourierCoeff_circleConjugate_of_beta_ne_top hE hp hf, smul_smul,
    fourierCoeff_sub (integrable_const _) hf₁, AddCircle.fourierCoeff_const]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [Int.periodicHilbertSymbol_mul_self hm, neg_one_smul, Pi.single_eq_of_ne hm, zero_sub]

end Multiplier

/-! ### Values in a Hilbert space -/

section InnerProductSpace

variable {p : ℝ≥0∞}

section RCLike

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {f : AddCircle (1 : ℝ) → H}
  (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 H]

include 𝕜

/-- **Almost everywhere existence of the conjugate function.** For `f ∈ Lᵖ`, `1 < p ≤ ∞`, on the
circle, with values in a real or complex inner product space, the truncated conjugate functions of
`f` converge at almost every point. -/
theorem ae_hasCircleConjugateAt_of_memLp (hp : 1 < p) (hf : MemLp f p haarAddCircle) :
    ∀ᵐ x ∂haarAddCircle, HasCircleConjugateAt f (circleConjugate f x) x :=
  ae_hasCircleConjugateAt_of_beta_ne_top (UMD.beta_real_two_ne_top 𝕜) hp hf

/-- For `f ∈ Lᵖ`, `1 < p < ∞`, with values in a real or complex inner product space, the conjugate
function of `f` is in `Lᵖ`. -/
theorem memLp_circleConjugate (hp : 1 < p) (hp_top : p ≠ ∞) (hf : MemLp f p haarAddCircle) :
    MemLp (circleConjugate f) p haarAddCircle :=
  memLp_circleConjugate_of_beta_ne_top (UMD.beta_real_two_ne_top 𝕜) hp hp_top hf

/-- **Convergence of the truncations in `Lᵖ`.** For `f ∈ Lᵖ`, `1 < p < ∞`, with values in a real or
complex inner product space, the truncated conjugate functions of `f` converge in `Lᵖ` to the
conjugate function. -/
theorem tendsto_eLpNorm_circleConjugateTruncated_sub (hp : 1 < p) (hp_top : p ≠ ∞)
    (hf : MemLp f p haarAddCircle) :
    Tendsto (fun ε ↦ eLpNorm (fun x ↦ circleConjugateTruncated f ε x - circleConjugate f x) p
      haarAddCircle) (𝓝[>] 0) (𝓝 0) :=
  tendsto_eLpNorm_circleConjugateTruncated_sub_of_beta_ne_top (UMD.beta_real_two_ne_top 𝕜)
    hp hp_top hf

end RCLike

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {f : AddCircle (1 : ℝ) → H}

/-- **The conjugate function is a Fourier multiplier.** For `f ∈ Lᵖ`, `1 < p ≤ ∞`, with values in a
complex inner product space, the `m`-th Fourier coefficient of the conjugate function is that of
`f` multiplied by `Int.periodicHilbertSymbol m = -i sign m`. -/
theorem fourierCoeff_circleConjugate (hp : 1 < p) (hf : MemLp f p haarAddCircle) (m : ℤ) :
    AddCircle.fourierCoeff (circleConjugate f) m =
      Int.periodicHilbertSymbol m • AddCircle.fourierCoeff f m :=
  fourierCoeff_circleConjugate_of_beta_ne_top (UMD.beta_real_two_ne_top ℂ) hp hf m

/-- **Inversion.** For `f ∈ Lᵖ`, `1 < p ≤ ∞`, with values in a complex Hilbert space, the conjugate
function of the conjugate function of `f` is `-f` plus the mean of `f`. -/
theorem circleConjugate_circleConjugate_ae_eq [CompleteSpace H] (hp : 1 < p)
    (hf : MemLp f p haarAddCircle) :
    circleConjugate (circleConjugate f) =ᵐ[haarAddCircle]
      fun x ↦ -f x + AddCircle.fourierCoeff f 0 :=
  circleConjugate_circleConjugate_ae_eq_of_beta_ne_top (UMD.beta_real_two_ne_top ℂ) hp hf

end InnerProductSpace

end TauCeti
