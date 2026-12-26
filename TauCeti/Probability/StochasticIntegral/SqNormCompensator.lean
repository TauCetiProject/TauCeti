/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Stieltjes.Doleans
public import TauCeti.Probability.StochasticIntegral.Isometric
public import TauCeti.Probability.StochasticIntegral.SqNormIntegral
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.DoobMeyer.Uniqueness
import TauCeti.Probability.Martingale.SecondMoment
import TauCeti.Probability.Martingale.SquareIntegrable.DoleansMeasure
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.SimpleProcess.L2Bound
import TauCeti.Probability.Process.SimpleProcess.Martingale
import TauCeti.Probability.Process.SimpleProcess.NormalForm
import TauCeti.Probability.Process.SimpleProcess.Predictable
import TauCeti.Probability.Process.SimpleProcess.Stieltjes

/-!
# The compensator of the squared norm of a stochastic integral

Let `M` be a Hilbert-valued martingale with square-integrable values, and let `A` be a process with
nondecreasing right-continuous paths such that `‖M‖² - A` is a martingale, for example the
predictable quadratic variation `⟨M⟩`. Let `N = ∫ B(V, dM)`, where `B` is a continuous bilinear map
with values in a Hilbert space. The isometry of the stochastic integral computes the expectation of
`‖N t - N s‖²` on the events known at time `s`. This file expresses it with processes:

* if `‖B e x‖ = ‖e‖ ‖x‖`, then `‖N‖² - ∫ ‖V‖² dA` is a martingale;
* in general, `‖B‖² ∫ ‖V‖² dA - ‖N‖²` is a submartingale.

Here `∫ ‖V‖² dA` is the process `t ↦ ∫_{(⊥, t]} ‖V‖² dA` (`TauCeti.sqNormIntegral`). Both statements
are proved for simple processes `V`, and for predictable processes `V` which are square integrable
for the Doléans measure of `A`.

If `V` is simple and `A` is predictable, then `∫ ‖V‖² dA` is predictable. So in the first case it is
the predictable quadratic variation of `N`, by the uniqueness of the Doob–Meyer decomposition:
`⟨∫ B(V, dM)⟩ = ∫ ‖V‖² d⟨M⟩`. In general, if `C` is a process such that `‖N‖² - C` is a martingale,
then `‖B‖² ∫ ‖V‖² dA - C` is a submartingale. This is the inequality
`⟨N⟩ ≤ ‖B‖² ∫ ‖V‖² d⟨M⟩` for the increments, in conditional expectation.

## Main statements

* `MeasureTheory.Martingale.martingale_norm_sq_sub_sqNormIntegral`,
  `MeasureTheory.Martingale.submartingale_mul_sqNormIntegral_sub_norm_sq`: the general criteria, for
  a martingale `N` whose increments have second moments given, or bounded, by `‖V‖² dμ`, where `μ`
  is the Doléans measure of `A`.
* `TauCeti.SimpleProcess.martingale_norm_sq_integral_sub`,
  `TauCeti.SimpleProcess.submartingale_mul_sqNormIntegral_sub_norm_sq_integral`: elementary
  integrals.
* `TauCeti.SimpleProcess.submartingale_mul_sqNormIntegral_sub`: `‖B‖² ∫ ‖V‖² dA - C` is a
  submartingale.
* `TauCeti.SimpleProcess.isStronglyPredictable_sqNormIntegral`: `∫ ‖V‖² dA` is predictable.
* `TauCeti.SimpleProcess.indist_sqNormIntegral`: the predictable quadratic variation of an
  elementary integral.
* `TauCeti.martingale_norm_sq_stochasticIntegralL2_sub`,
  `TauCeti.submartingale_mul_sqNormIntegral_sub_norm_sq_stochasticIntegralL2`: the isometric
  stochastic integral.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §18.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Section I.4d.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

/-- The class of a predictable process in `L²(ν)` can be replaced by the process in the integral of
the squared norm. -/
private theorem setLIntegral_eNorm_toL2Predictable_sq {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderClosedTopology ι] [MeasurableSpace ι]
    [OpensMeasurableSpace ι] {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E]
    {ν : Measure (ι × Ω)} {V : ι → Ω → E} (hV : IsStronglyPredictable 𝓕 V)
    (hV_mem : MemLp (uncurry V) 2 ν) (S : Set (ι × Ω)) :
    ∫⁻ p in S, ‖hV.toL2Predictable hV_mem p‖ₑ ^ 2 ∂ν = ∫⁻ p in S, ‖V p.1 p.2‖ₑ ^ 2 ∂ν :=
  lintegral_congr_ae <| ae_restrict_of_ae <|
    (ae_eq_of_ae_eq_trim (hV.coeFn_toL2Predictable hV_mem)).mono fun p hp ↦ by
      simp only [hp, uncurry]

/-- The expectation of `‖N t‖² - ‖N s‖²` on an event known at time `s` is the second moment of the
increment of the martingale `N`. -/
private theorem setIntegral_norm_sq_sub_norm_sq {ι Ω G : Type*} {mΩ : MeasurableSpace Ω}
    [Preorder ι] {P : Measure Ω} {𝓕 : Filtration ι mΩ} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] {N : ι → Ω → G} (hN : Martingale N 𝓕 P)
    (hN_two : ∀ t, MemLp (N t) 2 P) {s t : ι} (hst : s ≤ t) {S : Set Ω}
    (hS : MeasurableSet[𝓕 s] S) :
    ∫ ω in S, (‖N t ω‖ ^ 2 - ‖N s ω‖ ^ 2) ∂P
      = (∫⁻ ω in S, ‖N t ω - N s ω‖ₑ ^ 2 ∂P).toReal := by
  rw [hN.setLIntegral_eNorm_sub_sq hst (hN_two t) hS, ENNReal.toReal_ofReal]
  rw [← hN.setIntegral_norm_sub_sq hst (hN_two t) hS]
  exact integral_nonneg fun ω ↦ by positivity

/-- If `N` is adapted and `‖N‖² - A` is a martingale, then `A` is adapted. -/
theorem _root_.MeasureTheory.StronglyAdapted.adapted_of_martingale_norm_sq_sub {ι Ω G : Type*}
    {mΩ : MeasurableSpace Ω} [Preorder ι] {P : Measure Ω} {𝓕 : Filtration ι mΩ}
    [SeminormedAddCommGroup G] {N : ι → Ω → G} {A : ι → Ω → ℝ} (hN : StronglyAdapted 𝓕 N)
    (hNA : Martingale (fun t ω ↦ ‖N t ω‖ ^ 2 - A t ω) 𝓕 P) : Adapted 𝓕 A := fun t ↦ by
  convert (((hN t).norm.pow 2).sub (hNA.stronglyAdapted t)).measurable using 1
  ext ω
  simp

variable {ι Ω E F G : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
  [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι]
  [MeasurableSpace ι] [BorelSpace ι] {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  {A : ι → Ω → ℝ}

/-! ### Expectations of the process `∫ ‖V‖² dA` -/

section Expectation

variable [SeminormedAddCommGroup E] [SFinite P] {V : ι → Ω → E}
  (hA : Adapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
  (hV : IsStronglyPredictable 𝓕 V) {s t : ι}
  (hfin : ∫⁻ p in Ioc ⊥ t ×ˢ univ, ‖V p.1 p.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A ≠ ∞)

include hA hA_mono hA_rc hV

/-- The integral of `‖V‖²` over a rectangle `(s, t] × S` for the Doléans measure of `A` is the
expectation of `∫_{(s, t]} ‖V‖² dA` on `S`. -/
theorem setLIntegral_eNorm_sq_doleansMeasureOfMono_Ioc_prod (s t : ι) {S : Set Ω}
    (hS : MeasurableSet S) :
    ∫⁻ p in Ioc s t ×ˢ S, ‖V p.1 p.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A
      = ∫⁻ ω in S, ∫⁻ u in Ioc s t, ‖V u ω‖ₑ ^ 2 ∂stieltjesMeasureOfMono (A · ω) ∂P :=
  Measure.setLIntegral_doleansMeasureOfMono_prod
    (measurable_stieltjesMeasureOfMono (fun t ↦ (hA t).mono (𝓕.le t) le_rfl) hA_mono hA_rc)
    ((hV.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod).eNorm.pow_const 2)
    measurableSet_Ioc hS

include hfin

/-- If `‖V‖²` has a finite integral over `(⊥, t] × Ω` for the Doléans measure of `A`, then almost
surely `∫_{(⊥, t]} ‖V‖² dA` is finite. -/
theorem ae_setLIntegral_eNorm_sq_stieltjesMeasureOfMono_ne_top :
    ∀ᵐ ω ∂P, ∫⁻ u in Ioc ⊥ t, ‖V u ω‖ₑ ^ 2 ∂stieltjesMeasureOfMono (A · ω) ≠ ∞ := by
  rw [setLIntegral_eNorm_sq_doleansMeasureOfMono_Ioc_prod hA hA_mono hA_rc hV _ _ .univ,
    setLIntegral_univ] at hfin
  exact (ae_lt_top ((adapted_setLIntegral_enorm_sq_stieltjesMeasureOfMono hA hA_mono hA_rc
    hV.isStronglyProgressive t).mono (𝓕.le t) le_rfl) hfin).mono fun ω h ↦ h.ne

/-- The expectation of the increment over `(s, t]` of `t ↦ ∫_{(⊥, t]} ‖V‖² dA`, on an event `S`, is
the integral of `‖V‖²` over `(s, t] × S` for the Doléans measure of `A`. -/
theorem setLIntegral_ofReal_sqNormIntegral_sub (hst : s ≤ t) {S : Set Ω} (hS : MeasurableSet S) :
    ∫⁻ ω in S, ENNReal.ofReal (sqNormIntegral A V t ω - sqNormIntegral A V s ω) ∂P
      = ∫⁻ p in Ioc s t ×ˢ S, ‖V p.1 p.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A := by
  rw [setLIntegral_eNorm_sq_doleansMeasureOfMono_Ioc_prod hA hA_mono hA_rc hV _ _ hS]
  refine setLIntegral_congr_fun_ae hS ?_
  filter_upwards [ae_setLIntegral_eNorm_sq_stieltjesMeasureOfMono_ne_top hA hA_mono hA_rc hV hfin]
    with ω hω _ using ofReal_sqNormIntegral_sub hω hst

/-- If `‖V‖²` has a finite integral over `(⊥, t] × Ω` for the Doléans measure of `A`, then the
random variable `∫_{(⊥, t]} ‖V‖² dA` is integrable. -/
theorem integrable_sqNormIntegral : Integrable (sqNormIntegral A V t) P := by
  have hm : Measurable (sqNormIntegral A V t) :=
    (adapted_sqNormIntegral hA hA_mono hA_rc hV.isStronglyProgressive t).mono (𝓕.le t) le_rfl
  refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ sqNormIntegral_nonneg A V t ω)).1 ?_
  have h := setLIntegral_ofReal_sqNormIntegral_sub hA hA_mono hA_rc hV hfin bot_le .univ
  simp only [sqNormIntegral_bot, sub_zero, setLIntegral_univ] at h
  exact h ▸ hfin

/-- The expectation of the increment over `(s, t]` of `t ↦ ∫_{(⊥, t]} ‖V‖² dA`, on an event `S`, as
a Bochner integral. -/
theorem setIntegral_sqNormIntegral_sub (hst : s ≤ t) {S : Set Ω} (hS : MeasurableSet S) :
    ∫ ω in S, (sqNormIntegral A V t ω - sqNormIntegral A V s ω) ∂P
      = (∫⁻ p in Ioc s t ×ˢ S, ‖V p.1 p.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A).toReal := by
  have hm (r : ι) : Measurable (sqNormIntegral A V r) :=
    (adapted_sqNormIntegral hA hA_mono hA_rc hV.isStronglyProgressive r).mono (𝓕.le r) le_rfl
  have hsub : Measurable fun ω ↦ sqNormIntegral A V t ω - sqNormIntegral A V s ω :=
    (hm t).sub (hm s)
  rw [← setLIntegral_ofReal_sqNormIntegral_sub hA hA_mono hA_rc hV hfin hst hS,
    integral_eq_lintegral_of_nonneg_ae ?_ hsub.aestronglyMeasurable]
  filter_upwards [ae_restrict_of_ae
    (ae_setLIntegral_eNorm_sq_stieltjesMeasureOfMono_ne_top hA hA_mono hA_rc hV hfin)] with ω hω
  rw [Pi.zero_apply, sub_nonneg, sqNormIntegral_def, sqNormIntegral_def]
  exact ENNReal.toReal_mono hω (lintegral_mono_set (Ioc_subset_Ioc_right hst))

end Expectation

/-! ### From second moments of increments to compensators -/

section Criterion

variable [SigmaFiniteFiltration P 𝓕] [SeminormedAddCommGroup E] [NormedAddCommGroup G]
  [InnerProductSpace ℝ G] [CompleteSpace G] {V : ι → Ω → E} {N : ι → Ω → G}

/-- Let `N` be a Hilbert-valued martingale with square-integrable values. Suppose that the second
moments of its increments are given by the measure `‖V‖² dμ`, where `μ` is the Doléans measure of an
adapted process `A` with nondecreasing right-continuous paths:
`E[1_S ‖N t - N s‖²] = ∫_{(s, t] × S} ‖V‖² dμ` for `s ≤ t` and `S ∈ 𝓕 s`. Then
`‖N‖² - ∫ ‖V‖² dA` is a martingale. -/
theorem _root_.MeasureTheory.Martingale.martingale_norm_sq_sub_sqNormIntegral
    (hN : Martingale N 𝓕 P) (hN_two : ∀ t, MemLp (N t) 2 P) (hA : Adapted 𝓕 A)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hV : IsStronglyPredictable 𝓕 V)
    (h : ∀ ⦃s t⦄, s ≤ t → ∀ S, MeasurableSet[𝓕 s] S → ∫⁻ ω in S, ‖N t ω - N s ω‖ₑ ^ 2 ∂P
      = ∫⁻ p in Ioc s t ×ˢ S, ‖V p.1 p.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A) :
    Martingale (fun t ω ↦ ‖N t ω‖ ^ 2 - sqNormIntegral A V t ω) 𝓕 P := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hfin (t : ι) :
      ∫⁻ p in Ioc ⊥ t ×ˢ univ, ‖V p.1 p.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A ≠ ∞ := by
    rw [← h bot_le univ .univ, hN.setLIntegral_eNorm_sub_sq bot_le (hN_two t) .univ]
    exact ENNReal.ofReal_ne_top
  have hN_int (t : ι) : Integrable (fun ω ↦ ‖N t ω‖ ^ 2) P := (hN_two t).norm.integrable_sq
  have hV_int (t : ι) := integrable_sqNormIntegral hA hA_mono hA_rc hV (hfin t)
  refine (StronglyAdapted.martingale_iff_setIntegral_eq
    (X := fun t ω ↦ ‖N t ω‖ ^ 2 - sqNormIntegral A V t ω) (fun t ↦ ?_)
    fun t ↦ (hN_int t).sub (hV_int t)).2 fun s t hst S hS ↦ ?_
  · exact ((hN.stronglyAdapted t).norm.pow 2).sub
      (adapted_sqNormIntegral hA hA_mono hA_rc hV.isStronglyProgressive t).stronglyMeasurable
  · have h₁ := setIntegral_norm_sq_sub_norm_sq hN hN_two hst hS
    rw [h hst S hS, ← setIntegral_sqNormIntegral_sub hA hA_mono hA_rc hV (hfin t) hst
      (𝓕.le s S hS), integral_sub (hN_int t).integrableOn (hN_int s).integrableOn,
      integral_sub (hV_int t).integrableOn (hV_int s).integrableOn] at h₁
    rw [integral_sub (hN_int s).integrableOn (hV_int s).integrableOn,
      integral_sub (hN_int t).integrableOn (hV_int t).integrableOn]
    linarith

/-- Let `N` be a Hilbert-valued martingale with square-integrable values. Suppose that the second
moments of its increments are at most those of the measure `c ‖V‖² dμ`, where `μ` is the Doléans
measure of an adapted process `A` with nondecreasing right-continuous paths:
`E[1_S ‖N t - N s‖²] ≤ c ∫_{(s, t] × S} ‖V‖² dμ` for `s ≤ t` and `S ∈ 𝓕 s`. If `‖V‖²` has a finite
integral over `(⊥, t] × Ω` for every `t`, then `c ∫ ‖V‖² dA - ‖N‖²` is a submartingale. -/
theorem _root_.MeasureTheory.Martingale.submartingale_mul_sqNormIntegral_sub_norm_sq
    (hN : Martingale N 𝓕 P) (hN_two : ∀ t, MemLp (N t) 2 P) (hA : Adapted 𝓕 A)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hV : IsStronglyPredictable 𝓕 V) {c : ℝ} (hc : 0 ≤ c)
    (hfin : ∀ t, ∫⁻ p in Ioc ⊥ t ×ˢ univ, ‖V p.1 p.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A ≠ ∞)
    (h : ∀ ⦃s t⦄, s ≤ t → ∀ S, MeasurableSet[𝓕 s] S → ∫⁻ ω in S, ‖N t ω - N s ω‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal c * ∫⁻ p in Ioc s t ×ˢ S, ‖V p.1 p.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A) :
    Submartingale (fun t ω ↦ c * sqNormIntegral A V t ω - ‖N t ω‖ ^ 2) 𝓕 P := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hN_int (t : ι) : Integrable (fun ω ↦ ‖N t ω‖ ^ 2) P := (hN_two t).norm.integrable_sq
  have hV_int (t : ι) := integrable_sqNormIntegral hA hA_mono hA_rc hV (hfin t)
  refine submartingale_of_setIntegral_le (fun t ↦ ?_)
    (fun t ↦ ((hV_int t).const_mul c).sub (hN_int t)) fun s t hst S hS ↦ ?_
  · exact ((adapted_sqNormIntegral hA hA_mono hA_rc
      hV.isStronglyProgressive t).stronglyMeasurable.const_mul c).sub
      ((hN.stronglyAdapted t).norm.pow 2)
  · have hS_fin : ∫⁻ p in Ioc s t ×ˢ S, ‖V p.1 p.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A ≠ ∞ :=
      ne_top_of_le_ne_top (hfin t)
        (lintegral_mono_set (prod_mono (Ioc_subset_Ioc_left bot_le) (subset_univ S)))
    have h₁ := ENNReal.toReal_mono (by finiteness) (h hst S hS)
    rw [← setIntegral_norm_sq_sub_norm_sq hN hN_two hst hS, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc, ← setIntegral_sqNormIntegral_sub hA hA_mono hA_rc hV (hfin t) hst
      (𝓕.le s S hS), integral_sub (hN_int t).integrableOn (hN_int s).integrableOn,
      integral_sub (hV_int t).integrableOn (hV_int s).integrableOn] at h₁
    rw [integral_sub ((hV_int s).const_mul c).integrableOn (hN_int s).integrableOn,
      integral_sub ((hV_int t).const_mul c).integrableOn (hN_int t).integrableOn,
      integral_const_mul, integral_const_mul]
    linarith

end Criterion

/-! ### Simple integrands -/

namespace SimpleProcess

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [CompactIccSpace ι] in
/-- The process `t ↦ ∫_{(⊥, t]} ‖V‖² dA` of a simple process `V` is finite. -/
theorem setLIntegral_eNorm_sq_stieltjesMeasureOfMono_ne_top (V : SimpleProcess E 𝓕)
    (A : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞ := by
  obtain ⟨D, hD⟩ := V.exists_norm_coe_le
  refine (setLIntegral_lt_top_of_le_nnreal (stieltjesMeasureOfMono_Ioc_ne_top _ _ _)
    ⟨D.toNNReal ^ 2, fun s _ ↦ ?_⟩).ne
  rw [ENNReal.coe_pow, ← ofReal_norm]
  gcongr
  exact ENNReal.ofReal_le_ofReal (hD s ω)

/-- For a simple process `V` and a predictable process `A` with nondecreasing right-continuous
paths, the process `t ↦ ∫_{(⊥, t]} ‖V‖² dA` is predictable: it is the elementary integral against
`A` of a real simple process with process `‖V‖²`. -/
theorem isStronglyPredictable_sqNormIntegral (V : SimpleProcess E 𝓕)
    (hA : IsStronglyPredictable 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) :
    IsStronglyPredictable 𝓕 (sqNormIntegral A V) := by
  obtain ⟨W, hW⟩ := V.exists_coe_eq_comp (g := fun x ↦ ‖x‖ ^ 2) (by fun_prop) (by simp)
    fun D ↦ ⟨D ^ 2, fun x hx ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg x) hx 2⟩
  suffices h : sqNormIntegral A V = (W ●[ContinuousLinearMap.mul ℝ ℝ] A) from
    h ▸ W.isStronglyPredictable_integral hA
  ext t ω
  rw [W.integral_apply_eq_setIntegral_stieltjesMeasureOfMono (hA_mono ω) (hA_rc ω) t,
    sqNormIntegral_def, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun s ↦ by simp [hW])
      (by simpa using W.isStronglyPredictable.stronglyMeasurable_path.aestronglyMeasurable)]
  simp [hW, ENNReal.ofReal_pow]

variable [SigmaFiniteFiltration P 𝓕] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {M : ι → Ω → F} {C : ι → Ω → ℝ} {B : E →L[ℝ] F →L[ℝ] G} (V : SimpleProcess E 𝓕)
  (hM : Martingale M 𝓕 P) (hM_two : ∀ t, MemLp (M t) 2 P)
  (hMA : Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) 𝓕 P)
  (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))

include hM hM_two hMA hA_mono hA_rc

/-- Let `M` be a Hilbert-valued martingale with square-integrable values and let `A` be a process
with nondecreasing right-continuous paths such that `‖M‖² - A` is a martingale. For a simple process
`V` and a continuous bilinear map `B` with values in a Hilbert space such that `‖B e x‖ = ‖e‖ ‖x‖`,
`‖V ●[B] M‖² - ∫ ‖V‖² dA` is a martingale. -/
theorem martingale_norm_sq_integral_sub (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖) :
    Martingale (fun t ω ↦ ‖(V ●[B] M) t ω‖ ^ 2 - sqNormIntegral A V t ω) 𝓕 P :=
  (V.martingale_integral hM).martingale_norm_sq_sub_sqNormIntegral
    (fun _ ↦ V.memLp_integral_apply fun s _ ↦ hM_two s)
    (hM.stronglyAdapted.adapted_of_martingale_norm_sq_sub hMA) hA_mono hA_rc
    V.isStronglyPredictable fun _ _ hst _ hS ↦
      V.setLIntegral_eNorm_integral_sub_sq_eq hM hB (fun _ v _ huv _ _ hF ↦
        hM.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral hMA hA_mono hA_rc huv (hM_two v) hF)
        hst ((hM_two _).sub (hM_two _)) hS

/-- Let `M` be a Hilbert-valued martingale with square-integrable values and let `A` be a process
with nondecreasing right-continuous paths such that `‖M‖² - A` is a martingale. For a simple process
`V` and a continuous bilinear map `B` with values in a Hilbert space,
`‖B‖² ∫ ‖V‖² dA - ‖V ●[B] M‖²` is a submartingale. -/
theorem submartingale_mul_sqNormIntegral_sub_norm_sq_integral :
    Submartingale (fun t ω ↦ ‖B‖ ^ 2 * sqNormIntegral A V t ω - ‖(V ●[B] M) t ω‖ ^ 2) 𝓕 P := by
  refine (V.martingale_integral hM).submartingale_mul_sqNormIntegral_sub_norm_sq
    (fun t ↦ V.memLp_integral_apply fun s _ ↦ hM_two s)
    (hM.stronglyAdapted.adapted_of_martingale_norm_sq_sub hMA) hA_mono hA_rc
    V.isStronglyPredictable (by positivity) (fun t ↦ ?_) fun _ _ hst _ hS ↦ ?_
  · obtain ⟨D, hD⟩ := V.exists_norm_coe_le
    refine (setLIntegral_lt_top_of_le_nnreal ?_ ⟨D.toNNReal ^ 2, fun p _ ↦ ?_⟩).ne
    · rw [hM.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral hMA hA_mono hA_rc bot_le (hM_two t)
        .univ, hM.setLIntegral_eNorm_sub_sq bot_le (hM_two t) .univ]
      exact ENNReal.ofReal_ne_top
    · rw [ENNReal.coe_pow, ← ofReal_norm]
      gcongr
      exact ENNReal.ofReal_le_ofReal (hD p.1 p.2)
  · rw [ENNReal.ofReal_pow (norm_nonneg B), ofReal_norm]
    exact V.setLIntegral_eNorm_integral_sub_sq_le hM (fun _ v _ huv _ _ hF ↦
      (hM.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral hMA hA_mono hA_rc huv (hM_two v) hF).ge)
      hst ((hM_two _).sub (hM_two _)) hS

/-- If moreover `C` is any process such that `‖V ●[B] M‖² - C` is a martingale, then
`‖B‖² ∫ ‖V‖² dA - C` is a submartingale. -/
theorem submartingale_mul_sqNormIntegral_sub
    (hC : Martingale (fun t ω ↦ ‖(V ●[B] M) t ω‖ ^ 2 - C t ω) 𝓕 P) :
    Submartingale (fun t ω ↦ ‖B‖ ^ 2 * sqNormIntegral A V t ω - C t ω) 𝓕 P := by
  convert (V.submartingale_mul_sqNormIntegral_sub_norm_sq_integral (B := B) hM hM_two hMA hA_mono
    hA_rc).add_martingale hC using 1
  ext t ω
  simp

/-- **The predictable quadratic variation of an elementary integral.** Let `M` be a Hilbert-valued
martingale with square-integrable values, and let `B` be a continuous bilinear map with values in a
Hilbert space such that `‖B e x‖ = ‖e‖ ‖x‖`. Let `A` and `C` be predictable processes with
nondecreasing right-continuous paths, with `C ⊥ = 0` almost surely, such that `‖M‖² - A` and
`‖V ●[B] M‖² - C` are martingales. Then `C t = ∫_{(⊥, t]} ‖V‖² dA` for all `t`, almost surely. -/
theorem indist_sqNormIntegral (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖) (hA : IsStronglyPredictable 𝓕 A)
    (hVC : Martingale (fun t ω ↦ ‖(V ●[B] M) t ω‖ ^ 2 - C t ω) 𝓕 P)
    (hC : IsStronglyPredictable 𝓕 C) (hC_mono : ∀ ω, Monotone (C · ω))
    (hC_rc : ∀ ω, IsRightContinuous (C · ω)) (hC_bot : C ⊥ =ᵐ[P] 0) :
    C ≡ᵐ[P] sqNormIntegral A V := by
  have hfin (ω : Ω) (t : ι) := V.setLIntegral_eNorm_sq_stieltjesMeasureOfMono_ne_top A t ω
  refine (doob_meyer_unique_of_integrable (S := fun t ω ↦ ‖(V ●[B] M) t ω‖ ^ 2)
    (fun t ↦ (V.memLp_integral_apply fun s _ ↦ hM_two s).norm.integrable_sq)
    (by ext; simp) (by ext; simp) hVC
    (V.martingale_norm_sq_integral_sub hM hM_two hMA hA_mono hA_rc hB) hC hC_mono hC_rc
    (V.isStronglyPredictable_sqNormIntegral hA hA_mono hA_rc)
    (fun ω ↦ monotone_sqNormIntegral (hfin ω)) (fun ω ↦ isRightContinuous_sqNormIntegral (hfin ω))
    ?_).1
  filter_upwards [hC_bot] with ω hω
  simp [hω]

end SimpleProcess

/-! ### Square-integrable integrands -/

section SquareIntegrable

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [IsFiniteMeasure P] [𝓕.IsComplete P] [IsFiniteMeasure (P.doleansMeasureOfMono A)]
  {M : ι → Ω → F} {V : ι → Ω → E} {B : E →L[ℝ] F →L[ℝ] G} (hM : IsSquareIntegrable M 𝓕 P)
  (hMA : Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) 𝓕 P)
  (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
  (hV : IsStronglyPredictable 𝓕 V) (hV_mem : MemLp (uncurry V) 2 (P.doleansMeasureOfMono A))

include hMA hA_mono hA_rc

/-- **The compensator of the squared norm of a stochastic integral.** Let `M` be a Hilbert-valued
square-integrable martingale and let `A` be a process with nondecreasing right-continuous paths such
that `‖M‖² - A` is a martingale, for example the predictable quadratic variation of `M`. Let `B` be
a continuous bilinear map with values in a Hilbert space such that `‖B e x‖ = ‖e‖ ‖x‖`. For a
predictable process `V` which is square integrable for the Doléans measure of `A`, the stochastic
integral `N = ∫ B(V, dM)` is such that `‖N‖² - ∫ ‖V‖² dA` is a martingale. -/
theorem martingale_norm_sq_stochasticIntegralL2_sub (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖) :
    Martingale (fun t ω ↦ ‖stochasticIntegralL2 B hM (P.doleansMeasureOfMono A)
      (hV.toL2Predictable hV_mem) t ω‖ ^ 2 - sqNormIntegral A V t ω) 𝓕 P := by
  set N := stochasticIntegralL2 B hM (P.doleansMeasureOfMono A) (hV.toL2Predictable hV_mem)
  refine N.isSquareIntegrable.martingale.martingale_norm_sq_sub_sqNormIntegral
    N.isSquareIntegrable.memLp_two
    (hM.martingale.stronglyAdapted.adapted_of_martingale_norm_sq_sub hMA) hA_mono hA_rc hV
    fun s t hst S hS ↦ ?_
  rw [← setLIntegral_eNorm_toL2Predictable_sq hV hV_mem]
  exact setLIntegral_eNorm_stochasticIntegralL2_sub_sq_eq hM hB (fun _ v huv _ hF ↦
    hM.martingale.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral hMA hA_mono hA_rc huv
      (hM.memLp_two v) hF) _ hst hS

/-- Let `M` be a Hilbert-valued square-integrable martingale and let `A` be a process with
nondecreasing right-continuous paths such that `‖M‖² - A` is a martingale. For a continuous bilinear
map `B` with values in a Hilbert space and a predictable process `V` which is square integrable for
the Doléans measure of `A`, the stochastic integral `N = ∫ B(V, dM)` is such that
`‖B‖² ∫ ‖V‖² dA - ‖N‖²` is a submartingale. -/
theorem submartingale_mul_sqNormIntegral_sub_norm_sq_stochasticIntegralL2 :
    Submartingale (fun t ω ↦ ‖B‖ ^ 2 * sqNormIntegral A V t ω -
      ‖stochasticIntegralL2 B hM (P.doleansMeasureOfMono A) (hV.toL2Predictable hV_mem) t ω‖ ^ 2)
      𝓕 P := by
  set N := stochasticIntegralL2 B hM (P.doleansMeasureOfMono A) (hV.toL2Predictable hV_mem)
  refine N.isSquareIntegrable.martingale.submartingale_mul_sqNormIntegral_sub_norm_sq
    N.isSquareIntegrable.memLp_two
    (hM.martingale.stronglyAdapted.adapted_of_martingale_norm_sq_sub hMA) hA_mono hA_rc hV
    (by positivity) (fun t ↦ ?_) fun s t hst S hS ↦ ?_
  · have h := eLpNorm_two_sq_eq_lintegral hV_mem.aestronglyMeasurable
    exact ne_top_of_le_ne_top (h ▸ ENNReal.pow_ne_top hV_mem.eLpNorm_ne_top)
      (setLIntegral_le_lintegral _ _)
  · rw [ENNReal.ofReal_pow (norm_nonneg B), ofReal_norm,
      ← setLIntegral_eNorm_toL2Predictable_sq hV hV_mem]
    exact setLIntegral_eNorm_stochasticIntegralL2_sub_sq_le hM (fun _ v huv _ hF ↦
      (hM.martingale.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral hMA hA_mono hA_rc huv
        (hM.memLp_two v) hF).ge) _ hst hS

end SquareIntegrable

end TauCeti
