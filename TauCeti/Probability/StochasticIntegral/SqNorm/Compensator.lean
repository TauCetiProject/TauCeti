/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticIntegral.Isometric.Basic
public import TauCeti.Probability.StochasticIntegral.SqNorm.Integral
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.DoobMeyer.Uniqueness
import TauCeti.Probability.Martingale.SecondMoment
import TauCeti.Probability.Martingale.SquareIntegrable.DoleansMeasure
import TauCeti.Probability.Process.Filtration.Progressive
import TauCeti.Probability.Process.SimpleProcess.L2Bound
import TauCeti.Probability.StochasticIntegral.ControlProcess.Integrable
import TauCeti.Probability.StochasticIntegral.SqNorm.Doleans
import TauCeti.Probability.StochasticIntegral.SqNorm.Predictable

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
are proved in two cases:

* `V` is simple, and `M` is any martingale as above, for a σ-finite filtration;
* `V` is predictable and square integrable for the Doléans measure of `A`, and `N` is the isometric
  stochastic integral `TauCeti.stochasticIntegralL2`. This case needs more: `M` is a càdlàg
  martingale bounded in `L²` (`TauCeti.IsSquareIntegrable`), the filtration is complete, and the
  underlying measure and the Doléans measure of `A` are finite.

Suppose now that `V` is simple. If `A` is predictable, then `∫ ‖V‖² dA` is predictable
(`TauCeti.SimpleProcess.isStronglyPredictable_sqNormIntegral`). So if moreover
`‖B e x‖ = ‖e‖ ‖x‖`, it is the predictable quadratic variation of `N`, by the uniqueness of the
Doob–Meyer decomposition: `⟨∫ B(V, dM)⟩ = ∫ ‖V‖² d⟨M⟩`. For any `B`, if `C` is a process such that
`‖N‖² - C` is a martingale, then `‖B‖² ∫ ‖V‖² dA - C` is a submartingale. This is the inequality
`⟨N⟩ ≤ ‖B‖² ∫ ‖V‖² d⟨M⟩` for the increments, in conditional expectation.

## Main statements

* `MeasureTheory.Martingale.martingale_norm_sq_sub_sqNormIntegral`,
  `MeasureTheory.Martingale.submartingale_mul_sqNormIntegral_sub_norm_sq`: the general criteria, for
  a strongly progressive process `V` and a martingale `N` whose increments have second moments given
  by `‖V‖² dμ`, or bounded by `c ‖V‖² dμ` with `c ≥ 0`, where `μ` is the Doléans measure of `A`.
* `TauCeti.SimpleProcess.martingale_norm_sq_integral_sub_sqNormIntegral`,
  `TauCeti.SimpleProcess.submartingale_mul_sqNormIntegral_sub_norm_sq_integral`: elementary
  integrals.
* `TauCeti.SimpleProcess.submartingale_mul_sqNormIntegral_sub`: `‖B‖² ∫ ‖V‖² dA - C` is a
  submartingale.
* `TauCeti.SimpleProcess.indist_sqNormIntegral`: the predictable quadratic variation of an
  elementary integral.
* `TauCeti.martingale_norm_sq_stochasticIntegralL2_sub_sqNormIntegral`,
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

variable {ι Ω E F G : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
  [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι]
  [MeasurableSpace ι] [BorelSpace ι] {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  {A : ι → Ω → ℝ}

/-! ### From second moments of increments to compensators -/

section Criterion

variable [SigmaFiniteFiltration P 𝓕] [SeminormedAddCommGroup E] [NormedAddCommGroup G]
  [InnerProductSpace ℝ G] [CompleteSpace G] {V : ι → Ω → E} {N : ι → Ω → G}

/-- Let `N` be a Hilbert-valued martingale with square-integrable values, let `A` be an adapted
process with nondecreasing right-continuous paths, and let `V` be a strongly progressive process.
Suppose that the second moments of the increments of `N` are given by the measure `‖V‖² dμ`, where
`μ` is the Doléans measure of `A`:
`E[1_S ‖N t - N s‖²] = ∫_{(s, t] × S} ‖V‖² dμ` for `s ≤ t` and `S ∈ 𝓕 s`. Then
`‖N‖² - ∫ ‖V‖² dA` is a martingale. -/
theorem _root_.MeasureTheory.Martingale.martingale_norm_sq_sub_sqNormIntegral
    (hN : Martingale N 𝓕 P) (hN_two : ∀ t, MemLp (N t) 2 P) (hA : Adapted 𝓕 A)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hV : IsStronglyProgressive 𝓕 V)
    (h : ∀ ⦃s t⦄, s ≤ t → ∀ S, MeasurableSet[𝓕 s] S → ∫⁻ ω in S, ‖N t ω - N s ω‖ₑ ^ 2 ∂P
      = ∫⁻ p in Ioc s t ×ˢ S, ‖V p.1 p.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A) :
    Martingale (fun t ω ↦ ‖N t ω‖ ^ 2 - sqNormIntegral A V t ω) 𝓕 P := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hfin (t : ι) :
      ∫⁻ p in Ioc ⊥ t ×ˢ univ, ‖V p.1 p.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A ≠ ∞ := by
    rw [← h bot_le univ .univ, hN.setLIntegral_eNorm_sub_sq bot_le (hN_two t) .univ]
    exact ENNReal.ofReal_ne_top
  have hN_int (t : ι) : Integrable (fun ω ↦ ‖N t ω‖ ^ 2) P := (hN_two t).norm.integrable_sq
  have hA_meas := measurable_stieltjesMeasureOfMono (fun t ↦ (hA t).mono (𝓕.le t) le_rfl)
    hA_mono hA_rc
  have hV_meas : AEStronglyMeasurable (uncurry V) (P.doleansMeasureOfMono A) :=
    hV.stronglyMeasurable_uncurry.aestronglyMeasurable
  have hV_int (t : ι) := hV_meas.integrable_sqNormIntegral hA_meas (hfin t)
  refine (StronglyAdapted.martingale_iff_setIntegral_eq
    (X := fun t ω ↦ ‖N t ω‖ ^ 2 - sqNormIntegral A V t ω) (fun t ↦ ?_)
    fun t ↦ (hN_int t).sub (hV_int t)).2 fun s t hst S hS ↦ ?_
  · exact ((hN.stronglyAdapted t).norm.pow 2).sub
      (adapted_sqNormIntegral hA hA_mono hA_rc hV t).stronglyMeasurable
  · have h₁ := hN.setIntegral_norm_sq_sub_norm_sq hst (hN_two t) hS
    rw [h hst S hS, ← hV_meas.setIntegral_sqNormIntegral_sub hA_meas (hfin t) hst
      (𝓕.le s S hS), integral_sub (hN_int t).integrableOn (hN_int s).integrableOn,
      integral_sub (hV_int t).integrableOn (hV_int s).integrableOn] at h₁
    rw [integral_sub (hN_int s).integrableOn (hV_int s).integrableOn,
      integral_sub (hN_int t).integrableOn (hV_int t).integrableOn]
    linarith

/-- Let `N` be a Hilbert-valued martingale with square-integrable values, let `A` be an adapted
process with nondecreasing right-continuous paths, and let `V` be a strongly progressive process.
Suppose that, for a constant `c ≥ 0`, the second moments of the increments of `N` are bounded by the
measure `c ‖V‖² dμ`, where `μ` is the Doléans measure of `A`:
`E[1_S ‖N t - N s‖²] ≤ c ∫_{(s, t] × S} ‖V‖² dμ` for `s ≤ t` and `S ∈ 𝓕 s`. If `‖V‖²` has a finite
integral over `(⊥, t] × Ω` for every `t`, then `c ∫ ‖V‖² dA - ‖N‖²` is a submartingale. -/
theorem _root_.MeasureTheory.Martingale.submartingale_mul_sqNormIntegral_sub_norm_sq
    (hN : Martingale N 𝓕 P) (hN_two : ∀ t, MemLp (N t) 2 P) (hA : Adapted 𝓕 A)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hV : IsStronglyProgressive 𝓕 V) {c : ℝ} (hc : 0 ≤ c)
    (hfin : ∀ t, ∫⁻ p in Ioc ⊥ t ×ˢ univ, ‖V p.1 p.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A ≠ ∞)
    (h : ∀ ⦃s t⦄, s ≤ t → ∀ S, MeasurableSet[𝓕 s] S → ∫⁻ ω in S, ‖N t ω - N s ω‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal c * ∫⁻ p in Ioc s t ×ˢ S, ‖V p.1 p.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A) :
    Submartingale (fun t ω ↦ c * sqNormIntegral A V t ω - ‖N t ω‖ ^ 2) 𝓕 P := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hN_int (t : ι) : Integrable (fun ω ↦ ‖N t ω‖ ^ 2) P := (hN_two t).norm.integrable_sq
  have hA_meas := measurable_stieltjesMeasureOfMono (fun t ↦ (hA t).mono (𝓕.le t) le_rfl)
    hA_mono hA_rc
  have hV_meas : AEStronglyMeasurable (uncurry V) (P.doleansMeasureOfMono A) :=
    hV.stronglyMeasurable_uncurry.aestronglyMeasurable
  have hV_int (t : ι) := hV_meas.integrable_sqNormIntegral hA_meas (hfin t)
  refine submartingale_of_setIntegral_le (fun t ↦ ?_)
    (fun t ↦ ((hV_int t).const_mul c).sub (hN_int t)) fun s t hst S hS ↦ ?_
  · exact ((adapted_sqNormIntegral hA hA_mono hA_rc hV t).stronglyMeasurable.const_mul c).sub
      ((hN.stronglyAdapted t).norm.pow 2)
  · have hS_fin : ∫⁻ p in Ioc s t ×ˢ S, ‖V p.1 p.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A ≠ ∞ :=
      ne_top_of_le_ne_top (hfin t)
        (lintegral_mono_set (prod_mono (Ioc_subset_Ioc_left bot_le) (subset_univ S)))
    have h₁ := ENNReal.toReal_mono (by finiteness) (h hst S hS)
    rw [← hN.setIntegral_norm_sq_sub_norm_sq hst (hN_two t) hS, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc, ← hV_meas.setIntegral_sqNormIntegral_sub hA_meas (hfin t) hst
      (𝓕.le s S hS), integral_sub (hN_int t).integrableOn (hN_int s).integrableOn,
      integral_sub (hV_int t).integrableOn (hV_int s).integrableOn] at h₁
    rw [integral_sub ((hV_int s).const_mul c).integrableOn (hN_int s).integrableOn,
      integral_sub ((hV_int t).const_mul c).integrableOn (hN_int t).integrableOn,
      integral_const_mul, integral_const_mul]
    linarith

end Criterion

/-! ### Simple integrands -/

namespace SimpleProcess

variable [SigmaFiniteFiltration P 𝓕] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {M : ι → Ω → F} {C : ι → Ω → ℝ} {B : E →L[ℝ] F →L[ℝ] G} (V : SimpleProcess E 𝓕)
  (hM : Martingale M 𝓕 P) (hM_two : ∀ t, MemLp (M t) 2 P)
  (hMA : Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) 𝓕 P)
  (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))

include hM hM_two hMA hA_mono hA_rc

/-- Let `M` be a Hilbert-valued martingale with square-integrable values and let `A` be a process
with nondecreasing right-continuous paths such that `‖M‖² - A` is a martingale. For a simple process
`V` and a continuous bilinear map `B` with values in a Hilbert space such that `‖B e x‖ = ‖e‖ ‖x‖`,
`‖V ●[B] M‖² - ∫ ‖V‖² dA` is a martingale. -/
theorem martingale_norm_sq_integral_sub_sqNormIntegral (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖) :
    Martingale (fun t ω ↦ ‖(V ●[B] M) t ω‖ ^ 2 - sqNormIntegral A V t ω) 𝓕 P :=
  (V.martingale_integral hM).martingale_norm_sq_sub_sqNormIntegral
    (fun _ ↦ V.memLp_integral_apply fun s _ ↦ hM_two s)
    (hM.stronglyAdapted.adapted_of_martingale_norm_sq_sub hMA) hA_mono hA_rc
    V.isStronglyPredictable.isStronglyProgressive fun _ _ hst _ hS ↦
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
    V.isStronglyPredictable.isStronglyProgressive (by positivity) (fun t ↦ ?_) fun _ _ hst _ hS ↦ ?_
  · have : IsFiniteMeasure ((P.doleansMeasureOfMono A).restrict (Ioc ⊥ t ×ˢ univ)) :=
      isFiniteMeasure_restrict.2
        (hM.doleansMeasureOfMono_Ioc_prod_univ_ne_top hMA hA_mono hA_rc (hM_two t))
    have h := V.memLp 2 ((P.doleansMeasureOfMono A).restrict (Ioc ⊥ t ×ˢ univ))
    exact (h.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.1 h).ne
  · rw [ENNReal.ofReal_pow (norm_nonneg B), ofReal_norm]
    exact V.setLIntegral_eNorm_integral_sub_sq_le hM (fun _ v _ huv _ _ hF ↦
      (hM.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral hMA hA_mono hA_rc huv (hM_two v) hF).ge)
      hst ((hM_two _).sub (hM_two _)) hS

/-- Let `M` be a Hilbert-valued martingale with square-integrable values and let `A` be a process
with nondecreasing right-continuous paths such that `‖M‖² - A` is a martingale. Let `V` be a simple
process and let `B` be a continuous bilinear map with values in a Hilbert space. If `C` is a process
such that `‖V ●[B] M‖² - C` is a martingale, then `‖B‖² ∫ ‖V‖² dA - C` is a submartingale. -/
theorem submartingale_mul_sqNormIntegral_sub
    (hC : Martingale (fun t ω ↦ ‖(V ●[B] M) t ω‖ ^ 2 - C t ω) 𝓕 P) :
    Submartingale (fun t ω ↦ ‖B‖ ^ 2 * sqNormIntegral A V t ω - C t ω) 𝓕 P := by
  convert (V.submartingale_mul_sqNormIntegral_sub_norm_sq_integral (B := B) hM hM_two hMA hA_mono
    hA_rc).add_martingale hC using 1
  ext t ω
  simp

/-- **The predictable quadratic variation of an elementary integral.** Let `M` be a Hilbert-valued
martingale with square-integrable values, let `V` be a simple process, and let `B` be a continuous
bilinear map with values in a Hilbert space such that `‖B e x‖ = ‖e‖ ‖x‖`. Let `A` and `C` be
predictable processes with nondecreasing right-continuous paths, with `C ⊥ = 0` almost surely, such
that `‖M‖² - A` and `‖V ●[B] M‖² - C` are martingales. Then `C t = ∫_{(⊥, t]} ‖V‖² dA` for all `t`,
almost surely. -/
theorem indist_sqNormIntegral (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖) (hA : IsStronglyPredictable 𝓕 A)
    (hVC : Martingale (fun t ω ↦ ‖(V ●[B] M) t ω‖ ^ 2 - C t ω) 𝓕 P)
    (hC : IsStronglyPredictable 𝓕 C) (hC_mono : ∀ ω, Monotone (C · ω))
    (hC_rc : ∀ ω, IsRightContinuous (C · ω)) (hC_bot : C ⊥ =ᵐ[P] 0) :
    C ≡ᵐ[P] sqNormIntegral A V := by
  have hfin := (V.isControlIntegrable (A := A)).lintegral_ne_top
  refine (doob_meyer_unique_of_integrable (S := fun t ω ↦ ‖(V ●[B] M) t ω‖ ^ 2)
    (fun t ↦ (V.memLp_integral_apply fun s _ ↦ hM_two s).norm.integrable_sq)
    (by ext; simp) (by ext; simp) hVC
    (V.martingale_norm_sq_integral_sub_sqNormIntegral hM hM_two hMA hA_mono hA_rc hB) hC hC_mono
    hC_rc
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
theorem martingale_norm_sq_stochasticIntegralL2_sub_sqNormIntegral
    (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖) :
    Martingale (fun t ω ↦ ‖stochasticIntegralL2 B hM (P.doleansMeasureOfMono A)
      (hV.toL2Predictable hV_mem) t ω‖ ^ 2 - sqNormIntegral A V t ω) 𝓕 P := by
  set N := stochasticIntegralL2 B hM (P.doleansMeasureOfMono A) (hV.toL2Predictable hV_mem)
  refine N.isSquareIntegrable.martingale.martingale_norm_sq_sub_sqNormIntegral
    N.isSquareIntegrable.memLp_two
    (hM.martingale.stronglyAdapted.adapted_of_martingale_norm_sq_sub hMA) hA_mono hA_rc
    hV.isStronglyProgressive fun s t hst S hS ↦ ?_
  rw [← hV.setLIntegral_eNorm_toL2Predictable_sq hV_mem]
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
    (hM.martingale.stronglyAdapted.adapted_of_martingale_norm_sq_sub hMA) hA_mono hA_rc
    hV.isStronglyProgressive (by positivity) (fun t ↦ ?_) fun s t hst S hS ↦ ?_
  · have h := hV_mem.restrict (Ioc ⊥ t ×ˢ univ)
    exact (h.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.1 h).ne
  · rw [ENNReal.ofReal_pow (norm_nonneg B), ofReal_norm,
      ← hV.setLIntegral_eNorm_toL2Predictable_sq hV_mem]
    exact setLIntegral_eNorm_stochasticIntegralL2_sub_sq_le hM (fun _ v huv _ hF ↦
      (hM.martingale.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral hMA hA_mono hA_rc huv
        (hM.memLp_two v) hF).ge) _ hst hS

end SquareIntegrable

end TauCeti
