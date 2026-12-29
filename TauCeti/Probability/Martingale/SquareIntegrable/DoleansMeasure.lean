/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareIntegrable.Basic
public import TauCeti.Probability.Process.Stieltjes.Doleans
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.SecondMoment

/-!
# The Doléans measure of a compensator of `‖M‖²`

Let `M` be a Hilbert-valued square-integrable martingale and let `A` be a process with nondecreasing
right-continuous paths such that `‖M‖² - A` is a martingale. For example, `A` can be the predictable
quadratic variation `⟨M⟩`, or `A t = t` for a real Brownian motion on a bounded time interval. This
file proves that the Doléans measure of `A` gives to a predictable rectangle `(u, v] × S`,
`S ∈ 𝓕 u`, the mass `E[1_S ‖M v - M u‖²]`, and that it is finite.

These are the hypotheses on the measure `ν` in the construction of the isometric stochastic integral
against `M`, so the Doléans measure of `A` can be used there. No predictability of `A` is needed,
so `A` may also be the quadratic variation `[M]`.

## Main statements

* `MeasureTheory.Martingale.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral`: the mass of a
  predictable rectangle.
* `MeasureTheory.Martingale.doleansMeasureOfMono_Ioc_prod_univ_ne_top`: the Doléans measure is
  finite on bounded time intervals, also when `M` is not bounded in `L²`.
* `MeasureTheory.Martingale.setLIntegral_doleansMeasureOfMono`: the integral over a measurable
  rectangle is an iterated integral.
* `TauCeti.IsSquareIntegrable.isFiniteMeasure_doleansMeasureOfMono`: the Doléans measure is finite.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §18.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal

variable {ι Ω F : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  [SecondCountableTopology ι] {P : Measure Ω} {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {M : ι → Ω → F} {A : ι → Ω → ℝ}

/-- Let `M` be a Hilbert-valued martingale which is square integrable at time `v`, and let `A` have
nondecreasing right-continuous paths and be such that `‖M‖² - A` is a martingale. The Doléans
measure of `A` gives the mass `E[1_S ‖M v - M u‖²]` to the rectangle `(u, v] × S`, for `u ≤ v` and
`S` known at time `u`. -/
theorem MeasureTheory.Martingale.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral
    (hM : Martingale M 𝓕 P) (hMA : Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) 𝓕 P)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω)) {u v : ι}
    (huv : u ≤ v) (hv : MemLp (M v) 2 P) {S : Set Ω} (hS : MeasurableSet[𝓕 u] S) :
    P.doleansMeasureOfMono A (Ioc u v ×ˢ S) = ∫⁻ ω in S, ‖M v ω - M u ω‖ₑ ^ 2 ∂P := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hA (t : ι) : Measurable (A t) := (hMA.stronglyMeasurable_of_sub
    (fun t ↦ ((hM.stronglyMeasurable t).norm.pow 2).mono (𝓕.le t)) t).measurable
  have hMvu : Integrable (fun ω ↦ ‖M v ω‖ ^ 2 - ‖M u ω‖ ^ 2) P :=
    hv.norm.integrable_sq.sub (hM.memLp_of_le huv one_le_two hv).norm.integrable_sq
  have hN : Integrable (fun ω ↦ (‖M v ω‖ ^ 2 - A v ω) - (‖M u ω‖ ^ 2 - A u ω)) P :=
    (hMA.integrable v).sub (hMA.integrable u)
  have hA_int : Integrable (fun ω ↦ A v ω - A u ω) P :=
    (hMvu.sub hN).congr (ae_of_all _ fun ω ↦ by simp only [Pi.sub_apply]; ring)
  have h0 : ∫ ω in S, ((‖M v ω‖ ^ 2 - A v ω) - (‖M u ω‖ ^ 2 - A u ω)) ∂P = 0 := by
    rw [integral_sub (hMA.integrable v).integrableOn (hMA.integrable u).integrableOn,
      hMA.setIntegral_eq huv hS, sub_self]
  rw [Measure.doleansMeasureOfMono_Ioc_prod hA hA_mono hA_rc (𝓕.le u S hS) hA_int.integrableOn,
    hM.setLIntegral_eNorm_sub_sq huv hv hS]
  congr 1
  rw [← sub_eq_zero, ← neg_eq_zero, ← h0,
    ← integral_sub hA_int.integrableOn hMvu.integrableOn, ← integral_neg]
  congr 1 with ω
  ring

/-- Let `M` be a Hilbert-valued martingale which is square integrable at time `v`, and let `A` have
nondecreasing right-continuous paths and be such that `‖M‖² - A` is a martingale. The Doléans
measure of `A` gives a finite mass to `(u, v] × Ω`. -/
theorem MeasureTheory.Martingale.doleansMeasureOfMono_Ioc_prod_univ_ne_top
    (hM : Martingale M 𝓕 P) (hMA : Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) 𝓕 P)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω)) {u v : ι}
    (hv : MemLp (M v) 2 P) : P.doleansMeasureOfMono A (Ioc u v ×ˢ univ) ≠ ∞ := by
  rcases le_or_gt u v with huv | hvu
  · rw [hM.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral hMA hA_mono hA_rc huv hv .univ,
      setLIntegral_univ]
    have h := hv.sub (hM.memLp_of_le huv one_le_two hv)
    exact (h.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.1 h).ne
  · simp [Ioc_eq_empty hvu.not_gt]

omit [CompleteSpace F] in
/-- Let `M` be a martingale with values in a real inner product space, not necessarily complete, and
let `A` have nondecreasing right-continuous paths and be such that `‖M‖² - A` is a martingale. The
integral of a nonnegative function over a measurable rectangle `s × S` for the Doléans measure of
`A` is an iterated integral. This is `MeasureTheory.Measure.setLIntegral_doleansMeasureOfMono`, with
the measurability of `A` deduced from the martingales. -/
theorem MeasureTheory.Martingale.setLIntegral_doleansMeasureOfMono
    (hM : Martingale M 𝓕 P) (hMA : Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) 𝓕 P)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω)) {s : Set ι}
    {S : Set Ω} (hs : MeasurableSet s) (hS : MeasurableSet S) {f : ι × Ω → ℝ≥0∞}
    (hf : AEMeasurable f ((P.doleansMeasureOfMono A).restrict (s ×ˢ S))) :
    ∫⁻ p in s ×ˢ S, f p ∂P.doleansMeasureOfMono A
      = ∫⁻ ω in S, ∫⁻ t in s, f (t, ω) ∂stieltjesMeasureOfMono (A · ω) ∂P := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hA (t : ι) : Measurable (A t) := (hMA.stronglyMeasurable_of_sub
    (fun t ↦ ((hM.stronglyMeasurable t).norm.pow 2).mono (𝓕.le t)) t).measurable
  exact Measure.setLIntegral_doleansMeasureOfMono
    (measurable_stieltjesMeasureOfMono hA hA_mono hA_rc) hs hS hf

/-- Let `M` be a Hilbert-valued square-integrable martingale, and let `A` have nondecreasing
right-continuous paths and be such that `‖M‖² - A` is a martingale. Then the Doléans measure of `A`
is finite. -/
theorem TauCeti.IsSquareIntegrable.isFiniteMeasure_doleansMeasureOfMono
    (hM : IsSquareIntegrable M 𝓕 P) (hMA : Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) 𝓕 P)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω)) :
    IsFiniteMeasure (P.doleansMeasureOfMono A) := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hA (t : ι) : Measurable (A t) := (hMA.stronglyMeasurable_of_sub
    (fun t ↦ ((hM.martingale.stronglyMeasurable t).norm.pow 2).mono (𝓕.le t)) t).measurable
  have hC := hM.iSup_eLpNorm_lt_top
  set C := ⨆ t, eLpNorm (M t) 2 P
  refine ⟨?_⟩
  rw [Measure.doleansMeasureOfMono_univ_eq_iSup hA hA_mono hA_rc]
  refine (iSup_le fun t ↦ ?_ : _ ≤ (C + C) ^ 2).trans_lt (by finiteness)
  have hIoc : ∫⁻ ω, ENNReal.ofReal (A t ω - A ⊥ ω) ∂P
      = P.doleansMeasureOfMono A (Ioc ⊥ t ×ˢ univ) := by
    rw [Measure.doleansMeasureOfMono_prod (measurable_stieltjesMeasureOfMono hA hA_mono hA_rc)
      measurableSet_Ioc .univ, setLIntegral_univ]
    simp only [(hA_mono _).stieltjesMeasureOfMono_Ioc (hA_rc _)]
  rw [hIoc, hM.martingale.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral hMA hA_mono hA_rc bot_le
    (hM.memLp_two t) .univ, setLIntegral_univ]
  have h := eLpNorm_two_sq_eq_lintegral
    ((hM.memLp_two t).sub (hM.memLp_two ⊥)).aestronglyMeasurable
  simp only [Pi.sub_apply] at h
  rw [← h]
  gcongr
  exact (eLpNorm_sub_le one_le_two).trans
    (add_le_add (le_iSup (fun t ↦ eLpNorm (M t) 2 P) t) (le_iSup (fun t ↦ eLpNorm (M t) 2 P) ⊥))
