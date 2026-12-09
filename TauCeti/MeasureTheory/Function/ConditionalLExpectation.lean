/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

/-!
# Nonnegative conditional expectations and changes of measure

This file supplies the tower and measurable-multiplier laws for native `condLExp`, and
Bayes' formula for a measure given by a nonnegative density. The multiplication form does
not require the density to be strictly positive. The quotient form holds almost everywhere
for the new measure when its restriction to the conditioning sigma-algebra is sigma-finite.
Observables may have infinite expectation.
On a sigma-finite sub-sigma-algebra, domination of one nonnegative function by another in set
integrals is preserved by truncating both at a constant level.
For a finite measure, the real conditional probability of a set agrees almost everywhere with
the nonnegative conditional expectation of its indicator, and the lower integral of a measurable
multiplier over a measurable set is its lower integral against that conditional probability.

The density-restriction identity identifies the conditional density on a sub-sigma-algebra.
It allows weighted integral identities to be used before any integrability or cancellation
argument, as needed for changes of probability measure.

The construction uses Mathlib's `condLExp`, `ae_eq_condLExp` and `Measure.withDensity`.
For the classical measure-change formula, see Karatzas and Shreve,
*Brownian Motion and Stochastic Calculus*, second edition, §3.5.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace TauCeti.MeasureTheory

variable {Ω : Type*} {m₀ m m₁ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
  {X Z G : Ω → ℝ≥0∞}

/-- Conditioning successively on a larger and then a smaller sigma-algebra is the same
as conditioning on the smaller one. The larger trimmed measure must be sigma-finite. -/
theorem condLExp_condLExp_of_le (hle : m ≤ m₁) (hm₁ : m₁ ≤ m₀)
    [SigmaFinite (P.trim hm₁)] :
    P⁻[P⁻[X | m₁] | m] =ᵐ[P] P⁻[X | m] := by
  by_cases hP : SigmaFinite (P.trim (hle.trans hm₁))
  swap; · simp_rw [condLExp_of_not_sigmaFinite (hle.trans hm₁) hP]; rfl
  refine ae_eq_condLExp (hle.trans hm₁) P X (measurable_condLExp _ _ _) ?_
  intro s hs
  rw [setLIntegral_condLExp (hle.trans hm₁) P _ hs,
    setLIntegral_condLExp hm₁ P _ (hle s hs)]

/-- Restricting a measure with density to a sub-sigma-algebra replaces its density by
its conditional expectation. No measurability of the original density is needed here. -/
theorem trim_withDensity_eq_withDensity_condLExp (hm : m ≤ m₀)
    [SigmaFinite (P.trim hm)] :
    (P.withDensity Z).trim hm = (P.trim hm).withDensity P⁻[Z | m] := by
  ext s hs
  rw [trim_measurableSet_eq hm hs, withDensity_apply _ hs,
    setLIntegral_condLExp_trim hm P Z hs, withDensity_apply _ (hm s hs)]

/-- A measurable nonnegative weight can be tested against the conditional expectation
or the original function with the same result, including infinite integrals. -/
theorem lintegral_mul_condLExp (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    (hZ : AEMeasurable[m₀] Z P) (hG : Measurable[m] G) :
    ∫⁻ ω, G ω * P⁻[Z | m] ω ∂P = ∫⁻ ω, G ω * Z ω ∂P := by
  calc
    _ = ∫⁻ ω, P⁻[Z | m] ω * G ω ∂P := by simp_rw [mul_comm]
    _ = ∫⁻ ω, P⁻[Z | m] ω * G ω ∂P.trim hm :=
      (lintegral_trim hm ((measurable_condLExp _ _ _).mul hG)).symm
    _ = ∫⁻ ω, G ω ∂(P.trim hm).withDensity P⁻[Z | m] :=
      (lintegral_withDensity_eq_lintegral_mul _ (measurable_condLExp _ _ _) hG).symm
    _ = ∫⁻ ω, G ω ∂(P.withDensity Z).trim hm := by
      rw [trim_withDensity_eq_withDensity_condLExp hm]
    _ = ∫⁻ ω, G ω ∂P.withDensity Z := lintegral_trim hm hG
    _ = ∫⁻ ω, Z ω * G ω ∂P :=
      lintegral_withDensity_eq_lintegral_mul₀ hZ (hG.mono hm le_rfl).aemeasurable
    _ = _ := by simp_rw [mul_comm]

/-- The weighted integral identity also holds on every set in the conditioning
sigma-algebra. -/
theorem setLIntegral_mul_condLExp (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    (hZ : AEMeasurable[m₀] Z P) (hG : Measurable[m] G)
    {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, G ω * P⁻[Z | m] ω ∂P = ∫⁻ ω in s, G ω * Z ω ∂P := by
  simpa only [← Set.indicator_mul_left, lintegral_indicator (hm s hs)] using
    lintegral_mul_condLExp hm hZ (hG.indicator hs)

/-- For a finite measure, the real conditional probability `P[1_A | m]` of a null-measurable set
`A`, read in `ℝ≥0∞`, is almost everywhere the nonnegative conditional expectation of `1_A`. -/
theorem ofReal_condExp_indicator_ae_eq_condLExp [IsFiniteMeasure P] {A : Set Ω}
    (hA : @NullMeasurableSet Ω m₀ A P) :
    (fun ω ↦ ENNReal.ofReal (P[A.indicator (1 : Ω → ℝ) | m] ω)) =ᵐ[P]
      P⁻[A.indicator 1 | m] := by
  have hind : (fun ω ↦ ENNReal.ofReal (A.indicator (1 : Ω → ℝ) ω)) = A.indicator 1 := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [← hind]
  exact (condLExp_ofReal m ((integrable_const 1).indicator₀ hA)
    (.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)).symm

/-- Over a measurable set `A`, the lower integral of an `m`-measurable function `G` equals its
lower integral against the conditional probability `P[1_A | m]`, for a finite measure and a
sub-sigma-algebra `m`. -/
theorem setLIntegral_eq_lintegral_ofReal_condExp_mul [IsFiniteMeasure P] (hm : m ≤ m₀)
    {A : Set Ω} (hA : MeasurableSet[m₀] A) (hG : Measurable[m] G) :
    ∫⁻ ω in A, G ω ∂P = ∫⁻ ω, ENNReal.ofReal (P[A.indicator (1 : Ω → ℝ) | m] ω) * G ω ∂P := by
  calc
    _ = ∫⁻ ω, G ω * A.indicator 1 ω ∂P := by
      rw [← lintegral_indicator hA]
      simp_rw [← Set.indicator_mul_right, Pi.one_apply, mul_one]
    _ = ∫⁻ ω, G ω * P⁻[A.indicator 1 | m] ω ∂P :=
      (lintegral_mul_condLExp hm (measurable_const.indicator hA).aemeasurable hG).symm
    _ = _ := lintegral_congr_ae ((ofReal_condExp_indicator_ae_eq_condLExp (m := m) (A := A)
      hA.nullMeasurableSet).mono fun ω h ↦ by simp only [h, mul_comm])

/-- Pull an arbitrary nonnegative measurable factor out of conditional expectation.
Neither boundedness nor integrability of the factor is required. -/
theorem condLExp_mul_of_measurable_left (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    (hG : Measurable[m] G) (hX : AEMeasurable[m₀] X P) :
    P⁻[G * X | m] =ᵐ[P] G * P⁻[X | m] := by
  refine (ae_eq_condLExp hm P _ (hG.mul (measurable_condLExp _ _ _)) ?_).symm
  intro s hs
  exact setLIntegral_mul_condLExp hm hX hG hs

/-- Nonnegative Bayes' formula in multiplication form. It remains valid where the
conditional density vanishes, and allows observables of infinite expectation. -/
theorem condLExp_withDensity_mul (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    [SigmaFinite ((P.withDensity Z).trim hm)]
    (hZ : AEMeasurable[m₀] Z P) (hX : AEMeasurable[m₀] X (P.withDensity Z)) :
    P⁻[Z | m] * (P.withDensity Z)⁻[X | m] =ᵐ[P] P⁻[Z * X | m] := by
  refine ae_eq_condLExp hm P _ ((measurable_condLExp _ _ _).mul
    (measurable_condLExp _ _ _)) ?_
  intro s hs
  calc
    _ = ∫⁻ ω in s, (P.withDensity Z)⁻[X | m] ω * Z ω ∂P := by
      simpa only [Pi.mul_apply, mul_comm] using
        setLIntegral_mul_condLExp hm hZ (measurable_condLExp m (P.withDensity Z) X) hs
    _ = ∫⁻ ω in s, (P.withDensity Z)⁻[X | m] ω ∂P.withDensity Z := by
      rw [setLIntegral_withDensity_eq_lintegral_mul₀ hZ
        (measurable_condLExp' _ _ _).aemeasurable (hm s hs)]
      simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ ω in s, X ω ∂P.withDensity Z := setLIntegral_condLExp hm _ _ hs
    _ = _ := setLIntegral_withDensity_eq_lintegral_mul₀' hZ hX (hm s hs)

/-- The conditional density is nonzero almost everywhere for the measure it defines.
It may vanish on a set of positive base measure when the two measures are not equivalent. -/
theorem condLExp_ne_zero_withDensity (hm : m ≤ m₀) [SigmaFinite (P.trim hm)] :
    ∀ᵐ ω ∂P.withDensity Z, P⁻[Z | m] ω ≠ 0 := by
  have h : ∀ᵐ ω ∂(P.trim hm).withDensity P⁻[Z | m], P⁻[Z | m] ω ≠ 0 :=
    (ae_withDensity_iff (measurable_condLExp _ _ _)).2 (Filter.Eventually.of_forall
      (fun _ h ↦ h))
  rw [← trim_withDensity_eq_withDensity_condLExp hm] at h
  exact ae_of_ae_trim hm h

/-- Nonnegative Bayes' formula for a density change with sigma-finite trimmed measure.
The quotient identity holds almost everywhere for the new measure, without assuming
strict positivity of the density. Under equivalence it therefore also holds almost
everywhere for the base measure. No integrability of the observable is required. -/
theorem condLExp_withDensity (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    [SigmaFinite ((P.withDensity Z).trim hm)]
    (hZ : AEMeasurable[m₀] Z P) (hX : AEMeasurable[m₀] X (P.withDensity Z)) :
    (P.withDensity Z)⁻[X | m] =ᵐ[P.withDensity Z] P⁻[Z * X | m] / P⁻[Z | m] := by
  have htop : ∀ᵐ ω ∂P.trim hm, P⁻[Z | m] ω ≠ ∞ := by
    have : SigmaFinite ((P.trim hm).withDensity P⁻[Z | m]) := by
      rw [← trim_withDensity_eq_withDensity_condLExp hm]
      infer_instance
    filter_upwards [Measure.rnDeriv_ne_top ((P.trim hm).withDensity P⁻[Z | m]) (P.trim hm),
      Measure.rnDeriv_withDensity (P.trim hm) (measurable_condLExp _ _ _)] with ω hfinite heq
    rwa [heq] at hfinite
  filter_upwards [(withDensity_absolutelyContinuous P Z).ae_eq
    (condLExp_withDensity_mul hm hZ hX), condLExp_ne_zero_withDensity hm,
    (withDensity_absolutelyContinuous P Z).ae_le (ae_of_ae_trim hm htop)] with ω hmul hzero hfinite
  exact (ENNReal.eq_div_iff hzero hfinite).2 hmul

/-- On a sigma-finite sub-sigma-algebra, domination in set integrals survives truncation at a
constant. If `X` is `m`-measurable and `∫_s X ≤ ∫_s Y` for every `m`-measurable set `s`, then
`∫_s (X - c) ≤ ∫_s (Y - c)` for every such `s` and every `c`, with truncated subtraction.

Sigma-finiteness is needed: for the trivial sigma-algebra under a measure of infinite mass, the
constants `X = 2` and `Y = 1` satisfy the hypothesis, while `X - 1` has infinite integral and
`Y - 1` vanishes. -/
theorem setLIntegral_tsub_le_of_forall_setLIntegral_le (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    {Y : Ω → ℝ≥0∞} (hX : Measurable[m] X)
    (hXY : ∀ s, MeasurableSet[m] s → ∫⁻ ω in s, X ω ∂P ≤ ∫⁻ ω in s, Y ω ∂P) (c : ℝ≥0∞)
    {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, (X ω - c) ∂P ≤ ∫⁻ ω in s, (Y ω - c) ∂P := by
  -- `X` lies below the conditional expectation of `Y`, which lies below that of `Y - c` plus `c`.
  have hXle : X ≤ᵐ[P] P⁻[Y | m] := by
    refine ae_le_of_ae_le_trim (hm := hm) (ae_le_of_forall_setLIntegral_le_of_sigmaFinite hX
      fun t ht _ ↦ ?_)
    rw [setLIntegral_trim hm hX ht, setLIntegral_condLExp_trim hm P Y ht]
    exact hXY t ht
  have hmono : P⁻[Y | m] ≤ᵐ[P] P⁻[(fun ω ↦ Y ω - c) + fun _ ↦ c | m] :=
    condLExp_mono (Filter.Eventually.of_forall fun ω ↦ le_tsub_add)
  have hadd := condLExp_add_right (mΩ := m) (P := P) (fun ω ↦ Y ω - c)
    (aemeasurable_const (b := c) (μ := P))
  rw [condLExp_const hm P c] at hadd
  calc ∫⁻ ω in s, (X ω - c) ∂P ≤ ∫⁻ ω in s, P⁻[fun ω ↦ Y ω - c | m] ω ∂P := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [hXle, hmono, hadd] with ω h₁ h₂ h₃
        rw [h₃] at h₂
        exact tsub_le_iff_right.2 (h₁.trans h₂)
    _ = ∫⁻ ω in s, (Y ω - c) ∂P := setLIntegral_condLExp hm P _ hs

end TauCeti.MeasureTheory
