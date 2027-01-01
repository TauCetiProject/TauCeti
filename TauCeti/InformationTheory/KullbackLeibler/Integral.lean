/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.Integral.EReal.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.MeasureTheory.Integral.EReal.Log.Basic
import TauCeti.MeasureTheory.Integral.EReal.Log.LikelihoodRatio
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.LogLikelihoodRatio
import TauCeti.MeasureTheory.Measure.WithDensity.Lintegral
import TauCeti.Probability.ConditionalProbability

/-!
# The Kullback–Leibler integral and its duality with expected logarithms

For measures `P` and `μ`, the integral `klIntegral P μ = ∫ log (dP/dμ) dP` of the log-likelihood
ratio is `⊤` if `P` is not absolutely continuous with respect to `μ` or if the ratio is not
integrable. It has values in `EReal`. For finite measures, Mathlib's divergence
`InformationTheory.klDiv P μ` adds the correction `μ(𝓧) - P(𝓧)`, which makes it nonnegative. The two
are infinite together, and they agree if the masses are equal. If the masses are different and the
integral is finite, they differ, and the integral without correction is the one which is dual to the
expected logarithm: for finite measures,

`klIntegral P μ = sup {∫ log X dP : ∫ X dμ ≤ P(𝓧)}`,

where `X` ranges over the measurable functions with values in `[0, ∞]`. In hypothesis testing with
e-values, `μ` is a law of the null hypothesis, `P` is the alternative, and `X` is a bet against `μ`.

For a finite measure `P` and a set `𝓔` of bets, almost everywhere measurable for `P`, suppose that
`X ∈ 𝓔` satisfies `∫ Y / X dP ≤ P(𝓧)` for every `Y ∈ 𝓔`, and that its expected logarithm is not
`-∞`, for instance because `1 ∈ 𝓔`. Then `X` maximizes the expected logarithm in `𝓔`, the measure
with density `X⁻¹` with respect to `P` minimizes `klIntegral P` over the measures `μ` such that
`∫ Y dμ ≤ P(𝓧)` for every `Y ∈ 𝓔`, and the two values are equal.

This condition on `X` is sufficient for the duality, and it is weaker than being a numeraire. A
numeraire satisfies the stronger bound `∫ Y / X dP ≤ P(0 < X < ∞)` for every `Y ∈ 𝓔`, and the
reverse information projection is the measure with density `X⁻¹` for a numeraire `X`. The two bounds
are the same if `X` is finite `P`-almost everywhere. If `X` is infinite on a set of positive
measure, both values of the duality are `⊤`, and `X` need not be a numeraire.

## Main definitions

* `MeasureTheory.Measure.klIntegral`: the integral of the log-likelihood ratio, in `EReal`.

## Main statements

* `MeasureTheory.Measure.klIntegral_eq_boltzmannEntropy`: for σ-finite `P` and finite `μ`,
  `klIntegral P μ` is the Boltzmann entropy of `P` relative to `μ`.
* `MeasureTheory.Measure.coe_klDiv_add_measure_univ_eq_klIntegral_add`,
  `MeasureTheory.Measure.klIntegral_eq_klDiv`: comparison with Mathlib's `klDiv`, for finite
  measures.
* `MeasureTheory.Measure.klDiv_lt_klIntegral`: for finite `P`, if `μ(𝓧) < P(𝓧)` and `klIntegral P μ`
  is finite, then `klDiv P μ` is strictly smaller than `klIntegral P μ`.
* `MeasureTheory.Measure.klIntegral_eq_erealIntegral_llr`: if `P ≪ μ`, then `klIntegral P μ` is the
  extended integral of the log-likelihood ratio, if this integral is not `⊥`.
* `MeasureTheory.Measure.klIntegral_eq_erealIntegral_log_inv_rnDeriv`: for σ-finite `P` and finite
  `μ`, `klIntegral P μ` is the integral of `log (dμ/dP)⁻¹`, with no absolute continuity or
  integrability assumption.
* `MeasureTheory.Measure.klIntegral_withDensity_inv`: for σ-finite `P`, `klIntegral P (X⁻¹ P)` is
  the integral of `log X`, if `X` is almost everywhere measurable for `P` and this integral is not
  `⊥`.
* `MeasureTheory.Measure.klIntegral_cond_restrict`,
  `MeasureTheory.Measure.klDiv_cond_restrict_lt_klIntegral`: the integral from the conditional law
  `Q[|A]` to the restriction of `Q` to `A` is `-log Q(A)` if `0 < Q(A) < ∞`, and `klDiv` is strictly
  smaller if `0 < Q(A) < 1`.
* `MeasureTheory.Measure.erealIntegral_log_le_klIntegral`: weak duality, for finite `P`, arbitrary
  `μ` and a function which is almost everywhere measurable for `P`.
* `MeasureTheory.Measure.iSup_erealIntegral_log_eq_klIntegral`: the variational formula for finite
  measures `P` and `μ`, with a supremum over measurable functions.
* `MeasureTheory.Measure.mul_log_le_klIntegral`, `MeasureTheory.Measure.klIntegral_nonneg`: lower
  bounds from the masses.
* `TauCeti.isGreatest_erealIntegral_log`, `TauCeti.isLeast_klIntegral`,
  `TauCeti.iSup_erealIntegral_log_eq_iInf_klIntegral`: strong duality for a finite measure `P` and a
  set `𝓔` of functions, almost everywhere measurable for `P`, if some `X ∈ 𝓔` satisfies
  `∫ Y / X dP ≤ P(𝓧)` for every `Y ∈ 𝓔` and the integral of `log X` is not `⊥`, for instance because
  `1 ∈ 𝓔`. The condition on the integral of `log X` is not needed for the maximality of `X`.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `Statlib/EValues/RIPr.lean` by Rémy Degenne, declarations `klIntegral`, `klIntegral_eq_klDiv`,
`klIntegral_eq_eintegral_log_inv_rnDeriv`, `maxUtility_eq_klIntegral_ripr`,
`maxUtility_le_klIntegral_of_mem_effectiveSet`, `maxUtility_eq_iInf_klIntegral_effectiveSet` and
`maxUtility_singleton_eq_klDiv`. The statements are given here for sets of functions instead of
e-variables, and for finite measures.
-/

public section

open MeasureTheory InformationTheory Set
open scoped ENNReal ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {P μ : Measure 𝓧} {X : 𝓧 → ℝ≥0∞}

namespace MeasureTheory.Measure

/-! ### Definition and comparison with the Kullback–Leibler divergence -/

open scoped Classical in
/-- The integral `∫ log (dP/dμ) dP` of the log-likelihood ratio, in `EReal`. It is `⊤` if `P` is not
absolutely continuous with respect to `μ`, or if the log-likelihood ratio is not integrable. Unlike
Mathlib's `klDiv`, it has no correction for the difference of the masses, and it may be negative. -/
noncomputable def klIntegral (P μ : Measure 𝓧) : EReal :=
  if P ≪ μ ∧ Integrable (llr P μ) P then ((∫ x, llr P μ x ∂P : ℝ) : EReal) else ⊤

open scoped Classical in
/-- The defining equation of the Kullback–Leibler integral. -/
theorem klIntegral_def (P μ : Measure 𝓧) :
    klIntegral P μ =
      if P ≪ μ ∧ Integrable (llr P μ) P then ((∫ x, llr P μ x ∂P : ℝ) : EReal) else ⊤ := (rfl)

theorem klIntegral_of_ac_of_integrable (h_ac : P ≪ μ) (h_int : Integrable (llr P μ) P) :
    klIntegral P μ = ((∫ x, llr P μ x ∂P : ℝ) : EReal) := by
  simp [klIntegral, h_ac, h_int]

@[simp]
theorem klIntegral_of_not_ac (h : ¬ P ≪ μ) : klIntegral P μ = ⊤ := by
  simp [klIntegral, h]

@[simp]
theorem klIntegral_of_not_integrable (h : ¬ Integrable (llr P μ) P) : klIntegral P μ = ⊤ := by
  simp [klIntegral, h]

theorem klIntegral_ne_top_iff : klIntegral P μ ≠ ⊤ ↔ P ≪ μ ∧ Integrable (llr P μ) P := by
  by_cases h : P ≪ μ ∧ Integrable (llr P μ) P <;> simp [klIntegral, h]

/-- The Kullback–Leibler integral is infinite exactly when the divergence `klDiv` is. -/
theorem klIntegral_eq_top_iff_klDiv_eq_top : klIntegral P μ = ⊤ ↔ klDiv P μ = ∞ := by
  rw [← not_iff_not, ← ne_eq, ← ne_eq, klIntegral_ne_top_iff, klDiv_ne_top_iff]

@[simp]
theorem klIntegral_ne_bot : klIntegral P μ ≠ ⊥ := by
  by_cases h : P ≪ μ ∧ Integrable (llr P μ) P <;> simp [klIntegral, h]

@[simp]
theorem klIntegral_self (P : Measure 𝓧) [SigmaFinite P] : klIntegral P P = 0 := by
  have h := llr_self P
  rw [klIntegral_of_ac_of_integrable .rfl ((integrable_congr h).2 (integrable_zero _ _ _)),
    integral_congr_ae h]
  simp

@[simp]
theorem klIntegral_zero_left (μ : Measure 𝓧) : klIntegral 0 μ = 0 := by
  rw [klIntegral_of_ac_of_integrable (.zero μ) integrable_zero_measure]
  simp

@[simp]
theorem klIntegral_zero_right [NeZero P] : klIntegral P 0 = ⊤ :=
  klIntegral_of_not_ac (Measure.absolutelyContinuous_zero_iff.not.2 (NeZero.ne P))

/-- For σ-finite `P` and finite `μ`, the Kullback–Leibler integral `klIntegral P μ` is the Boltzmann
entropy of `P` relative to `μ`, which is defined by integrals with respect to `μ` instead of `P`. -/
theorem klIntegral_eq_boltzmannEntropy [SigmaFinite P] [IsFiniteMeasure μ] :
    klIntegral P μ = TauCeti.boltzmannEntropy μ P := by
  by_cases h_ac : P ≪ μ
  swap
  · rw [klIntegral_of_not_ac h_ac, TauCeti.boltzmannEntropy_of_not_absolutelyContinuous h_ac]
  have h_eq := TauCeti.boltzmannEntropy_eq_potentialEnergy_llr h_ac
  by_cases h_int : Integrable (llr P μ) P
  · rw [klIntegral_of_ac_of_integrable h_ac h_int, h_eq,
      TauCeti.potentialEnergy_of_integrable h_int]
  · rw [klIntegral_of_not_integrable h_int]
    by_contra h_top
    exact h_int ((TauCeti.integrable_iff_potentialEnergy_ne_top_and_ne_bot
      (stronglyMeasurable_llr P μ).aestronglyMeasurable).2
      ⟨h_eq ▸ Ne.symm h_top, h_eq ▸ TauCeti.boltzmannEntropy_ne_bot⟩)

/-- For finite measures, Mathlib's divergence `klDiv P μ` is the Kullback–Leibler integral corrected
by the masses: `klDiv P μ + P(𝓧) = klIntegral P μ + μ(𝓧)`. -/
theorem coe_klDiv_add_measure_univ_eq_klIntegral_add [IsFiniteMeasure P] [IsFiniteMeasure μ] :
    (klDiv P μ : EReal) + P univ = klIntegral P μ + μ univ := by
  rw [TauCeti.klDiv_eq_boltzmannEntropy_add_sub, ← klIntegral_eq_boltzmannEntropy,
    ← EReal.coe_ennreal_toReal (measure_ne_top P univ), ← measureReal_def, EReal.sub_add_cancel,
    measureReal_def, EReal.coe_ennreal_toReal (measure_ne_top μ univ)]

/-- For finite measures of equal mass, the Kullback–Leibler integral is Mathlib's `klDiv`. -/
theorem klIntegral_eq_klDiv [IsFiniteMeasure P] (h : P univ = μ univ) :
    klIntegral P μ = klDiv P μ := by
  have : IsFiniteMeasure μ := ⟨h ▸ measure_lt_top P univ⟩
  rw [klIntegral_eq_boltzmannEntropy, TauCeti.klDiv_eq_boltzmannEntropy_of_measure_univ_eq h]

/-- If `P` is finite, `μ` has a strictly smaller mass and `klIntegral P μ` is finite, then Mathlib's
`klDiv P μ` is strictly smaller than `klIntegral P μ`. -/
theorem klDiv_lt_klIntegral [IsFiniteMeasure P] (h : μ univ < P univ)
    (h_top : klIntegral P μ ≠ ⊤) : (klDiv P μ : EReal) < klIntegral P μ := by
  have : IsFiniteMeasure μ := ⟨h.trans (measure_lt_top P univ)⟩
  have h_eq := coe_klDiv_add_measure_univ_eq_klIntegral_add (P := P) (μ := μ)
  have h_div : (klDiv P μ : EReal) ≠ ⊤ := by
    simpa using klIntegral_eq_top_iff_klDiv_eq_top.not.1 h_top
  -- Otherwise the side of `h_eq` with the smaller mass is strictly smaller.
  by_contra! h_le
  exact (EReal.add_lt_add_of_lt_of_le (EReal.coe_ennreal_lt_coe_ennreal_iff.2 h) h_le
    klIntegral_ne_bot h_div).ne (by rw [add_comm, ← h_eq, add_comm])

/-! ### The integral as an expected logarithm -/

/-- If `P ≪ μ` and the extended integral of the log-likelihood ratio with respect to `P` is not `⊥`,
then it is the Kullback–Leibler integral `klIntegral P μ`. The last hypothesis is needed, since
`klIntegral` is never `⊥`. It holds if `P` is σ-finite and `μ` is finite
(`MeasureTheory.erealIntegral_llr_ne_bot`). -/
theorem klIntegral_eq_erealIntegral_llr (h_ac : P ≪ μ)
    (h_bot : erealIntegral P (fun x ↦ (llr P μ x : EReal)) ≠ ⊥) :
    klIntegral P μ = erealIntegral P (fun x ↦ (llr P μ x : EReal)) := by
  by_cases h_int : Integrable (llr P μ) P
  · rw [klIntegral_of_ac_of_integrable h_ac h_int, erealIntegral_coe h_int]
  · rw [klIntegral_of_not_integrable h_int]
    by_contra h
    refine h_int ?_
    simpa using integrable_toReal_of_erealIntegral_ne_bot_of_ne_top
      (measurable_llr P μ).coe_real_ereal.aemeasurable h_bot (Ne.symm h)

/-- For σ-finite `P` and finite `μ`, the Kullback–Leibler integral `klIntegral P μ` is the extended
integral of `log (dμ/dP)⁻¹` with respect to `P`. No absolute continuity is needed: on the part of
`P` which is singular to `μ`, the density `dμ/dP` vanishes, and the logarithm is `⊤`. -/
theorem klIntegral_eq_erealIntegral_log_inv_rnDeriv [SigmaFinite P] [IsFiniteMeasure μ] :
    klIntegral P μ = erealIntegral P (fun x ↦ ENNReal.log (μ.rnDeriv P x)⁻¹) := by
  simp only [ENNReal.log_inv]
  by_cases h_ac : P ≪ μ
  · rw [erealIntegral_congr_ae (neg_log_rnDeriv_ae_eq_llr h_ac),
      klIntegral_eq_erealIntegral_llr h_ac (erealIntegral_llr_ne_bot h_ac)]
  · rw [klIntegral_of_not_ac h_ac, erealIntegral_neg_log_rnDeriv_eq_top h_ac]

/-- Let `P` be σ-finite and let `X` be almost everywhere measurable for `P`. If the integral of
`log X` is not `⊥`, for instance if `X⁻¹` has finite integral
(`MeasureTheory.erealIntegral_log_ne_bot`), then it is the Kullback–Leibler integral from `P` to the
measure with density `X⁻¹` with respect to `P`. If `X` is a numeraire, this measure is the reverse
information projection of `P`. The function `X` may be infinite on a set of positive measure: both
sides are then `⊤`. The hypothesis is needed, since `klIntegral` is never `⊥`. -/
theorem klIntegral_withDensity_inv [SigmaFinite P] (hX : AEMeasurable X P)
    (hX_bot : erealIntegral P (fun x ↦ ENNReal.log (X x)) ≠ ⊥) :
    klIntegral P (P.withDensity fun x ↦ (X x)⁻¹) =
      erealIntegral P (fun x ↦ ENNReal.log (X x)) := by
  have hlog : AEMeasurable (fun x ↦ ENNReal.log (X x)) P := by fun_prop
  by_cases hX_top : ∀ᵐ x ∂P, X x ≠ ∞
  · have hX_zero : ∀ᵐ x ∂P, X x ≠ 0 := by
      filter_upwards [ae_ne_bot_of_erealIntegral_ne_bot hlog hX_bot] with x hx
      simpa using hx
    have : SigmaFinite (P.withDensity fun x ↦ (X x)⁻¹) :=
      SigmaFinite.withDensity_of_ne_top (hX_zero.mono fun _ ↦ ENNReal.inv_ne_top.2)
    have h_ac : P ≪ P.withDensity fun x ↦ (X x)⁻¹ :=
      withDensity_absolutelyContinuous' hX.inv (hX_top.mono fun _ ↦ ENNReal.inv_ne_zero.2)
    -- The density `dP/dμ` is `X`, so `log X` is the log-likelihood ratio.
    have h_llr : (fun x ↦ ENNReal.log (X x)) =ᵐ[P]
        fun x ↦ (llr P (P.withDensity fun x ↦ (X x)⁻¹) x : EReal) := by
      filter_upwards [log_rnDeriv_ae_eq_llr h_ac, P.rnDeriv_self,
        rnDeriv_withDensity_right P P hX.fun_inv (hX_top.mono fun _ ↦ ENNReal.inv_ne_zero.2)
          (hX_zero.mono fun _ ↦ ENNReal.inv_ne_top.2)] with x h1 h2 h3
      rw [← h1, h3, h2, inv_inv, mul_one]
    rw [erealIntegral_congr_ae h_llr] at hX_bot ⊢
    exact klIntegral_eq_erealIntegral_llr h_ac hX_bot
  · -- The set where `X = ∞` is null for the density `X⁻¹`, but not for `P`.
    have h_pos : P {x | X x = ∞} ≠ 0 := fun h ↦ hX_top (measure_eq_zero_iff_ae_notMem.1 h)
    rw [klIntegral_of_not_ac fun h_ac ↦ hX_top (h_ac.ae_le ?_), eq_comm, erealIntegral_eq_top_iff]
    · refine ⟨lintegral_eq_top_of_measure_eq_top_ne_zero hlog.ereal_toENNReal ?_,
        erealIntegral_eq_bot_iff.not.1 hX_bot⟩
      simpa using h_pos
    · refine (ae_withDensity_iff' hX.inv).2 (ae_of_all _ fun x hx h ↦ hx ?_)
      simp [h]

/-- If `0 < Q(A) < ∞`, the Kullback–Leibler integral from the conditional law `Q[|A]` to the
restriction of `Q` to `A` is `-log Q(A)`. -/
theorem klIntegral_cond_restrict (Q : Measure 𝓧) {A : Set 𝓧} (hA : Q A ≠ 0) (hA_top : Q A ≠ ∞) :
    klIntegral Q[|A] (Q.restrict A) = -ENNReal.log (Q A) := by
  have : IsProbabilityMeasure Q[|A] :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hA hA_top
  have hQA : Q.restrict A = Q[|A].withDensity fun _ ↦ ((Q A)⁻¹)⁻¹ := by
    rw [withDensity_const, inv_inv, ProbabilityTheory.measure_smul_cond hA_top]
  rw [hQA, klIntegral_withDensity_inv aemeasurable_const (by simp [hA_top])]
  simp [ENNReal.log_inv]

/-- If `0 < Q(A) < 1`, Mathlib's `klDiv` from the conditional law `Q[|A]` to the restriction of `Q`
to `A` is strictly smaller than `klIntegral`. For a null event, both are `0`. -/
theorem klDiv_cond_restrict_lt_klIntegral (Q : Measure 𝓧) {A : Set 𝓧} (hA : Q A ≠ 0)
    (hA_lt : Q A < 1) :
    (klDiv Q[|A] (Q.restrict A) : EReal) < klIntegral Q[|A] (Q.restrict A) := by
  have hA_top : Q A ≠ ∞ := hA_lt.ne_top
  have : IsProbabilityMeasure Q[|A] :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hA hA_top
  exact klDiv_lt_klIntegral (by simpa using hA_lt)
    (by simp [klIntegral_cond_restrict Q hA hA_top, hA])

/-! ### Weak duality and the variational formula -/

/-- **Weak duality.** Let `P` be finite. If `X` is almost everywhere measurable for `P` and has
integral at most `P(𝓧)` with respect to `μ`, then the expected logarithm of `X` under `P` is at most
`klIntegral P μ`. The measure `μ` is arbitrary. -/
theorem erealIntegral_log_le_klIntegral [IsFiniteMeasure P] (hX : AEMeasurable X P)
    (hX_le : ∫⁻ x, X x ∂μ ≤ P univ) :
    erealIntegral P (fun x ↦ ENNReal.log (X x)) ≤ klIntegral P μ := by
  by_cases h : P ≪ μ ∧ Integrable (llr P μ) P
  swap
  · rw [← klIntegral_ne_top_iff, not_ne_iff] at h
    simp [h]
  obtain ⟨h_ac, h_int⟩ := h
  rcases eq_or_ne (erealIntegral P fun x ↦ ENNReal.log (X x)) ⊥ with hbot | hbot
  · simp [hbot]
  have hX_zero : ∀ᵐ x ∂P, X x ≠ 0 := by
    filter_upwards [ae_ne_bot_of_erealIntegral_ne_bot (by fun_prop) hbot] with x hx
    simpa using hx
  -- `P` has a density with respect to `μ`, since `X` is positive and has finite integral.
  have := haveLebesgueDecomposition_of_lintegral_ne_top hX hX_zero
    (ne_top_of_le_ne_top (measure_ne_top P univ) hX_le)
  -- The integral is the one of `log (dP/dμ)`, and `∫ X / (dP/dμ) dP ≤ ∫ X dμ ≤ P(𝓧)`.
  rw [klIntegral_of_ac_of_integrable h_ac h_int, ← erealIntegral_coe h_int,
    ← erealIntegral_congr_ae (log_rnDeriv_ae_eq_llr h_ac)]
  refine erealIntegral_log_le_erealIntegral_log (P.measurable_rnDeriv μ).aemeasurable hX ?_
  calc ∫⁻ x, X x / P.rnDeriv μ x ∂P
    _ = ∫⁻ x, X x / P.rnDeriv μ x ∂μ.withDensity (P.rnDeriv μ) := by
      rw [Measure.withDensity_rnDeriv_eq P μ h_ac]
    _ ≤ ∫⁻ x, P.rnDeriv μ x * (X x / P.rnDeriv μ x) ∂μ :=
      lintegral_withDensity_le_lintegral_mul μ (P.measurable_rnDeriv μ) _
    _ ≤ ∫⁻ x, X x ∂μ := lintegral_mono fun _ ↦ ENNReal.mul_div_le
    _ ≤ P univ := hX_le

/-- For σ-finite `P` and finite `μ`, some measurable function `X` with integral at most `P(𝓧)` with
respect to `μ` has expected logarithm `klIntegral P μ` under `P`: the likelihood ratio `(dμ/dP)⁻¹`,
modified to be `0` on a set which is null for `P` and carries the part of `μ` singular to `P`. -/
theorem exists_erealIntegral_log_eq_klIntegral (P μ : Measure 𝓧) [SigmaFinite P]
    [IsFiniteMeasure μ] :
    ∃ X : 𝓧 → ℝ≥0∞, Measurable X ∧ ∫⁻ x, X x ∂μ ≤ P univ ∧
      erealIntegral P (fun x ↦ ENNReal.log (X x)) = klIntegral P μ := by
  obtain ⟨s, hs, hμs, hPs⟩ := μ.mutuallySingular_singularPart P
  have hmeas : Measurable fun x ↦ (μ.rnDeriv P x)⁻¹ := (μ.measurable_rnDeriv P).inv
  have hμ : μ.restrict s = (P.withDensity (μ.rnDeriv P)).restrict s := by
    conv_lhs => rw [μ.haveLebesgueDecomposition_add P]
    rw [Measure.restrict_add, Measure.restrict_eq_zero.2 hμs, zero_add]
  refine ⟨s.indicator fun x ↦ (μ.rnDeriv P x)⁻¹, hmeas.indicator hs, ?_, ?_⟩
  · calc ∫⁻ x, s.indicator (fun x ↦ (μ.rnDeriv P x)⁻¹) x ∂μ
      _ = ∫⁻ x in s, (μ.rnDeriv P x)⁻¹ ∂P.withDensity (μ.rnDeriv P) := by
        rw [lintegral_indicator hs, hμ]
      _ ≤ ∫⁻ x, (μ.rnDeriv P x)⁻¹ ∂P.withDensity (μ.rnDeriv P) := setLIntegral_le_lintegral _ _
      _ ≤ P univ := by
        simpa [withDensity_apply] using
          le_iff.1 (withDensity_inv_same_le (μ.measurable_rnDeriv P).aemeasurable) univ .univ
  · rw [klIntegral_eq_erealIntegral_log_inv_rnDeriv]
    refine erealIntegral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hPs] with x hx
    rw [indicator_of_mem (not_notMem.1 hx)]

/-- **The variational formula for the Kullback–Leibler integral.** For finite measures `P` and `μ`,
`klIntegral P μ` is the greatest expected logarithm under `P` of a measurable function with values
in `[0, ∞]` whose integral with respect to `μ` is at most `P(𝓧)`. If `P` and `μ` are probability
measures, it is `klDiv P μ` by `MeasureTheory.Measure.klIntegral_eq_klDiv`. -/
theorem iSup_erealIntegral_log_eq_klIntegral (P μ : Measure 𝓧) [IsFiniteMeasure P]
    [IsFiniteMeasure μ] :
    ⨆ (X : 𝓧 → ℝ≥0∞) (_ : Measurable X ∧ ∫⁻ x, X x ∂μ ≤ P univ),
      erealIntegral P (fun x ↦ ENNReal.log (X x)) = klIntegral P μ := by
  refine le_antisymm
    (iSup₂_le fun X hX ↦ erealIntegral_log_le_klIntegral hX.1.aemeasurable hX.2) ?_
  obtain ⟨X, hX, hX_le, h_eq⟩ := exists_erealIntegral_log_eq_klIntegral P μ
  exact h_eq.symm.trans_le (le_iSup₂_of_le X ⟨hX, hX_le⟩ le_rfl)

/-- **The log-sum inequality.** For finite `P`, the Kullback–Leibler integral is at least the value
`P(𝓧) log (P(𝓧) / μ(𝓧))` given by the total masses. -/
theorem mul_log_le_klIntegral (P μ : Measure 𝓧) [IsFiniteMeasure P] :
    (P.real univ : EReal) * ENNReal.log (P univ / μ univ) ≤ klIntegral P μ := by
  rw [← erealIntegral_const]
  refine erealIntegral_log_le_klIntegral (X := fun _ ↦ P univ / μ univ) aemeasurable_const ?_
  rw [lintegral_const, mul_comm]
  exact ENNReal.mul_div_le

/-- For finite `P`, the Kullback–Leibler integral is nonnegative if the mass of `μ` is at most that
of `P`. -/
theorem klIntegral_nonneg [IsFiniteMeasure P] (h : μ univ ≤ P univ) : 0 ≤ klIntegral P μ := by
  simpa using erealIntegral_log_le_klIntegral (P := P) (μ := μ) (X := fun _ ↦ 1)
    aemeasurable_const (by simpa using h)

end MeasureTheory.Measure

/-! ### Strong duality for a set of functions -/

namespace TauCeti

variable {𝓔 : Set (𝓧 → ℝ≥0∞)}

/-- Let `P` be a finite measure and let `𝓔` be a set of functions with values in `[0, ∞]`, almost
everywhere measurable for `P`. If `X ∈ 𝓔` satisfies `∫ Y / X dP ≤ P(𝓧)` for every `Y ∈ 𝓔`, then `X`
has the greatest expected logarithm under `P` among the elements of `𝓔`. -/
theorem isGreatest_erealIntegral_log [IsFiniteMeasure P] (h𝓔 : ∀ Y ∈ 𝓔, AEMeasurable Y P)
    (hX : X ∈ 𝓔) (h_num : ∀ Y ∈ 𝓔, ∫⁻ x, Y x / X x ∂P ≤ P univ) :
    IsGreatest ((fun Y ↦ erealIntegral P fun x ↦ ENNReal.log (Y x)) '' 𝓔)
      (erealIntegral P fun x ↦ ENNReal.log (X x)) :=
  ⟨mem_image_of_mem _ hX, forall_mem_image.2 fun Y hY ↦
    erealIntegral_log_le_erealIntegral_log (h𝓔 X hX) (h𝓔 Y hY) (h_num Y hY)⟩

/-- Let `P` be a finite measure and let `𝓔` be a set of functions with values in `[0, ∞]`. If
`X ∈ 𝓔` is almost everywhere measurable for `P` and satisfies `∫ Y / X dP ≤ P(𝓧)` for every `Y ∈ 𝓔`,
and if its expected logarithm under `P` is not `⊥`, then this expected logarithm is the least value
of `klIntegral P` over the measures `μ` such that `∫ Y dμ ≤ P(𝓧)` for every `Y ∈ 𝓔`. It is attained
at the measure with density `X⁻¹` with respect to `P`
(`MeasureTheory.Measure.klIntegral_withDensity_inv`). The other elements of `𝓔` need not be
measurable. The expected logarithm is not `⊥` if `𝓔` contains `1`, by the bound for `Y = 1` and
`MeasureTheory.erealIntegral_log_ne_bot`. -/
theorem isLeast_klIntegral [IsFiniteMeasure P] (hX_meas : AEMeasurable X P)
    (hX_bot : erealIntegral P (fun x ↦ ENNReal.log (X x)) ≠ ⊥) (hX : X ∈ 𝓔)
    (h_num : ∀ Y ∈ 𝓔, ∫⁻ x, Y x / X x ∂P ≤ P univ) :
    IsLeast (P.klIntegral '' {μ | ∀ Y ∈ 𝓔, ∫⁻ x, Y x ∂μ ≤ P univ})
      (erealIntegral P fun x ↦ ENNReal.log (X x)) := by
  refine ⟨⟨P.withDensity fun x ↦ (X x)⁻¹, fun Y hY ↦
    (lintegral_withDensity_inv_le_lintegral_div hX_meas Y).trans (h_num Y hY),
    Measure.klIntegral_withDensity_inv hX_meas hX_bot⟩,
    forall_mem_image.2 fun μ hμ ↦ ?_⟩
  exact Measure.erealIntegral_log_le_klIntegral hX_meas (hμ X hX)

/-- **Strong duality** between expected logarithms and Kullback–Leibler integrals. Let `P` be a
finite measure and let `𝓔` be a set of functions with values in `[0, ∞]`, almost everywhere
measurable for `P`. Let `X ∈ 𝓔` satisfy `∫ Y / X dP ≤ P(𝓧)` for every `Y ∈ 𝓔`, and suppose that its
expected logarithm under `P` is not `⊥`. The supremum of the expected logarithms under `P` over `𝓔`
is the infimum of `klIntegral P` over the measures `μ` such that `∫ Y dμ ≤ P(𝓧)` for every `Y ∈ 𝓔`.
Both are attained: see `TauCeti.isGreatest_erealIntegral_log` and `TauCeti.isLeast_klIntegral`. The
expected logarithm of `X` is not `⊥` if `𝓔` contains `1`, by the bound for `Y = 1` and
`MeasureTheory.erealIntegral_log_ne_bot`. -/
theorem iSup_erealIntegral_log_eq_iInf_klIntegral [IsFiniteMeasure P]
    (h𝓔 : ∀ Y ∈ 𝓔, AEMeasurable Y P)
    (hX_bot : erealIntegral P (fun x ↦ ENNReal.log (X x)) ≠ ⊥) (hX : X ∈ 𝓔)
    (h_num : ∀ Y ∈ 𝓔, ∫⁻ x, Y x / X x ∂P ≤ P univ) :
    ⨆ Y ∈ 𝓔, erealIntegral P (fun x ↦ ENNReal.log (Y x)) =
      ⨅ (μ : Measure 𝓧) (_ : ∀ Y ∈ 𝓔, ∫⁻ x, Y x ∂μ ≤ P univ), P.klIntegral μ := by
  have h_sup := (isGreatest_erealIntegral_log h𝓔 hX h_num).isLUB.sSup_eq
  have h_inf := (isLeast_klIntegral (h𝓔 X hX) hX_bot hX h_num).isGLB.sInf_eq
  rw [sSup_image] at h_sup
  rw [sInf_image] at h_inf
  exact h_sup.trans h_inf.symm

end TauCeti
